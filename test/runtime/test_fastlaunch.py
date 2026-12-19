"""Unit, live-GPU correctness, and host-enqueue latency tests for fastlaunch."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import ctypes
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import time

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.launch import fastlaunch  # noqa: E402

try:
    import torch
except ImportError:  # pragma: no cover
    torch = None  # type: ignore[assignment]


def _cuda_available() -> bool:
    return torch is not None and bool(torch.cuda.is_available())


def _load_cuda_driver() -> ctypes.CDLL:
    cuda = ctypes.CDLL("libcuda.so.1")
    cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
    cuda.cuModuleLoadData.restype = ctypes.c_int
    cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
    cuda.cuModuleUnload.restype = ctypes.c_int
    cuda.cuModuleGetFunction.argtypes = [
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.c_void_p,
        ctypes.c_char_p,
    ]
    cuda.cuModuleGetFunction.restype = ctypes.c_int
    return cuda


def _sm_arch() -> str:
    assert torch is not None
    major, minor = torch.cuda.get_device_capability(0)
    return f"sm_{major}{minor}"


def _compile_ptx_to_cubin_or_ptx(ptx_source: str, tmp_dir: Path) -> bytes:
    """Assemble PTX to a real cubin with ptxas when available, else return NUL-terminated PTX."""
    ptxas = shutil.which("ptxas")
    if ptxas:
        ptx_path = tmp_dir / "test_kernel.ptx"
        cubin_path = tmp_dir / "test_kernel.cubin"
        ptx_path.write_text(ptx_source, encoding="utf-8")
        proc = subprocess.run(
            [ptxas, f"-arch={_sm_arch()}", str(ptx_path), "-o", str(cubin_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0 and cubin_path.is_file():
            return cubin_path.read_bytes()
    return ptx_source.encode("utf-8") + b"\x00"


class _LoadedTestKernel:
    def __init__(self, cuda: ctypes.CDLL, image: bytes, entry_name: str) -> None:
        self._cuda = cuda
        self._buf = ctypes.create_string_buffer(image, len(image))
        self.mod = ctypes.c_void_p()
        rc = cuda.cuModuleLoadData(ctypes.byref(self.mod), ctypes.cast(self._buf, ctypes.c_void_p))
        assert rc == 0, f"cuModuleLoadData failed (rc={rc})"
        self.fn = ctypes.c_void_p()
        rc = cuda.cuModuleGetFunction(ctypes.byref(self.fn), self.mod, entry_name.encode("utf-8"))
        assert rc == 0, f"cuModuleGetFunction({entry_name}) failed (rc={rc})"

    def unload(self) -> None:
        if self.mod.value:
            self._cuda.cuModuleUnload(self.mod)
            self.mod = ctypes.c_void_p()


# PTX kernels matching the exact ABIs of launch_5, launch_6, launch_7,
# launch_8_a2a, launch_8_p2p, and launch_generic (all with trailing counter_ptr).
_PTX_TEST_SUITE = r"""
.version 7.0
.target sm_80
.address_size 64

// 5-arg ABI: 3 ptrs + 2 i32s + counter_ptr
// Writes out[0] = in0[0] + in2[0] + a3 + a4 + counter[0] (tid==0, bid==0)
.visible .entry k_test_5(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .s32 p_a3,
    .param .s32 p_a4,
    .param .u64 p_cnt
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %cnt;
    .reg .s32 %a3, %a4, %v0, %v2, %vc, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE5;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.s32 %a3, [p_a3];
    ld.param.s32 %a4, [p_a4];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %v0, [%a0];
    ld.global.s32 %v2, [%a2];
    ld.global.s32 %vc, [%cnt];
    add.s32 %sum, %v0, %v2;
    add.s32 %sum, %sum, %a3;
    add.s32 %sum, %sum, %a4;
    add.s32 %sum, %sum, %vc;
    st.global.s32 [%a1], %sum;
    // Dirty counter to prove next launch resets it to 0
    mov.s32 %vc, 777;
    st.global.s32 [%cnt], %vc;
DONE5:
    ret;
}

// 6-arg ABI (matches twoshot_allreduce_bf16): 4 ptrs + 2 i32s + counter_ptr
// Writes out[0] = a0[0] + a2[0] + a3[0] + a4 + a5 + counter[0] into a1[0]
.visible .entry k_test_6(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .u64 p_a3,
    .param .s32 p_a4,
    .param .s32 p_a5,
    .param .u64 p_cnt
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %a3, %cnt;
    .reg .s32 %a4, %a5, %v0, %v2, %v3, %vc, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE6;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.u64 %a3, [p_a3];
    ld.param.s32 %a4, [p_a4];
    ld.param.s32 %a5, [p_a5];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %v0, [%a0];
    ld.global.s32 %v2, [%a2];
    ld.global.s32 %v3, [%a3];
    ld.global.s32 %vc, [%cnt];
    add.s32 %sum, %v0, %v2;
    add.s32 %sum, %sum, %v3;
    add.s32 %sum, %sum, %a4;
    add.s32 %sum, %sum, %a5;
    add.s32 %sum, %sum, %vc;
    st.global.s32 [%a1], %sum;
    mov.s32 %vc, 999;
    st.global.s32 [%cnt], %vc;
DONE6:
    ret;
}

// 6-arg ABI without trailing counter_ptr (for non-barrier / launch_only test)
.visible .entry k_test_6_nocnt(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .u64 p_a3,
    .param .s32 p_a4,
    .param .s32 p_a5
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %a3;
    .reg .s32 %a4, %a5, %v0, %v2, %v3, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE6N;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.u64 %a3, [p_a3];
    ld.param.s32 %a4, [p_a4];
    ld.param.s32 %a5, [p_a5];

    ld.global.s32 %v0, [%a0];
    ld.global.s32 %v2, [%a2];
    ld.global.s32 %v3, [%a3];
    add.s32 %sum, %v0, %v2;
    add.s32 %sum, %sum, %v3;
    add.s32 %sum, %sum, %a4;
    add.s32 %sum, %sum, %a5;
    st.global.s32 [%a1], %sum;
DONE6N:
    ret;
}

// 7-arg ABI (matches alltoall_varlen_bytes / tp_gemm_rs_tf32_bk32):
// 5 ptrs + 2 i32s + counter_ptr
// a2 points to an int32 array of length a6 (uploaded via pre-launch H2D).
// Writes a1[0] = a0[0] + sum(a2[0..a6-1]) + a3[0] + a4[0] + a5 + counter[0].
.visible .entry k_test_7(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .u64 p_a3,
    .param .u64 p_a4,
    .param .s32 p_a5,
    .param .s32 p_a6,
    .param .u64 p_cnt
) {
    .reg .pred %p0, %ploop;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %a3, %a4, %cnt, %off, %ptr;
    .reg .s32 %a5, %a6, %i, %v, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE7;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.u64 %a3, [p_a3];
    ld.param.u64 %a4, [p_a4];
    ld.param.s32 %a5, [p_a5];
    ld.param.s32 %a6, [p_a6];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %sum, [%a0];
    ld.global.s32 %v, [%a3];
    add.s32 %sum, %sum, %v;
    ld.global.s32 %v, [%a4];
    add.s32 %sum, %sum, %v;
    add.s32 %sum, %sum, %a5;
    ld.global.s32 %v, [%cnt];
    add.s32 %sum, %sum, %v;

    mov.s32 %i, 0;
LOOP7:
    setp.ge.s32 %ploop, %i, %a6;
    @%ploop bra ENDLOOP7;
    mul.wide.s32 %off, %i, 4;
    add.u64 %ptr, %a2, %off;
    ld.global.s32 %v, [%ptr];
    add.s32 %sum, %sum, %v;
    add.s32 %i, %i, 1;
    bra LOOP7;
ENDLOOP7:
    st.global.s32 [%a1], %sum;
    mov.s32 %v, 555;
    st.global.s32 [%cnt], %v;
DONE7:
    ret;
}

// 8-arg alltoall ABI: 6 ptrs + 2 i32s + counter_ptr
.visible .entry k_test_8_a2a(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .u64 p_a3,
    .param .u64 p_a4,
    .param .u64 p_a5,
    .param .s32 p_a6,
    .param .s32 p_a7,
    .param .u64 p_cnt
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %a3, %a4, %a5, %cnt;
    .reg .s32 %a6, %a7, %v, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE8A;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.u64 %a3, [p_a3];
    ld.param.u64 %a4, [p_a4];
    ld.param.u64 %a5, [p_a5];
    ld.param.s32 %a6, [p_a6];
    ld.param.s32 %a7, [p_a7];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %sum, [%a0];
    ld.global.s32 %v, [%a2];
    add.s32 %sum, %sum, %v;
    ld.global.s32 %v, [%a3];
    add.s32 %sum, %sum, %v;
    ld.global.s32 %v, [%a4];
    add.s32 %sum, %sum, %v;
    ld.global.s32 %v, [%a5];
    add.s32 %sum, %sum, %v;
    add.s32 %sum, %sum, %a6;
    add.s32 %sum, %sum, %a7;
    ld.global.s32 %v, [%cnt];
    add.s32 %sum, %sum, %v;
    st.global.s32 [%a1], %sum;
DONE8A:
    ret;
}

// 8-arg P2P exchange ABI: 3 ptrs + 5 i32s + counter_ptr
.visible .entry k_test_8_p2p(
    .param .u64 p_a0,
    .param .u64 p_a1,
    .param .u64 p_a2,
    .param .s32 p_a3,
    .param .s32 p_a4,
    .param .s32 p_a5,
    .param .s32 p_a6,
    .param .s32 p_a7,
    .param .u64 p_cnt
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %a0, %a1, %a2, %cnt;
    .reg .s32 %a3, %a4, %a5, %a6, %a7, %v, %sum;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONE8P;

    ld.param.u64 %a0, [p_a0];
    ld.param.u64 %a1, [p_a1];
    ld.param.u64 %a2, [p_a2];
    ld.param.s32 %a3, [p_a3];
    ld.param.s32 %a4, [p_a4];
    ld.param.s32 %a5, [p_a5];
    ld.param.s32 %a6, [p_a6];
    ld.param.s32 %a7, [p_a7];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %sum, [%a0];
    ld.global.s32 %v, [%a2];
    add.s32 %sum, %sum, %v;
    add.s32 %sum, %sum, %a3;
    add.s32 %sum, %sum, %a4;
    add.s32 %sum, %sum, %a5;
    add.s32 %sum, %sum, %a6;
    add.s32 %sum, %sum, %a7;
    ld.global.s32 %v, [%cnt];
    add.s32 %sum, %sum, %v;
    st.global.s32 [%a1], %sum;
DONE8P:
    ret;
}

// Generic mixed-ABI test: (u64 out, s32 neg_i, f32 scale, u64 h2d_in, u64 cnt)
.visible .entry k_test_generic(
    .param .u64 p_out,
    .param .s32 p_neg,
    .param .f32 p_scale,
    .param .u64 p_in,
    .param .u64 p_cnt
) {
    .reg .pred %p0;
    .reg .u32 %r_tid, %r_bid, %t;
    .reg .u64 %out, %in, %cnt;
    .reg .s32 %neg, %vin, %vc;
    .reg .f32 %scale, %f_in, %f_neg, %f_cnt, %res;

    mov.u32 %r_tid, %tid.x;
    mov.u32 %r_bid, %ctaid.x;
    or.b32 %t, %r_tid, %r_bid;
    setp.ne.u32 %p0, %t, 0;
    @%p0 bra DONEG;

    ld.param.u64 %out, [p_out];
    ld.param.s32 %neg, [p_neg];
    ld.param.f32 %scale, [p_scale];
    ld.param.u64 %in, [p_in];
    ld.param.u64 %cnt, [p_cnt];

    ld.global.s32 %vin, [%in];
    ld.global.s32 %vc, [%cnt];
    cvt.rn.f32.s32 %f_in, %vin;
    cvt.rn.f32.s32 %f_neg, %neg;
    cvt.rn.f32.s32 %f_cnt, %vc;
    mul.f32 %res, %f_in, %scale;
    add.f32 %res, %res, %f_neg;
    add.f32 %res, %res, %f_cnt;
    st.global.f32 [%out], %res;
DONEG:
    ret;
}
"""


def test_fastlaunch_available_and_zero_torch_abi(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """fastlaunch compiles cleanly into a user cache dir with zero PyTorch/CUDA link deps."""
    monkeypatch.setenv("KCERT_FASTLAUNCH_CACHE_DIR", str(tmp_path / "fl_cache"))
    fastlaunch.reset_cache_for_tests()
    try:
        assert fastlaunch.is_available(), f"fastlaunch unavailable: {fastlaunch.last_error()}"
        assert fastlaunch.last_error() is None
        so_path = fastlaunch.compiled_so_path()
        assert so_path is not None and so_path.is_file()
        assert str(so_path).startswith(str((tmp_path / "fl_cache").resolve()))

        # Confirm zero link-time dependency on PyTorch or CUDA SDK libraries
        ldd = shutil.which("ldd")
        if ldd:
            out = subprocess.check_output([ldd, str(so_path)], text=True)
            assert "libtorch" not in out
            assert "libcudart" not in out
            assert "libcuda.so" not in out
    finally:
        fastlaunch.reset_cache_for_tests()


def test_fastlaunch_concurrent_compile_is_race_free(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Concurrent multi-rank compilation into an empty cache dir must never race."""
    cache_dir = tmp_path / "concurrent_cache"
    monkeypatch.setenv("KCERT_FASTLAUNCH_CACHE_DIR", str(cache_dir))

    def _compile_one(_idx: int) -> Path:
        return fastlaunch._compile_shared_lib(fastlaunch._SOURCE_PATH)

    with ThreadPoolExecutor(max_workers=8) as ex:
        paths = list(ex.map(_compile_one, range(8)))

    assert len(set(paths)) == 1
    assert paths[0].is_file()
    leftover_tmps = [p for p in cache_dir.iterdir() if p.name.endswith(".tmp.so")]
    assert leftover_tmps == []


def test_fastlaunch_graceful_disable_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    """Disabling fastlaunch fails cleanly without crashing on import/probe."""
    monkeypatch.setenv("KCERT_DISABLE_FASTLAUNCH", "1")
    fastlaunch.reset_cache_for_tests()
    try:
        assert fastlaunch.is_available() is False
        assert fastlaunch.last_error() is not None
        with pytest.raises(RuntimeError, match="unavailable"):
            fastlaunch.launch_6(0, 1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    finally:
        monkeypatch.delenv("KCERT_DISABLE_FASTLAUNCH", raising=False)
        fastlaunch.reset_cache_for_tests()


@pytest.mark.skipif(not _cuda_available(), reason="CUDA GPU required")
def test_fastlaunch_all_abis_on_real_gpu(tmp_path: Path) -> None:
    """Verify launch_5, launch_6, launch_7, launch_7_with_h2d_i32, launch_8_a2a, launch_8_p2p, generic."""
    assert fastlaunch.is_available(), f"fastlaunch unavailable: {fastlaunch.last_error()}"
    assert torch is not None

    torch.cuda.set_device(0)
    stream = torch.cuda.current_stream(0)
    stream_ptr = int(stream.cuda_stream)

    cuda = _load_cuda_driver()
    image = _compile_ptx_to_cubin_or_ptx(_PTX_TEST_SUITE, tmp_path)

    k5 = _LoadedTestKernel(cuda, image, "k_test_5")
    k6 = _LoadedTestKernel(cuda, image, "k_test_6")
    k7 = _LoadedTestKernel(cuda, image, "k_test_7")
    k8a = _LoadedTestKernel(cuda, image, "k_test_8_a2a")
    k8p = _LoadedTestKernel(cuda, image, "k_test_8_p2p")
    kg = _LoadedTestKernel(cuda, image, "k_test_generic")
    try:
        # Shared buffers
        b0 = torch.tensor([10], dtype=torch.int32, device="cuda:0")
        b2 = torch.tensor([20], dtype=torch.int32, device="cuda:0")
        b3 = torch.tensor([30], dtype=torch.int32, device="cuda:0")
        b4 = torch.tensor([40], dtype=torch.int32, device="cuda:0")
        b5 = torch.tensor([50], dtype=torch.int32, device="cuda:0")
        stg = torch.zeros((1,), dtype=torch.int32, device="cuda:0")
        dst = torch.zeros((1,), dtype=torch.int32, device="cuda:0")
        cnt = torch.tensor([123456], dtype=torch.int32, device="cuda:0")

        # 1. launch_5 (3 ptrs + 2 i32s + counter reset + post-launch D2D copy)
        rc = fastlaunch.launch_5(
            k5.fn, 4, 128, 0, stream_ptr, 1, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(b2.data_ptr()),
            3, 4,
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 20 + 3 + 4 + 0(reset counter) = 37
        assert int(stg.item()) == 37
        assert int(dst.item()) == 37
        # Confirm kernel dirtied counter; next launch must reset it again
        assert int(cnt.item()) == 777

        # 2. launch_6 (4 ptrs + 2 i32s + cooperative + counter reset + D2D copy)
        dst.zero_()
        rc = fastlaunch.launch_6(
            k6.fn, 4, 128, 0, stream_ptr, 1, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(b2.data_ptr()), int(b3.data_ptr()),
            5, 6,
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 20 + 30 + 5 + 6 + 0 = 71
        assert int(stg.item()) == 71
        assert int(dst.item()) == 71
        assert int(cnt.item()) == 999

        # 3. launch_7_with_h2d_i32 (<= 8 inline int32s: pre-launch H2D + counter reset + D2D copy)
        h2d_dev = torch.zeros((16,), dtype=torch.int32, device="cuda:0")
        dst.zero_()
        rc = fastlaunch.launch_7_with_h2d_i32(
            k7.fn, 4, 128, 0, stream_ptr, 1, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(h2d_dev.data_ptr()),
            int(b3.data_ptr()), int(b4.data_ptr()),
            7, 4,
            h2d_dst=int(h2d_dev.data_ptr()),
            h2d_vals=(11, 22, 33, 44),
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 30 + 40 + 7 + (11+22+33+44=110) = 197
        assert int(dst.item()) == 197

        # 3b. launch_7_with_h2d_i32 (> 8 int32s fallback path)
        dst.zero_()
        vals12 = tuple(range(1, 13))  # sum = 78
        rc = fastlaunch.launch_7_with_h2d_i32(
            k7.fn, 2, 64, 0, stream_ptr, 0, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(h2d_dev.data_ptr()),
            int(b3.data_ptr()), int(b4.data_ptr()),
            2, 12,
            h2d_dst=int(h2d_dev.data_ptr()),
            h2d_vals=vals12,
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 30 + 40 + 2 + 78 = 160
        assert int(dst.item()) == 160

        # 4. launch_8_a2a (6 ptrs + 2 i32s + counter reset + D2D copy)
        dst.zero_()
        rc = fastlaunch.launch_8_a2a(
            k8a.fn, 4, 128, 0, stream_ptr, 1, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(b2.data_ptr()),
            int(b3.data_ptr()), int(b4.data_ptr()), int(b5.data_ptr()),
            8, 9,
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 20 + 30 + 40 + 50 + 8 + 9 = 167
        assert int(dst.item()) == 167

        # 5. launch_8_p2p (3 ptrs + 5 i32s + counter reset + D2D copy)
        dst.zero_()
        rc = fastlaunch.launch_8_p2p(
            k8p.fn, 4, 128, 0, stream_ptr, 1, int(cnt.data_ptr()),
            int(b0.data_ptr()), int(stg.data_ptr()), int(b2.data_ptr()),
            1, 2, 3, 4, 5,
            copy_dst=int(dst.data_ptr()), copy_src=int(stg.data_ptr()), copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 + 20 + 1 + 2 + 3 + 4 + 5 = 45
        assert int(dst.item()) == 45

        # 6. launch_generic (mixed pointer/i32/f32 + H2D bytes + counter + D2D copy)
        f_stg = torch.zeros((1,), dtype=torch.float32, device="cuda:0")
        f_dst = torch.zeros((1,), dtype=torch.float32, device="cuda:0")
        h2d_scalar = torch.zeros((1,), dtype=torch.int32, device="cuda:0")
        cnt.fill_(4242)
        rc = fastlaunch.launch_generic(
            kg.fn,
            (2, 1, 1),
            (64, 1, 1),
            0,
            stream_ptr,
            1,
            int(cnt.data_ptr()),
            [
                ("pointer", int(f_stg.data_ptr())),
                ("i32", -5),
                ("f32", 2.5),
                ("pointer", int(h2d_scalar.data_ptr())),
            ],
            h2d_dst=int(h2d_scalar.data_ptr()),
            h2d_src=(ctypes.c_int32 * 1)(10),
            h2d_bytes=4,
            copy_dst=int(f_dst.data_ptr()),
            copy_src=int(f_stg.data_ptr()),
            copy_bytes=4,
        )
        assert rc == 0
        stream.synchronize()
        # 10 * 2.5 + (-5) + 0(counter) = 20.0
        assert abs(float(f_dst.item()) - 20.0) < 1e-5
    finally:
        k5.unload()
        k6.unload()
        k7.unload()
        k8a.unload()
        k8p.unload()
        kg.unload()


@pytest.mark.skipif(not _cuda_available(), reason="CUDA GPU required")
def test_fastlaunch_launch_6_host_enqueue_latency_under_10us(tmp_path: Path) -> None:
    """Benchmark kcert_fl_launch_6 host-enqueue latency and verify < 10 us per call."""
    assert fastlaunch.is_available(), f"fastlaunch unavailable: {fastlaunch.last_error()}"
    assert torch is not None

    torch.cuda.set_device(0)
    stream = torch.cuda.current_stream(0)
    stream_ptr = int(stream.cuda_stream)

    cuda = _load_cuda_driver()
    image = _compile_ptx_to_cubin_or_ptx(_PTX_TEST_SUITE, tmp_path)
    k6 = _LoadedTestKernel(cuda, image, "k_test_6")
    k6_nocnt = _LoadedTestKernel(cuda, image, "k_test_6_nocnt")
    try:
        a0 = torch.tensor([1], dtype=torch.int32, device="cuda:0")
        a1 = torch.zeros((1024,), dtype=torch.int32, device="cuda:0")
        a2 = torch.tensor([2], dtype=torch.int32, device="cuda:0")
        a3 = torch.tensor([3], dtype=torch.int32, device="cuda:0")
        dst = torch.zeros((1024,), dtype=torch.int32, device="cuda:0")
        cnt = torch.zeros((1,), dtype=torch.int32, device="cuda:0")

        p0 = int(a0.data_ptr())
        p1 = int(a1.data_ptr())
        p2 = int(a2.data_ptr())
        p3 = int(a3.data_ptr())
        pdst = int(dst.data_ptr())
        pcnt = int(cnt.data_ptr())
        fn = k6.fn

        # Warmup
        for _ in range(50):
            rc = fastlaunch.launch_6(fn, 4, 128, 0, stream_ptr, 1, pcnt, p0, p1, p2, p3, 0, 1, pdst, p1, 4096)
            assert rc == 0
        stream.synchronize()

        # Measure full launch_6 (cuMemsetD32Async + cuLaunchCooperativeKernel + cuMemcpyDtoDAsync_v2)
        iters = 200
        samples_full_us: list[float] = []
        for _ in range(7):
            stream.synchronize()
            t0 = time.perf_counter()
            for ep in range(iters):
                rc = fastlaunch.launch_6(
                    fn, 4, 128, 0, stream_ptr, 1, pcnt,
                    p0, p1, p2, p3, 0, ep,
                    pdst, p1, 4096,
                )
                if rc != 0:
                    raise AssertionError(f"launch_6 failed (rc={rc})")
            t1 = time.perf_counter()
            stream.synchronize()
            samples_full_us.append((t1 - t0) * 1e6 / iters)

        # Measure launch_6 without optional D2D copy (cuMemsetD32Async + cuLaunchCooperativeKernel)
        samples_nocopy_us: list[float] = []
        for _ in range(7):
            stream.synchronize()
            t0 = time.perf_counter()
            for ep in range(iters):
                rc = fastlaunch.launch_6(
                    fn, 4, 128, 0, stream_ptr, 1, pcnt,
                    p0, p1, p2, p3, 0, ep,
                )
                if rc != 0:
                    raise AssertionError(f"launch_6 failed (rc={rc})")
            t1 = time.perf_counter()
            stream.synchronize()
            samples_nocopy_us.append((t1 - t0) * 1e6 / iters)

        # Measure pure kernel launch (no counter memset, no D2D copy)
        fn_nocnt = k6_nocnt.fn
        samples_launch_only_us: list[float] = []
        for _ in range(7):
            stream.synchronize()
            t0 = time.perf_counter()
            for ep in range(iters):
                rc = fastlaunch.launch_6(
                    fn_nocnt, 4, 128, 0, stream_ptr, 0, 0,
                    p0, p1, p2, p3, 0, ep,
                )
                if rc != 0:
                    raise AssertionError(f"launch_6 failed (rc={rc})")
            t1 = time.perf_counter()
            stream.synchronize()
            samples_launch_only_us.append((t1 - t0) * 1e6 / iters)

        med_full = statistics.median(samples_full_us)
        med_nocopy = statistics.median(samples_nocopy_us)
        med_launch = statistics.median(samples_launch_only_us)
        print(
            f"\n[fastlaunch bench] launch_6 median host-enqueue: "
            f"launch_only={med_launch:.2f} us/call, "
            f"memset+coop={med_nocopy:.2f} us/call, "
            f"full(memset+coop+d2d)={med_full:.2f} us/call"
        )
        assert med_launch < 10.0, f"Expected < 10 us host-enqueue (launch_only), got {med_launch:.2f} us"
        assert med_nocopy < 10.0, f"Expected < 10 us host-enqueue (memset+coop), got {med_nocopy:.2f} us"
        assert med_full < 15.0, f"Expected < 15 us host-enqueue (memset+coop+d2d), got {med_full:.2f} us"
    finally:
        k6.unload()
        k6_nocnt.unload()


# ---------------------------------------------------------------------------
# Shared infrastructure tests: runtime/cache.py & runtime/launch/_cuda_driver.py
# ---------------------------------------------------------------------------


def test_runtime_cache_atomic_file_build_and_artifact_cache(tmp_path: Path) -> None:
    """Verify atomic_write_bytes, atomic_file_build, and AtomicArtifactCache concurrency."""
    from runtime.cache import (
        AtomicArtifactCache,
        atomic_file_build,
        atomic_write_bytes,
        sha256_digest,
    )

    assert sha256_digest("abc", b"123") == sha256_digest(b"abc123")

    raw_target = tmp_path / "sub" / "blob.bin"
    atomic_write_bytes(raw_target, b"v1")
    assert raw_target.read_bytes() == b"v1"
    atomic_write_bytes(raw_target, b"v2-updated")
    assert raw_target.read_bytes() == b"v2-updated"

    # Stamp hit vs mismatch rebuild + failure cleanup without clobbering existing artifact
    out_file = tmp_path / "art.cubin"
    stamp_file = tmp_path / ".art.cubin.sha256"
    build_calls: list[str] = []

    def _build_v1(tmp_out: Path) -> None:
        build_calls.append("v1")
        tmp_out.write_bytes(b"CUBIN_V1")

    atomic_file_build(out_file, stamp_file, "stamp-1", _build_v1)
    assert out_file.read_bytes() == b"CUBIN_V1"
    assert build_calls == ["v1"]

    # Matching stamp skips build
    atomic_file_build(out_file, stamp_file, "stamp-1", _build_v1)
    assert build_calls == ["v1"]

    # Failed rebuild leaves existing artifact intact and cleans temp files
    def _build_fail(tmp_out: Path) -> None:
        tmp_out.write_bytes(b"PARTIAL")
        raise RuntimeError("boom")

    with pytest.raises(RuntimeError, match="boom"):
        atomic_file_build(out_file, stamp_file, "stamp-2", _build_fail)
    assert out_file.read_bytes() == b"CUBIN_V1"
    assert [p for p in tmp_path.iterdir() if ".tmp" in p.name] == []

    # Different stamp rebuilds cleanly
    atomic_file_build(out_file, stamp_file, "stamp-2", lambda p: p.write_bytes(b"CUBIN_V2"))
    assert out_file.read_bytes() == b"CUBIN_V2"

    # AtomicArtifactCache concurrent get_or_build_bytes runs build_fn exactly once
    cache = AtomicArtifactCache(tmp_path / "cache_root")
    counter = {"n": 0}

    def _build_bytes() -> bytes:
        counter["n"] += 1
        time.sleep(0.02)
        return b"SHARED_ARTIFACT_BYTES"

    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(
            ex.map(
                lambda _: cache.get_or_build_bytes("mod.bin", _build_bytes, expected_stamp="s1"),
                range(8),
            )
        )
    assert all(data == b"SHARED_ARTIFACT_BYTES" for data, _ in results)
    assert counter["n"] == 1
    assert sum(1 for _, hit in results if not hit) == 1
    assert cache.is_fresh("mod.bin", "s1") is True
    assert cache.is_fresh("mod.bin", "other") is False


def test_cuda_driver_shim_binding_context_errors_and_canonical_ipc_handle() -> None:
    """Verify _cuda_driver.py canonical CUipcMemHandle, mock-safe binding, error strings, and context guard."""
    import inspect
    from runtime.launch import _cuda_driver as drv
    from runtime.launch import multigpu_ipc

    # Canonical single ctypes.Structure definition (prevents LP_CUipcMemHandle mismatches)
    assert drv.CUipcMemHandle is multigpu_ipc.CUipcMemHandle
    assert "cuLaunchCooperativeKernelMultiDevice" not in inspect.getsource(drv)

    class _MockDriver:
        def __init__(self) -> None:
            self.ctx = 0x100
            self.ops: list[tuple[object, ...]] = []

        def cuDeviceGetCount(self, out_ptr: Any) -> int:
            out_ptr._obj.value = 4
            return 0

        def cuDeviceGetAttribute(self, out_ptr: Any, attrib: int, dev: int) -> int:
            out_ptr._obj.value = attrib + dev
            return 0

        def cuDeviceGetP2PAttribute(self, out_ptr: Any, attrib: int, src: int, dst: int) -> int:
            out_ptr._obj.value = 1 if src != dst else 0
            return 0

        def cuCtxGetCurrent(self, out_ptr: Any) -> int:
            out_ptr._obj.value = self.ctx
            return 0

        def cuCtxSetCurrent(self, ctx: Any) -> int:
            val = ctx.value if isinstance(ctx, ctypes.c_void_p) else int(ctx)
            self.ctx = val
            self.ops.append(("cuCtxSetCurrent", val))
            return 0

        def cuMemsetD32Async(self, ptr: int, val: int, words: int, stream: Any) -> int:
            self.ops.append(("D32", ptr, val, words))
            return 0

        def cuMemsetD8Async(self, ptr: int, val: int, nbytes: int, stream: Any) -> int:
            self.ops.append(("D8", ptr, val, nbytes))
            return 0

        def cuStreamSynchronize(self, _stream: Any) -> int:
            self.ops.append(("sync",))
            return 0

        def cuGetErrorName(self, code: int, out_ptr: Any) -> int:
            if code == 700:
                out_ptr._obj.value = b"CUDA_ERROR_ILLEGAL_ADDRESS"
                return 0
            return 1

        def cuGetErrorString(self, code: int, out_ptr: Any) -> int:
            if code == 700:
                out_ptr._obj.value = b"an illegal memory access was encountered"
                return 0
            return 1

    mock = _MockDriver()
    shim = drv.CudaDriverShim(mock, prefix="test_drv")
    assert shim.lib is mock
    assert shim.query_device_count() == 4
    assert shim.query_device_attribute(10, 2) == 12
    assert shim.query_p2p_attribute(2, 0, 1) == 1

    # Context guard saves & restores even when inner block raises
    with pytest.raises(ValueError, match="inner"):
        with shim.preserve_context():
            mock.cuCtxSetCurrent(0x200)
            assert mock.ctx == 0x200
            raise ValueError("inner")
    assert mock.ctx == 0x100

    # Rich error formatting via cuGetErrorName + cuGetErrorString
    with pytest.raises(RuntimeError, match="CUDA_ERROR_ILLEGAL_ADDRESS"):
        shim.check(700, "cuLaunchKernel")

    # zero_device_memory picks D32 for 4-byte multiples and D8 otherwise
    shim.zero_device_memory(0x1000, 16, ctypes.c_void_p(0), synchronize=True)
    shim.zero_device_memory(0x2000, 5, ctypes.c_void_p(0), synchronize=False)
    assert ("D32", 0x1000, 0, 4) in mock.ops
    assert ("D8", 0x2000, 0, 5) in mock.ops
    assert mock.ops.count(("sync",)) == 1

    # pack_kernel_arg handles pointers, signed/unsigned ints, floats
    assert isinstance(drv.pack_kernel_arg("pointer", 0x1234), ctypes.c_uint64)
    assert isinstance(drv.pack_kernel_arg("i32", -7), ctypes.c_int32)
    assert isinstance(drv.pack_kernel_arg("u32", (1 << 31) + 5), ctypes.c_uint32)
    assert isinstance(drv.pack_kernel_arg("f32", 1.5), ctypes.c_float)
    assert isinstance(drv.pack_kernel_arg("f64", 2.5), ctypes.c_double)

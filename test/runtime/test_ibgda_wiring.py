"""Comprehensive unit & negative tests for KCert P_M4 IBGDA wiring:

1. ``verify_emitted_sync`` P_M4 positive + all 4 negative controls.
2. ``find_nvshmem_paths()`` / ``is_ibgda_available()`` graceful absence & mocked probing.
3. ``kcert_ibgda_device.cu`` API inspection, real ``nvcc`` compile verification (when
   ``nvcc`` is installed), and fail-closed ``link_ptx_with_ibgda_nvshmem`` pipeline tests
   proving invalid PTX is rejected *before* ``ptxas``/``nvlink`` are invoked.
4. ``HostStreamBankReuseGuard`` stream-switch ``cudaEvent`` bridge, 2-bank ping-pong pool,
   and mocked ``MultiGpuIbgdaProcessContext`` lifecycle tests.
"""
from __future__ import annotations

import ctypes
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.verify_emitted_sync import (  # noqa: E402
    SyncTranslationValidationError,
    assert_emitted_sync_valid,
    verify_emitted_sync,
)
from runtime.launch import multigpu_ibgda as ibgda  # noqa: E402
from runtime.launch.multigpu import MultiGpuPlanRejected  # noqa: E402
from runtime.launch.multigpu_ibgda import (  # noqa: E402
    HostStreamBankReuseGuard,
    IBGDA_COLLECTIVE_ABI,
    IbgdaBankPair,
    KCERT_IBGDA_DEVICE_CU,
    MultiGpuIbgdaProcessContext,
    build_ibgda_device_artifacts,
    compile_ibgda_kernel_to_ptx,
    find_nvshmem_paths,
    is_ibgda_available,
    link_ptx_with_ibgda_nvshmem,
    load_or_compile_ibgda_cubin,
    pack_ibgda_collective_args,
)


# ---------------------------------------------------------------------------
# Shared P_M4 test fixtures / PTX snippets
# ---------------------------------------------------------------------------

IBGDA_MANIFEST: list[dict[str, Any]] = [
    {"kind": "gpu_settle_cta"},
    {"kind": "ibgda_put_nbi"},
    {"kind": "gpu_settle_cta"},
    {"kind": "ibgda_quiet"},
    {"kind": "ibgda_signal"},
    {"kind": "ibgda_sys_acquire"},
    {"kind": "gpu_settle_cta"},
]

VALID_IBGDA_PTX = """
.version 8.0
.target sm_90a
.address_size 64

.extern .func kcert_ibgda_putmem_nbi_block (
    .param .b64 p0, .param .b64 p1, .param .b64 p2, .param .b32 p3
);
.extern .func kcert_ibgda_quiet ();
.extern .func kcert_ibgda_signal_op (
    .param .b64 p0, .param .b64 p1, .param .b32 p2, .param .b32 p3
);

.visible .entry kcert_ibgda_ring_kernel() {
    .reg .pred %p<2>;
    .reg .u64 %rd<4>;
    bar.sync 0;
    call.uni kcert_ibgda_putmem_nbi_block, (p0, p1, p2, p3);
    bar.sync 0;
    call.uni kcert_ibgda_quiet, ();
    call.uni kcert_ibgda_signal_op, (sp0, sp1, sp2, sp3);
    {
        .reg .pred %kp;
        .reg .u64 %ksig;
    KIBGDA_WAIT:
        ld.acquire.sys.global.u64 %ksig, [%rd1];
        setp.lt.u64 %kp, %ksig, %rd2;
        @%kp bra KIBGDA_WAIT;
    }
    bar.sync 0;
    ret;
}
"""


def _make_mock_nvshmem_tree(root: Path, *, lib_subdir: str = "lib") -> dict[str, Path]:
    inc = root / "include"
    lib = root / lib_subdir
    inc.mkdir(parents=True, exist_ok=True)
    lib.mkdir(parents=True, exist_ok=True)
    (inc / "nvshmem.h").write_text("/* mock nvshmem.h */\n", encoding="utf-8")
    (inc / "nvshmemx.h").write_text("/* mock nvshmemx.h */\n", encoding="utf-8")
    (lib / "libnvshmem_device.a").write_bytes(b"!<arch>\n")
    (lib / "libnvshmem_host.so").write_bytes(b"\x7fELFmock")
    return {
        "include": inc.resolve(),
        "lib": lib.resolve(),
        "device_lib": (lib / "libnvshmem_device.a").resolve(),
        "host_lib": (lib / "libnvshmem_host.so").resolve(),
    }


# ---------------------------------------------------------------------------
# 1. verify_emitted_sync P_M4 positive + 4 negative controls
# ---------------------------------------------------------------------------


def test_p_m4_verify_positive_and_four_negatives() -> None:
    """End-to-end P_M4 positive control + all 4 fail-closed negative controls."""
    # Positive
    rep_ok = assert_emitted_sync_valid(
        IBGDA_MANIFEST,
        VALID_IBGDA_PTX,
        entry_point="kcert_ibgda_ring_kernel",
    )
    assert rep_ok.ok is True
    assert rep_ok.ptx_counts["ibgda_put_nbi"] == 1
    assert rep_ok.ptx_counts["ibgda_quiet"] == 1
    assert rep_ok.ptx_counts["ibgda_signal"] == 1
    assert rep_ok.ptx_counts["ibgda_sys_acquire"] == 1

    # Negative 1: missing quiet
    neg1 = VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", "// omitted quiet")
    r1 = verify_emitted_sync(IBGDA_MANIFEST, neg1)
    assert r1.ok is False
    assert any("P_M4 violation" in v for v in r1.violations)

    # Negative 2: fence.sc.sys / membar.sys / bar.sync 0 cannot replace IBGDA_QUIET
    for bad_fence in ("fence.sc.sys;", "membar.sys;", "bar.sync 0;"):
        neg2 = VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", bad_fence)
        r2 = verify_emitted_sync(
            [{"kind": "ibgda_put_nbi"}, {"kind": "ibgda_signal"}, {"kind": "ibgda_sys_acquire"}],
            neg2,
        )
        assert r2.ok is False
        assert any("P_M4 violation" in v for v in r2.violations)

    # Negative 3: conditional branch bypassing quiet before signal
    neg3 = VALID_IBGDA_PTX.replace(
        "call.uni kcert_ibgda_quiet, ();",
        "@%p0 bra L_SKIP_Q;\n    call.uni kcert_ibgda_quiet, ();\nL_SKIP_Q:",
    )
    r3 = verify_emitted_sync(IBGDA_MANIFEST, neg3)
    assert r3.ok is False
    assert r3.ptx_counts["ibgda_quiet"] == 1
    assert any("P_M4 violation" in v for v in r3.violations)

    # Negative 4: volatile load instead of ld.acquire.sys (NVSHMEM 2.11.0 bug)
    neg4 = VALID_IBGDA_PTX.replace(
        "ld.acquire.sys.global.u64 %ksig, [%rd1];",
        "ld.volatile.global.u64 %ksig, [%rd1];",
    )
    r4 = verify_emitted_sync(IBGDA_MANIFEST, neg4)
    assert r4.ok is False
    assert r4.ptx_counts["ibgda_sys_acquire"] == 0
    assert any("ld.acquire.sys" in v for v in r4.violations)


# ---------------------------------------------------------------------------
# 2. find_nvshmem_paths() & is_ibgda_available()
# ---------------------------------------------------------------------------


def test_find_nvshmem_paths_graceful_when_absent(monkeypatch: pytest.MonkeyPatch) -> None:
    """When NVSHMEM env vars and standard paths are absent, return None / False cleanly."""
    for var in (
        "TACC_NVSHMEM_INC",
        "TACC_NVSHMEM_LIB",
        "TACC_NVSHMEM_DIR",
        "KCERT_NVSHMEM_HOME",
        "NVSHMEM_HOME",
    ):
        monkeypatch.delenv(var, raising=False)
    monkeypatch.setattr(ibgda, "_probe_nvshmem_root", lambda _p: None)
    monkeypatch.setattr(ibgda, "_probe_nvshmem_pair", lambda _i, _l: None)

    assert find_nvshmem_paths() is None
    assert is_ibgda_available() is False


def test_find_nvshmem_paths_tacc_and_home_env(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Probes TACC_NVSHMEM_INC/LIB first, then NVSHMEM_HOME (including lib64)."""
    for var in (
        "TACC_NVSHMEM_INC",
        "TACC_NVSHMEM_LIB",
        "TACC_NVSHMEM_DIR",
        "KCERT_NVSHMEM_HOME",
        "NVSHMEM_HOME",
    ):
        monkeypatch.delenv(var, raising=False)

    tacc_tree = _make_mock_nvshmem_tree(tmp_path / "tacc_nvshmem", lib_subdir="lib")
    home_tree = _make_mock_nvshmem_tree(tmp_path / "home_nvshmem", lib_subdir="lib64")

    # NVSHMEM_HOME with lib64
    monkeypatch.setenv("NVSHMEM_HOME", str(tmp_path / "home_nvshmem"))
    found_home = find_nvshmem_paths()
    assert found_home == home_tree

    # TACC_NVSHMEM_INC/LIB overrides NVSHMEM_HOME
    monkeypatch.setenv("TACC_NVSHMEM_INC", str(tacc_tree["include"]))
    monkeypatch.setenv("TACC_NVSHMEM_LIB", str(tacc_tree["lib"]))
    found_tacc = find_nvshmem_paths()
    assert found_tacc == tacc_tree

    # Missing libnvshmem_device.a fails closed (does not return partial paths)
    (tacc_tree["lib"] / "libnvshmem_device.a").unlink()
    found_fallback = find_nvshmem_paths()
    assert found_fallback == home_tree

    # is_ibgda_available reflects both NVSHMEM and CUDA CLI tool presence
    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: tmp_path / name)
    assert is_ibgda_available() is True
    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: None if name == "nvlink" else tmp_path / name)
    assert is_ibgda_available() is False


# ---------------------------------------------------------------------------
# 3. kcert_ibgda_device.cu inspection, real nvcc check, & fail-closed link pipeline
# ---------------------------------------------------------------------------


def test_kcert_ibgda_device_cu_exports_required_abi() -> None:
    """Verify kcert_ibgda_device.cu declares every required device wrapper & host C shim."""
    assert KCERT_IBGDA_DEVICE_CU.is_file()
    src = KCERT_IBGDA_DEVICE_CU.read_text(encoding="utf-8")

    # Device-side extern "C" __device__ __noinline__ wrappers
    for sym in (
        'extern "C" __device__ __noinline__ void kcert_ibgda_putmem_nbi_block',
        'extern "C" __device__ __noinline__ void kcert_ibgda_quiet',
        'extern "C" __device__ __noinline__ void kcert_ibgda_signal_op',
    ):
        assert sym in src, f"Missing device wrapper declaration: {sym}"

    assert "nvshmemx_putmem_nbi_block(" in src
    assert "nvshmem_quiet(" in src
    assert "nvshmemx_signal_op(" in src
    assert "NVSHMEM_SIGNAL_SET" in src
    assert "NVSHMEM_SIGNAL_ADD" in src

    # Host-side extern "C" lifecycle shims (zero PyTorch ABI)
    for host_sym in (
        "kcert_ibgda_uniqueid_size",
        "kcert_ibgda_get_uniqueid",
        "kcert_ibgda_init_uniqueid",
        "kcert_ibgda_malloc",
        "kcert_ibgda_free",
        "kcert_ibgda_module_init",
        "kcert_ibgda_module_finalize",
        "kcert_ibgda_barrier_all_on_stream",
        "kcert_ibgda_my_pe",
        "kcert_ibgda_n_pes",
        "kcert_ibgda_finalize",
    ):
        assert host_sym in src, f"Missing host lifecycle shim: {host_sym}"

    assert "nvshmemx_cumodule_init(" in src
    assert "nvshmemx_cumodule_finalize(" in src
    assert "nvshmemx_set_attr_uniqueid_args(" in src
    assert "NVSHMEMX_INIT_WITH_UNIQUEID" in src
    assert "#include <torch" not in src
    assert "#include <ATen" not in src


def test_kcert_ibgda_device_cu_compiles_with_real_nvcc_against_stub_headers(
    tmp_path: Path,
) -> None:
    """When real nvcc is present, verify kcert_ibgda_device.cu compiles cleanly to both
    relocatable device object (-dc) and host shared library (-shared) against stub headers."""
    nvcc = shutil.which("nvcc")
    if nvcc is None:
        pytest.skip("nvcc not installed on host")

    inc = tmp_path / "stub_nvshmem" / "include"
    lib = tmp_path / "stub_nvshmem" / "lib"
    inc.mkdir(parents=True)
    lib.mkdir(parents=True)

    (inc / "nvshmem.h").write_text(
        """
        #pragma once
        #include <stddef.h>
        #include <stdint.h>
        #define NVSHMEM_SIGNAL_SET 9
        #define NVSHMEM_SIGNAL_ADD 10
        #ifdef __cplusplus
        extern "C" {
        #endif
        __device__ void nvshmem_quiet(void);
        void* nvshmem_malloc(size_t size);
        void nvshmem_free(void* ptr);
        void nvshmem_barrier_all(void);
        int nvshmem_my_pe(void);
        int nvshmem_n_pes(void);
        void nvshmem_finalize(void);
        void nvshmemx_hostlib_finalize(void);
        #ifdef __cplusplus
        }
        #endif
        """,
        encoding="utf-8",
    )
    (inc / "nvshmemx.h").write_text(
        """
        #pragma once
        #include <cuda.h>
        #include <cuda_runtime.h>
        #include <nvshmem.h>
        typedef struct { char internal[128]; } nvshmemx_uniqueid_t;
        typedef struct { void* mpi_comm; nvshmemx_uniqueid_t uid; int rank; int nranks; } nvshmemx_init_attr_t;
        #define NVSHMEMX_UNIQUEID_INITIALIZER {{0}}
        #define NVSHMEMX_INIT_ATTR_INITIALIZER {0}
        #define NVSHMEMX_INIT_WITH_UNIQUEID (1u << 1)
        #ifdef __cplusplus
        extern "C" {
        #endif
        __device__ void nvshmemx_putmem_nbi_block(void* dest, const void* source, size_t nelems, int pe);
        __device__ void nvshmemx_signal_op(uint64_t* sig_addr, uint64_t signal, int sig_op, int pe);
        int nvshmemx_get_uniqueid(nvshmemx_uniqueid_t* id);
        int nvshmemx_set_attr_uniqueid_args(int myrank, int nranks, nvshmemx_uniqueid_t* id, nvshmemx_init_attr_t* attr);
        int nvshmemx_init_attr(unsigned int flags, nvshmemx_init_attr_t* attributes);
        int nvshmemx_hostlib_init_attr(unsigned int flags, nvshmemx_init_attr_t* attributes);
        int nvshmemx_cumodule_init(CUmodule module);
        int nvshmemx_cumodule_finalize(CUmodule module);
        void nvshmemx_barrier_all_on_stream(cudaStream_t stream);
        #ifdef __cplusplus
        }
        #endif
        """,
        encoding="utf-8",
    )

    # Build a tiny stub libnvshmem_host.so so -lnvshmem_host links cleanly
    stub_c = tmp_path / "stub_host.c"
    stub_c.write_text(
        """
        #include <stddef.h>
        void* nvshmem_malloc(size_t s) { (void)s; return (void*)0x1000; }
        void nvshmem_free(void* p) { (void)p; }
        void nvshmem_barrier_all(void) {}
        int nvshmem_my_pe(void) { return 0; }
        int nvshmem_n_pes(void) { return 1; }
        void nvshmem_finalize(void) {}
        void nvshmemx_hostlib_finalize(void) {}
        int nvshmemx_get_uniqueid(void* id) { (void)id; return 0; }
        int nvshmemx_set_attr_uniqueid_args(int r, int n, void* id, void* a) { (void)r;(void)n;(void)id;(void)a; return 0; }
        int nvshmemx_init_attr(unsigned int f, void* a) { (void)f;(void)a; return 0; }
        int nvshmemx_hostlib_init_attr(unsigned int f, void* a) { (void)f;(void)a; return 0; }
        int nvshmemx_cumodule_init(void* m) { (void)m; return 0; }
        int nvshmemx_cumodule_finalize(void* m) { (void)m; return 0; }
        void nvshmemx_barrier_all_on_stream(void* s) { (void)s; }
        """,
        encoding="utf-8",
    )
    cc = shutil.which("gcc") or shutil.which("cc")
    if cc is None:
        pytest.skip("gcc/cc not installed")
    subprocess.run(
        [cc, "-shared", "-fPIC", str(stub_c), "-o", str(lib / "libnvshmem_host.so")],
        check=True,
    )
    (lib / "libnvshmem_device.a").write_bytes(b"!<arch>\n")

    nv_paths = {
        "include": inc,
        "lib": lib,
        "device_lib": lib / "libnvshmem_device.a",
        "host_lib": lib / "libnvshmem_host.so",
    }
    cache_dir = tmp_path / "cache"
    dev_obj, host_so = build_ibgda_device_artifacts(
        "sm_80",
        cache_dir,
        nvshmem_paths=nv_paths,
    )
    assert dev_obj.is_file() and dev_obj.name == "kcert_ibgda_device_sm_80.o"
    assert host_so.is_file() and host_so.name == "libkcert_ibgda_host_sm_80.so"

    # Load host_so via _IbgdaHostLib and verify ctypes binding works end-to-end!
    host_lib = ibgda._IbgdaHostLib(host_so)
    assert host_lib.uniqueid_size() == 128
    assert len(host_lib.get_uniqueid()) == 128
    assert host_lib.my_pe() == 0
    assert host_lib.n_pes() == 1


def test_link_ptx_rejects_invalid_ptx_before_invoking_ptxas_or_nvlink(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Fail-closed guarantee: link_ptx_with_ibgda_nvshmem MUST reject invalid P_M4 PTX
    BEFORE invoking nvcc, ptxas, or nvlink."""
    invoked_cmds: list[list[str]] = []

    def _forbid_run(cmd: Any, what: str) -> str:
        invoked_cmds.append([str(c) for c in cmd])
        raise AssertionError(f"Tool should NEVER have been invoked: {what}: {cmd}")

    monkeypatch.setattr(ibgda, "_run_tool", _forbid_run)

    nv_paths = _make_mock_nvshmem_tree(tmp_path / "nvshmem")
    bad_variants = [
        VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", "// dropped quiet"),
        VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", "fence.sc.sys;"),
        VALID_IBGDA_PTX.replace(
            "call.uni kcert_ibgda_quiet, ();",
            "@%p0 bra L_SKIP;\n call.uni kcert_ibgda_quiet, ();\nL_SKIP:",
        ),
        VALID_IBGDA_PTX.replace(
            "ld.acquire.sys.global.u64 %ksig, [%rd1];",
            "ld.volatile.global.u64 %ksig, [%rd1];",
        ),
    ]

    for bad_ptx in bad_variants:
        with pytest.raises(SyncTranslationValidationError):
            link_ptx_with_ibgda_nvshmem(
                bad_ptx,
                IBGDA_MANIFEST,
                sm="sm_90a",
                cache_dir=tmp_path / "cache",
                verify=True,
                nvshmem_paths=nv_paths,
            )

    assert invoked_cmds == []


def test_link_ptx_mock_pipeline_invokes_ptxas_c_and_nvlink_and_caches(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Mock link pipeline: validates P_M4, runs ptxas -c and nvlink with device object +
    libnvshmem_device.a, returns (cubin_bytes, report), and reuses cache on 2nd call."""
    nv_paths = _make_mock_nvshmem_tree(tmp_path / "nvshmem")
    calls: list[tuple[str, list[str]]] = []

    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: tmp_path / "bin" / name)

    def _fake_run(cmd: Any, what: str) -> str:
        argv = [str(c) for c in cmd]
        calls.append((what, argv))
        out_idx = argv.index("-o") + 1
        out_path = Path(argv[out_idx])
        if "ptxas" in argv[0]:
            assert "-c" in argv
            assert "-arch=sm_90a" in argv
            out_path.write_bytes(b"MOCK_OBJ_BYTES")
        elif "nvlink" in argv[0]:
            assert "-arch=sm_90a" in argv
            assert str(nv_paths["device_lib"]) in argv
            assert any("kcert_ibgda_device_sm_90a.o" in a for a in argv)
            out_path.write_bytes(b"\x7fELF_MOCK_IBGDA_CUBIN")
        elif "nvcc" in argv[0]:
            out_path.write_bytes(b"MOCK_NVCC_ARTIFACT")
        return ""

    monkeypatch.setattr(ibgda, "_run_tool", _fake_run)

    cache_dir = tmp_path / "cache"
    cubin1, report1 = link_ptx_with_ibgda_nvshmem(
        VALID_IBGDA_PTX,
        IBGDA_MANIFEST,
        sm="sm_90a",
        cache_dir=cache_dir,
        verify=True,
        nvshmem_paths=nv_paths,
    )
    assert cubin1 == b"\x7fELF_MOCK_IBGDA_CUBIN"
    assert report1["ok"] is True
    assert report1["ptx_counts"]["ibgda_quiet"] == 1
    assert any("ptxas" in argv[0] for _, argv in calls)
    assert any("nvlink" in argv[0] for _, argv in calls)

    # Second identical call hits content-hashed cache (zero extra tool calls)
    n_before = len(calls)
    cubin2, report2 = link_ptx_with_ibgda_nvshmem(
        VALID_IBGDA_PTX,
        IBGDA_MANIFEST,
        sm="sm_90a",
        cache_dir=cache_dir,
        verify=True,
        nvshmem_paths=nv_paths,
    )
    assert cubin2 == cubin1
    assert report2["ok"] is True
    assert len(calls) == n_before


# ---------------------------------------------------------------------------
# 4. HostStreamBankReuse stream-switch event bridge & 2-bank pool tests
# ---------------------------------------------------------------------------


class _FakeEvent:
    _next_id = 1

    def __init__(self) -> None:
        self.event_id = _FakeEvent._next_id
        _FakeEvent._next_id += 1
        self.recorded_on: list[int] = []

    def record(self, stream: _FakeStream) -> None:
        self.recorded_on.append(stream.cuda_stream)


class _FakeStream:
    def __init__(self, stream_id: int) -> None:
        self.cuda_stream = stream_id
        self.waited_events: list[_FakeEvent] = []

    def wait_event(self, ev: _FakeEvent) -> None:
        self.waited_events.append(ev)


def test_host_stream_bank_reuse_same_stream_zero_bridges() -> None:
    """Back-to-back ping-pong launches on the SAME stream insert ZERO wait_event bridges."""
    guard = HostStreamBankReuseGuard(num_banks=2, event_factory=_FakeEvent)
    s1 = _FakeStream(101)
    banks: list[int] = []

    for _ in range(6):
        b = guard.next_bank_index()
        banks.append(b)
        bridged = guard.before_launch(s1, b)
        assert bridged is False
        guard.after_launch(s1, b)

    assert banks == [0, 1, 0, 1, 0, 1]
    assert s1.waited_events == []
    st = guard.stats()
    assert st["launches"] == 6
    assert st["stream_switches"] == 0
    assert st["bridge_waits"] == 0
    assert st["last_stream_id"] == 101


def test_host_stream_bank_reuse_cross_stream_inserts_event_bridges() -> None:
    """Switching streams inserts GPU-side wait_event bridges for pool handoff & bank reuse."""
    guard = HostStreamBankReuseGuard(num_banks=2, event_factory=_FakeEvent)
    s1 = _FakeStream(101)
    s2 = _FakeStream(202)
    s3 = _FakeStream(303)

    # Launch 0: bank 0 on S1 (first launch -> no bridge)
    b0 = guard.next_bank_index()
    assert b0 == 0
    assert guard.before_launch(s1, b0) is False
    ev0 = guard.after_launch(s1, b0)
    assert ev0.recorded_on == [101]

    # Launch 1: bank 1 on S2 (switch S1 -> S2 -> S2 must wait on ev0)
    b1 = guard.next_bank_index()
    assert b1 == 1
    assert guard.before_launch(s2, b1) is True
    assert s2.waited_events == [ev0]
    ev1 = guard.after_launch(s2, b1)
    assert ev1.recorded_on == [202]

    # Launch 2: bank 0 on S3 (switch S2 -> S3 AND bank 0 was last on S1 -> waits on BOTH ev1 & ev0!)
    b2 = guard.next_bank_index()
    assert b2 == 0
    assert guard.before_launch(s3, b2) is True
    assert s3.waited_events == [ev1, ev0]
    ev2 = guard.after_launch(s3, b2)

    # Launch 3: bank 1 on S3 (same pool stream S3, but bank 1 was last on S2 -> waits on ev1!)
    b3 = guard.next_bank_index()
    assert b3 == 1
    assert guard.before_launch(s3, b3) is True
    assert s3.waited_events == [ev1, ev0, ev1]
    guard.after_launch(s3, b3)

    # Launch 4: bank 0 on S3 (now both pool and bank 0 were last on S3 -> ZERO bridge!)
    b4 = guard.next_bank_index()
    assert b4 == 0
    assert guard.before_launch(s3, b4) is False
    guard.after_launch(s3, b4)

    st = guard.stats()
    assert st["launches"] == 5
    assert st["stream_switches"] == 3
    assert st["bridge_waits"] == 4
    assert ev2.recorded_on == [303]


def test_ibgda_bank_pair_and_mock_process_context_lifecycle(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Exercise MultiGpuIbgdaProcessContext bootstrap, symmetric alloc, load_cubin
    (cuModuleLoadData + kcert_ibgda_module_init), launch_ibgda with stream-switch guard,
    and clean teardown (kcert_ibgda_module_finalize BEFORE cuModuleUnload)."""
    monkeypatch.setattr(ibgda, "_NVSHMEM_INITIALIZED", False)

    events_log: list[str] = []

    class _MockHostLib:
        def __init__(self) -> None:
            self._next_ptr = 0x100000
            self.freed: list[int] = []
            self.inited_modules: list[int] = []
            self.finalized_modules: list[int] = []

        def uniqueid_size(self) -> int:
            return 16

        def get_uniqueid(self) -> bytes:
            events_log.append("get_uniqueid")
            return b"0123456789abcdef"

        def init_uniqueid(self, uid: bytes, rank: int, world_size: int) -> None:
            events_log.append(f"init_uniqueid:{rank}/{world_size}:{len(uid)}")

        def malloc(self, nbytes: int) -> int:
            ptr = self._next_ptr
            self._next_ptr += ((nbytes + 255) // 256) * 256
            events_log.append(f"malloc:{nbytes}->0x{ptr:x}")
            return ptr

        def free(self, ptr: int) -> None:
            self.freed.append(ptr)
            events_log.append(f"free:0x{ptr:x}")

        def module_init(self, mod: ctypes.c_void_p) -> None:
            self.inited_modules.append(int(mod.value))
            events_log.append(f"module_init:0x{mod.value:x}")

        def module_finalize(self, mod: ctypes.c_void_p) -> None:
            self.finalized_modules.append(int(mod.value))
            events_log.append(f"module_finalize:0x{mod.value:x}")

        def barrier_all_on_stream(self, stream_ptr: ctypes.c_void_p) -> None:
            events_log.append(f"barrier_stream:{int(stream_ptr.value or 0)}")

        def barrier_all(self) -> None:
            events_log.append("barrier_all")

        def my_pe(self) -> int:
            return 0

        def n_pes(self) -> int:
            return 1

        def finalize(self) -> None:
            events_log.append("nvshmem_finalize")

    class _MockCuda:
        def __init__(self) -> None:
            self.launches: list[tuple[int, tuple[int, int, int], tuple[int, int, int], int]] = []

        def cuModuleLoadData(self, mod_out: Any, _raw_ptr: Any) -> int:
            mod_out._obj.value = 0xAA00
            events_log.append("cuModuleLoadData:0xaa00")
            return 0

        def cuModuleGetFunction(self, fn_out: Any, mod: ctypes.c_void_p, name: bytes) -> int:
            fn_out._obj.value = 0xBB00
            events_log.append(f"cuModuleGetFunction:0x{mod.value:x}:{name.decode()}")
            return 0

        def cuModuleUnload(self, mod: ctypes.c_void_p) -> int:
            events_log.append(f"cuModuleUnload:0x{mod.value:x}")
            return 0

        def cuLaunchKernel(
            self,
            fn: ctypes.c_void_p,
            gx: int,
            gy: int,
            gz: int,
            bx: int,
            by: int,
            bz: int,
            smem: int,
            stream: ctypes.c_void_p,
            _params: Any,
            _extra: Any,
        ) -> int:
            self.launches.append((int(fn.value), (gx, gy, gz), (bx, by, bz), int(stream.value or 0)))
            events_log.append(f"cuLaunchKernel:0x{fn.value:x}:stream={int(stream.value or 0)}")
            return 0

        def cuStreamSynchronize(self, _stream: ctypes.c_void_p) -> int:
            return 0

    host_lib = _MockHostLib()
    mock_cuda = _MockCuda()

    ctx = MultiGpuIbgdaProcessContext(
        rank=0,
        world_size=1,
        device_id=0,
        sm="sm_90a",
        cuda=mock_cuda,
        host_lib=host_lib,
        event_factory=_FakeEvent,
    )

    # 1. Bootstrap ran cleanly
    assert "get_uniqueid" in events_log
    assert "init_uniqueid:0/1:16" in events_log

    # 2. Allocate 2-bank ping-pong pool
    pair = ctx.allocate_bank_pair(4096, include_out=True, zero=False)
    assert isinstance(pair, IbgdaBankPair)
    assert pair.stg_allocs[0].local_ptr != pair.stg_allocs[1].local_ptr
    assert pair.out_allocs is not None
    assert pair.out_allocs[0].local_ptr != pair.out_allocs[1].local_ptr

    # 3. Load cubin -> verifies cuModuleLoadData THEN kcert_ibgda_module_init THEN cuModuleGetFunction
    loaded = ctx.load_cubin(b"\x7fELF_FAKE_CUBIN", "kcert_ibgda_ring_kernel")
    assert host_lib.inited_modules == [0xAA00]
    assert events_log.index("cuModuleLoadData:0xaa00") < events_log.index("module_init:0xaa00")
    assert events_log.index("module_init:0xaa00") < events_log.index(
        "cuModuleGetFunction:0xaa00:kcert_ibgda_ring_kernel"
    )

    # 4. Launch on stream S1 (bank 0) then switch to S2 (bank 1) -> bridge inserted
    s1 = _FakeStream(11)
    s2 = _FakeStream(22)
    binding = {
        "grid_dim": [4, 1, 1],
        "block_dim": [128, 1, 1],
        "dynamic_smem_bytes": 0,
        "cooperative": False,
        "argument_abi": ["pointer", "pointer", "i32"],
    }
    ctx.launch_ibgda(
        loaded,
        binding,
        [("pointer", pair.stg_allocs[0].local_ptr), ("pointer", pair.out_allocs[0].local_ptr), ("i32", 1024)],
        stream=s1,
        bank_guard=pair.guard,
    )
    ctx.launch_ibgda(
        loaded,
        binding,
        [("pointer", pair.stg_allocs[1].local_ptr), ("pointer", pair.out_allocs[1].local_ptr), ("i32", 1024)],
        stream=s2,
        bank_guard=pair.guard,
    )
    assert len(mock_cuda.launches) == 2
    assert pair.guard.stats()["stream_switches"] == 1
    assert pair.guard.stats()["bridge_waits"] == 1
    assert len(s2.waited_events) == 1

    # 5. Teardown: frees allocations, calls module_finalize BEFORE cuModuleUnload, finalizes NVSHMEM
    ctx.close(barrier=False, finalize_nvshmem=True)
    assert len(host_lib.freed) == 4
    assert host_lib.finalized_modules == [0xAA00]
    assert events_log.index("module_finalize:0xaa00") < events_log.index("cuModuleUnload:0xaa00")
    assert "nvshmem_finalize" in events_log
    assert ibgda._NVSHMEM_INITIALIZED is False

    # Unaligned allocation fails closed
    class _UnalignedHostLib(_MockHostLib):
        def malloc(self, nbytes: int) -> int:
            return 0x100001  # Not 128-byte aligned!

    with pytest.raises(MultiGpuPlanRejected, match="aligned"):
        ctx_bad = MultiGpuIbgdaProcessContext(
            rank=0,
            world_size=1,
            device_id=0,
            sm="sm_90a",
            cuda=mock_cuda,
            host_lib=_UnalignedHostLib(),
            bootstrap=False,
        )
        ctx_bad.allocate_symmetric(1024, barrier=False)


# ---------------------------------------------------------------------------
# 5. Live MLIR->PTX compilation, KCERT_IBGDA_PRECOMPILED_PTX_DIR, & 8-arg ABI
# ---------------------------------------------------------------------------


def test_compile_ibgda_kernel_to_ptx_live_and_sync_verify() -> None:
    """When multigpu_core and mlir-opt are present, lower all 3 IBGDA kernels to PTX
    for sm_90a and sm_80 and verify each passes P_M4 assert_emitted_sync_valid."""
    core = ROOT / "outputs" / "public" / "multigpu_core"
    if not core.is_file():
        pytest.skip(f"multigpu_core not found at {core}")
    try:
        ibgda._find_mlir_opt()
    except RuntimeError as exc:
        pytest.skip(f"mlir-opt unavailable: {exc}")

    cases = [
        (["emit-ibgda-allgather-bytes", "--world-size", "2", "--bytes", "4096", "--blocks", "4", "--threads", "128"], "kcert_ibgda_allgather_bytes"),
        (["emit-ibgda-alltoall-bytes", "--world-size", "2", "--bytes", "4096", "--blocks", "4", "--threads", "128"], "kcert_ibgda_alltoall_bytes"),
        (["emit-ibgda-allreduce", "--world-size", "2", "--elems", "1024", "--dtype", "f32", "--op", "sum", "--blocks", "4", "--threads", "128"], "kcert_ibgda_allreduce_f32_sum"),
    ]
    for chip in ("sm_90a", "sm_80"):
        for cli_args, expected_entry in cases:
            ptx_text, sync_manifest, entry_point = compile_ibgda_kernel_to_ptx(
                core, cli_args, chip=chip
            )
            assert entry_point == expected_entry
            assert f".target {chip}" in ptx_text
            rep = assert_emitted_sync_valid(
                sync_manifest=sync_manifest,
                ptx_text=ptx_text,
                entry_point=entry_point,
            )
            assert rep.ok is True
            assert rep.ptx_counts["ibgda_put_nbi"] >= 1
            assert rep.ptx_counts["ibgda_quiet"] >= 1
            assert rep.ptx_counts["ibgda_signal"] >= 1
            assert rep.ptx_counts["ibgda_sys_acquire"] >= 1


def test_load_or_compile_ibgda_cubin_precompiled_ptx_dir_and_fail_closed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """KCERT_IBGDA_PRECOMPILED_PTX_DIR bypasses multigpu_core/mlir-opt, enforces fail-closed
    P_M4 verification before ptxas/nvlink, and caches cubin by (kernel_key, sm, sha256(ptx))."""
    import json

    pre_dir = tmp_path / "precompiled_ptx"
    pre_dir.mkdir()
    kernel_key = "kcert_ibgda_ring_kernel"
    (pre_dir / f"{kernel_key}.ptx").write_text(VALID_IBGDA_PTX, encoding="utf-8")
    (pre_dir / f"{kernel_key}.manifest.json").write_text(
        json.dumps(IBGDA_MANIFEST), encoding="utf-8"
    )
    monkeypatch.setenv("KCERT_IBGDA_PRECOMPILED_PTX_DIR", str(pre_dir))

    # Guarantee neither multigpu_core nor mlir-opt is invoked when precompiled PTX exists!
    def _forbid_compile(*_args: Any, **_kwargs: Any) -> Any:
        raise AssertionError("compile_ibgda_kernel_to_ptx must NOT be called with precompiled PTX")

    monkeypatch.setattr(ibgda, "compile_ibgda_kernel_to_ptx", _forbid_compile)

    nv_paths = _make_mock_nvshmem_tree(tmp_path / "nvshmem")
    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: tmp_path / "bin" / name)
    calls: list[list[str]] = []

    def _fake_run(cmd: Any, _what: str) -> str:
        argv = [str(c) for c in cmd]
        calls.append(argv)
        out_path = Path(argv[argv.index("-o") + 1])
        if "nvlink" in argv[0]:
            out_path.write_bytes(b"\x7fELF_PRECOMPILED_LINKED_CUBIN")
        else:
            out_path.write_bytes(b"MOCK_OBJ")
        return ""

    monkeypatch.setattr(ibgda, "_run_tool", _fake_run)

    cache_dir = tmp_path / "cache"
    cubin1, rep1 = load_or_compile_ibgda_cubin(
        kernel_key=kernel_key,
        entry_point=kernel_key,
        cli_args=["emit-ibgda-allgather-bytes"],
        sm="sm_90a",
        cache_dir=cache_dir,
        multigpu_core=None,
        verify=True,
        nvshmem_paths=nv_paths,
    )
    assert cubin1 == b"\x7fELF_PRECOMPILED_LINKED_CUBIN"
    assert rep1["ok"] is True
    assert rep1["source"] == "precompiled_ptx"
    assert rep1["cache_hit"] is False
    n_calls_after_first = len(calls)
    assert n_calls_after_first > 0

    # 2nd call hits named cache with zero extra tool calls while still sync-validating.
    cubin2, rep2 = load_or_compile_ibgda_cubin(
        kernel_key=kernel_key,
        entry_point=kernel_key,
        cli_args=["emit-ibgda-allgather-bytes"],
        sm="sm_90a",
        cache_dir=cache_dir,
        multigpu_core=None,
        verify=True,
        nvshmem_paths=nv_paths,
    )
    assert cubin2 == cubin1
    assert rep2["ok"] is True
    assert rep2["cache_hit"] is True
    assert len(calls) == n_calls_after_first

    # Tampered precompiled PTX fails closed BEFORE invoking ptxas / nvlink!
    bad_key = "kcert_ibgda_bad_kernel"
    (pre_dir / f"{bad_key}.ptx").write_text(
        VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", "fence.sc.sys;"),
        encoding="utf-8",
    )
    (pre_dir / f"{bad_key}.manifest.json").write_text(
        json.dumps({"entry_point": "kcert_ibgda_ring_kernel", "sync_manifest": IBGDA_MANIFEST}),
        encoding="utf-8",
    )
    with pytest.raises(SyncTranslationValidationError):
        load_or_compile_ibgda_cubin(
            kernel_key=bad_key,
            entry_point="kcert_ibgda_ring_kernel",
            cli_args=[],
            sm="sm_90a",
            cache_dir=cache_dir,
            verify=True,
            nvshmem_paths=nv_paths,
        )
    assert len(calls) == n_calls_after_first


def test_pack_and_launch_ibgda_exact_8arg_collective_abi(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Verify exact 8-arg CollectiveIrPrinter.v C ABI packing & launch_ibgda dispatch."""
    packed = pack_ibgda_collective_args(
        sym_stg=0x10000,
        sym_sig=0x20000,
        local_src=0x30000,
        local_dst=0x40000,
        count=4096,
        rank=3,
        world_size=8,
        epoch=42,
    )
    assert IBGDA_COLLECTIVE_ABI == ("pointer", "pointer", "pointer", "pointer", "i64", "i32", "i32", "i64")
    expected_types = (
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_int64,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int64,
    )
    assert tuple(type(v) for v in packed) == expected_types
    assert tuple(v.value for v in packed) == (0x10000, 0x20000, 0x30000, 0x40000, 4096, 3, 8, 42)

    monkeypatch.setattr(ibgda, "_NVSHMEM_INITIALIZED", False)
    captured_args: list[tuple[int, ...]] = []

    class _MinHost:
        def module_init(self, _m: Any) -> None:
            pass
        def module_finalize(self, _m: Any) -> None:
            pass
        def free(self, _p: int) -> None:
            pass

    class _CaptureCuda:
        def cuModuleLoadData(self, mod_out: Any, _raw: Any) -> int:
            mod_out._obj.value = 0xAA01
            return 0
        def cuModuleGetFunction(self, fn_out: Any, _mod: Any, _name: bytes) -> int:
            fn_out._obj.value = 0xBB01
            return 0
        def cuModuleUnload(self, _mod: Any) -> int:
            return 0
        def cuLaunchKernel(self, _fn: Any, gx: int, gy: int, gz: int, bx: int, by: int, bz: int, _smem: int, _st: Any, params: Any, _ex: Any) -> int:
            assert (gx, gy, gz) == (8, 1, 1)
            assert (bx, by, bz) == (256, 1, 1)
            assert len(params) == 8
            vals = (
                ctypes.c_uint64.from_address(params[0]).value,
                ctypes.c_uint64.from_address(params[1]).value,
                ctypes.c_uint64.from_address(params[2]).value,
                ctypes.c_uint64.from_address(params[3]).value,
                ctypes.c_int64.from_address(params[4]).value,
                ctypes.c_int32.from_address(params[5]).value,
                ctypes.c_int32.from_address(params[6]).value,
                ctypes.c_int64.from_address(params[7]).value,
            )
            captured_args.append(vals)
            return 0

    ctx = MultiGpuIbgdaProcessContext(
        rank=3,
        world_size=8,
        device_id=0,
        sm="sm_90a",
        cuda=_CaptureCuda(),
        host_lib=_MinHost(),
        bootstrap=False,
        event_factory=_FakeEvent,
    )
    loaded = ctx.load_cubin(b"\x7fELF_FAKE_8ARG", "kcert_ibgda_allgather_bytes")
    s1 = _FakeStream(77)
    ctx.launch_ibgda(
        loaded,
        sym_stg=0x10000,
        sym_sig=0x20000,
        local_src=0x30000,
        local_dst=0x40000,
        count=4096,
        epoch=9,
        grid_dim=(8, 1, 1),
        block_dim=(256, 1, 1),
        stream=s1,
    )
    assert captured_args == [(0x10000, 0x20000, 0x30000, 0x40000, 4096, 3, 8, 9)]
    ctx.close(barrier=False)


# ---------------------------------------------------------------------------
# 6. Shared symmetric_transport.py contracts & optional cuobjdump SASS checks
# ---------------------------------------------------------------------------


def test_symmetric_transport_inheritance_and_base_contracts() -> None:
    """Verify IPC & IBGDA allocations/kernels/bank pairs inherit cleanly from symmetric_transport."""
    from runtime.launch import multigpu_ipc, symmetric_transport as sym

    assert ibgda.HostStreamBankReuseGuard is sym.HostStreamBankReuseGuard
    assert issubclass(multigpu_ipc.IpcSymmetricAllocation, sym.BaseSymmetricAllocation)
    assert issubclass(ibgda.IbgdaSymmetricAllocation, sym.BaseSymmetricAllocation)
    assert issubclass(multigpu_ipc.IpcLoadedKernel, sym.BaseLoadedKernel)
    assert issubclass(ibgda.IbgdaLoadedKernel, sym.BaseLoadedKernel)
    assert issubclass(ibgda.IbgdaBankPair, sym.BankPair)

    class _StubHost:
        def __init__(self) -> None:
            self.freed: list[int] = []
            self.finalized: list[int] = []

        def malloc(self, _n: int) -> int:
            return 0x40000

        def free(self, ptr: int) -> None:
            self.freed.append(ptr)

        def module_finalize(self, mod: ctypes.c_void_p) -> None:
            self.finalized.append(int(mod.value))

    class _SmemCuda:
        def __init__(self) -> None:
            self.set_smem: list[int] = []
            self.unloaded: list[int] = []

        def cuDeviceGetAttribute(self, out: Any, _attr: int, _dev: int) -> int:
            out._obj.value = 100 * 1024
            return 0

        def cuFuncGetAttribute(self, out: Any, _attr: int, _fn: Any) -> int:
            out._obj.value = 4 * 1024
            return 0

        def cuFuncSetAttribute(self, _fn: Any, _attr: int, val: int) -> int:
            self.set_smem.append(val)
            return 0

        def cuModuleUnload(self, mod: ctypes.c_void_p) -> int:
            self.unloaded.append(int(mod.value))
            return 0

        def cuStreamSynchronize(self, _st: Any) -> int:
            return 0

    host = _StubHost()
    cuda = _SmemCuda()
    alloc = ibgda.IbgdaSymmetricAllocation(
        host,
        cuda,
        nbytes=4096,
        rank=0,
        world_size=1,
        device_id=0,
    )
    assert alloc.local_ptr == 0x40000
    assert alloc.device_ptr == 0x40000
    assert alloc.nbytes == 4096
    alloc.close(barrier=False)
    assert host.freed == [0x40000]
    with pytest.raises(RuntimeError, match="closed"):
        _ = alloc.device_ptr

    # BaseLoadedKernel.ensure_dynamic_smem caches configured size & rejects over-limit
    k = ibgda.IbgdaLoadedKernel(
        cuda=cuda,
        host_lib=host,
        device_id=0,
        entry_point="k_test",
        cubin_sha256="deadbeef",
        module=ctypes.c_void_p(0xCAFE),
        function=ctypes.c_void_p(0xBEEF),
    )
    k.ensure_dynamic_smem(32 * 1024)
    k.ensure_dynamic_smem(16 * 1024)  # already configured >= 16 KB -> no extra driver call
    assert cuda.set_smem == [32 * 1024]
    with pytest.raises(MultiGpuPlanRejected, match="exceeds opt-in limit"):
        k.ensure_dynamic_smem(97 * 1024)
    k.unload()
    k.unload()  # idempotent
    assert host.finalized == [0xCAFE]
    assert cuda.unloaded == [0xCAFE]


def test_host_stream_bank_reuse_guard_single_int_fast_path_and_3bank_safety() -> None:
    """Steady-state same-stream calls hit the single-int fast path without breaking multi-bank safety."""
    guard = HostStreamBankReuseGuard(num_banks=3, event_factory=_FakeEvent)
    s1 = _FakeStream(1001)
    s2 = _FakeStream(2002)

    # First launch on S1 establishes uniform_stream_id = 1001
    assert guard.before_launch(s1, 0, stream_id=1001) is False
    guard.after_launch(s1, 0, stream_id=1001)
    assert guard._uniform_stream_id == 1001

    # Subsequent launches on S1 across all banks hit single-int fast path
    for b in (1, 2, 0, 1):
        assert guard.before_launch(s1, b, stream_id=1001) is False
        guard.after_launch(s1, b, stream_id=1001)
        assert guard._uniform_stream_id == 1001
    assert s1.waited_events == []

    # Switching bank 2 to S2 invalidates _uniform_stream_id until ALL banks move to S2
    assert guard.before_launch(s2, 2, stream_id=2002) is True
    guard.after_launch(s2, 2, stream_id=2002)
    assert guard._uniform_stream_id == -1

    # Bank 0 was still last used on S1 -> MUST still bridge on S2!
    assert guard.before_launch(s2, 0, stream_id=2002) is True
    guard.after_launch(s2, 0, stream_id=2002)
    assert guard._uniform_stream_id == -1

    # Bank 1 was still last used on S1 -> MUST still bridge on S2, then all 3 banks are on S2!
    assert guard.before_launch(s2, 1, stream_id=2002) is True
    guard.after_launch(s2, 1, stream_id=2002)
    assert guard._uniform_stream_id == 2002

    # Now steady-state on S2 hits single-int fast path again (zero bridges)
    prev_waits = len(s2.waited_events)
    assert guard.before_launch(s2, 2, stream_id=2002) is False
    assert len(s2.waited_events) == prev_waits

    guard.reset()
    assert guard._uniform_stream_id == -1
    assert guard.last_stream_id is None


def test_link_ptx_optional_cuobjdump_sass_verification_and_graceful_skip(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """When verify=True and cuobjdump produces SASS, assert_emitted_sync_valid checks SASS too;
    when cuobjdump is absent/unsupported, SASS is gracefully skipped while PTX is still verified."""
    nv_paths = _make_mock_nvshmem_tree(tmp_path / "nvshmem")
    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: tmp_path / "bin" / name)

    def _fake_run(cmd: Any, _what: str) -> str:
        argv = [str(c) for c in cmd]
        out_path = Path(argv[argv.index("-o") + 1])
        out_path.write_bytes(b"\x7fELF_FAKE_CUBIN")
        return ""

    monkeypatch.setattr(ibgda, "_run_tool", _fake_run)

    # 1. Valid SASS with LDG.E.STRONG.SYS -> sass_counts populated and ok=True
    valid_sass = (
        "\tcode for sm_90a\n"
        "\t\tFunction : kcert_ibgda_ring_kernel\n"
        "\t/*0000*/ BAR.SYNC 0x0 ;\n"
        "\t/*0010*/ LDG.E.STRONG.SYS R2, [R4.64] ;\n"
        "\t/*0020*/ ISETP.GE.U32.AND P0, PT, R2, R3, PT ;\n"
        "\t/*0030*/ CCTL.IVALL ;\n"
        "\t/*0040*/ @!P0 BRA 0x10 ;\n"
        "\t/*0050*/ BAR.SYNC 0x0 ;\n"
        "\t/*0060*/ EXIT ;\n"
    )
    monkeypatch.setattr(ibgda, "_disassemble_cubin_sass", lambda *_a, **_kw: valid_sass)
    _cubin, rep_ok = link_ptx_with_ibgda_nvshmem(
        VALID_IBGDA_PTX,
        IBGDA_MANIFEST,
        sm="sm_90a",
        cache_dir=tmp_path / "cache_sass_ok",
        verify=True,
        entry_point="kcert_ibgda_ring_kernel",
        nvshmem_paths=nv_paths,
    )
    assert rep_ok["ok"] is True
    assert rep_ok["sass_counts"] is not None
    assert rep_ok["sass_counts"]["LDG.E.STRONG.SYS"] == 1

    # 2. Tampered SASS missing LDG.E.STRONG.SYS -> fail-closed SyncTranslationValidationError!
    bad_sass = (
        "\tcode for sm_90a\n"
        "\t\tFunction : kcert_ibgda_ring_kernel\n"
        "\t/*0000*/ BAR.SYNC 0x0 ;\n"
        "\t/*0010*/ LDG.E R2, [R4.64] ;\n"
        "\t/*0020*/ EXIT ;\n"
    )
    monkeypatch.setattr(ibgda, "_disassemble_cubin_sass", lambda *_a, **_kw: bad_sass)
    with pytest.raises(SyncTranslationValidationError, match="LDG.E.STRONG.SYS"):
        link_ptx_with_ibgda_nvshmem(
            VALID_IBGDA_PTX,
            IBGDA_MANIFEST,
            sm="sm_90a",
            cache_dir=tmp_path / "cache_sass_ok",
            verify=True,
            entry_point="kcert_ibgda_ring_kernel",
            nvshmem_paths=nv_paths,
        )

    # 3. cuobjdump absent -> gracefully skips SASS while PTX verification still succeeds
    monkeypatch.setattr(ibgda, "_find_cuobjdump", lambda: None)
    monkeypatch.setattr(
        ibgda,
        "_disassemble_cubin_sass",
        ibgda._disassemble_cubin_sass,  # restore via real function below
    )
    # Restore real _disassemble_cubin_sass and verify _find_cuobjdump() -> None returns None
    monkeypatch.undo()
    monkeypatch.setattr(ibgda, "_find_cuda_tool", lambda name: None if name == "cuobjdump" else tmp_path / "bin" / name)
    monkeypatch.setattr(ibgda, "_run_tool", _fake_run)
    _cubin3, rep_nosass = link_ptx_with_ibgda_nvshmem(
        VALID_IBGDA_PTX,
        IBGDA_MANIFEST,
        sm="sm_90a",
        cache_dir=tmp_path / "cache_no_cuobjdump",
        verify=True,
        entry_point="kcert_ibgda_ring_kernel",
        nvshmem_paths=nv_paths,
    )
    assert rep_nosass["ok"] is True
    assert rep_nosass["sass_counts"] is None
    assert rep_nosass["ptx_counts"]["ibgda_quiet"] == 1


# ---------------------------------------------------------------------------
# 7. P0-4, P1-1, P1-6, and P1-4 (runtime/cache.py) regression tests
# ---------------------------------------------------------------------------


def test_p0_4_launch_ibgda_multiblock_disjoint_src_dst_contract(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P0-4: multi-block 8-arg launch rejects local_src == local_dst and overlapping
    byte ranges fail-closed with ValueError; single-block grid_dim=(1,1,1) is allowed."""
    monkeypatch.setattr(ibgda, "_NVSHMEM_INITIALIZED", False)

    class _MinHost:
        def module_init(self, _m: Any) -> None:
            pass

        def module_finalize(self, _m: Any) -> None:
            pass

        def free(self, _p: int) -> None:
            pass

    class _StubCuda:
        def __init__(self) -> None:
            self.launches: list[tuple[int, int, int]] = []

        def cuModuleLoadData(self, mod_out: Any, _raw: Any) -> int:
            mod_out._obj.value = 0xAA10
            return 0

        def cuModuleGetFunction(self, fn_out: Any, _mod: Any, _name: bytes) -> int:
            fn_out._obj.value = 0xBB10
            return 0

        def cuModuleUnload(self, _mod: Any) -> int:
            return 0

        def cuLaunchKernel(
            self,
            _fn: Any,
            gx: int,
            gy: int,
            gz: int,
            _bx: int,
            _by: int,
            _bz: int,
            _smem: int,
            _st: Any,
            _params: Any,
            _ex: Any,
        ) -> int:
            self.launches.append((gx, gy, gz))
            return 0

    cuda = _StubCuda()
    ctx = MultiGpuIbgdaProcessContext(
        rank=0,
        world_size=2,
        device_id=0,
        sm="sm_90a",
        cuda=cuda,
        host_lib=_MinHost(),
        bootstrap=False,
        event_factory=_FakeEvent,
    )
    loaded = ctx.load_cubin(b"\x7fELF_FAKE_P04", "kcert_ibgda_allgather_bytes")
    stream = _FakeStream(55)

    # 1. Multi-block (grid_dim[0] > 1) with identical local_src == local_dst -> ValueError!
    with pytest.raises(ValueError, match="disjoint local_src and local_dst"):
        ctx.launch_ibgda(
            loaded,
            sym_stg=0x10000,
            sym_sig=0x20000,
            local_src=0x30000,
            local_dst=0x30000,
            count=4096,
            epoch=1,
            grid_dim=(4, 1, 1),
            block_dim=(128, 1, 1),
            stream=stream,
        )

    # 2. Multi-block with partially overlapping [src, src+count) vs [dst, dst+count) -> ValueError!
    with pytest.raises(ValueError, match="non-overlapping local_src"):
        ctx.launch_ibgda(
            loaded,
            sym_stg=0x10000,
            sym_sig=0x20000,
            local_src=0x30000,
            local_dst=0x30800,
            count=4096,
            epoch=1,
            grid_dim=(4, 1, 1),
            block_dim=(128, 1, 1),
            stream=stream,
        )
    assert cuda.launches == []

    # 3. Single-block grid_dim=(1, 1, 1) with local_src == local_dst -> ALLOWED!
    ctx.launch_ibgda(
        loaded,
        sym_stg=0x10000,
        sym_sig=0x20000,
        local_src=0x30000,
        local_dst=0x30000,
        count=4096,
        epoch=1,
        grid_dim=(1, 1, 1),
        block_dim=(128, 1, 1),
        stream=stream,
    )
    assert cuda.launches == [(1, 1, 1)]
    ctx.close(barrier=False)


def test_p1_1_device_id_resolution_local_rank_and_single_gpu_per_node(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P1-1: when device_id is None, MultiGpuIbgdaProcessContext resolves LOCAL_RANK,
    then torch.cuda.current_device(), then rank % available — never crashing on 1-GPU/node
    clusters with rank=1 and device_count()==1."""
    monkeypatch.setattr(ibgda, "_NVSHMEM_INITIALIZED", False)

    class _FakeCudaNs:
        def __init__(self, *, avail: bool = True, dev_count: int = 1, cur_dev: int = 0) -> None:
            self._avail = avail
            self._dev_count = dev_count
            self._cur_dev = cur_dev
            self.set_devices: list[int] = []

        def is_available(self) -> bool:
            return self._avail

        def device_count(self) -> int:
            return self._dev_count

        def current_device(self) -> int:
            return self._cur_dev

        def set_device(self, dev: int) -> None:
            self.set_devices.append(dev)

        def get_device_capability(self, _dev: int) -> tuple[int, int]:
            return (9, 0)

    class _FakeTorch:
        def __init__(self, cuda_ns: _FakeCudaNs) -> None:
            self.cuda = cuda_ns

        def empty(self, *_a: Any, **_kw: Any) -> object:
            return object()

    class _FakeDriver:
        def cuCtxGetCurrent(self, out: Any) -> int:
            out._obj.value = 0xC001
            return 0

    class _MinHost:
        pass

    # Case 1: LOCAL_RANK=0 with rank=1, world_size=2, device_count() == 1 -> succeeds!
    fake_cuda_ns = _FakeCudaNs(avail=True, dev_count=1, cur_dev=0)
    monkeypatch.setattr(ibgda, "torch", _FakeTorch(fake_cuda_ns))
    monkeypatch.setattr(ibgda, "load_ipc_cuda_driver", lambda: _FakeDriver())
    monkeypatch.setenv("LOCAL_RANK", "0")

    ctx1 = MultiGpuIbgdaProcessContext(
        rank=1,
        world_size=2,
        device_id=None,
        sm="sm_90a",
        host_lib=_MinHost(),
        bootstrap=False,
    )
    assert ctx1.device_id == 0
    assert fake_cuda_ns.set_devices == [0]

    # Case 2: LOCAL_RANK unset -> falls back to torch.cuda.current_device()
    monkeypatch.delenv("LOCAL_RANK", raising=False)
    fake_cuda_ns2 = _FakeCudaNs(avail=True, dev_count=2, cur_dev=1)
    monkeypatch.setattr(ibgda, "torch", _FakeTorch(fake_cuda_ns2))
    ctx2 = MultiGpuIbgdaProcessContext(
        rank=3,
        world_size=4,
        device_id=None,
        sm="sm_90a",
        host_lib=_MinHost(),
        bootstrap=False,
    )
    assert ctx2.device_id == 1

    # Case 3: LOCAL_RANK unset and current_device unavailable -> falls back to rank % available
    fake_cuda_ns3 = _FakeCudaNs(avail=False, dev_count=1, cur_dev=0)
    monkeypatch.setattr(ibgda, "torch", _FakeTorch(fake_cuda_ns3))
    ctx3 = MultiGpuIbgdaProcessContext(
        rank=1,
        world_size=2,
        device_id=None,
        sm="sm_90a",
        cuda=_FakeDriver(),
        host_lib=_MinHost(),
        bootstrap=False,
    )
    assert ctx3.device_id == 0


def test_p1_6_launch_ibgda_calls_cu_ctx_set_current_on_fastlaunch_path(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P1-6: launch_ibgda MUST call cuCtxSetCurrent(self.primary_context) BEFORE
    _fastlaunch.launch_generic(...) on the C fastlaunch path."""
    monkeypatch.setattr(ibgda, "_NVSHMEM_INITIALIZED", False)
    call_order: list[str] = []

    class _FakeCudaNs:
        def is_available(self) -> bool:
            return True

        def device_count(self) -> int:
            return 1

        def current_device(self) -> int:
            return 0

        def set_device(self, _dev: int) -> None:
            pass

        def get_device_capability(self, _dev: int) -> tuple[int, int]:
            return (9, 0)

    class _FakeTorch:
        cuda = _FakeCudaNs()

        def empty(self, *_a: Any, **_kw: Any) -> object:
            return object()

    class _TrackingDriver:
        def cuCtxGetCurrent(self, out: Any) -> int:
            out._obj.value = 0xCAFE0001
            return 0

        def cuCtxSetCurrent(self, ctx_ptr: ctypes.c_void_p) -> int:
            call_order.append(f"cuCtxSetCurrent:0x{int(ctx_ptr.value or 0):x}")
            return 0

        def cuModuleLoadData(self, mod_out: Any, _raw: Any) -> int:
            mod_out._obj.value = 0xAA20
            return 0

        def cuModuleGetFunction(self, fn_out: Any, _mod: Any, _name: bytes) -> int:
            fn_out._obj.value = 0xBB20
            return 0

        def cuModuleUnload(self, _mod: Any) -> int:
            return 0

    class _FakeFastlaunch:
        def is_available(self) -> bool:
            return True

        def launch_generic(self, fn: int, *_args: Any) -> int:
            call_order.append(f"fastlaunch.launch_generic:0x{fn:x}")
            return 0

    class _MinHost:
        def module_init(self, _m: Any) -> None:
            pass

        def module_finalize(self, _m: Any) -> None:
            pass

    monkeypatch.setattr(ibgda, "torch", _FakeTorch())
    monkeypatch.setattr(ibgda, "load_ipc_cuda_driver", lambda: _TrackingDriver())
    monkeypatch.setattr(ibgda, "_fastlaunch", _FakeFastlaunch())

    ctx = MultiGpuIbgdaProcessContext(
        rank=0,
        world_size=1,
        device_id=0,
        sm="sm_90a",
        host_lib=_MinHost(),
        bootstrap=False,
    )
    loaded = ctx.load_cubin(b"\x7fELF_FAKE_FAST", "kcert_ibgda_allgather_bytes")
    call_order.clear()

    ctx.launch_ibgda(
        loaded,
        sym_stg=0x10000,
        sym_sig=0x20000,
        local_src=0x30000,
        local_dst=0x40000,
        count=4096,
        epoch=1,
        grid_dim=(4, 1, 1),
        block_dim=(128, 1, 1),
        stream=_FakeStream(88),
        use_fastlaunch=True,
    )

    assert "cuCtxSetCurrent:0xcafe0001" in call_order
    assert "fastlaunch.launch_generic:0xbb20" in call_order
    assert call_order.index("cuCtxSetCurrent:0xcafe0001") < call_order.index(
        "fastlaunch.launch_generic:0xbb20"
    )
    ctx.close(barrier=False)


def test_p1_4_atomic_file_build_unlinks_mismatched_stamp_before_replace(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P1-4: atomic_file_build MUST unlink any mismatched sidecar stamp BEFORE
    calling build_fn / os.replace so lock-free readers never observe a torn hit."""
    import os
    from runtime import cache as rcache

    target = tmp_path / "artifact.bin"
    stamp = tmp_path / ".artifact.bin.sha256"
    target.write_bytes(b"old-payload")
    stamp.write_text("old-stamp\n", encoding="ascii")

    events: list[str] = []
    real_replace = os.replace

    def _spy_replace(src: Any, dst: Any) -> None:
        if Path(dst) == target:
            assert not stamp.exists(), "stale stamp must be unlinked BEFORE os.replace(tmp_out, target)!"
            events.append("os.replace:stamp_absent")
        real_replace(src, dst)

    monkeypatch.setattr(rcache.os, "replace", _spy_replace)

    def _build(tmp_out: Path) -> None:
        assert not stamp.exists(), "stale stamp must be unlinked BEFORE build_fn runs!"
        events.append("build_fn:stamp_absent")
        tmp_out.write_bytes(b"new-payload")

    out = rcache.atomic_file_build(target, stamp, "new-stamp", _build)
    assert out == target
    assert target.read_bytes() == b"new-payload"
    assert stamp.read_text(encoding="ascii").strip() == "new-stamp"
    assert events == ["build_fn:stamp_absent", "os.replace:stamp_absent"]


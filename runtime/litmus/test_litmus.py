#!/usr/bin/env python3
"""
PTX Litmus Test Suite for Release 1 Fragment on NVIDIA A100 (sm_80).
Executes hardware litmus tests targeting CTA barrier synchronization (bar.sync)
and non-conflicting concurrent memory access to verify memory model invariants.
Corresponds to Design Spec Section 7.2, 8.4 and Roadmap WP2.10.
KCERT_PROFILE selects another profile (#588), e.g. h100@v0 on an H100: the programs are then
assembled for its target with its PTX version, and the device must match the profile.
"""

import os
import sys
import ctypes
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

import json

from runtime import profiles
from runtime.launch.launch_wrapper import cuda, check_cuda, CudaDeviceManager
from runtime import toolchain
from runtime.toolchain import PINS

# The litmus programs target the default profile, or KCERT_PROFILE, and use its pinned ptxas.
PROFILE = os.environ.get("KCERT_PROFILE", profiles.DEFAULT_PROFILE)
TARGET = profiles.profile(PROFILE)["sm_target"]
# The default profile keeps the PTX ISA 7.0 programs; another profile uses its own PTX version
# (sm_90a needs PTX ISA 8.0).
PTX_VERSION = "7.0" if PROFILE == profiles.DEFAULT_PROFILE else profiles.profile(PROFILE)["ptx_version"]
DEVICE = "NVIDIA A100 (sm_80)" if PROFILE == profiles.DEFAULT_PROFILE else f"{profiles.profile(PROFILE)['device_family']} ({TARGET})"

# Litmus Test 1: Message Passing with bar.sync
# Thread 0 writes data=42 then flag=1.
# bar.sync 0
# Thread 1 reads flag then data.
# Forbidden outcome: flag == 1 and data != 42
PTX_MP_BARRIER = r"""
.version __VERSION__
.target __TARGET__
.address_size 64

.visible .entry litmus_mp_barrier(
    .param .u64 d_data,
    .param .u64 d_flag,
    .param .u64 d_out_flag,
    .param .u64 d_out_data
) {
    .reg .pred %p0, %p1;
    .reg .u32 %t;
    .reg .u64 %p_data, %p_flag, %p_oflag, %p_odata;
    .reg .u32 %v_flag, %v_data;

    mov.u32 %t, %tid.x;
    ld.param.u64 %p_data, [d_data];
    ld.param.u64 %p_flag, [d_flag];
    ld.param.u64 %p_oflag, [d_out_flag];
    ld.param.u64 %p_odata, [d_out_data];

    // Thread 0: writer
    setp.eq.u32 %p0, %t, 0;
    @%p0 st.global.u32 [%p_data], 42;
    @%p0 st.global.u32 [%p_flag], 1;

    // CTA barrier
    bar.sync 0;

    // Thread 1: reader
    setp.eq.u32 %p1, %t, 1;
    @%p1 ld.global.u32 %v_flag, [%p_flag];
    @%p1 ld.global.u32 %v_data, [%p_data];
    @%p1 st.global.u32 [%p_oflag], %v_flag;
    @%p1 st.global.u32 [%p_odata], %v_data;

    ret;
}
"""

# Litmus Test 2: Store-Load barrier ordering
# Thread 0 stores to X, bar.sync 0, Thread 1 loads from X.
PTX_STORE_LOAD_BARRIER = r"""
.version __VERSION__
.target __TARGET__
.address_size 64

.visible .entry litmus_store_load_barrier(
    .param .u64 d_x,
    .param .u64 d_out
) {
    .reg .pred %p0, %p1;
    .reg .u32 %t;
    .reg .u64 %p_x, %p_out;
    .reg .u32 %v;

    mov.u32 %t, %tid.x;
    ld.param.u64 %p_x, [d_x];
    ld.param.u64 %p_out, [d_out];

    setp.eq.u32 %p0, %t, 0;
    @%p0 st.global.u32 [%p_x], 99;

    bar.sync 0;

    setp.eq.u32 %p1, %t, 1;
    @%p1 ld.global.u32 %v, [%p_x];
    @%p1 st.global.u32 [%p_out], %v;

    ret;
}
"""

def assemble_ptx(ptx_code: str) -> Path:
    with tempfile.NamedTemporaryFile("w", suffix=".ptx", delete=False) as f_ptx:
        f_ptx.write(ptx_code.replace("__TARGET__", TARGET).replace("__VERSION__", PTX_VERSION))
        ptx_path = Path(f_ptx.name)

    cubin_path = ptx_path.with_suffix(".cubin")
    ptxas = str(toolchain.tool_path("ptxas", profiles.resolve_pins(json.loads(PINS.read_text()), PROFILE)))
    cmd = [ptxas, "-arch=" + TARGET, str(ptx_path), "-o", str(cubin_path)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"ptxas assembly failed:\n{res.stderr}")
    return cubin_path

def run_litmus_tests():
    dev_mgr = CudaDeviceManager()
    if PROFILE != profiles.DEFAULT_PROFILE:
        name = ctypes.create_string_buffer(256)
        major, minor = ctypes.c_int(), ctypes.c_int()
        check_cuda(cuda.cuDeviceGetName(name, 256, dev_mgr.device))
        check_cuda(cuda.cuDeviceGetAttribute(ctypes.byref(major), 75, dev_mgr.device))
        check_cuda(cuda.cuDeviceGetAttribute(ctypes.byref(minor), 76, dev_mgr.device))
        if not profiles.device_matches(PROFILE, (major.value, minor.value), name.value.decode()):
            raise RuntimeError(f"the device {name.value.decode()} does not match the {PROFILE} profile")
        print(f"Device: {name.value.decode()} (compute capability {major.value}.{minor.value})")
    print(f"Running PTX Litmus Tests on {DEVICE}...")

    # 1. Message Passing Litmus Test
    cubin_mp = assemble_ptx(PTX_MP_BARRIER)
    module_mp = ctypes.c_void_p()
    check_cuda(cuda.cuModuleLoadData(ctypes.byref(module_mp), cubin_mp.read_bytes()))
    fn_mp = ctypes.c_void_p()
    check_cuda(cuda.cuModuleGetFunction(ctypes.byref(fn_mp), module_mp, b"litmus_mp_barrier"))

    d_data = ctypes.c_uint64()
    d_flag = ctypes.c_uint64()
    d_oflag = ctypes.c_uint64()
    d_odata = ctypes.c_uint64()

    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_data), 4))
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_flag), 4))
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_oflag), 4))
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_odata), 4))

    forbidden_mp_count = 0
    num_iterations = 1000

    for _ in range(num_iterations):
        zero = ctypes.c_uint32(0)
        check_cuda(cuda.cuMemcpyHtoD_v2(d_data.value, ctypes.byref(zero), 4))
        check_cuda(cuda.cuMemcpyHtoD_v2(d_flag.value, ctypes.byref(zero), 4))
        check_cuda(cuda.cuMemcpyHtoD_v2(d_oflag.value, ctypes.byref(zero), 4))
        check_cuda(cuda.cuMemcpyHtoD_v2(d_odata.value, ctypes.byref(zero), 4))

        args = [d_data, d_flag, d_oflag, d_odata]
        params = (ctypes.c_void_p * len(args))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in args])

        check_cuda(cuda.cuLaunchKernel(fn_mp, 1, 1, 1, 32, 1, 1, 0, None, params, None))
        check_cuda(cuda.cuCtxSynchronize())

        res_flag = ctypes.c_uint32()
        res_data = ctypes.c_uint32()
        check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.byref(res_flag), d_oflag.value, 4))
        check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.byref(res_data), d_odata.value, 4))

        if res_flag.value == 1 and res_data.value != 42:
            forbidden_mp_count += 1

    cuda.cuMemFree_v2(d_data.value)
    cuda.cuMemFree_v2(d_flag.value)
    cuda.cuMemFree_v2(d_oflag.value)
    cuda.cuMemFree_v2(d_odata.value)

    if forbidden_mp_count > 0:
        print(f"FAILED: Observed {forbidden_mp_count} forbidden MP outcomes!")
        return False
    print(f"PASSED: MP with bar.sync ({num_iterations} runs): 0 forbidden outcomes observed.")

    # 2. Store-Load Ordering Litmus Test
    cubin_sl = assemble_ptx(PTX_STORE_LOAD_BARRIER)
    module_sl = ctypes.c_void_p()
    check_cuda(cuda.cuModuleLoadData(ctypes.byref(module_sl), cubin_sl.read_bytes()))
    fn_sl = ctypes.c_void_p()
    check_cuda(cuda.cuModuleGetFunction(ctypes.byref(fn_sl), module_sl, b"litmus_store_load_barrier"))

    d_x = ctypes.c_uint64()
    d_out = ctypes.c_uint64()
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_x), 4))
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_out), 4))

    forbidden_sl_count = 0
    for _ in range(num_iterations):
        zero = ctypes.c_uint32(0)
        check_cuda(cuda.cuMemcpyHtoD_v2(d_x.value, ctypes.byref(zero), 4))
        check_cuda(cuda.cuMemcpyHtoD_v2(d_out.value, ctypes.byref(zero), 4))

        args = [d_x, d_out]
        params = (ctypes.c_void_p * len(args))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in args])

        check_cuda(cuda.cuLaunchKernel(fn_sl, 1, 1, 1, 32, 1, 1, 0, None, params, None))
        check_cuda(cuda.cuCtxSynchronize())

        res_out = ctypes.c_uint32()
        check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.byref(res_out), d_out.value, 4))

        if res_out.value != 99:
            forbidden_sl_count += 1

    cuda.cuMemFree_v2(d_x.value)
    cuda.cuMemFree_v2(d_out.value)

    if forbidden_sl_count > 0:
        print(f"FAILED: Observed {forbidden_sl_count} forbidden Store-Load outcomes!")
        return False
    print(f"PASSED: Store-Load ordering with bar.sync ({num_iterations} runs): 0 forbidden outcomes observed.")

    print("\nALL PTX LITMUS TESTS PASSED ON A100 HARDWARE!" if PROFILE == profiles.DEFAULT_PROFILE
          else f"\nALL PTX LITMUS TESTS PASSED ON {profiles.profile(PROFILE)['device_family']} HARDWARE!")
    return True

if __name__ == "__main__":
    success = run_litmus_tests()
    sys.exit(0 if success else 1)

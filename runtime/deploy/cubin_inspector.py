#!/usr/bin/env python3
"""
Cubin Inspector and Deployment Obligations Verifier.
Inspects compiled cubins and enforces the physical deployment obligations of a
target profile (runtime/target_profiles.json; the default is a100@v0).
Corresponds to Design Spec Section 8.3, 8.4, and Roadmap WP1.6.
"""

import sys
import re
import subprocess
import json
from pathlib import Path
from typing import Dict, Any

from runtime import profiles

# The default profile's limits. They are the values of
# spec/profiles/a100_v0/{Limits,Resources,Launch}.v;
# test/local/test_target_profiles.py compares them with the extracted target.
_DEFAULT_LIMITS = profiles.profile()["limits"]
MAX_REGISTERS_PER_THREAD = _DEFAULT_LIMITS["registers_per_thread"]
MAX_REGISTERS_PER_SM = _DEFAULT_LIMITS["registers_per_block"]
CONSTANT_BANK_BYTES = 65536  # one constant bank, sm_80 and sm_90a (CUDA C Programming Guide, Table 23)
STATIC_SMEM_LIMIT = _DEFAULT_LIMITS["static_workgroup_bytes"]
MAX_SMEM_PER_BLOCK = _DEFAULT_LIMITS["optin_workgroup_bytes_per_block"]
MAX_SMEM_PER_SM = _DEFAULT_LIMITS["workgroup_bytes_per_sm"]
MAX_THREADS_PER_BLOCK = _DEFAULT_LIMITS["block_threads"]
MAX_BLOCK_DIM_X, MAX_BLOCK_DIM_Y, MAX_BLOCK_DIM_Z = _DEFAULT_LIMITS["block_dim"]
MAX_GRID_DIM_X, MAX_GRID_DIM_Y, MAX_GRID_DIM_Z = _DEFAULT_LIMITS["grid_dim"]
MAX_STACK_BYTES_PER_THREAD = _DEFAULT_LIMITS["stack_bytes_per_thread"]
MAX_LOCAL_BYTES_PER_THREAD = _DEFAULT_LIMITS["local_bytes_per_thread"]

def reported_reserved_shared_bytes(profile: str = None) -> int:
    """The per-block reserved shared memory that cuobjdump's SHARED count includes for a profile's cubins.

    For sm_90 targets ptxas places the 1 KB system reserve inside the kernel's .nv.shared section, so
    -res-usage reports SHARED = declared bytes + 1024 for every kernel that uses shared memory (static or
    dynamic) and 0 for a kernel that uses none; sm_80 cubins report the declared bytes. (ptxas 12.3.107: a
    kernel declaring 16 / 49152 static bytes reports 1040 / 50176 for sm_90a and 16 / 49152 for sm_80, an
    extern-only kernel reports 1024, and 49168 declared bytes are refused by ptxas for both, at 0xc000.) The
    reserve is the profile's workgroup_reserved_bytes_per_block, which the occupancy model adds separately."""
    if profile is None:
        return 0
    entry = profiles.profile(profile)
    if int(re.match(r"[0-9]+", entry["cubin_sm"]).group(0)) < 90:
        return 0
    return entry["limits"]["workgroup_reserved_bytes_per_block"]


def parse_cuobjdump_output(out: str, entry_point: str = None, profile: str = None) -> Dict[str, int]:
    """Parses cuobjdump -res-usage output and extracts hardware resource metrics for exact entry point.

    With a profile whose cubins report the reserved shared memory inside SHARED (sm_90), static_smem_bytes is
    the declared bytes: SHARED minus the reserve (a nonzero SHARED below the reserve is refused)."""
    target_block = out
    if entry_point:
        # Search for exact Function <entry_point>: block
        pattern = rf'Function\s+{re.escape(entry_point)}\s*:(.*?)(?=\n\s*Function\b|\Z)'
        m_func = re.search(pattern, out, re.DOTALL)
        if m_func:
            target_block = m_func.group(1)
        else:
            raise ValueError(f"Entry point '{entry_point}' not found in cuobjdump output:\n{out}")

    # Parse line like: "REG:4 STACK:0 SHARED:0 LOCAL:0 CONSTANT[0]:352"
    m_reg = re.search(r'\bREG:(\d+)', target_block)
    m_stack = re.search(r'\bSTACK:(\d+)', target_block)
    m_shared = re.search(r'\bSHARED:(\d+)', target_block)
    m_local = re.search(r'\bLOCAL:(\d+)', target_block)

    if not all((m_reg, m_stack, m_shared, m_local)):
        raise ValueError(f"Incomplete resource usage in cuobjdump output:\n{target_block}")

    # Constant banks (#1118): CONSTANT[0] holds the kernel parameters and the driver's reserved words, other
    # banks the module's constant data. Each bank is at most 64 KiB. ptxas already refuses more than 32,764
    # parameter bytes on sm_80 and sm_90a (CUDA 12.3); this check is a second line for a cubin from elsewhere.
    for bank, size in re.findall(r'\bCONSTANT\[(\d+)\]:(\d+)', target_block):
        if int(size) > CONSTANT_BANK_BYTES:
            raise ValueError(f"CONSTANT[{bank}]:{size} exceeds the {CONSTANT_BANK_BYTES}-byte constant bank")

    shared = int(m_shared.group(1))
    reserved = reported_reserved_shared_bytes(profile)
    if reserved and shared:
        if shared < reserved:
            raise ValueError(f"SHARED:{shared} is below the {reserved}-byte reserve the {profile} cubins report")
        shared -= reserved
    return {
        "reg_count": int(m_reg.group(1)),
        "stack_bytes": int(m_stack.group(1)),
        "static_smem_bytes": shared,
        "local_bytes": int(m_local.group(1)),
    }

def inspect_cubin(cubin_path: Path, entry_point: str = None) -> Dict[str, int]:
    """Runs cuobjdump -res-usage to extract hardware resource utilization."""
    proc = subprocess.run(["cuobjdump", "-res-usage", str(cubin_path)],
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"cuobjdump failed on {cubin_path}:\n{proc.stderr}")

    return parse_cuobjdump_output(proc.stdout, entry_point=entry_point)

def check_deployment_obligations(cubin_info: Dict[str, int], plan: Dict[str, Any],
                                 profile: str = profiles.DEFAULT_PROFILE) -> bool:
    """Verifies that physical resource usage meets all deployment obligations (Spec Section 8.3)."""
    limits = profiles.profile(profile)["limits"]
    MAX_BLOCK_DIM_X, MAX_BLOCK_DIM_Y, MAX_BLOCK_DIM_Z = limits["block_dim"]
    MAX_GRID_DIM_X, MAX_GRID_DIM_Y, MAX_GRID_DIM_Z = limits["grid_dim"]
    MAX_THREADS_PER_BLOCK = limits["block_threads"]
    MAX_REGISTERS_PER_THREAD = limits["registers_per_thread"]
    MAX_REGISTERS_PER_SM = limits["registers_per_block"]
    MAX_STACK_BYTES_PER_THREAD = limits["stack_bytes_per_thread"]
    MAX_LOCAL_BYTES_PER_THREAD = limits["local_bytes_per_thread"]
    STATIC_SMEM_LIMIT = limits["static_workgroup_bytes"]
    MAX_SMEM_PER_BLOCK = limits["optin_workgroup_bytes_per_block"]
    # 1. Block dimensions validation
    block_dim = plan.get("block_dim", (256, 1, 1))
    if not (isinstance(block_dim, (tuple, list)) and len(block_dim) == 3):
        print(f"REJECTED: Invalid block_dim format: {block_dim}")
        return False

    bx, by, bz = block_dim
    if not all(isinstance(d, int) for d in (bx, by, bz)):
        print(f"REJECTED: Block dimensions must be integers: {block_dim}")
        return False

    if bx <= 0 or by <= 0 or bz <= 0:
        print(f"REJECTED: Block dimensions must be strictly positive: {block_dim}")
        return False

    if bx > MAX_BLOCK_DIM_X or by > MAX_BLOCK_DIM_Y or bz > MAX_BLOCK_DIM_Z:
        print(f"REJECTED: Block dimensions {block_dim} exceed per-axis limits ({MAX_BLOCK_DIM_X}, {MAX_BLOCK_DIM_Y}, {MAX_BLOCK_DIM_Z})")
        return False

    threads_per_block = bx * by * bz
    if threads_per_block > MAX_THREADS_PER_BLOCK:
        print(f"REJECTED: Total threads per block {threads_per_block} exceeds limit {MAX_THREADS_PER_BLOCK}")
        return False

    # 2. Grid dimensions validation (if specified)
    if "grid_dim" in plan:
        grid_dim = plan["grid_dim"]
        if not (isinstance(grid_dim, (tuple, list)) and len(grid_dim) == 3):
            print(f"REJECTED: Invalid grid_dim format: {grid_dim}")
            return False
        gx, gy, gz = grid_dim
        if not all(isinstance(d, int) for d in (gx, gy, gz)):
            print(f"REJECTED: Grid dimensions must be integers: {grid_dim}")
            return False
        if gx <= 0 or gy <= 0 or gz <= 0:
            print(f"REJECTED: Grid dimensions must be strictly positive: {grid_dim}")
            return False
        if gx > MAX_GRID_DIM_X or gy > MAX_GRID_DIM_Y or gz > MAX_GRID_DIM_Z:
            print(f"REJECTED: Grid dimensions {grid_dim} exceed limits")
            return False

    # 3. Register allocation and warp granularity (the sm_80 allocation rule;
    #    a profile with another rule must change this computation)
    reg = cubin_info.get("reg_count", 0)
    if not isinstance(reg, int) or reg < 0:
        print(f"REJECTED: Invalid register count: {reg}")
        return False

    if reg > MAX_REGISTERS_PER_THREAD:
        print(f"REJECTED: Register count {reg} exceeds limit {MAX_REGISTERS_PER_THREAD}")
        return False

    # sm_80 allocates registers in units of 4 registers per thread per warp
    # Register file per warp is allocated in chunks of 256 registers
    warps_per_block = (threads_per_block + 31) // 32
    allocated_regs_per_thread = ((reg + 3) // 4) * 4 if reg > 0 else 0
    regs_per_warp = allocated_regs_per_thread * 32
    # Round warp registers to sm_80 allocation granularity (256 registers)
    regs_per_warp = ((regs_per_warp + 255) // 256) * 256
    total_regs_block = warps_per_block * regs_per_warp

    if total_regs_block > MAX_REGISTERS_PER_SM:
        print(f"REJECTED: Total allocated registers {total_regs_block} exceeds SM limit {MAX_REGISTERS_PER_SM}")
        return False

    # The hardware launch check assumes the warps are spread over the 4 register sub-partitions (16,384 registers
    # each; a warp takes its registers from one): the warp count is rounded up to 4 (#1115; CUDA's
    # cuda_occupancy.h, cudaOccMaxBlocksPerSMRegsLimit). A block over it is refused with
    # CUDA_ERROR_LAUNCH_OUT_OF_RESOURCES, e.g. 288 threads at 200 registers (measured on the A100).
    partitions = limits["register_sub_partitions"]
    assumed_regs_block = -(-warps_per_block // partitions) * partitions * regs_per_warp
    if assumed_regs_block > MAX_REGISTERS_PER_SM:
        print(f"REJECTED: {warps_per_block} warps of {regs_per_warp} registers need {assumed_regs_block} registers "
              f"over {partitions} sub-partitions, more than {MAX_REGISTERS_PER_SM}")
        return False

    # 4. Stack and local memory usage
    stack_bytes = cubin_info.get("stack_bytes", 0)
    local_bytes = cubin_info.get("local_bytes", 0)
    if stack_bytes < 0 or local_bytes < 0:
        print(f"REJECTED: Negative stack or local memory: stack={stack_bytes}, local={local_bytes}")
        return False

    if stack_bytes > MAX_STACK_BYTES_PER_THREAD:
        print(f"REJECTED: Stack bytes {stack_bytes} exceeds limit {MAX_STACK_BYTES_PER_THREAD}")
        return False

    if local_bytes > MAX_LOCAL_BYTES_PER_THREAD:
        print(f"REJECTED: Local bytes {local_bytes} exceeds limit {MAX_LOCAL_BYTES_PER_THREAD}")
        return False

    # 5. Shared memory limits
    static_smem = cubin_info.get("static_smem_bytes", 0)
    dynamic_smem = plan.get("dynamic_smem_bytes", 0)
    if static_smem < 0 or dynamic_smem < 0:
        print(f"REJECTED: Negative shared memory: static={static_smem}, dynamic={dynamic_smem}")
        return False

    if static_smem > STATIC_SMEM_LIMIT:
        print(f"REJECTED: Static shared memory {static_smem} exceeds {STATIC_SMEM_LIMIT} bytes")
        return False

    total_smem = static_smem + dynamic_smem
    optin = plan.get("smem_optin", False)

    if not optin and total_smem > STATIC_SMEM_LIMIT:
        print(f"REJECTED: Shared memory {total_smem} exceeds {STATIC_SMEM_LIMIT // 1024}KB without dynamic opt-in")
        return False

    if total_smem > MAX_SMEM_PER_BLOCK:
        print(f"REJECTED: Shared memory {total_smem} exceeds max limit {MAX_SMEM_PER_BLOCK}")
        return False

    print("PASSED: All physical deployment obligations verified.")
    return True

if __name__ == "__main__":
    if len(sys.argv) > 1:
        info = inspect_cubin(Path(sys.argv[1]))
        print(json.dumps(info, indent=2))
        check_deployment_obligations(info, {"block_dim": (256, 1, 1), "dynamic_smem_bytes": 0})
    else:
        print("Usage: cubin_inspector.py <cubin_path>")

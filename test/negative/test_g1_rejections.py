#!/usr/bin/env python3
"""
Gate G1 Negative Acceptance Test Suite.
Verifies that the deployment pipeline mechanically rejects:
1. Valid certificate paired with wrong cubin hash
2. Wrong entry point
3. Register allocation exceeding hardware limit (> 255)
4. Shared memory boundary: 48KB accepted without opt-in; 48KB + 1 byte rejected
5. Threads per block exceeding 1024 limit
6. Contract violation: overlapping buffers for disjoint contract
Corresponds to Design Spec Section 8.4 and Roadmap WP1.9 / Gate G1.
"""

import sys
import numpy as np
from pathlib import Path
import re
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from runtime.deploy.cubin_inspector import check_deployment_obligations, parse_cuobjdump_output
from runtime.launch.launch_wrapper import LaunchWrapper

def test_cubin_hash_mismatch():
    print("Testing rejection of wrong cubin pairing...")
    with tempfile.TemporaryDirectory(prefix="kdsl-g1-") as tmp_dir:
        tmp_cubin = Path(tmp_dir) / "dummy.cubin"
        tmp_cubin.write_bytes(b"dummy cubin content for hash verification")
        try:
            LaunchWrapper(tmp_cubin, expected_sha256="0" * 64)
            print("  FAILED: LaunchWrapper failed to reject mismatched cubin hash!")
            return False
        except ValueError as e:
            assert "Cubin SHA256 mismatch" in str(e), f"Unexpected error message: {e}"
            print("  PASSED: Wrong cubin hash rejected by provenance check.")
            return True

def test_wrong_entry_point():
    print("Testing rejection of invalid entry point and substring matches...")
    # 1. Pure inspection test: exact match prevents substring false positives
    mock_cuobjdump = "Function not_target:\nREG:4 STACK:0 SHARED:0 LOCAL:0 CONSTANT[0]:352\n"
    try:
        parse_cuobjdump_output(mock_cuobjdump, entry_point="target")
        print("  FAILED: Entry point matching incorrectly matched substring 'not_target' when querying 'target'!")
        return False
    except ValueError as e:
        assert "Entry point 'target' not found" in str(e), f"Unexpected error: {e}"

    # 2. Exact match succeeds
    res_exact = parse_cuobjdump_output(mock_cuobjdump, entry_point="not_target")
    assert res_exact["reg_count"] == 4, f"Unexpected parsed metrics: {res_exact}"

    # 3. Multi-function cuobjdump discriminates between functions
    multi_cuobjdump = (
        "Function func_alpha:\nREG:8 STACK:0 SHARED:0 LOCAL:0 CONSTANT[0]:352\n"
        "Function func_beta:\nREG:64 STACK:1024 SHARED:4096 LOCAL:512 CONSTANT[0]:352\n"
    )
    res_beta = parse_cuobjdump_output(multi_cuobjdump, entry_point="func_beta")
    assert res_beta["reg_count"] == 64 and res_beta["stack_bytes"] == 1024, f"Mismatch on func_beta: {res_beta}"
    oversized = "Function big:\nREG:8 STACK:0 SHARED:0 LOCAL:0 CONSTANT[0]:65540\n"
    try:
        parse_cuobjdump_output(oversized, entry_point="big")
        raise AssertionError("A constant bank over 64 KiB must be refused (#1118)")
    except ValueError:
        pass
    assert parse_cuobjdump_output("Function k:\nREG:8 STACK:0 SHARED:0 LOCAL:0 CONSTANT[0]:38792 CONSTANT[2]:16\n",
                                  entry_point="k")["reg_count"] == 8

    print("  PASSED: Exact entry point matching enforced.")
    return True

def test_missing_expected_hash_rejection():
    print("Testing rejection when expected hash is omitted...")
    with tempfile.TemporaryDirectory(prefix="kdsl-g1-") as tmp_dir:
        cubin_path = Path(tmp_dir) / "dummy.cubin"
        cubin_path.write_bytes(b"dummy cubin")
        with patch("runtime.launch.launch_wrapper.ctypes.CDLL") as driver:
            try:
                LaunchWrapper(cubin_path, expected_sha256=None)
                raise AssertionError("Initialization without expected hash was allowed")
            except RuntimeError as e:
                assert "driver initialization reached without expected hash" in str(e)
            driver.assert_not_called()
    print("  PASSED: Missing hash rejected before loading the driver.")
    return True

def test_register_limit_rejection():
    print("Testing rejection of excessive register count (> 255)...")
    cubin_info = {"reg_count": 256, "stack_bytes": 0, "static_smem_bytes": 0, "local_bytes": 0}
    plan = {"block_dim": (256, 1, 1), "dynamic_smem_bytes": 0}
    res = check_deployment_obligations(cubin_info, plan)
    assert res is False, "Excessive register count must be rejected!"
    print("  PASSED: Excessive register allocation (> 255) rejected.")
    return True

def test_register_sub_partition_rejection():
    print("Testing rejection of a block over the 4 register sub-partitions (#1115)...")
    plan = {"block_dim": (288, 1, 1), "dynamic_smem_bytes": 0}
    # 9 warps x 6,400 = 57,600 fits 65,536, but the hardware rounds to 12 warps (76,800): refused on the A100.
    over = {"reg_count": 200, "stack_bytes": 0, "static_smem_bytes": 0, "local_bytes": 0}
    assert check_deployment_obligations(over, plan) is False, "288 threads at 200 registers must be rejected!"
    fits = {"reg_count": 168, "stack_bytes": 0, "static_smem_bytes": 0, "local_bytes": 0}
    assert check_deployment_obligations(fits, plan) is True, "288 threads at 168 registers launch on the A100"
    print("  PASSED: 288 x 200 rejected, 288 x 168 accepted.")
    return True

def test_shared_memory_boundary():
    print("Testing shared memory boundary classification...")
    # Exact 48KB (49152 bytes) without opt-in -> ACCEPTED
    cubin_48kb = {"reg_count": 32, "stack_bytes": 0, "static_smem_bytes": 49152, "local_bytes": 0}
    plan_no_optin = {"block_dim": (256, 1, 1), "dynamic_smem_bytes": 0, "smem_optin": False}
    assert check_deployment_obligations(cubin_48kb, plan_no_optin) is True, "48KB without opt-in must be accepted"
    print("  PASSED: 48 KB static shared memory accepted without opt-in.")

    # 48KB + 1 byte (49153 bytes) without opt-in -> REJECTED
    cubin_48kb_plus_one = {"reg_count": 32, "stack_bytes": 0, "static_smem_bytes": 49153, "local_bytes": 0}
    assert check_deployment_obligations(cubin_48kb_plus_one, plan_no_optin) is False, "48KB + 1 without opt-in must be rejected"
    print("  PASSED: 48 KB + 1 byte rejected without dynamic opt-in.")
    return True

def test_threads_per_block_limit():
    print("Testing rejection of block dimensions exceeding limits and invalid shapes...")
    cubin_info = {"reg_count": 32, "stack_bytes": 0, "static_smem_bytes": 0, "local_bytes": 0}
    
    # 1. 1025 threads per block exceeds max_threads_per_block (1024)
    assert check_deployment_obligations(cubin_info, {"block_dim": (1025, 1, 1)}) is False
    # 2. Zero dimension
    assert check_deployment_obligations(cubin_info, {"block_dim": (0, 1, 1)}) is False
    # 3. Negative dimension
    assert check_deployment_obligations(cubin_info, {"block_dim": (-1, 1, 1)}) is False
    # 4. Z dimension exceeds 64
    assert check_deployment_obligations(cubin_info, {"block_dim": (1, 1, 65)}) is False

    print("  PASSED: Oversized and invalid block dimensions rejected.")
    return True

def test_stack_and_local_memory_limits():
    print("Testing rejection of excessive stack and local memory...")
    cubin_large_stack = {"reg_count": 32, "stack_bytes": 10**9, "static_smem_bytes": 0, "local_bytes": 0}
    assert check_deployment_obligations(cubin_large_stack, {"block_dim": (256, 1, 1)}) is False

    cubin_large_local = {"reg_count": 32, "stack_bytes": 0, "static_smem_bytes": 0, "local_bytes": 10**9}
    assert check_deployment_obligations(cubin_large_local, {"block_dim": (256, 1, 1)}) is False
    print("  PASSED: Excessive stack and local memory (1GB) rejected.")
    return True

def test_contract_validation():
    print("Testing rejection of contract violations (aliasing, dtype, contiguity, undersized)...")
    wrapper = object.__new__(LaunchWrapper)
    
    # 1. Overlapping memory
    shared_buf = np.zeros(128, dtype=np.int32)
    try:
        wrapper.check_contract([shared_buf, shared_buf, shared_buf])
        assert False, "Aliased buffers were not rejected!"
    except ValueError as e:
        assert "Contract violation" in str(e)

    # 2. Non-contiguous buffer
    non_contig = np.zeros((8, 8), dtype=np.int32).T
    try:
        wrapper.check_contract([non_contig])
        assert False, "Non-contiguous buffer was not rejected!"
    except ValueError as e:
        assert "Contract violation" in str(e) and "contiguous" in str(e)

    # 3. Wrong dtype
    float_buf = np.zeros(64, dtype=np.float32)
    try:
        wrapper.check_contract([float_buf], expected_dtype=np.dtype(np.int32))
        assert False, "Wrong dtype was not rejected!"
    except ValueError as e:
        assert "Contract violation" in str(e) and "dtype" in str(e)

    # 4. Undersized buffer
    small_buf = np.zeros(16, dtype=np.int32)
    try:
        wrapper.check_contract([small_buf], min_elements=32)
        assert False, "Undersized buffer was not rejected!"
    except ValueError as e:
        assert "Contract violation" in str(e) and "size" in str(e)

    # 5. Undersized GEMM buffers in launch_gemm
    try:
        wrapper.launch_gemm(np.zeros(1, dtype=np.float32), np.zeros(1, dtype=np.float32), np.zeros(1, dtype=np.float32), 64, 64, 64)
        assert False, "Undersized GEMM buffers were not rejected!"
    except ValueError as e:
        assert "Contract violation" in str(e) and "size" in str(e)

    print("  PASSED: Contract violations (aliasing, contiguity, dtype, undersized) rejected.")
    return True

def main():
    print("Running Gate G1 Negative Acceptance Suite...")
    results = [
        test_cubin_hash_mismatch(),
        test_missing_expected_hash_rejection(),
        test_wrong_entry_point(),
        test_register_limit_rejection(),
        test_register_sub_partition_rejection(),
        test_shared_memory_boundary(),
        test_threads_per_block_limit(),
        test_stack_and_local_memory_limits(),
        test_contract_validation(),
    ]
    if all(results):
        print("\nALL GATE G1 NEGATIVE ACCEPTANCE TESTS PASSED! Deployment obligations enforced.")
        return 0
    else:
        print("\nGATE G1 NEGATIVE ACCEPTANCE TESTS FAILED.")
        return 1

if __name__ == "__main__":
    sys.exit(main())

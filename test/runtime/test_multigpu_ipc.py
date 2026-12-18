"""Unit and live 2-process (1-GPU-per-process) CUDA IPC tests for KCert collectives."""
from __future__ import annotations

import ctypes
import inspect
import os
from pathlib import Path
import socket
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.multigpu_build import compile_certified_multigpu_kernel
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    MultiGpuLaunchContract,
    MultiGpuPlanRejected,
    load_cuda_driver,
    query_device_count,
)
import runtime.launch.multigpu_ipc as mgpu_ipc
from runtime.launch.multigpu_ipc import (
    CU_IPC_HANDLE_SIZE,
    CUipcMemHandle,
    IpcSymmetricAllocation,
    MultiGpuIpcProcessContext,
    build_combined_peer_table,
    load_ipc_cuda_driver,
)
from runtime.launch.multigpu_torch import (
    atomic_f32_envelope,
    tree_f32_envelope,
)

MULTIGPU_CORE = ROOT / "outputs" / "public" / "multigpu_core"


def _require_cuda_gpus(min_gpus: int = 1) -> None:
    try:
        cuda = load_cuda_driver()
        count = query_device_count(cuda)
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")
    if count < min_gpus:
        pytest.skip(f"Need >= {min_gpus} GPUs for live IPC test, found {count}")


def _find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return int(sock.getsockname()[1])


def _make_deterministic_f32(seed: int, n: int) -> Any:
    import torch

    gen = torch.Generator(device="cpu")
    gen.manual_seed(seed)
    return torch.randn((n,), generator=gen, dtype=torch.float32) * 3.5 + 0.125


# ---------------------------------------------------------------------------
# 1. Unit tests: CUipcMemHandle, zero-copy __cuda_array_interface__, contracts
# ---------------------------------------------------------------------------


def test_cu_ipc_mem_handle_struct_size_and_roundtrip():
    assert CU_IPC_HANDLE_SIZE == 64
    assert ctypes.sizeof(CUipcMemHandle) == 64

    # Include embedded NUL bytes to verify no C-string truncation occurs
    raw = bytes((i * 7) % 256 for i in range(64))
    assert b"\x00" in raw
    handle = CUipcMemHandle.from_bytes(raw)
    assert handle.to_bytes() == raw
    assert len(handle.to_bytes()) == 64

    with pytest.raises(ValueError, match="exactly 64 bytes"):
        CUipcMemHandle.from_bytes(b"too-short")
    with pytest.raises(ValueError, match="exactly 64 bytes"):
        CUipcMemHandle.from_bytes(b"\x01" * 65)
    with pytest.raises(TypeError):
        CUipcMemHandle.from_bytes("not-bytes")  # type: ignore[arg-type]

    # Static hygiene: deprecated multi-device cooperative launch API is never referenced
    assert "cuLaunchCooperativeKernelMultiDevice" not in inspect.getsource(mgpu_ipc)


def test_ipc_allocation_zero_copy_cuda_array_interface_and_contract():
    _require_cuda_gpus(1)
    import torch

    cuda = load_ipc_cuda_driver()
    torch.cuda.set_device(0)
    _ = torch.empty(1, device="cuda:0")

    with (
        IpcSymmetricAllocation(
            cuda,
            nbytes=4096,
            rank=0,
            world_size=1,
            device_id=0,
            zero=True,
            exchange=False,
        ) as payload_alloc,
        IpcSymmetricAllocation(
            cuda,
            nbytes=4 * SIGNAL_ALIGNMENT,
            rank=0,
            world_size=1,
            device_id=0,
            zero=True,
            exchange=False,
        ) as sig_alloc,
    ):
        assert payload_alloc.local_ptr % SIGNAL_ALIGNMENT == 0
        assert sig_alloc.local_ptr % SIGNAL_ALIGNMENT == 0
        assert payload_alloc.peer_ptrs == (payload_alloc.local_ptr,)
        assert sig_alloc.peer_ptrs == (sig_alloc.local_ptr,)

        # Exported IPC handle must be exactly 64 bytes
        exported = payload_alloc.export_handle()
        assert isinstance(exported, bytes)
        assert len(exported) == 64
        # Repeated export is cached and stable
        assert payload_alloc.export_handle() == exported

        # Zero-copy float32 view
        f32_view = payload_alloc.local_tensor(torch.float32, (1024,))
        assert f32_view.data_ptr() == payload_alloc.local_ptr
        assert f32_view.device == torch.device("cuda:0")
        assert f32_view.dtype == torch.float32
        assert tuple(f32_view.shape) == (1024,)
        assert torch.all(f32_view == 0).item()

        # Mutate via f32 view and observe immediately through an int32 & 2D view
        f32_view[0] = 1.5
        f32_view[17] = -42.25
        i32_view = payload_alloc.local_tensor(torch.int32, (1024,))
        assert i32_view.data_ptr() == payload_alloc.local_ptr
        assert int(i32_view[0].cpu()) == 0x3FC00000  # IEEE-754 bits for 1.5f
        f32_2d = payload_alloc.local_tensor(torch.float32, (32, 32))
        assert f32_2d.data_ptr() == payload_alloc.local_ptr
        assert float(f32_2d[0, 17].cpu()) == -42.25

        # Zero-copy bfloat16 view
        bf16_view = payload_alloc.local_tensor(torch.bfloat16, (2048,))
        assert bf16_view.data_ptr() == payload_alloc.local_ptr
        assert bf16_view.dtype == torch.bfloat16

        # Oversized view is rejected
        with pytest.raises(ValueError, match="exceeding allocation size"):
            payload_alloc.local_tensor(torch.float32, (1025,))

        # Combined peer table helper
        combined = build_combined_peer_table([payload_alloc, sig_alloc])
        assert combined.dtype == torch.int64
        assert combined.device == torch.device("cuda:0")
        assert combined.tolist() == [payload_alloc.local_ptr, sig_alloc.local_ptr]

        # MultiGpuLaunchContract validates cleanly on real IPC allocations
        contract = MultiGpuLaunchContract(
            world_size=1,
            buf_slots=1024,
            num_channels=4,
            signal_bases=sig_alloc.peer_ptrs,
            payload_bases=payload_alloc.peer_ptrs,
            payload_bytes=payload_alloc.nbytes,
            device_ids=(0,),
            payload_extents=(payload_alloc.nbytes,),
            signal_stride_bytes=SIGNAL_ALIGNMENT,
            signal_bytes=sig_alloc.nbytes,
            launch_gen=0,
            max_ep_per_launch=2,
            require_native_atomics=False,
        )
        report = contract.validate(cuda=cuda)
        assert report["world_size"] == 1
        assert report["payload_bytes"] == 4096
        assert report["signal_bytes"] == 4 * SIGNAL_ALIGNMENT

        # Overlapping contract on same allocation must be rejected
        bad_contract = MultiGpuLaunchContract(
            world_size=1,
            buf_slots=1024,
            num_channels=4,
            signal_bases=payload_alloc.peer_ptrs,
            payload_bases=payload_alloc.peer_ptrs,
            payload_bytes=payload_alloc.nbytes,
            device_ids=(0,),
            payload_extents=(payload_alloc.nbytes,),
            signal_stride_bytes=SIGNAL_ALIGNMENT,
            signal_bytes=sig_alloc.nbytes,
        )
        with pytest.raises(MultiGpuPlanRejected, match="overlaps payload buffer"):
            bad_contract.validate(cuda=cuda)

    # Closed allocation rejects further views and close() is idempotent
    assert payload_alloc.closed is True
    payload_alloc.close()
    with pytest.raises(RuntimeError, match="closed"):
        payload_alloc.local_tensor(torch.float32, (16,))


# ---------------------------------------------------------------------------
# 2. Live 2-process worker: Certified Ring AllGather (@kcert_ring_allgather_f32)
# ---------------------------------------------------------------------------


def _ring_allgather_worker(
    rank: int,
    world_size: int,
    port: int,
    cubin_path: str,
    cubin_sha256: str,
    binding: dict[str, Any],
    n_total: int,
    num_launches: int,
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        # Confirm each rank runs in a distinct OS process
        pids: list[int | None] = [None] * world_size
        dist.all_gather_object(pids, os.getpid())
        assert len(set(pids)) == world_size, f"Expected distinct OS PIDs, got {pids}"

        shard_n = n_total // world_size
        with MultiGpuIpcProcessContext(
            rank=rank,
            world_size=world_size,
            device_id=rank,
            require_native_atomics=True,
        ) as ctx:
            assert ctx.peer_device_ids == (0, 1)
            assert ctx.topology["p2p_access"] == {(0, 1): 1, (1, 0): 1}
            assert ctx.topology["native_atomics"] == {(0, 1): 1, (1, 0): 1}

            loaded = ctx.load_cubin(
                Path(cubin_path),
                binding["entry_point"],
                expected_sha256=cubin_sha256,
            )

            with ctx.allocate_workspace(
                buf_bytes=n_total * 4,
                num_signal_channels=1,
                max_ep_per_launch=1,
                cooperative=True,
            ) as ws:
                # Zero-copy view of local IPC output buffer
                out_view = ws.payload_alloc.local_tensor(torch.float32, (n_total,))
                assert out_view.data_ptr() == ws.payload_ptr
                out_view.fill_(-999.0)
                ctx.synchronize(watchdog_seconds=10.0)
                ctx.barrier()

                # Pre-allocate 16 distinct input shards on this rank's GPU
                in_shards_cpu = [
                    _make_deterministic_f32(1000 * k + 17 * rank + 3, shard_n)
                    for k in range(num_launches)
                ]
                in_shards_gpu = [
                    t.to(device=f"cuda:{rank}", non_blocking=False) for t in in_shards_cpu
                ]
                ctx.barrier()

                # Enqueue 16 back-to-back launches with ZERO host sync and ZERO signal reset!
                for k in range(num_launches):
                    launch_gen, epoch_base = ws.prepare_epoch()
                    assert launch_gen == k
                    assert epoch_base == k
                    args = [
                        ("pointer", in_shards_gpu[k].data_ptr()),
                        ("pointer", ws.peer_buf_table_ptr),
                        ("pointer", ws.sig_buf_table_ptr),
                        ("i32", rank),
                        ("i32", epoch_base),
                    ]
                    ctx.launch(loaded, binding, args, workspace=ws, synchronize=False)
                    ws.commit_epoch()

                assert ws.epoch_manager.launch_gen == num_launches

                # Single host sync after all 16 launches under LaunchWatchdog
                ctx.synchronize(watchdog_seconds=15.0)

                # Signal buffer must reflect all 16 monotonic epochs with zero resets
                sig_val = int(ws.signal_tensor().cpu()[0])
                assert sig_val == num_launches, (
                    f"rank {rank}: expected signal={num_launches}, got {sig_val}"
                )

                # Verify bit-exact match against torch.cat([shard0_last, shard1_last])
                last_k = num_launches - 1
                expected_shard0 = _make_deterministic_f32(1000 * last_k + 3, shard_n)
                expected_shard1 = _make_deterministic_f32(1000 * last_k + 17 + 3, shard_n)
                expected_cat = torch.cat([expected_shard0, expected_shard1], dim=0)

                actual_cpu = out_view.cpu()
                assert torch.equal(
                    actual_cpu.view(torch.int32), expected_cat.view(torch.int32)
                ), f"rank {rank}: ring_allgather output differs from bit-exact torch.cat"

                # Cross-process bit-identity check
                out_bytes = actual_cpu.numpy().tobytes()
                gathered_bytes: list[bytes | None] = [None] * world_size
                dist.all_gather_object(gathered_bytes, out_bytes)
                assert gathered_bytes[0] == gathered_bytes[1], (
                    "rank 0 and rank 1 ring_allgather outputs are not bit-identical"
                )

                # Exercise multi-process reset_epochs + PreparedIpcLaunch at gen 0
                ws.reset_epochs(ctx, watchdog_seconds=15.0)
                assert ws.epoch_manager.launch_gen == 0
                assert int(ws.signal_tensor().cpu()[0]) == 0

                prepared = ctx.prepare_launch(
                    loaded,
                    binding,
                    [
                        ("pointer", in_shards_gpu[0].data_ptr()),
                        ("pointer", ws.peer_buf_table_ptr),
                        ("pointer", ws.sig_buf_table_ptr),
                        ("i32", rank),
                        ("i32", 0),
                    ],
                    workspace=ws,
                    epoch_arg_index=4,
                )
                ep_used = prepared.launch(synchronize=True, watchdog_seconds=15.0)
                assert ep_used == 0
                assert ws.epoch_manager.launch_gen == 1
                assert int(ws.signal_tensor().cpu()[0]) == 1

                expected_cat0 = torch.cat(
                    [
                        _make_deterministic_f32(3, shard_n),
                        _make_deterministic_f32(20, shard_n),
                    ],
                    dim=0,
                )
                assert torch.equal(
                    out_view.cpu().view(torch.int32), expected_cat0.view(torch.int32)
                )
    finally:
        dist.destroy_process_group()


def test_live_2process_certified_ring_allgather_16_launches(tmp_path: Path):
    """Live 2-process (1 GPU per OS process) certified @kcert_ring_allgather_f32 test."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch.multiprocessing as mp

    n_total = 20480  # 10240 floats/rank = 2560 vec4 -> exercises 4x-ILP main loop AND tail loop
    blocks = 4
    threads = 128
    num_launches = 16

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "ring_allgather", "2", str(n_total), str(blocks), str(threads)],
        tmp_path / "ring_allgather_ipc",
        profile="a100@v0",
        disassemble=True,
    )
    assert receipt["compiler_provenance"]["protocol_verified"] is True
    assert receipt["sass_audit"] is not None
    assert receipt["sass_audit"]["has_sys_scope_ops"] is True

    port = _find_free_port()
    mp.spawn(
        _ring_allgather_worker,
        args=(
            2,
            port,
            receipt["cubin_path"],
            receipt["files"]["cubin"]["sha256"],
            receipt["binding"],
            n_total,
            num_launches,
        ),
        nprocs=2,
        join=True,
    )


# ---------------------------------------------------------------------------
# 3. Live 2-process worker: Certified 2-Sync Push Two-Shot AllReduce
# ---------------------------------------------------------------------------


def _twoshot_allreduce_worker(
    rank: int,
    world_size: int,
    port: int,
    cubin_path: str,
    cubin_sha256: str,
    binding: dict[str, Any],
    n_total: int,
    num_launches: int,
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        pids: list[int | None] = [None] * world_size
        dist.all_gather_object(pids, os.getpid())
        assert len(set(pids)) == world_size, f"Expected distinct OS PIDs, got {pids}"

        with MultiGpuIpcProcessContext(
            rank=rank,
            world_size=world_size,
            device_id=rank,
            require_native_atomics=True,
        ) as ctx:
            loaded = ctx.load_cubin(
                Path(cubin_path),
                binding["entry_point"],
                expected_sha256=cubin_sha256,
            )

            with ctx.allocate_workspace(
                buf_bytes=n_total * 4,
                num_signal_channels=1,
                max_ep_per_launch=2,  # Sync 1 (+1) + Sync 2 (+2)
                cooperative=True,
                extra_peer_allocs={"out": n_total * 4},
            ) as ws:
                out_alloc = ws.extra_allocs["out"]
                out_view = out_alloc.local_tensor(torch.float32, (n_total,))
                assert out_view.data_ptr() == out_alloc.local_ptr
                out_view.fill_(-777.0)

                # Combined peer table: [stg_0, stg_1, out_0, out_1]
                combined_peer_table = ctx.build_combined_peer_table(
                    [ws.payload_alloc, out_alloc]
                )
                assert combined_peer_table.tolist() == (
                    list(ws.payload_ptrs) + list(out_alloc.peer_ptrs)
                )

                # Pre-allocate 16 distinct FP32 inputs on this rank's GPU
                in_bufs_cpu = [
                    _make_deterministic_f32(5000 + 97 * k + 31 * rank, n_total)
                    for k in range(num_launches)
                ]
                in_bufs_gpu = [
                    t.to(device=f"cuda:{rank}", non_blocking=False) for t in in_bufs_cpu
                ]
                ctx.synchronize(watchdog_seconds=10.0)
                ctx.barrier()

                # Execute 16 back-to-back launches with ZERO host sync and ZERO signal reset!
                for k in range(num_launches):
                    launch_gen, epoch_base = ws.prepare_epoch()
                    assert launch_gen == k
                    assert epoch_base == 2 * k
                    args = [
                        ("pointer", in_bufs_gpu[k].data_ptr()),
                        ("pointer", out_alloc.local_ptr),
                        ("pointer", int(combined_peer_table.data_ptr())),
                        ("pointer", ws.sig_buf_table_ptr),
                        ("i32", rank),
                        ("i32", epoch_base),
                    ]
                    ctx.launch(loaded, binding, args, workspace=ws, synchronize=False)
                    ws.commit_epoch()

                assert ws.epoch_manager.launch_gen == num_launches

                # Single host sync after all 16 launches under LaunchWatchdog
                ctx.synchronize(watchdog_seconds=15.0)

                sig_val = int(ws.signal_tensor().cpu()[0])
                assert sig_val == 2 * num_launches, (
                    f"rank {rank}: expected signal={2 * num_launches}, got {sig_val}"
                )

                actual_cpu = out_view.cpu()

                # Cross-process bit-identity check
                out_bytes = actual_cpu.numpy().tobytes()
                gathered_bytes: list[bytes | None] = [None] * world_size
                dist.all_gather_object(gathered_bytes, out_bytes)
                assert gathered_bytes[0] == gathered_bytes[1], (
                    "rank 0 and rank 1 twoshot_allreduce outputs are not bit-identical"
                )

                # Exact FP32 & FP64 CollectiveFloatBounds check for final launch (k=15)
                last_k = num_launches - 1
                x0 = _make_deterministic_f32(5000 + 97 * last_k, n_total)
                x1 = _make_deterministic_f32(5000 + 97 * last_k + 31, n_total)

                ref_f32 = x0 + x1
                assert torch.equal(
                    actual_cpu.view(torch.int32), ref_f32.view(torch.int32)
                ), f"rank {rank}: twoshot_allreduce differs from bit-exact FP32 sum"

                x0_64 = x0.to(torch.float64)
                x1_64 = x1.to(torch.float64)
                ref_64 = x0_64 + x1_64
                actual_64 = actual_cpu.to(torch.float64)
                sum_abs_64 = x0_64.abs() + x1_64.abs()
                err_64 = (actual_64 - ref_64).abs()

                violations = 0
                for idx in range(n_total):
                    s_abs = float(sum_abs_64[idx])
                    bound = tree_f32_envelope(1, 1, s_abs, ftz=False)
                    assert bound == atomic_f32_envelope(1, s_abs)
                    if float(err_64[idx]) > bound:
                        violations += 1
                assert violations == 0, (
                    f"rank {rank}: {violations} CollectiveFloatBounds violations"
                )

                # Oversized cooperative grid must be rejected before launch
                bad_binding = {**binding, "grid_dim": [100000, 1, 1]}
                with pytest.raises(MultiGpuPlanRejected, match="exceeds"):
                    ctx.launch(
                        loaded,
                        bad_binding,
                        [
                            ("pointer", in_bufs_gpu[0].data_ptr()),
                            ("pointer", out_alloc.local_ptr),
                            ("pointer", int(combined_peer_table.data_ptr())),
                            ("pointer", ws.sig_buf_table_ptr),
                            ("i32", rank),
                            ("i32", 99),
                        ],
                        workspace=ws,
                    )
    finally:
        dist.destroy_process_group()


def test_live_2process_certified_twoshot_allreduce_16_launches(tmp_path: Path):
    """Live 2-process (1 GPU per OS process) certified @kcert_twoshot_allreduce_f32 test."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch.multiprocessing as mp

    n_total = 20480  # 10240 floats/rank = 2560 vec4 -> exercises 4x-ILP main loop AND tail loop
    blocks = 4
    threads = 128
    num_launches = 16

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "twoshot_allreduce", "2", str(n_total), str(blocks), str(threads)],
        tmp_path / "twoshot_allreduce_ipc",
        profile="a100@v0",
        disassemble=True,
    )
    assert receipt["compiler_provenance"]["protocol_verified"] is True
    assert receipt["sass_audit"] is not None
    assert receipt["sass_audit"]["has_sys_scope_ops"] is True

    port = _find_free_port()
    mp.spawn(
        _twoshot_allreduce_worker,
        args=(
            2,
            port,
            receipt["cubin_path"],
            receipt["files"]["cubin"]["sha256"],
            receipt["binding"],
            n_total,
            num_launches,
        ),
        nprocs=2,
        join=True,
    )

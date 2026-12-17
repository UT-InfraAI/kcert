"""Unit and live-GPU tests for KCert's multi-GPU cooperative launch contract (P_M2)."""
from __future__ import annotations

import inspect
import sys
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import runtime.launch.multigpu as mgpu
from runtime.launch.cooperative import CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE
from runtime.launch.multigpu import (
    CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH,
    CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED,
    CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT,
    CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED,
    CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED,
    SIGNAL_ALIGNMENT,
    U32_MAX,
    MultiGpuLaunchContract,
    MultiGpuPlanRejected,
    SignalEpochManager,
    check_p2p_topology,
    check_per_device_cooperative_capacity,
    launch_multigpu_cooperative,
    load_cuda_driver,
    query_device_count,
    query_p2p_attribute,
    shifted_epoch,
)


class _Fn:
    """Mock CUDA Driver entry point recording invocations."""

    def __init__(self, body):
        self.body = body

    def __call__(self, *args):
        return self.body(*args)


class FakeMultiGpuCuda:
    """Deterministic mock CUDA Driver backend for multi-GPU launch testing.

    Intentionally omits ``cuLaunchCooperativeKernelMultiDevice`` so any attempt
    to touch the deprecated API fails immediately with ``AttributeError``.
    """

    _kdsl_multigpu_bound = True

    def __init__(
        self,
        *,
        num_devices: int = 2,
        sm_counts: dict[int, int] | None = None,
        blocks_per_sm: dict[int, int] | None = None,
        p2p_access: dict[tuple[int, int], int] | None = None,
        native_atomics: dict[tuple[int, int], int] | None = None,
        multicast: dict[int, int] | None = None,
        cooperative_launch: dict[int, int] | None = None,
        launch_return_code: int = 0,
    ) -> None:
        self.calls: list[tuple[Any, ...]] = []
        self.current_ctx: Any = None
        self.num_devices = num_devices
        self.sm_counts = sm_counts or {d: 108 for d in range(num_devices)}
        self.blocks_per_sm = blocks_per_sm or {d: 4 for d in range(num_devices)}
        self.p2p_access = (
            p2p_access
            if p2p_access is not None
            else {(i, j): 1 for i in range(num_devices) for j in range(num_devices) if i != j}
        )
        self.native_atomics = (
            native_atomics
            if native_atomics is not None
            else {(i, j): 1 for i in range(num_devices) for j in range(num_devices) if i != j}
        )
        self.multicast = multicast or {d: 0 for d in range(num_devices)}
        self.cooperative_launch = cooperative_launch or {d: 1 for d in range(num_devices)}
        self.launch_return_code = launch_return_code

        self.cuInit = _Fn(self._init)
        self.cuDeviceGetCount = _Fn(self._get_count)
        self.cuDeviceGetAttribute = _Fn(self._get_attr)
        self.cuDeviceGetP2PAttribute = _Fn(self._get_p2p_attr)
        self.cuCtxSetCurrent = _Fn(self._ctx_set_current)
        self.cuOccupancyMaxActiveBlocksPerMultiprocessor = _Fn(self._occupancy)
        self.cuLaunchCooperativeKernel = _Fn(self._launch_coop)
        self.cuStreamSynchronize = _Fn(self._stream_sync)
        self.cuMemsetD32Async = _Fn(self._memset_d32_async)

    def _init(self, flags: int) -> int:
        self.calls.append(("cuInit", flags))
        return 0

    def _get_count(self, out_ptr) -> int:
        out_ptr._obj.value = self.num_devices
        self.calls.append(("cuDeviceGetCount",))
        return 0

    def _get_attr(self, out_ptr, attrib: int, device: int) -> int:
        if attrib == CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT:
            out_ptr._obj.value = self.sm_counts[device]
        elif attrib == CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH:
            out_ptr._obj.value = self.cooperative_launch[device]
        elif attrib == CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED:
            out_ptr._obj.value = self.multicast[device]
        else:
            raise AssertionError(f"unexpected device attribute query: {attrib}")
        self.calls.append(("cuDeviceGetAttribute", attrib, device, out_ptr._obj.value))
        return 0

    def _get_p2p_attr(self, out_ptr, attrib: int, src: int, dst: int) -> int:
        if attrib == CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED:
            out_ptr._obj.value = self.p2p_access.get((src, dst), 0)
        elif attrib == CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED:
            out_ptr._obj.value = self.native_atomics.get((src, dst), 0)
        else:
            raise AssertionError(f"unexpected P2P attribute query: {attrib}")
        self.calls.append(("cuDeviceGetP2PAttribute", attrib, src, dst, out_ptr._obj.value))
        return 0

    def _ctx_set_current(self, ctx) -> int:
        self.current_ctx = ctx
        self.calls.append(("cuCtxSetCurrent", ctx))
        return 0

    def _occupancy(self, out_ptr, fn, threads: int, smem: int) -> int:
        dev = self.current_ctx if isinstance(self.current_ctx, int) else 0
        out_ptr._obj.value = self.blocks_per_sm.get(dev, 4)
        self.calls.append(("cuOccupancyMaxActiveBlocksPerMultiprocessor", dev, fn, threads, smem))
        return 0

    def _launch_coop(
        self, fn, gx, gy, gz, bx, by, bz, smem, stream, params
    ) -> int:
        self.calls.append(
            ("cuLaunchCooperativeKernel", self.current_ctx, fn, (gx, gy, gz), (bx, by, bz), smem, stream, params)
        )
        return self.launch_return_code

    def _stream_sync(self, stream) -> int:
        self.calls.append(("cuStreamSynchronize", self.current_ctx, stream))
        return 0

    def _memset_d32_async(self, ptr: int, val: int, count: int, stream) -> int:
        self.calls.append(("cuMemsetD32Async", self.current_ctx, ptr, val, count, stream))
        return 0


def _make_contract(**overrides) -> MultiGpuLaunchContract:
    defaults = dict(
        world_size=2,
        buf_slots=1024,
        num_channels=4,
        signal_bases=(0x100000, 0x200000),
        payload_bases=(0x1000000, 0x2000000),
        payload_bytes=4096,
        device_ids=(0, 1),
        payload_extents=(4096, 4096),
        signal_stride_bytes=SIGNAL_ALIGNMENT,
        launch_gen=0,
        max_ep_per_launch=8,
        require_native_atomics=True,
        require_multicast=False,
    )
    defaults.update(overrides)
    return MultiGpuLaunchContract(**defaults)


def _binding(grid: int, threads: int = 256) -> dict[str, Any]:
    return {
        "grid_dim": [grid, 1, 1],
        "block_dim": [threads, 1, 1],
        "dynamic_smem_bytes": 0,
        "cooperative": True,
    }


# ---------------------------------------------------------------------------
# 1. MultiGpuLaunchContract validation tests
# ---------------------------------------------------------------------------


def test_contract_valid_2gpu_and_adjacent_non_overlapping_buffers():
    cuda = FakeMultiGpuCuda(num_devices=2)
    # Signal buffer ends right where payload buffer starts (strictly disjoint)
    sig_bytes = 4 * SIGNAL_ALIGNMENT
    contract = _make_contract(
        signal_bases=(0x100000, 0x200000),
        payload_bases=(0x100000 + sig_bytes, 0x200000 + sig_bytes),
    )
    report = contract.validate(cuda=cuda)
    assert report["world_size"] == 2
    assert report["signal_bytes"] == sig_bytes
    assert report["topology"]["p2p_access"] == {(0, 1): 1, (1, 0): 1}
    assert report["topology"]["native_atomics"] == {(0, 1): 1, (1, 0): 1}


@pytest.mark.parametrize(
    "signal_base,payload_base",
    [
        (0x100000, 0x100000),  # exact overlap
        (0x100000, 0x100100),  # payload starts inside 512B signal buffer
        (0x100800, 0x100000),  # signal sits inside 4096B payload buffer
        (0x100000, 0x1001FC),  # 4-byte overlap at tail of 512B signal buffer
    ],
)
def test_contract_rejects_non_disjoint_signal_and_payload(signal_base, payload_base):
    contract = _make_contract(
        signal_bases=(signal_base, 0x200000),
        payload_bases=(payload_base, 0x2000000),
    )
    with pytest.raises(MultiGpuPlanRejected, match="overlaps payload buffer"):
        contract.validate()


@pytest.mark.parametrize("bad_sig", [0, 0x100004, 0x100040, 0x10007F])
def test_contract_rejects_misaligned_or_null_signal(bad_sig):
    contract = _make_contract(signal_bases=(bad_sig, 0x200000))
    with pytest.raises(MultiGpuPlanRejected):
        contract.validate()


def test_contract_rejects_mismatched_symmetric_payload_extents():
    contract = _make_contract(payload_bytes=4096, payload_extents=(4096, 8192))
    with pytest.raises(MultiGpuPlanRejected, match="asymmetric payload extent"):
        contract.validate()

    bad_bytes = _make_contract(payload_bytes=0, payload_extents=(0, 0))
    with pytest.raises(MultiGpuPlanRejected, match="payload_bytes"):
        bad_bytes.validate()


@pytest.mark.parametrize(
    "field,val",
    [
        ("world_size", 0),
        ("buf_slots", 0),
        ("num_channels", 0),
        ("max_ep_per_launch", 0),
        ("launch_gen", -1),
        ("signal_stride_bytes", 64),
    ],
)
def test_contract_rejects_invalid_dimensions(field, val):
    contract = _make_contract(**{field: val})
    with pytest.raises(MultiGpuPlanRejected):
        contract.validate()


def test_contract_rejects_missing_p2p_access():
    cuda = FakeMultiGpuCuda(
        num_devices=2,
        p2p_access={(0, 1): 1, (1, 0): 0},
    )
    contract = _make_contract(require_native_atomics=False)
    with pytest.raises(MultiGpuPlanRejected, match="P2P access unsupported"):
        contract.validate(cuda=cuda)


def test_contract_rejects_missing_native_atomics_when_required():
    cuda = FakeMultiGpuCuda(
        num_devices=2,
        p2p_access={(0, 1): 1, (1, 0): 1},
        native_atomics={(0, 1): 1, (1, 0): 0},
    )
    # Allowed when not required
    contract_opt = _make_contract(require_native_atomics=False)
    report = contract_opt.validate(cuda=cuda)
    assert report["topology"]["native_atomics"][(1, 0)] == 0

    # Rejected when required
    contract_req = _make_contract(require_native_atomics=True)
    with pytest.raises(MultiGpuPlanRejected, match="native atomics unsupported"):
        contract_req.validate(cuda=cuda)


def test_contract_rejects_missing_multicast_when_required():
    cuda = FakeMultiGpuCuda(num_devices=2, multicast={0: 1, 1: 0})
    contract = _make_contract(require_multicast=True)
    with pytest.raises(MultiGpuPlanRejected, match="multicast"):
        contract.validate(cuda=cuda)

    cuda_ok = FakeMultiGpuCuda(num_devices=2, multicast={0: 1, 1: 1})
    report = contract.validate(cuda=cuda_ok)
    assert report["topology"]["multicast_supported"] == {0: 1, 1: 1}


def test_contract_rejects_cooperative_grid_exceeding_sm_capacity():
    # 108 SMs * 2 blocks/SM = 216 max on GPU 1; grid 256 must be rejected before ANY launch!
    cuda = FakeMultiGpuCuda(
        num_devices=2,
        sm_counts={0: 108, 1: 108},
        blocks_per_sm={0: 4, 1: 2},
    )
    contract = _make_contract()
    with pytest.raises(MultiGpuPlanRejected, match="exceeds 2 blocks/SM x 108 SMs = 216"):
        launch_multigpu_cooperative(
            cuda,
            contract,
            functions=("fn0", "fn1"),
            bindings=(_binding(256), _binding(256)),
            parameters_per_rank=("p0", "p1"),
            streams=("s0", "s1"),
            contexts=(0, 1),
        )
    # Zero kernels launched on any rank when rejected
    assert not [c for c in cuda.calls if c[0] == "cuLaunchCooperativeKernel"]


def test_per_device_capacity_rejects_unsupported_cooperative_launch():
    cuda = FakeMultiGpuCuda(num_devices=2, cooperative_launch={0: 1, 1: 0})
    with pytest.raises(MultiGpuPlanRejected, match="does not support cooperative launch"):
        check_per_device_cooperative_capacity(cuda, 1, "fn1", _binding(64), context=1)


# ---------------------------------------------------------------------------
# 2. SignalEpochManager monotonic launch_gen separation, overflow & sync reset
# ---------------------------------------------------------------------------


def test_signal_epoch_manager_100_launches_separation_inequality():
    """Verify PtxMultiGpuPremises.launch_gen_epoch_separation across 100 launches:
    ml_signal_init_bound g ch < shifted_epoch launch_gen E ep <= (launch_gen + 1) * E.
    """
    world_size, num_channels, max_ep = 4, 3, 7
    mgr = SignalEpochManager(world_size, num_channels, max_ep)

    for k in range(100):
        gen, base = mgr.prepare_launch()
        assert gen == k
        assert base == k * max_ep

        for ep in range(1, max_ep + 1):
            se = mgr.epoch_for(ep)
            assert se == shifted_epoch(k, max_ep, ep) == k * max_ep + ep
            for g in range(world_size):
                for ch in range(num_channels):
                    assert mgr.signal_init_bounds[g][ch] < se
                    assert se <= (k + 1) * max_ep

        next_gen = mgr.commit_launch()
        assert next_gen == k + 1
        for g in range(world_size):
            for ch in range(num_channels):
                assert mgr.signal_init_bounds[g][ch] == (k + 1) * max_ep


def test_signal_epoch_manager_refuses_u32_overflow_before_wrapping():
    max_ep = 16
    max_valid_gen = U32_MAX // max_ep - 1  # (max_valid_gen + 1) * max_ep <= U32_MAX
    assert (max_valid_gen + 1) * max_ep <= U32_MAX
    assert (max_valid_gen + 2) * max_ep > U32_MAX

    mgr = SignalEpochManager(2, 2, max_ep, initial_gen=max_valid_gen)
    gen, _ = mgr.prepare_launch()
    assert gen == max_valid_gen
    assert mgr.epoch_for(max_ep) <= U32_MAX
    mgr.commit_launch()
    assert mgr.launch_gen == max_valid_gen + 1

    # Next launch would wrap u32 -> must be refused before launch!
    with pytest.raises(MultiGpuPlanRejected, match="u32 epoch overflow"):
        mgr.prepare_launch()
    with pytest.raises(MultiGpuPlanRejected, match="u32 epoch overflow"):
        mgr.epoch_for(1)
    with pytest.raises(MultiGpuPlanRejected, match="overflows u32"):
        shifted_epoch(max_valid_gen + 1, max_ep, max_ep)


def test_signal_epoch_manager_host_synced_all_rank_reset():
    cuda = FakeMultiGpuCuda(num_devices=2)
    max_ep = 16
    overflow_gen = U32_MAX // max_ep
    mgr = SignalEpochManager(2, 4, max_ep, initial_gen=overflow_gen)

    with pytest.raises(MultiGpuPlanRejected, match="u32 epoch overflow"):
        mgr.prepare_launch()

    sig_bases = (0x100000, 0x200000)
    sig_bytes = 4 * SIGNAL_ALIGNMENT
    mgr.reset_after_all_rank_sync(
        cuda,
        streams=("s0", "s1"),
        signal_bases=sig_bases,
        signal_bytes=sig_bytes,
        contexts=(0, 1),
    )

    assert mgr.launch_gen == 0
    assert mgr.signal_init_bounds == [[0, 0, 0, 0], [0, 0, 0, 0]]
    assert mgr.prepare_launch() == (0, 0)
    assert mgr.epoch_for(1) == 1

    # Verify exact 3-phase ordering: all pre-syncs -> all memsets -> all post-syncs
    op_seq = [c[0] for c in cuda.calls if c[0] in ("cuStreamSynchronize", "cuMemsetD32Async")]
    assert op_seq == [
        "cuStreamSynchronize",
        "cuStreamSynchronize",
        "cuMemsetD32Async",
        "cuMemsetD32Async",
        "cuStreamSynchronize",
        "cuStreamSynchronize",
    ]
    memsets = [c for c in cuda.calls if c[0] == "cuMemsetD32Async"]
    assert memsets == [
        ("cuMemsetD32Async", 0, 0x100000, 0, sig_bytes // 4, "s0"),
        ("cuMemsetD32Async", 1, 0x200000, 0, sig_bytes // 4, "s1"),
    ]


# ---------------------------------------------------------------------------
# 3. Per-device cooperative launch orchestration (NO MultiDevice API!)
# ---------------------------------------------------------------------------


def test_per_device_cooperative_launch_orchestration_and_no_deprecated_multidevice():
    # Static check: cuLaunchCooperativeKernelMultiDevice is NEVER referenced in code
    source = inspect.getsource(mgpu)
    assert "cuLaunchCooperativeKernelMultiDevice" not in source

    cuda = FakeMultiGpuCuda(num_devices=2, sm_counts={0: 108, 1: 108}, blocks_per_sm={0: 4, 1: 4})
    assert not hasattr(cuda, "cuLaunchCooperativeKernelMultiDevice")

    contract = _make_contract(world_size=2, num_channels=2, max_ep_per_launch=5)
    mgr = SignalEpochManager(world_size=2, num_channels=2, max_ep_per_launch=5)

    # Launch twice reusing the same contract with SignalEpochManager
    r0 = launch_multigpu_cooperative(
        cuda,
        contract,
        functions=("fn0", "fn1"),
        bindings=(_binding(64), _binding(64)),
        parameters_per_rank=("params0", "params1"),
        streams=("stream0", "stream1"),
        contexts=(0, 1),
        epoch_manager=mgr,
        synchronize=True,
    )
    assert r0["launch_gen"] == 0
    assert r0["epoch_base"] == 0
    assert r0["next_launch_gen"] == 1

    r1 = launch_multigpu_cooperative(
        cuda,
        contract,
        functions=("fn0", "fn1"),
        bindings=(_binding(64), _binding(64)),
        parameters_per_rank=("params0", "params1"),
        streams=("stream0", "stream1"),
        contexts=(0, 1),
        epoch_manager=mgr,
        synchronize=True,
    )
    assert r1["launch_gen"] == 1
    assert r1["epoch_base"] == 5
    assert r1["next_launch_gen"] == 2

    launches = [c for c in cuda.calls if c[0] == "cuLaunchCooperativeKernel"]
    assert len(launches) == 4
    assert launches[0] == (
        "cuLaunchCooperativeKernel", 0, "fn0", (64, 1, 1), (256, 1, 1), 0, "stream0", "params0"
    )
    assert launches[1] == (
        "cuLaunchCooperativeKernel", 1, "fn1", (64, 1, 1), (256, 1, 1), 0, "stream1", "params1"
    )
    syncs = [c for c in cuda.calls if c[0] == "cuStreamSynchronize"]
    assert len(syncs) == 4


def test_driver_cooperative_too_large_maps_to_plan_rejected():
    cuda = FakeMultiGpuCuda(
        num_devices=2,
        launch_return_code=CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE,
    )
    contract = _make_contract()
    with pytest.raises(MultiGpuPlanRejected, match="CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE"):
        launch_multigpu_cooperative(
            cuda,
            contract,
            functions=("fn0", "fn1"),
            bindings=(_binding(32), _binding(32)),
            parameters_per_rank=("p0", "p1"),
            streams=("s0", "s1"),
            contexts=(0, 1),
        )


# ---------------------------------------------------------------------------
# 4. Live 2x A100 NV12 hardware smoke check
# ---------------------------------------------------------------------------


def test_live_2x_a100_nv12_p2p_and_native_atomics():
    """Live CUDA Driver query verifying GPU 0 <-> GPU 1 P2P access & native atomics."""
    try:
        cuda = load_cuda_driver()
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")

    count = query_device_count(cuda)
    if count < 2:
        pytest.skip(f"Need >= 2 GPUs for live NVLink P2P check, found {count}")

    for src, dst in ((0, 1), (1, 0)):
        access = query_p2p_attribute(cuda, CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED, src, dst)
        native_atom = query_p2p_attribute(
            cuda, CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED, src, dst
        )
        assert access == 1, f"Expected P2P access supported between GPU {src} and GPU {dst}"
        assert native_atom == 1, f"Expected P2P native atomics supported between GPU {src} and GPU {dst}"

    topo = check_p2p_topology(cuda, (0, 1), require_native_atomics=True, require_multicast=False)
    assert topo["p2p_access"] == {(0, 1): 1, (1, 0): 1}
    assert topo["native_atomics"] == {(0, 1): 1, (1, 0): 1}

    contract = _make_contract(device_ids=(0, 1), require_native_atomics=True)
    report = contract.validate(cuda=cuda)
    assert report["topology"]["p2p_access"] == {(0, 1): 1, (1, 0): 1}
    assert report["topology"]["native_atomics"] == {(0, 1): 1, (1, 0): 1}

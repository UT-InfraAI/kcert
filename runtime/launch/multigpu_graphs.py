"""CUDA Graphs capture/replay and ``torch.library`` custom ops for KCert multi-GPU kernels.

Solves the **anti-ABA under CUDA Graph replay** problem for KCert's certified
multi-GPU NVLink kernels (``P_M2`` / ``launch_gen_epoch_separation``):

- KCert's certified kernels accept a monotonic ``epoch_base``
  (``launch_gen * max_ep_per_launch``) parameter so back-to-back launches need
  zero host-blocking signal resets. Naively replaying a static ``CUgraphExec``
  with a baked ``epoch_base`` would reuse an old signal epoch and trigger ABA
  corruption.
- This module provides three certified, anti-ABA execution mechanisms built on
  top of ``MultiGpuTorchContext``, ``PreparedMultiGpuLaunch``,
  ``MultiGpuLaunchContract``, and ``SignalEpochManager``:

  1. **Epoch-Advancing Per-Device ``CUgraphExec`` (``MultiGpuGraphHandle``):**
     Explicitly constructs one ``CUgraph`` per rank (``cuGraphCreate`` +
     optional ``cuGraphAddMemsetNode`` for ``%kgrid_counter`` when
     ``cooperative=True`` + ``cuGraphAddKernelNode_v2`` +
     ``CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE=1`` via
     ``cuGraphKernelNodeSetAttribute`` when ``requires_coresidency=True``),
     instantiates ``CUgraphExec``, and on every ``.replay()`` advances
     ``SignalEpochManager`` and updates ONLY ``epoch_base`` in-place via
     ``cuGraphExecKernelNodeSetParams_v2`` before ``cuGraphLaunch``.
  2. **Multi-Slot Ring Graph Pool (``MultiGpuGraphRing``) & Composite PyTorch
     Stream Capture (``MultiGpuCapturedGraph``):**
     - ``MultiGpuGraphRing`` pre-instantiates ``R`` per-device ``CUgraphExec``
       slots with either pre-bound monotonic epoch strides (zero parameter
       updates across the first ``R`` replays, then automatic in-place epoch
       advancement on subsequent revolutions) or disjoint per-slot buffers /
       signal workspaces.
     - ``MultiGpuCapturedGraph`` uses ``cuStreamBeginCapture_v2`` /
       ``cuStreamEndCapture`` on per-device ``torch.cuda.Stream`` handles so
       arbitrary PyTorch ops compose with KCert's certified kernels inside a
       single CUDA Graph per device while still updating the captured KCert
       kernel node's ``epoch_base`` on every replay.
  3. **``torch.library`` Custom Ops (``register_kcert_multigpu_ops()``):**
     Registers four custom ops under namespace ``kcert_mgpu``:
     - ``kcert_mgpu::twoshot_allreduce``
     - ``kcert_mgpu::ring_allgather``
     - ``kcert_mgpu::tp_gemm_reducescatter_tf32``
     - ``kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32``
     with compiled cubin + workspace caching, ``MultiGpuLaunchContract``
     enforcement, and Meta/FakeTensor registrations.
"""
from __future__ import annotations

import atexit
import ctypes
from dataclasses import dataclass
import logging
import math
import os
from pathlib import Path
import shutil
import tempfile
from typing import Any, Callable, Sequence

try:
    import torch
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]

from runtime.backend.multigpu_build import DEFAULT_PROFILE, compile_certified_multigpu_kernel
from runtime.launch.cooperative import (
    CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE,
    DEFAULT_WATCHDOG_SECONDS,
    LaunchWatchdog,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    U32_MAX,
    MultiGpuPlanRejected,
    SignalEpochManager,
    _bind as _bind_multigpu_driver,
    check_per_device_cooperative_capacity,
)
from runtime.launch.multigpu_torch import (
    CUDA_SUCCESS,
    MultiGpuLoadedKernel,
    MultiGpuTorchContext,
    MultiGpuWorkspace,
    PreparedMultiGpuLaunch,
    _bind_torch_driver,
    _pack_kernel_arg,
    _ptr_to_signed_i64,
    _resolve_stream_ptr,
    _restore_current_context,
    _save_current_context,
)

_LOGGER = logging.getLogger(__name__)

# CUDA Driver API Graph & Stream Capture constants (cuda.h)
CU_GRAPH_NODE_TYPE_KERNEL = 0
CU_GRAPH_NODE_TYPE_MEMCPY = 1
CU_GRAPH_NODE_TYPE_MEMSET = 2

CU_LAUNCH_ATTRIBUTE_COOPERATIVE = 2
CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE = CU_LAUNCH_ATTRIBUTE_COOPERATIVE

CU_STREAM_CAPTURE_MODE_GLOBAL = 0
CU_STREAM_CAPTURE_MODE_THREAD_LOCAL = 1
CU_STREAM_CAPTURE_MODE_RELAXED = 2


class CUDA_KERNEL_NODE_PARAMS_v1(ctypes.Structure):
    """CUDA Driver ``CUDA_KERNEL_NODE_PARAMS_v1`` struct."""

    _fields_ = [
        ("func", ctypes.c_void_p),
        ("gridDimX", ctypes.c_uint),
        ("gridDimY", ctypes.c_uint),
        ("gridDimZ", ctypes.c_uint),
        ("blockDimX", ctypes.c_uint),
        ("blockDimY", ctypes.c_uint),
        ("blockDimZ", ctypes.c_uint),
        ("sharedMemBytes", ctypes.c_uint),
        ("kernelParams", ctypes.POINTER(ctypes.c_void_p)),
        ("extra", ctypes.POINTER(ctypes.c_void_p)),
    ]


class CUDA_KERNEL_NODE_PARAMS_v2(ctypes.Structure):
    """CUDA Driver ``CUDA_KERNEL_NODE_PARAMS_v2`` struct (CUDA 12+)."""

    _fields_ = [
        ("func", ctypes.c_void_p),
        ("gridDimX", ctypes.c_uint),
        ("gridDimY", ctypes.c_uint),
        ("gridDimZ", ctypes.c_uint),
        ("blockDimX", ctypes.c_uint),
        ("blockDimY", ctypes.c_uint),
        ("blockDimZ", ctypes.c_uint),
        ("sharedMemBytes", ctypes.c_uint),
        ("kernelParams", ctypes.POINTER(ctypes.c_void_p)),
        ("extra", ctypes.POINTER(ctypes.c_void_p)),
        ("kern", ctypes.c_void_p),
        ("ctx", ctypes.c_void_p),
    ]


class CUDA_MEMSET_NODE_PARAMS(ctypes.Structure):
    """CUDA Driver ``CUDA_MEMSET_NODE_PARAMS`` struct."""

    _fields_ = [
        ("dst", ctypes.c_uint64),
        ("pitch", ctypes.c_size_t),
        ("value", ctypes.c_uint),
        ("elementSize", ctypes.c_uint),
        ("width", ctypes.c_size_t),
        ("height", ctypes.c_size_t),
    ]


class CUlaunchAttributeValue(ctypes.Union):
    """CUDA Driver 64-byte ``CUlaunchAttributeValue`` / ``CUkernelNodeAttrValue`` union."""

    _fields_ = [
        ("pad", ctypes.c_char * 64),
        ("cooperative", ctypes.c_int),
    ]


if ctypes.sizeof(CUlaunchAttributeValue) != 64:  # pragma: no cover - ABI invariant
    raise RuntimeError(
        f"CUlaunchAttributeValue size mismatch: expected 64, got {ctypes.sizeof(CUlaunchAttributeValue)}"
    )


def _check_cuda(result: int, what: str) -> None:
    if result != CUDA_SUCCESS:
        raise RuntimeError(f"multigpu_graphs: {what}: CUDA error code {result}")


def _require_torch() -> Any:
    if torch is None:
        raise RuntimeError("multigpu_graphs requires PyTorch with CUDA support")
    if not torch.cuda.is_available():
        raise RuntimeError("multigpu_graphs requires CUDA-capable GPUs")
    return torch


def _bind_graph_driver(cuda: Any) -> None:
    """Bind CUDA Driver Graph & Stream Capture entry points (idempotent; mock-friendly)."""
    _bind_multigpu_driver(cuda)
    if hasattr(cuda, "cuDeviceGet"):
        _bind_torch_driver(cuda)
    if getattr(cuda, "_kdsl_multigpu_graphs_bound", False):
        return

    cuda.cuGraphCreate.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint]
    cuda.cuGraphCreate.restype = ctypes.c_int

    cuda.cuGraphDestroy.argtypes = [ctypes.c_void_p]
    cuda.cuGraphDestroy.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphAddKernelNode_v2"):
        cuda.cuGraphAddKernelNode_v2.argtypes = [
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_size_t,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v2),
        ]
        cuda.cuGraphAddKernelNode_v2.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphAddKernelNode"):
        cuda.cuGraphAddKernelNode.argtypes = [
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_size_t,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v1),
        ]
        cuda.cuGraphAddKernelNode.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphAddMemsetNode"):
        cuda.cuGraphAddMemsetNode.argtypes = [
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_size_t,
            ctypes.POINTER(CUDA_MEMSET_NODE_PARAMS),
            ctypes.c_void_p,
        ]
        cuda.cuGraphAddMemsetNode.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphKernelNodeSetAttribute"):
        cuda.cuGraphKernelNodeSetAttribute.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.POINTER(CUlaunchAttributeValue),
        ]
        cuda.cuGraphKernelNodeSetAttribute.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphKernelNodeGetAttribute"):
        cuda.cuGraphKernelNodeGetAttribute.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.POINTER(CUlaunchAttributeValue),
        ]
        cuda.cuGraphKernelNodeGetAttribute.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphExecKernelNodeSetParams_v2"):
        cuda.cuGraphExecKernelNodeSetParams_v2.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v2),
        ]
        cuda.cuGraphExecKernelNodeSetParams_v2.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphExecKernelNodeSetParams"):
        cuda.cuGraphExecKernelNodeSetParams.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v1),
        ]
        cuda.cuGraphExecKernelNodeSetParams.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphInstantiateWithFlags"):
        cuda.cuGraphInstantiateWithFlags.argtypes = [
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
            ctypes.c_uint64,
        ]
        cuda.cuGraphInstantiateWithFlags.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphInstantiate"):
        cuda.cuGraphInstantiate.argtypes = [
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        cuda.cuGraphInstantiate.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphUpload"):
        cuda.cuGraphUpload.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        cuda.cuGraphUpload.restype = ctypes.c_int

    cuda.cuGraphLaunch.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    cuda.cuGraphLaunch.restype = ctypes.c_int

    cuda.cuGraphExecDestroy.argtypes = [ctypes.c_void_p]
    cuda.cuGraphExecDestroy.restype = ctypes.c_int

    if hasattr(cuda, "cuStreamBeginCapture_v2"):
        cuda.cuStreamBeginCapture_v2.argtypes = [ctypes.c_void_p, ctypes.c_int]
        cuda.cuStreamBeginCapture_v2.restype = ctypes.c_int

    if hasattr(cuda, "cuStreamEndCapture"):
        cuda.cuStreamEndCapture.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
        cuda.cuStreamEndCapture.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphGetNodes"):
        cuda.cuGraphGetNodes.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.POINTER(ctypes.c_size_t),
        ]
        cuda.cuGraphGetNodes.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphNodeGetType"):
        cuda.cuGraphNodeGetType.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_int)]
        cuda.cuGraphNodeGetType.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphKernelNodeGetParams_v2"):
        cuda.cuGraphKernelNodeGetParams_v2.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v2),
        ]
        cuda.cuGraphKernelNodeGetParams_v2.restype = ctypes.c_int

    if hasattr(cuda, "cuGraphKernelNodeGetParams"):
        cuda.cuGraphKernelNodeGetParams.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v1),
        ]
        cuda.cuGraphKernelNodeGetParams.restype = ctypes.c_int

    cuda._kdsl_multigpu_graphs_bound = True


def _use_v2_kernel_node_api(cuda: Any) -> bool:
    return bool(
        hasattr(cuda, "cuGraphAddKernelNode_v2")
        and hasattr(cuda, "cuGraphExecKernelNodeSetParams_v2")
    )


def _make_kernel_node_params(
    use_v2: bool,
    fn: ctypes.c_void_p,
    grid_dim: tuple[int, int, int],
    block_dim: tuple[int, int, int],
    dynamic_smem: int,
    params_arr: Any,
) -> CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2:
    if use_v2:
        return CUDA_KERNEL_NODE_PARAMS_v2(
            func=fn,
            gridDimX=int(grid_dim[0]),
            gridDimY=int(grid_dim[1]),
            gridDimZ=int(grid_dim[2]),
            blockDimX=int(block_dim[0]),
            blockDimY=int(block_dim[1]),
            blockDimZ=int(block_dim[2]),
            sharedMemBytes=int(dynamic_smem),
            kernelParams=params_arr,
            extra=None,
            kern=None,
            ctx=None,
        )
    return CUDA_KERNEL_NODE_PARAMS_v1(
        func=fn,
        gridDimX=int(grid_dim[0]),
        gridDimY=int(grid_dim[1]),
        gridDimZ=int(grid_dim[2]),
        blockDimX=int(block_dim[0]),
        blockDimY=int(block_dim[1]),
        blockDimZ=int(block_dim[2]),
        sharedMemBytes=int(dynamic_smem),
        kernelParams=params_arr,
        extra=None,
    )


def _instantiate_graph(cuda: Any, graph: ctypes.c_void_p, label: str) -> ctypes.c_void_p:
    graph_exec = ctypes.c_void_p()
    if hasattr(cuda, "cuGraphInstantiateWithFlags"):
        res = cuda.cuGraphInstantiateWithFlags(ctypes.byref(graph_exec), graph, 0)
        _check_cuda(res, f"cuGraphInstantiateWithFlags({label})")
    else:
        err_node = ctypes.c_void_p()
        res = cuda.cuGraphInstantiate(
            ctypes.byref(graph_exec), graph, ctypes.byref(err_node), None, 0
        )
        _check_cuda(res, f"cuGraphInstantiate({label})")
    return graph_exec


def _set_kernel_node_params(
    cuda: Any,
    use_v2: bool,
    graph_exec: ctypes.c_void_p,
    kernel_node: ctypes.c_void_p,
    params: CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2,
    label: str,
) -> None:
    if use_v2:
        res = cuda.cuGraphExecKernelNodeSetParams_v2(graph_exec, kernel_node, ctypes.byref(params))
        _check_cuda(res, f"cuGraphExecKernelNodeSetParams_v2({label})")
    else:
        res = cuda.cuGraphExecKernelNodeSetParams(graph_exec, kernel_node, ctypes.byref(params))
        _check_cuda(res, f"cuGraphExecKernelNodeSetParams({label})")


def _pack_rank_arguments(
    context: Any,
    binding: dict[str, Any],
    kernel_args_per_rank: Sequence[Sequence[tuple[str, Any]]],
    *,
    workspace: MultiGpuWorkspace | None,
    uses_grid_barrier: bool,
    epoch_arg_index: int | None,
) -> tuple[list[list[Any]], list[Any], list[int | None]]:
    """Validate and pack per-rank kernel arguments, appending ``%kgrid_counter`` if needed."""
    w = len(context.device_ids)
    if len(kernel_args_per_rank) != w:
        raise ValueError(
            f"Expected kernel_args_per_rank of length {w}, got {len(kernel_args_per_rank)}"
        )

    declared_abi = binding.get("argument_abi")
    packed_scalars: list[list[Any]] = []
    packed_arrays: list[Any] = []
    counter_ptrs: list[int | None] = []

    for rank in range(w):
        rank_args = list(kernel_args_per_rank[rank])
        counter_ptr: int | None = None

        if uses_grid_barrier:
            if isinstance(declared_abi, list):
                expected_public = len(declared_abi)
                if len(rank_args) == expected_public + 1:
                    counter_ptr = int(rank_args[-1][1])
                elif len(rank_args) == expected_public:
                    if workspace is not None:
                        counter_ptr = workspace.grid_counter_ptrs[rank]
                    else:
                        counter_ptr = context._ensure_internal_grid_counters()[rank]
                    rank_args.append(("pointer", counter_ptr))
                else:
                    raise ValueError(
                        f"Rank {rank} cooperative kernel expects {expected_public} "
                        f"(or {expected_public + 1} with kgrid_counter) args, got {len(rank_args)}"
                    )
            else:
                if workspace is not None:
                    counter_ptr = workspace.grid_counter_ptrs[rank]
                elif rank_args and rank_args[-1][0] == "pointer":
                    counter_ptr = int(rank_args[-1][1])
        elif isinstance(declared_abi, list) and len(rank_args) != len(declared_abi):
            raise ValueError(
                f"Rank {rank} kernel expects {len(declared_abi)} args, got {len(rank_args)}"
            )

        if epoch_arg_index is not None:
            if not (0 <= epoch_arg_index < len(rank_args)):
                raise ValueError(
                    f"epoch_arg_index={epoch_arg_index} out of range for {len(rank_args)} args"
                )
            abi_t = rank_args[epoch_arg_index][0]
            if abi_t not in ("i32", "u32"):
                raise ValueError(
                    f"epoch_arg_index={epoch_arg_index} must have ABI type 'i32' or 'u32', got {abi_t!r}"
                )

        c_vals = [_pack_kernel_arg(abi_type, val) for abi_type, val in rank_args]
        arr = (ctypes.c_void_p * len(c_vals))(*(ctypes.addressof(v) for v in c_vals))
        packed_scalars.append(c_vals)
        packed_arrays.append(arr)
        counter_ptrs.append(counter_ptr)

    return packed_scalars, packed_arrays, counter_ptrs


def _build_per_device_explicit_graphs(
    cuda: Any,
    ctxs: Sequence[ctypes.c_void_p],
    device_ids: tuple[int, ...],
    fns: Sequence[ctypes.c_void_p],
    grid_dim: tuple[int, int, int],
    block_dim: tuple[int, int, int],
    dynamic_smem: int,
    packed_arrays: Sequence[Any],
    counter_ptrs: Sequence[int | None],
    *,
    uses_grid_barrier: bool,
    needs_coresidency: bool,
    upload_streams: Sequence[ctypes.c_void_p] | None = None,
) -> tuple[
    list[ctypes.c_void_p],
    list[ctypes.c_void_p],
    list[ctypes.c_void_p],
    list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2],
    bool,
]:
    """Construct and instantiate one explicit ``(CUgraph, CUgraphNode, CUgraphExec)`` per rank."""
    use_v2 = _use_v2_kernel_node_api(cuda)
    graphs: list[ctypes.c_void_p] = []
    kernel_nodes: list[ctypes.c_void_p] = []
    graph_execs: list[ctypes.c_void_p] = []
    node_params_list: list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2] = []

    has_saved, saved_ctx = _save_current_context(cuda)
    try:
        for rank, dev in enumerate(device_ids):
            _check_cuda(cuda.cuCtxSetCurrent(ctxs[rank]), f"cuCtxSetCurrent(rank={rank}, dev={dev})")

            graph = ctypes.c_void_p()
            _check_cuda(cuda.cuGraphCreate(ctypes.byref(graph), 0), f"cuGraphCreate(rank={rank})")
            graphs.append(graph)

            deps_ptr = None
            num_deps = 0
            if uses_grid_barrier and counter_ptrs[rank] is not None:
                memset_node = ctypes.c_void_p()
                memset_params = CUDA_MEMSET_NODE_PARAMS(
                    dst=int(counter_ptrs[rank]),  # type: ignore[arg-type]
                    pitch=0,
                    value=0,
                    elementSize=4,
                    width=1,
                    height=1,
                )
                _check_cuda(
                    cuda.cuGraphAddMemsetNode(
                        ctypes.byref(memset_node),
                        graph,
                        None,
                        0,
                        ctypes.byref(memset_params),
                        ctxs[rank],
                    ),
                    f"cuGraphAddMemsetNode(kgrid_counter, rank={rank})",
                )
                dep_arr = (ctypes.c_void_p * 1)(memset_node)
                deps_ptr = dep_arr
                num_deps = 1

            kparams = _make_kernel_node_params(
                use_v2,
                fns[rank],
                grid_dim,
                block_dim,
                dynamic_smem,
                packed_arrays[rank],
            )
            knode = ctypes.c_void_p()
            if use_v2:
                res = cuda.cuGraphAddKernelNode_v2(
                    ctypes.byref(knode), graph, deps_ptr, num_deps, ctypes.byref(kparams)
                )
                _check_cuda(res, f"cuGraphAddKernelNode_v2(rank={rank})")
            else:
                res = cuda.cuGraphAddKernelNode(
                    ctypes.byref(knode), graph, deps_ptr, num_deps, ctypes.byref(kparams)
                )
                _check_cuda(res, f"cuGraphAddKernelNode(rank={rank})")

            if needs_coresidency:
                if not hasattr(cuda, "cuGraphKernelNodeSetAttribute"):
                    raise MultiGpuPlanRejected(
                        "multigpu_graphs: CUDA driver does not expose cuGraphKernelNodeSetAttribute "
                        "required for CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE on co-resident kernels"
                    )
                coop_val = CUlaunchAttributeValue()
                coop_val.cooperative = 1
                res_attr = cuda.cuGraphKernelNodeSetAttribute(
                    knode, CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE, ctypes.byref(coop_val)
                )
                if res_attr == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                    raise MultiGpuPlanRejected(
                        f"multigpu_graphs: rank {rank} (dev {dev}) rejected cooperative graph node "
                        "(CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                    )
                _check_cuda(
                    res_attr,
                    f"cuGraphKernelNodeSetAttribute(COOPERATIVE=1, rank={rank})",
                )
                if hasattr(cuda, "cuGraphKernelNodeGetAttribute"):
                    verify_val = CUlaunchAttributeValue()
                    _check_cuda(
                        cuda.cuGraphKernelNodeGetAttribute(
                            knode, CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE, ctypes.byref(verify_val)
                        ),
                        f"cuGraphKernelNodeGetAttribute(COOPERATIVE, rank={rank})",
                    )
                    if verify_val.cooperative != 1:
                        raise MultiGpuPlanRejected(
                            f"multigpu_graphs: rank {rank} failed to verify cooperative graph attribute "
                            f"(got {verify_val.cooperative})"
                        )

            graph_exec = _instantiate_graph(cuda, graph, f"rank={rank}, dev={dev}")
            graph_execs.append(graph_exec)
            if upload_streams is not None and hasattr(cuda, "cuGraphUpload"):
                _check_cuda(
                    cuda.cuGraphUpload(graph_exec, upload_streams[rank]),
                    f"cuGraphUpload(rank={rank})",
                )

            kernel_nodes.append(knode)
            node_params_list.append(kparams)
    except Exception:
        for idx, ge in enumerate(graph_execs):
            if ge and ge.value:
                cuda.cuCtxSetCurrent(ctxs[idx])
                cuda.cuGraphExecDestroy(ge)
        for idx, g in enumerate(graphs):
            if g and g.value:
                cuda.cuCtxSetCurrent(ctxs[idx])
                cuda.cuGraphDestroy(g)
        raise
    finally:
        _restore_current_context(cuda, has_saved, saved_ctx)

    return graphs, kernel_nodes, graph_execs, node_params_list, use_v2


def _destroy_graphs_and_execs(
    cuda: Any,
    ctxs: Sequence[ctypes.c_void_p],
    graph_execs: Sequence[ctypes.c_void_p],
    graphs: Sequence[ctypes.c_void_p],
) -> None:
    """Destroy per-device ``CUgraphExec`` and ``CUgraph`` handles cleanly with context restore."""
    errors: list[str] = []
    has_saved, saved_ctx = _save_current_context(cuda)
    try:
        for rank, ge in enumerate(graph_execs):
            if ge and ge.value:
                cuda.cuCtxSetCurrent(ctxs[rank])
                res = cuda.cuGraphExecDestroy(ge)
                if res != CUDA_SUCCESS:
                    errors.append(f"cuGraphExecDestroy(rank={rank}): code {res}")
        for rank, g in enumerate(graphs):
            if g and g.value:
                cuda.cuCtxSetCurrent(ctxs[rank])
                res = cuda.cuGraphDestroy(g)
                if res != CUDA_SUCCESS:
                    errors.append(f"cuGraphDestroy(rank={rank}): code {res}")
    finally:
        _restore_current_context(cuda, has_saved, saved_ctx)
    if errors:
        raise RuntimeError("multigpu_graphs: cleanup failed: " + "; ".join(errors))


def _resolve_replay_epoch(
    *,
    epoch_base: int | None,
    workspace: MultiGpuWorkspace | None,
    context: Any,
    stream_ptrs: Sequence[ctypes.c_void_p],
    has_epoch_param: bool,
    auto_reset_on_overflow: bool,
    enforce_monotonic_epoch: bool,
    last_replayed_epoch: int | None,
    max_ep_per_launch: int = 1,
) -> tuple[int | None, bool]:
    """Resolve and validate the anti-ABA ``epoch_base`` for a graph replay.

    Returns ``(resolved_epoch_base, managed_by_workspace)``.
    """
    if not has_epoch_param:
        return None, False

    if epoch_base is None:
        if workspace is None:
            raise MultiGpuPlanRejected(
                "multigpu_graphs: replay() requires either an attached MultiGpuWorkspace "
                "or an explicit epoch_base to enforce anti-ABA epoch separation"
            )
        try:
            _, resolved = workspace.prepare_epoch()
        except MultiGpuPlanRejected:
            if not auto_reset_on_overflow:
                raise
            workspace.reset_epochs(context, streams=stream_ptrs)
            _, resolved = workspace.prepare_epoch()
        return int(resolved), True

    if workspace is not None:
        raise MultiGpuPlanRejected(
            "multigpu_graphs: explicit epoch_base is forbidden when a MultiGpuWorkspace is "
            "attached (would desynchronize workspace.epoch_manager)"
        )

    max_ep = int(max_ep_per_launch)
    if max_ep < 1:
        raise MultiGpuPlanRejected(
            f"multigpu_graphs: max_ep_per_launch must be >= 1, got {max_ep}"
        )

    ev = int(epoch_base)
    if ev < 0 or ev + max_ep > U32_MAX:
        raise MultiGpuPlanRejected(
            f"multigpu_graphs: explicit epoch_base={ev} with max_ep_per_launch={max_ep} "
            f"exceeds u32 epoch range (ev + max_ep={ev + max_ep} > {U32_MAX})"
        )
    if (
        enforce_monotonic_epoch
        and last_replayed_epoch is not None
        and ev < last_replayed_epoch + max_ep
    ):
        raise MultiGpuPlanRejected(
            f"multigpu_graphs: anti-ABA violation: replay epoch_base={ev} does not maintain "
            f"separation >= {max_ep} above previous replayed epoch_base={last_replayed_epoch}; "
            "call reset_epoch_tracking() only after an all-rank signal-buffer reset"
        )
    return ev, False


# ---------------------------------------------------------------------------
# 1. Epoch-Advancing Per-Device CUgraphExec (MultiGpuGraphHandle)
# ---------------------------------------------------------------------------


class MultiGpuGraphHandle:
    """Epoch-advancing per-device ``CUgraphExec`` for certified KCert multi-GPU kernels.

    Builds one explicit ``CUgraph`` + ``CUgraphExec`` per participating GPU:
    - Prepends a ``CUDA_MEMSET_NODE_PARAMS`` node zeroing ``%kgrid_counter`` when
      ``binding['cooperative']`` is True.
    - Sets ``CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE = 1`` when
      ``requires_coresidency`` (or ``cooperative``) is True, after verifying
      per-device SM co-residency across all ranks.
    - On every ``.replay()``, advances ``SignalEpochManager`` and patches ONLY
      ``epoch_base`` in-place via ``cuGraphExecKernelNodeSetParams_v2``,
      preserving ``launch_gen_epoch_separation`` across arbitrary replays.
    """

    def __init__(
        self,
        context: Any,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        packed_scalars: list[list[Any]],
        packed_arrays: list[Any],
        stream_ptrs: list[ctypes.c_void_p],
        counter_ptrs: list[int | None],
        graphs: list[ctypes.c_void_p],
        kernel_nodes: list[ctypes.c_void_p],
        graph_execs: list[ctypes.c_void_p],
        node_params: list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2],
        *,
        use_v2: bool,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
    ) -> None:
        max_ep = int(max_ep_per_launch)
        if max_ep < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_graphs: max_ep_per_launch must be >= 1, got {max_ep}"
            )
        self._context = context
        self._loaded = loaded
        self._cuda = context.cuda
        self._binding = dict(binding)
        self._device_ids = tuple(context.device_ids)
        self._ctxs = [context.primary_contexts[d] for d in self._device_ids]
        self._packed_scalars = packed_scalars
        self._packed_arrays = packed_arrays
        self._stream_ptrs = list(stream_ptrs)
        self._counter_ptrs = list(counter_ptrs)
        self._graphs = list(graphs)
        self._kernel_nodes = list(kernel_nodes)
        self._graph_execs = list(graph_execs)
        self._node_params = list(node_params)
        self._use_v2 = bool(use_v2)
        self._workspace = workspace
        self._epoch_arg_index = epoch_arg_index
        self._max_ep_per_launch = max_ep
        self._epoch_scalars = (
            [scalars[epoch_arg_index] for scalars in packed_scalars]
            if epoch_arg_index is not None
            else None
        )
        self._uses_grid_barrier = bool(binding.get("cooperative", False))
        self._needs_coresidency = bool(
            binding.get("requires_coresidency", self._uses_grid_barrier)
        )
        self._auto_reset_on_overflow = bool(auto_reset_on_overflow)
        self._enforce_monotonic_epoch = bool(enforce_monotonic_epoch)
        self._last_replayed_epoch: int | None = None
        self._replay_count: int = 0
        self._params_dirty: bool = False
        self._closed: bool = False

    @property
    def max_ep_per_launch(self) -> int:
        return self._max_ep_per_launch

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def device_ids(self) -> tuple[int, ...]:
        return self._device_ids

    @property
    def world_size(self) -> int:
        return len(self._device_ids)

    @property
    def replay_count(self) -> int:
        return self._replay_count

    @property
    def uses_grid_barrier(self) -> bool:
        return self._uses_grid_barrier

    @property
    def cooperative_graph_node(self) -> bool:
        return self._needs_coresidency

    @property
    def last_replayed_epoch(self) -> int | None:
        return self._last_replayed_epoch

    def reset_epoch_tracking(self) -> None:
        """Clear explicit monotonic epoch watermark (call only after all-rank signal reset)."""
        self._last_replayed_epoch = None

    def update_arg(self, rank: int, arg_index: int, value: Any) -> None:
        """Update a non-epoch kernel parameter in-place on ``rank`` for subsequent replays."""
        if self._closed:
            raise RuntimeError("Cannot update_arg on a closed MultiGpuGraphHandle")
        rank_scalars = self._packed_scalars[rank]
        n_args = len(rank_scalars)
        norm_idx = arg_index + n_args if arg_index < 0 else arg_index
        if not (0 <= norm_idx < n_args):
            raise IndexError(f"arg_index={arg_index} out of range for {n_args} args")
        if self._epoch_arg_index is not None and norm_idx == self._epoch_arg_index:
            raise ValueError(
                "Do not mutate epoch_base via update_arg(); pass epoch_base to replay() "
                "or let SignalEpochManager manage it automatically"
            )
        scalar = rank_scalars[norm_idx]
        scalar.value = int(value) if not isinstance(scalar, (ctypes.c_float, ctypes.c_double)) else float(value)
        self._params_dirty = True

    def replay(
        self,
        *,
        epoch_base: int | None = None,
        streams: Sequence[Any] | None = None,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-graph-replay",
    ) -> int | None:
        """Advance anti-ABA epoch, patch ``epoch_base`` in-place, and launch all ranks."""
        if self._closed:
            raise RuntimeError("Cannot replay a closed MultiGpuGraphHandle")
        if getattr(self._loaded, "unloaded", False):
            raise RuntimeError("Cannot replay MultiGpuGraphHandle with unloaded MultiGpuLoadedKernel")
        if self._workspace is not None and getattr(self._workspace, "closed", False):
            raise RuntimeError("Cannot replay MultiGpuGraphHandle on closed MultiGpuWorkspace")

        stream_ptrs = (
            self._stream_ptrs
            if streams is None
            else self._context._resolve_streams(streams)
        )

        resolved_epoch, managed_epoch = _resolve_replay_epoch(
            epoch_base=epoch_base,
            workspace=self._workspace,
            context=self._context,
            stream_ptrs=stream_ptrs,
            has_epoch_param=(self._epoch_scalars is not None),
            auto_reset_on_overflow=self._auto_reset_on_overflow,
            enforce_monotonic_epoch=self._enforce_monotonic_epoch,
            last_replayed_epoch=self._last_replayed_epoch,
            max_ep_per_launch=self._max_ep_per_launch,
        )

        if resolved_epoch is not None and self._epoch_scalars is not None:
            for scalar in self._epoch_scalars:
                scalar.value = resolved_epoch

        cuda = self._cuda
        ctxs = self._ctxs
        execs = self._graph_execs
        knodes = self._kernel_nodes
        kparams = self._node_params
        use_v2 = self._use_v2

        def _launch_all() -> None:
            has_saved, saved_ctx = _save_current_context(cuda)
            enqueued_ranks = 0
            try:
                for rank in range(len(ctxs)):
                    try:
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent(rank={rank})",
                        )
                        if self._epoch_scalars is not None or self._params_dirty:
                            _set_kernel_node_params(
                                cuda,
                                use_v2,
                                execs[rank],
                                knodes[rank],
                                kparams[rank],
                                f"rank={rank}",
                            )
                        _check_cuda(
                            cuda.cuGraphLaunch(execs[rank], stream_ptrs[rank]),
                            f"cuGraphLaunch(rank={rank})",
                        )
                        enqueued_ranks += 1
                    except Exception:
                        if enqueued_ranks > 0:
                            _LOGGER.error(
                                "Partial MultiGpuGraphHandle replay failure on rank %d (device %d): "
                                "ranks 0..%d were already launched; advancing SignalEpochManager "
                                "to prevent stale epoch reuse.",
                                rank,
                                self._device_ids[rank],
                                enqueued_ranks - 1,
                            )
                            if self._workspace is not None:
                                self._workspace.epoch_manager._dirty = True  # type: ignore[attr-defined]
                                try:
                                    self._workspace.commit_epoch()
                                except Exception:
                                    pass
                        raise

                if synchronize:
                    for rank in range(len(ctxs)):
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent sync(rank={rank})",
                        )
                        _check_cuda(
                            cuda.cuStreamSynchronize(stream_ptrs[rank]),
                            f"cuStreamSynchronize(rank={rank})",
                        )
            finally:
                _restore_current_context(cuda, has_saved, saved_ctx)

        if synchronize:
            with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                _launch_all()
        else:
            _launch_all()

        self._params_dirty = False
        if managed_epoch and self._workspace is not None:
            self._workspace.commit_epoch()
        if resolved_epoch is not None:
            self._last_replayed_epoch = resolved_epoch
        self._replay_count += 1
        return resolved_epoch

    def close(self) -> None:
        """Destroy every per-device ``CUgraphExec`` and ``CUgraph`` (idempotent)."""
        if self._closed:
            return
        self._closed = True
        execs = self._graph_execs
        graphs = self._graphs
        self._graph_execs = [ctypes.c_void_p(0) for _ in execs]
        self._graphs = [ctypes.c_void_p(0) for _ in graphs]
        _destroy_graphs_and_execs(self._cuda, self._ctxs, execs, graphs)

    def __enter__(self) -> MultiGpuGraphHandle:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False


# ---------------------------------------------------------------------------
# 2. Multi-Slot Ring Graph Pool (MultiGpuGraphRing)
# ---------------------------------------------------------------------------


@dataclass
class _RingSlot:
    packed_scalars: list[list[Any]]
    packed_arrays: list[Any]
    counter_ptrs: list[int | None]
    graphs: list[ctypes.c_void_p]
    kernel_nodes: list[ctypes.c_void_p]
    graph_execs: list[ctypes.c_void_p]
    node_params: list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2]
    epoch_scalars: list[Any] | None
    baked_epoch: int | None
    workspace: MultiGpuWorkspace | None


class MultiGpuGraphRing:
    """Multi-slot ring pool of ``R`` pre-instantiated per-device ``CUgraphExec`` graphs.

    Supports two certified anti-ABA modes:

    1. **Pre-bound monotonic epoch stride (single shared workspace):**
       Pre-binds slot ``s in [0, R)`` with
       ``epoch_base = (gen_0 + s) * max_ep_per_launch`` at instantiation time.
       During the first ``R`` replays, ``.replay()`` fires ``cuGraphLaunch``
       with **zero** ``cuGraphExecKernelNodeSetParams`` updates while strictly
       advancing ``SignalEpochManager``. On revolution 2+ (or whenever the
       resolved ``epoch_base != slot.baked_epoch``), slot ``s`` is updated
       in-place via ``cuGraphExecKernelNodeSetParams_v2`` so arbitrary replay
       counts stay 100% ABA-free.
    2. **Disjoint per-slot buffers / workspaces (``slot_args_per_rank`` /
       ``slot_workspaces``):**
       Each ring slot can bind its own distinct input/output tensors and/or
       disjoint ``MultiGpuWorkspace`` (separate signal buffer & epoch manager)
       for round-robin microbatch pipelining across ``R`` independent slots.
    """

    def __init__(
        self,
        context: Any,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        slots: list[_RingSlot],
        stream_ptrs: list[ctypes.c_void_p],
        *,
        use_v2: bool,
        shared_workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
    ) -> None:
        if not slots:
            raise ValueError("MultiGpuGraphRing requires at least 1 slot")
        max_ep = int(max_ep_per_launch)
        if max_ep < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_graphs: max_ep_per_launch must be >= 1, got {max_ep}"
            )
        self._context = context
        self._loaded = loaded
        self._cuda = context.cuda
        self._binding = dict(binding)
        self._device_ids = tuple(context.device_ids)
        self._ctxs = [context.primary_contexts[d] for d in self._device_ids]
        self._slots = slots
        self._stream_ptrs = list(stream_ptrs)
        self._use_v2 = bool(use_v2)
        self._shared_workspace = shared_workspace
        self._epoch_arg_index = epoch_arg_index
        self._max_ep_per_launch = max_ep
        self._auto_reset_on_overflow = bool(auto_reset_on_overflow)
        self._enforce_monotonic_epoch = bool(enforce_monotonic_epoch)
        self._last_replayed_epoch: int | None = None
        self._cursor: int = 0
        self._replay_count: int = 0
        self._param_update_count: int = 0
        self._zero_update_replay_count: int = 0
        self._closed: bool = False

    @property
    def max_ep_per_launch(self) -> int:
        return self._max_ep_per_launch

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def num_slots(self) -> int:
        return len(self._slots)

    @property
    def cursor(self) -> int:
        return self._cursor

    @property
    def replay_count(self) -> int:
        return self._replay_count

    @property
    def param_update_count(self) -> int:
        return self._param_update_count

    @property
    def zero_update_replay_count(self) -> int:
        return self._zero_update_replay_count

    def reset_epoch_tracking(self) -> None:
        """Clear explicit monotonic epoch watermark (call only after all-rank signal reset)."""
        self._last_replayed_epoch = None

    def replay(
        self,
        *,
        slot_index: int | None = None,
        epoch_base: int | None = None,
        streams: Sequence[Any] | None = None,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-graph-ring-replay",
    ) -> tuple[int, int | None]:
        """Launch the next (or specified) ring slot and return ``(slot_idx, epoch_base)``."""
        if self._closed:
            raise RuntimeError("Cannot replay a closed MultiGpuGraphRing")
        if getattr(self._loaded, "unloaded", False):
            raise RuntimeError("Cannot replay MultiGpuGraphRing with unloaded MultiGpuLoadedKernel")

        idx = self._cursor if slot_index is None else int(slot_index)
        if not (0 <= idx < len(self._slots)):
            raise ValueError(f"slot_index={idx} out of range for num_slots={len(self._slots)}")
        slot = self._slots[idx]
        ws = slot.workspace if slot.workspace is not None else self._shared_workspace
        if ws is not None and getattr(ws, "closed", False):
            raise RuntimeError("Cannot replay MultiGpuGraphRing on closed MultiGpuWorkspace")

        stream_ptrs = (
            self._stream_ptrs
            if streams is None
            else self._context._resolve_streams(streams)
        )

        resolved_epoch, managed_epoch = _resolve_replay_epoch(
            epoch_base=epoch_base,
            workspace=ws,
            context=self._context,
            stream_ptrs=stream_ptrs,
            has_epoch_param=(slot.epoch_scalars is not None),
            auto_reset_on_overflow=self._auto_reset_on_overflow,
            enforce_monotonic_epoch=self._enforce_monotonic_epoch,
            last_replayed_epoch=self._last_replayed_epoch,
            max_ep_per_launch=self._max_ep_per_launch,
        )

        needs_param_patch = (
            resolved_epoch is not None
            and slot.epoch_scalars is not None
            and slot.baked_epoch != resolved_epoch
        )
        if needs_param_patch and slot.epoch_scalars is not None:
            for scalar in slot.epoch_scalars:
                scalar.value = int(resolved_epoch)  # type: ignore[arg-type]

        cuda = self._cuda
        ctxs = self._ctxs
        use_v2 = self._use_v2

        def _launch_slot() -> None:
            has_saved, saved_ctx = _save_current_context(cuda)
            enqueued_ranks = 0
            try:
                for rank in range(len(ctxs)):
                    try:
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent(slot={idx}, rank={rank})",
                        )
                        if needs_param_patch:
                            _set_kernel_node_params(
                                cuda,
                                use_v2,
                                slot.graph_execs[rank],
                                slot.kernel_nodes[rank],
                                slot.node_params[rank],
                                f"slot={idx}, rank={rank}",
                            )
                        _check_cuda(
                            cuda.cuGraphLaunch(slot.graph_execs[rank], stream_ptrs[rank]),
                            f"cuGraphLaunch(slot={idx}, rank={rank})",
                        )
                        enqueued_ranks += 1
                    except Exception:
                        if enqueued_ranks > 0 and ws is not None:
                            ws.epoch_manager._dirty = True  # type: ignore[attr-defined]
                            try:
                                ws.commit_epoch()
                            except Exception:
                                pass
                        raise

                if synchronize:
                    for rank in range(len(ctxs)):
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent sync(slot={idx}, rank={rank})",
                        )
                        _check_cuda(
                            cuda.cuStreamSynchronize(stream_ptrs[rank]),
                            f"cuStreamSynchronize(slot={idx}, rank={rank})",
                        )
            finally:
                _restore_current_context(cuda, has_saved, saved_ctx)

        if synchronize:
            with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                _launch_slot()
        else:
            _launch_slot()

        if needs_param_patch:
            slot.baked_epoch = resolved_epoch
            self._param_update_count += 1
        else:
            self._zero_update_replay_count += 1

        if managed_epoch and ws is not None:
            ws.commit_epoch()
        if resolved_epoch is not None and ws is None:
            self._last_replayed_epoch = resolved_epoch

        if slot_index is None:
            self._cursor = (self._cursor + 1) % len(self._slots)
        self._replay_count += 1
        return idx, resolved_epoch

    def close(self) -> None:
        """Destroy every slot's ``CUgraphExec`` and ``CUgraph`` handles (idempotent)."""
        if self._closed:
            return
        self._closed = True
        errors: list[str] = []
        for slot in self._slots:
            execs = slot.graph_execs
            graphs = slot.graphs
            slot.graph_execs = [ctypes.c_void_p(0) for _ in execs]
            slot.graphs = [ctypes.c_void_p(0) for _ in graphs]
            try:
                _destroy_graphs_and_execs(self._cuda, self._ctxs, execs, graphs)
            except Exception as exc:
                errors.append(str(exc))
        if errors:
            raise RuntimeError("multigpu_graphs: ring cleanup failed: " + "; ".join(errors))

    def __enter__(self) -> MultiGpuGraphRing:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False


# ---------------------------------------------------------------------------
# 3. Composite PyTorch + KCert Stream-Captured CUDA Graph (MultiGpuCapturedGraph)
# ---------------------------------------------------------------------------


class MultiGpuCapturedGraph:
    """Stream-captured composite PyTorch + KCert CUDA Graph with anti-ABA epoch update.

    Captures arbitrary per-device PyTorch ops together with KCert's certified
    cooperative/non-cooperative kernel launch via ``cuStreamBeginCapture_v2`` /
    ``cuStreamEndCapture``, automatically locates the captured KCert kernel node
    (verifying ``CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE == 1`` when required), and
    patches ONLY ``epoch_base`` via ``cuGraphExecKernelNodeSetParams_v2`` on
    every ``.replay()``.
    """

    def __init__(
        self,
        context: MultiGpuTorchContext,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        packed_scalars: list[list[Any]],
        packed_arrays: list[Any],
        stream_ptrs: list[ctypes.c_void_p],
        graphs: list[ctypes.c_void_p],
        kcert_nodes: list[ctypes.c_void_p],
        graph_execs: list[ctypes.c_void_p],
        node_params: list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2],
        captured_node_counts: list[int],
        *,
        use_v2: bool,
        streams: Sequence[Any] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
    ) -> None:
        max_ep = int(max_ep_per_launch)
        if max_ep < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_graphs: max_ep_per_launch must be >= 1, got {max_ep}"
            )
        self._context = context
        self._loaded = loaded
        self._cuda = context.cuda
        self._binding = dict(binding)
        self._device_ids = tuple(context.device_ids)
        self._ctxs = [context.primary_contexts[d] for d in self._device_ids]
        self._packed_scalars = packed_scalars
        self._packed_arrays = packed_arrays
        self._streams = list(streams) if streams is not None else []
        self._stream_ptrs = list(stream_ptrs)
        self._graphs = list(graphs)
        self._kcert_nodes = list(kcert_nodes)
        self._graph_execs = list(graph_execs)
        self._node_params = list(node_params)
        self._captured_node_counts = list(captured_node_counts)
        self._use_v2 = bool(use_v2)
        self._workspace = workspace
        self._epoch_arg_index = epoch_arg_index
        self._max_ep_per_launch = max_ep
        self._epoch_scalars = (
            [scalars[epoch_arg_index] for scalars in packed_scalars]
            if epoch_arg_index is not None
            else None
        )
        self._auto_reset_on_overflow = bool(auto_reset_on_overflow)
        self._enforce_monotonic_epoch = bool(enforce_monotonic_epoch)
        self._last_replayed_epoch: int | None = None
        self._replay_count: int = 0
        self._params_dirty: bool = False
        self._closed: bool = False

    @property
    def max_ep_per_launch(self) -> int:
        return self._max_ep_per_launch

    @property
    def streams(self) -> tuple[Any, ...]:
        """Read-only tuple of owned/bound CUDA stream objects."""
        return tuple(self._streams)

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def captured_node_counts(self) -> tuple[int, ...]:
        return tuple(self._captured_node_counts)

    @property
    def replay_count(self) -> int:
        return self._replay_count

    def reset_epoch_tracking(self) -> None:
        """Clear explicit monotonic epoch watermark (call only after all-rank signal reset)."""
        self._last_replayed_epoch = None

    def synchronize(
        self,
        *,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-captured-graph-sync",
    ) -> None:
        """Synchronize all streams owned/bound by this captured graph."""
        if self._closed:
            raise RuntimeError("Cannot synchronize a closed MultiGpuCapturedGraph")
        cuda = self._cuda
        ctxs = self._ctxs
        stream_ptrs = self._stream_ptrs

        def _sync_all() -> None:
            has_saved, saved_ctx = _save_current_context(cuda)
            try:
                for rank in range(len(ctxs)):
                    _check_cuda(
                        cuda.cuCtxSetCurrent(ctxs[rank]),
                        f"cuCtxSetCurrent sync(rank={rank})",
                    )
                    _check_cuda(
                        cuda.cuStreamSynchronize(stream_ptrs[rank]),
                        f"cuStreamSynchronize(captured rank={rank})",
                    )
            finally:
                _restore_current_context(cuda, has_saved, saved_ctx)

        with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
            _sync_all()

    def replay(
        self,
        *,
        epoch_base: int | None = None,
        streams: Sequence[Any] | None = None,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-captured-graph-replay",
    ) -> int | None:
        """Advance anti-ABA epoch, update the captured KCert node, and launch the full graph."""
        if self._closed:
            raise RuntimeError("Cannot replay a closed MultiGpuCapturedGraph")
        if getattr(self._loaded, "unloaded", False):
            raise RuntimeError("Cannot replay MultiGpuCapturedGraph with unloaded MultiGpuLoadedKernel")
        if self._workspace is not None and getattr(self._workspace, "closed", False):
            raise RuntimeError("Cannot replay MultiGpuCapturedGraph on closed MultiGpuWorkspace")

        stream_ptrs = (
            self._stream_ptrs
            if streams is None
            else self._context._resolve_streams(streams)
        )

        resolved_epoch, managed_epoch = _resolve_replay_epoch(
            epoch_base=epoch_base,
            workspace=self._workspace,
            context=self._context,
            stream_ptrs=stream_ptrs,
            has_epoch_param=(self._epoch_scalars is not None),
            auto_reset_on_overflow=self._auto_reset_on_overflow,
            enforce_monotonic_epoch=self._enforce_monotonic_epoch,
            last_replayed_epoch=self._last_replayed_epoch,
            max_ep_per_launch=self._max_ep_per_launch,
        )

        if resolved_epoch is not None and self._epoch_scalars is not None:
            for scalar in self._epoch_scalars:
                scalar.value = resolved_epoch

        cuda = self._cuda
        ctxs = self._ctxs
        execs = self._graph_execs
        knodes = self._kcert_nodes
        kparams = self._node_params
        use_v2 = self._use_v2

        def _launch_all() -> None:
            has_saved, saved_ctx = _save_current_context(cuda)
            enqueued_ranks = 0
            try:
                for rank in range(len(ctxs)):
                    try:
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent(rank={rank})",
                        )
                        if self._epoch_scalars is not None:
                            _set_kernel_node_params(
                                cuda,
                                use_v2,
                                execs[rank],
                                knodes[rank],
                                kparams[rank],
                                f"captured rank={rank}",
                            )
                        _check_cuda(
                            cuda.cuGraphLaunch(execs[rank], stream_ptrs[rank]),
                            f"cuGraphLaunch(captured rank={rank})",
                        )
                        enqueued_ranks += 1
                    except Exception:
                        if enqueued_ranks > 0 and self._workspace is not None:
                            self._workspace.epoch_manager._dirty = True  # type: ignore[attr-defined]
                            try:
                                self._workspace.commit_epoch()
                            except Exception:
                                pass
                        raise

                if synchronize:
                    for rank in range(len(ctxs)):
                        _check_cuda(
                            cuda.cuCtxSetCurrent(ctxs[rank]),
                            f"cuCtxSetCurrent sync(rank={rank})",
                        )
                        _check_cuda(
                            cuda.cuStreamSynchronize(stream_ptrs[rank]),
                            f"cuStreamSynchronize(captured rank={rank})",
                        )
            finally:
                _restore_current_context(cuda, has_saved, saved_ctx)

        if synchronize:
            with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                _launch_all()
        else:
            _launch_all()

        self._params_dirty = False
        if managed_epoch and self._workspace is not None:
            self._workspace.commit_epoch()
        if resolved_epoch is not None:
            self._last_replayed_epoch = resolved_epoch
        self._replay_count += 1
        return resolved_epoch

    def close(self) -> None:
        """Destroy every captured per-device ``CUgraphExec`` and ``CUgraph`` (idempotent)."""
        if self._closed:
            return
        self._closed = True
        execs = self._graph_execs
        graphs = self._graphs
        self._graph_execs = [ctypes.c_void_p(0) for _ in execs]
        self._graphs = [ctypes.c_void_p(0) for _ in graphs]
        _destroy_graphs_and_execs(self._cuda, self._ctxs, execs, graphs)

    def __enter__(self) -> MultiGpuCapturedGraph:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False


# ---------------------------------------------------------------------------
# 4. MultiGpuGraphExecutor Coordinator
# ---------------------------------------------------------------------------


class MultiGpuGraphExecutor:
    """Coordinator for building, capturing, and managing certified multi-GPU CUDA Graphs."""

    def __init__(self, context: Any) -> None:
        self.context = context
        self.cuda = context.cuda
        _bind_graph_driver(self.cuda)
        self._handles: list[Any] = []
        self._closed = False

    @property
    def closed(self) -> bool:
        return self._closed

    def _validate_common(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        workspace: MultiGpuWorkspace | None,
    ) -> tuple[tuple[int, int, int], tuple[int, int, int], int, bool, bool]:
        if self._closed:
            raise RuntimeError("MultiGpuGraphExecutor has been closed")
        if getattr(loaded, "unloaded", False):
            raise RuntimeError("Cannot create CUDA Graph from unloaded MultiGpuLoadedKernel")
        if workspace is not None and getattr(workspace, "closed", False):
            raise RuntimeError("Cannot create CUDA Graph on closed MultiGpuWorkspace")
        if tuple(loaded.device_ids) != tuple(self.context.device_ids):
            raise ValueError(
                f"Loaded kernel devices {loaded.device_ids} differ from context devices "
                f"{self.context.device_ids}"
            )
        grid_dim = tuple(int(v) for v in binding["grid_dim"])
        block_dim = tuple(int(v) for v in binding["block_dim"])
        if len(grid_dim) != 3 or len(block_dim) != 3:
            raise ValueError("binding grid_dim and block_dim must each have 3 elements")
        dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))
        uses_grid_barrier = bool(binding.get("cooperative", False))
        needs_coresidency = bool(binding.get("requires_coresidency", uses_grid_barrier))

        if dynamic_smem > 0 and hasattr(loaded, "ensure_dynamic_smem"):
            loaded.ensure_dynamic_smem(dynamic_smem)

        if needs_coresidency:
            cap_key = (
                getattr(loaded, "cubin_sha256", ""),
                getattr(loaded, "entry_point", ""),
                grid_dim,
                block_dim,
                dynamic_smem,
            )
            checked = getattr(self.context, "_coop_capacity_checked", None)
            if checked is None or cap_key not in checked:
                has_saved, saved_ctx = _save_current_context(self.cuda)
                try:
                    for dev in self.context.device_ids:
                        check_per_device_cooperative_capacity(
                            self.cuda,
                            dev,
                            loaded.function_for(dev),
                            binding,
                            context=self.context.primary_contexts[dev],
                        )
                finally:
                    _restore_current_context(self.cuda, has_saved, saved_ctx)
                if checked is not None:
                    checked.add(cap_key)

        return grid_dim, block_dim, dynamic_smem, uses_grid_barrier, needs_coresidency

    def build_graph(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        kernel_args_per_rank: Sequence[Sequence[tuple[str, Any]]],
        *,
        streams: Sequence[Any] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
        upload: bool = False,
    ) -> MultiGpuGraphHandle:
        """Build an epoch-advancing explicit per-device ``MultiGpuGraphHandle``."""
        grid_dim, block_dim, dynamic_smem, uses_grid_barrier, needs_coresidency = (
            self._validate_common(loaded, binding, workspace)
        )
        if workspace is not None and epoch_arg_index is None:
            raise MultiGpuPlanRejected(
                "multigpu_graphs: epoch_arg_index must be specified when workspace is attached "
                "so replay() enforces anti-ABA epoch advancement"
            )

        stream_ptrs = self.context._resolve_streams(streams)
        packed_scalars, packed_arrays, counter_ptrs = _pack_rank_arguments(
            self.context,
            binding,
            kernel_args_per_rank,
            workspace=workspace,
            uses_grid_barrier=uses_grid_barrier,
            epoch_arg_index=epoch_arg_index,
        )

        device_ids = tuple(self.context.device_ids)
        ctxs = [self.context.primary_contexts[d] for d in device_ids]
        fns = [loaded.function_for(d) for d in device_ids]

        graphs, knodes, execs, node_params, use_v2 = _build_per_device_explicit_graphs(
            self.cuda,
            ctxs,
            device_ids,
            fns,
            grid_dim,
            block_dim,
            dynamic_smem,
            packed_arrays,
            counter_ptrs,
            uses_grid_barrier=uses_grid_barrier,
            needs_coresidency=needs_coresidency,
            upload_streams=(stream_ptrs if upload else None),
        )

        handle = MultiGpuGraphHandle(
            context=self.context,
            loaded=loaded,
            binding=binding,
            packed_scalars=packed_scalars,
            packed_arrays=packed_arrays,
            stream_ptrs=stream_ptrs,
            counter_ptrs=counter_ptrs,
            graphs=graphs,
            kernel_nodes=knodes,
            graph_execs=execs,
            node_params=node_params,
            use_v2=use_v2,
            workspace=workspace,
            epoch_arg_index=epoch_arg_index,
            max_ep_per_launch=max_ep_per_launch,
            auto_reset_on_overflow=auto_reset_on_overflow,
            enforce_monotonic_epoch=enforce_monotonic_epoch,
        )
        self._handles.append(handle)
        return handle

    def from_prepared(
        self,
        prepared: PreparedMultiGpuLaunch,
        *,
        streams: Sequence[Any] | None = None,
        max_ep_per_launch: int = 1,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
        upload: bool = False,
    ) -> MultiGpuGraphHandle:
        """Promote a ``PreparedMultiGpuLaunch`` into an epoch-advancing ``MultiGpuGraphHandle``."""
        if prepared._context is not self.context:
            raise ValueError("PreparedMultiGpuLaunch belongs to a different MultiGpuTorchContext")
        loaded = prepared._loaded
        workspace = prepared._workspace
        binding = {
            "grid_dim": list(prepared._grid_dim),
            "block_dim": list(prepared._block_dim),
            "dynamic_smem_bytes": prepared._dynamic_smem,
            "cooperative": prepared._uses_grid_barrier,
            "requires_coresidency": prepared._needs_coresidency,
        }
        grid_dim, block_dim, dynamic_smem, uses_grid_barrier, needs_coresidency = (
            self._validate_common(loaded, binding, workspace)
        )
        if workspace is not None and prepared._epoch_arg_index is None:
            raise MultiGpuPlanRejected(
                "multigpu_graphs: PreparedMultiGpuLaunch must set epoch_arg_index when "
                "workspace is attached to enforce anti-ABA graph replay"
            )

        stream_ptrs = (
            list(prepared._stream_ptrs)
            if streams is None
            else self.context._resolve_streams(streams)
        )
        # Clone packed scalars so graph parameter updates never alias the eager handle.
        packed_scalars: list[list[Any]] = []
        packed_arrays: list[Any] = []
        for rank_scalars in prepared._packed_scalars:
            cloned = [type(v)(v.value) for v in rank_scalars]
            arr = (ctypes.c_void_p * len(cloned))(*(ctypes.addressof(v) for v in cloned))
            packed_scalars.append(cloned)
            packed_arrays.append(arr)

        device_ids = tuple(self.context.device_ids)
        ctxs = [self.context.primary_contexts[d] for d in device_ids]
        fns = [loaded.function_for(d) for d in device_ids]

        graphs, knodes, execs, node_params, use_v2 = _build_per_device_explicit_graphs(
            self.cuda,
            ctxs,
            device_ids,
            fns,
            grid_dim,
            block_dim,
            dynamic_smem,
            packed_arrays,
            prepared._counter_ptrs,
            uses_grid_barrier=uses_grid_barrier,
            needs_coresidency=needs_coresidency,
            upload_streams=(stream_ptrs if upload else None),
        )

        handle = MultiGpuGraphHandle(
            context=self.context,
            loaded=loaded,
            binding=binding,
            packed_scalars=packed_scalars,
            packed_arrays=packed_arrays,
            stream_ptrs=stream_ptrs,
            counter_ptrs=list(prepared._counter_ptrs),
            graphs=graphs,
            kernel_nodes=knodes,
            graph_execs=execs,
            node_params=node_params,
            use_v2=use_v2,
            workspace=workspace,
            epoch_arg_index=prepared._epoch_arg_index,
            max_ep_per_launch=max_ep_per_launch,
            auto_reset_on_overflow=auto_reset_on_overflow,
            enforce_monotonic_epoch=enforce_monotonic_epoch,
        )
        self._handles.append(handle)
        return handle

    def build_ring(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        kernel_args_per_rank: Sequence[Sequence[tuple[str, Any]]] | None = None,
        *,
        num_slots: int = 4,
        slot_args_per_rank: Sequence[Sequence[Sequence[tuple[str, Any]]]] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        slot_workspaces: Sequence[MultiGpuWorkspace] | None = None,
        streams: Sequence[Any] | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        prebind_epochs: bool = True,
        auto_reset_on_overflow: bool = False,
        upload: bool = False,
    ) -> MultiGpuGraphRing:
        """Pre-instantiate a multi-slot ``MultiGpuGraphRing`` of ``R`` per-device graphs."""
        if slot_args_per_rank is not None:
            num_slots = len(slot_args_per_rank)
        if num_slots < 1:
            raise ValueError(f"num_slots must be >= 1, got {num_slots}")
        if slot_args_per_rank is None and kernel_args_per_rank is None:
            raise ValueError("Provide either kernel_args_per_rank or slot_args_per_rank")
        if slot_workspaces is not None and len(slot_workspaces) != num_slots:
            raise ValueError(
                f"slot_workspaces length {len(slot_workspaces)} must match num_slots={num_slots}"
            )

        first_ws = slot_workspaces[0] if slot_workspaces is not None else workspace
        grid_dim, block_dim, dynamic_smem, uses_grid_barrier, needs_coresidency = (
            self._validate_common(loaded, binding, first_ws)
        )
        if (workspace is not None or slot_workspaces is not None) and epoch_arg_index is None:
            raise MultiGpuPlanRejected(
                "multigpu_graphs: epoch_arg_index must be specified when workspace is attached"
            )

        stream_ptrs = self.context._resolve_streams(streams)
        device_ids = tuple(self.context.device_ids)
        ctxs = [self.context.primary_contexts[d] for d in device_ids]
        fns = [loaded.function_for(d) for d in device_ids]

        slots: list[_RingSlot] = []
        use_v2 = _use_v2_kernel_node_api(self.cuda)
        try:
            for s in range(num_slots):
                s_ws = slot_workspaces[s] if slot_workspaces is not None else workspace
                if s_ws is not None and getattr(s_ws, "closed", False):
                    raise RuntimeError(f"Cannot build ring slot {s} on closed MultiGpuWorkspace")
                raw_args = (
                    slot_args_per_rank[s]
                    if slot_args_per_rank is not None
                    else kernel_args_per_rank
                )
                assert raw_args is not None

                packed_scalars, packed_arrays, counter_ptrs = _pack_rank_arguments(
                    self.context,
                    binding,
                    raw_args,
                    workspace=s_ws,
                    uses_grid_barrier=uses_grid_barrier,
                    epoch_arg_index=epoch_arg_index,
                )

                baked_epoch: int | None = None
                epoch_scalars = (
                    [scalars[epoch_arg_index] for scalars in packed_scalars]
                    if epoch_arg_index is not None
                    else None
                )
                if epoch_scalars is not None:
                    if prebind_epochs and s_ws is not None:
                        if slot_workspaces is not None:
                            # Disjoint workspace per slot: pre-bind slot's current epoch base.
                            candidate = s_ws.epoch_manager.current_base
                        else:
                            # Shared workspace: pre-bind monotonic stride (gen_0 + s) * E.
                            em = s_ws.epoch_manager
                            candidate_gen = em.launch_gen + s
                            upper = (candidate_gen + 1) * em.max_ep_per_launch
                            if upper <= U32_MAX:
                                candidate = candidate_gen * em.max_ep_per_launch
                            else:
                                candidate = None
                        if candidate is not None:
                            for sc in epoch_scalars:
                                sc.value = int(candidate)
                            baked_epoch = int(candidate)
                    else:
                        baked_epoch = int(epoch_scalars[0].value)

                graphs, knodes, execs, node_params, use_v2 = _build_per_device_explicit_graphs(
                    self.cuda,
                    ctxs,
                    device_ids,
                    fns,
                    grid_dim,
                    block_dim,
                    dynamic_smem,
                    packed_arrays,
                    counter_ptrs,
                    uses_grid_barrier=uses_grid_barrier,
                    needs_coresidency=needs_coresidency,
                    upload_streams=(stream_ptrs if upload else None),
                )
                slots.append(
                    _RingSlot(
                        packed_scalars=packed_scalars,
                        packed_arrays=packed_arrays,
                        counter_ptrs=counter_ptrs,
                        graphs=graphs,
                        kernel_nodes=knodes,
                        graph_execs=execs,
                        node_params=node_params,
                        epoch_scalars=epoch_scalars,
                        baked_epoch=baked_epoch,
                        workspace=(s_ws if slot_workspaces is not None else None),
                    )
                )
        except Exception:
            for slot in slots:
                try:
                    _destroy_graphs_and_execs(self.cuda, ctxs, slot.graph_execs, slot.graphs)
                except Exception:
                    pass
            raise

        ring = MultiGpuGraphRing(
            context=self.context,
            loaded=loaded,
            binding=binding,
            slots=slots,
            stream_ptrs=stream_ptrs,
            use_v2=use_v2,
            shared_workspace=(None if slot_workspaces is not None else workspace),
            epoch_arg_index=epoch_arg_index,
            max_ep_per_launch=max_ep_per_launch,
            auto_reset_on_overflow=auto_reset_on_overflow,
        )
        self._handles.append(ring)
        return ring

    def capture_graph(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        kernel_args_per_rank: Sequence[Sequence[tuple[str, Any]]],
        *,
        pre_op: Callable[[int, int, Any], None] | None = None,
        post_op: Callable[[int, int, Any], None] | None = None,
        streams: Sequence[Any] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
        max_ep_per_launch: int = 1,
        capture_mode: int = CU_STREAM_CAPTURE_MODE_RELAXED,
        auto_reset_on_overflow: bool = False,
        enforce_monotonic_epoch: bool = True,
    ) -> MultiGpuCapturedGraph:
        """Stream-capture PyTorch ``pre_op`` + KCert kernel + ``post_op`` into one graph per GPU.

        ``pre_op(rank, device_id, torch_stream)`` and
        ``post_op(rank, device_id, torch_stream)`` execute inside
        ``torch.cuda.stream(torch_stream)`` while the stream is capturing.
        """
        th = _require_torch()
        grid_dim, block_dim, dynamic_smem, uses_grid_barrier, needs_coresidency = (
            self._validate_common(loaded, binding, workspace)
        )
        if workspace is not None and epoch_arg_index is None:
            raise MultiGpuPlanRejected(
                "multigpu_graphs: epoch_arg_index must be specified when workspace is attached"
            )

        device_ids = tuple(self.context.device_ids)
        ctxs = [self.context.primary_contexts[d] for d in device_ids]
        fns = [loaded.function_for(d) for d in device_ids]

        # Stream capture requires non-default streams.
        if streams is None:
            torch_streams = [th.cuda.Stream(device=dev) for dev in device_ids]
        else:
            if len(streams) != len(device_ids):
                raise ValueError(
                    f"Expected {len(device_ids)} streams for devices {device_ids}, got {len(streams)}"
                )
            torch_streams = list(streams)

        stream_ptrs = [_resolve_stream_ptr(s) for s in torch_streams]
        for rank, sp in enumerate(stream_ptrs):
            if not sp.value:
                raise MultiGpuPlanRejected(
                    f"multigpu_graphs: rank {rank} stream capture requires a non-default CUDA stream"
                )

        packed_scalars, packed_arrays, counter_ptrs = _pack_rank_arguments(
            self.context,
            binding,
            kernel_args_per_rank,
            workspace=workspace,
            uses_grid_barrier=uses_grid_barrier,
            epoch_arg_index=epoch_arg_index,
        )

        cuda = self.cuda
        use_v2 = _use_v2_kernel_node_api(cuda)
        graphs: list[ctypes.c_void_p] = []
        kcert_nodes: list[ctypes.c_void_p] = []
        graph_execs: list[ctypes.c_void_p] = []
        node_params_list: list[CUDA_KERNEL_NODE_PARAMS_v1 | CUDA_KERNEL_NODE_PARAMS_v2] = []
        node_counts: list[int] = []

        orig_dev = th.cuda.current_device()
        has_saved, saved_ctx = _save_current_context(cuda)
        try:
            for rank, dev in enumerate(device_ids):
                th.cuda.set_device(dev)
                _check_cuda(cuda.cuCtxSetCurrent(ctxs[rank]), f"cuCtxSetCurrent(rank={rank})")
                s_obj = torch_streams[rank]
                s_ptr = stream_ptrs[rank]

                capturing = False
                cg = ctypes.c_void_p()
                try:
                    _check_cuda(
                        cuda.cuStreamBeginCapture_v2(s_ptr, int(capture_mode)),
                        f"cuStreamBeginCapture_v2(rank={rank})",
                    )
                    capturing = True

                    if pre_op is not None:
                        with th.cuda.stream(s_obj):
                            pre_op(rank, dev, s_obj)

                    if uses_grid_barrier and counter_ptrs[rank] is not None:
                        _check_cuda(
                            cuda.cuMemsetD32Async(int(counter_ptrs[rank]), 0, 1, s_ptr),  # type: ignore[arg-type]
                            f"cuMemsetD32Async(capture kgrid_counter, rank={rank})",
                        )

                    if needs_coresidency:
                        res = cuda.cuLaunchCooperativeKernel(
                            fns[rank],
                            grid_dim[0],
                            grid_dim[1],
                            grid_dim[2],
                            block_dim[0],
                            block_dim[1],
                            block_dim[2],
                            dynamic_smem,
                            s_ptr,
                            packed_arrays[rank],
                        )
                        if res == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                            raise MultiGpuPlanRejected(
                                f"multigpu_graphs: rank {rank} refused cooperative capture "
                                "(CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                            )
                        _check_cuda(res, f"cuLaunchCooperativeKernel(capture rank={rank})")
                    else:
                        _check_cuda(
                            cuda.cuLaunchKernel(
                                fns[rank],
                                grid_dim[0],
                                grid_dim[1],
                                grid_dim[2],
                                block_dim[0],
                                block_dim[1],
                                block_dim[2],
                                dynamic_smem,
                                s_ptr,
                                packed_arrays[rank],
                                None,
                            ),
                            f"cuLaunchKernel(capture rank={rank})",
                        )

                    if post_op is not None:
                        with th.cuda.stream(s_obj):
                            post_op(rank, dev, s_obj)

                    _check_cuda(
                        cuda.cuStreamEndCapture(s_ptr, ctypes.byref(cg)),
                        f"cuStreamEndCapture(rank={rank})",
                    )
                    capturing = False
                except Exception:
                    if capturing:
                        aborted = ctypes.c_void_p()
                        cuda.cuStreamEndCapture(s_ptr, ctypes.byref(aborted))
                        if aborted.value:
                            cuda.cuGraphDestroy(aborted)
                    raise

                graphs.append(cg)

                # Locate the captured KCert kernel node inside the graph.
                num_nodes = ctypes.c_size_t(0)
                _check_cuda(
                    cuda.cuGraphGetNodes(cg, None, ctypes.byref(num_nodes)),
                    f"cuGraphGetNodes count(rank={rank})",
                )
                node_counts.append(int(num_nodes.value))
                nodes = (ctypes.c_void_p * num_nodes.value)()
                _check_cuda(
                    cuda.cuGraphGetNodes(cg, nodes, ctypes.byref(num_nodes)),
                    f"cuGraphGetNodes list(rank={rank})",
                )

                found_node = None
                target_fn_val = int(fns[rank].value)
                for idx_n in range(int(num_nodes.value)):
                    nt = ctypes.c_int()
                    _check_cuda(
                        cuda.cuGraphNodeGetType(nodes[idx_n], ctypes.byref(nt)),
                        f"cuGraphNodeGetType(rank={rank})",
                    )
                    if nt.value != CU_GRAPH_NODE_TYPE_KERNEL:
                        continue
                    if use_v2:
                        np = CUDA_KERNEL_NODE_PARAMS_v2()
                        _check_cuda(
                            cuda.cuGraphKernelNodeGetParams_v2(nodes[idx_n], ctypes.byref(np)),
                            f"cuGraphKernelNodeGetParams_v2(rank={rank})",
                        )
                    else:
                        np = CUDA_KERNEL_NODE_PARAMS_v1()
                        _check_cuda(
                            cuda.cuGraphKernelNodeGetParams(nodes[idx_n], ctypes.byref(np)),
                            f"cuGraphKernelNodeGetParams(rank={rank})",
                        )
                    if np.func == target_fn_val:
                        found_node = ctypes.c_void_p(nodes[idx_n])
                        break

                if found_node is None:
                    raise RuntimeError(
                        f"multigpu_graphs: failed to locate captured KCert kernel node on rank {rank}"
                    )

                if needs_coresidency and hasattr(cuda, "cuGraphKernelNodeGetAttribute"):
                    verify_val = CUlaunchAttributeValue()
                    _check_cuda(
                        cuda.cuGraphKernelNodeGetAttribute(
                            found_node, CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE, ctypes.byref(verify_val)
                        ),
                        f"cuGraphKernelNodeGetAttribute(captured rank={rank})",
                    )
                    if verify_val.cooperative != 1:
                        raise MultiGpuPlanRejected(
                            f"multigpu_graphs: captured KCert node on rank {rank} did not retain "
                            f"CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE=1 (got {verify_val.cooperative})"
                        )

                kparams = _make_kernel_node_params(
                    use_v2,
                    fns[rank],
                    grid_dim,
                    block_dim,
                    dynamic_smem,
                    packed_arrays[rank],
                )
                ge = _instantiate_graph(cuda, cg, f"captured rank={rank}")
                kcert_nodes.append(found_node)
                graph_execs.append(ge)
                node_params_list.append(kparams)
        except Exception:
            for idx, ge in enumerate(graph_execs):
                if ge and ge.value:
                    cuda.cuCtxSetCurrent(ctxs[idx])
                    cuda.cuGraphExecDestroy(ge)
            for idx, g in enumerate(graphs):
                if g and g.value:
                    cuda.cuCtxSetCurrent(ctxs[idx])
                    cuda.cuGraphDestroy(g)
            raise
        finally:
            th.cuda.set_device(orig_dev)
            _restore_current_context(cuda, has_saved, saved_ctx)

        captured = MultiGpuCapturedGraph(
            context=self.context,
            loaded=loaded,
            binding=binding,
            packed_scalars=packed_scalars,
            packed_arrays=packed_arrays,
            stream_ptrs=stream_ptrs,
            graphs=graphs,
            kcert_nodes=kcert_nodes,
            graph_execs=graph_execs,
            node_params=node_params_list,
            captured_node_counts=node_counts,
            use_v2=use_v2,
            streams=torch_streams,
            workspace=workspace,
            epoch_arg_index=epoch_arg_index,
            max_ep_per_launch=max_ep_per_launch,
            auto_reset_on_overflow=auto_reset_on_overflow,
            enforce_monotonic_epoch=enforce_monotonic_epoch,
        )
        self._handles.append(captured)
        return captured

    def close(self) -> None:
        """Close all graph handles created by this executor (idempotent)."""
        if self._closed:
            return
        self._closed = True
        errors: list[str] = []
        for h in self._handles:
            try:
                if not h.closed:
                    h.close()
            except Exception as exc:
                errors.append(str(exc))
        self._handles.clear()
        if errors:
            raise RuntimeError("multigpu_graphs: executor cleanup failed: " + "; ".join(errors))

    def __enter__(self) -> MultiGpuGraphExecutor:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False


# ---------------------------------------------------------------------------
# 5. torch.library Custom Op Registration (kcert_mgpu::*)
# ---------------------------------------------------------------------------


def _resolve_multigpu_core_path() -> Path:
    env_override = os.environ.get("KCERT_MULTIGPU_CORE")
    if env_override:
        p = Path(env_override).expanduser().resolve()
    else:
        p = Path(__file__).resolve().parents[2] / "outputs" / "public" / "multigpu_core"
    if not p.is_file():
        raise FileNotFoundError(
            f"kcert_mgpu: certified compiler binary not found at {p} "
            "(set KCERT_MULTIGPU_CORE or build outputs/public/multigpu_core)"
        )
    return p


@dataclass
class _CachedOpState:
    receipt: dict[str, Any]
    loaded: MultiGpuLoadedKernel
    workspaces: list[MultiGpuWorkspace]
    out_bufs_banks: list[list[Any] | None]
    combined_peer_tables_banks: list[dict[int, Any] | None]
    bank_events: list[list[Any]]
    bank_event_recorded: list[bool]
    next_bank: int = 0

    @property
    def workspace(self) -> MultiGpuWorkspace:
        return self.workspaces[0]

    @property
    def out_bufs(self) -> list[Any] | None:
        return self.out_bufs_banks[0]

    @property
    def combined_peer_tables(self) -> dict[int, Any] | None:
        return self.combined_peer_tables_banks[0]


def _ring_allgather_max_ep_per_launch(world_size: int) -> int:
    """Return certified ``max_ep_per_launch`` for ``kcert_ring_allgather_f32``.

    For ``W = 2``, the kernel emits a single sync round (``epoch_base + 1``).
    For ``W >= 3``, it emits ``W - 1`` ring rounds (``epoch_base + 1 .. epoch_base + W - 1``)
    plus an exit bracket at ``epoch_base + W``, requiring ``max_ep_per_launch = W``.
    """
    w = int(world_size)
    if w < 2:
        raise MultiGpuPlanRejected(
            f"kcert_mgpu::ring_allgather requires world_size >= 2, got {w}"
        )
    return 1 if w == 2 else w


class KCertMultiGpuOpCache:
    """Process-local cache for compiled KCert cubins, contexts, and validated workspaces."""

    def __init__(self) -> None:
        self._contexts: dict[tuple[int, ...], MultiGpuTorchContext] = {}
        self._ops: dict[tuple[Any, ...], _CachedOpState] = {}
        self._tmp_root: Path | None = None
        self._owns_tmp_root: bool = False
        self._compile_count: int = 0
        self._cache_hits: int = 0

    @property
    def compile_count(self) -> int:
        return self._compile_count

    @property
    def cache_hits(self) -> int:
        return self._cache_hits

    def _ensure_build_root(self) -> Path:
        if self._tmp_root is None:
            env_dir = os.environ.get("KCERT_MULTIGPU_OP_CACHE_DIR")
            if env_dir:
                p = Path(env_dir).expanduser().resolve()
                p.mkdir(parents=True, exist_ok=True)
                self._tmp_root = p
                self._owns_tmp_root = False
            else:
                self._tmp_root = Path(tempfile.mkdtemp(prefix="kcert_mgpu_ops_"))
                self._owns_tmp_root = True
        return self._tmp_root

    def get_context(self, device_ids: tuple[int, ...]) -> MultiGpuTorchContext:
        ctx = self._contexts.get(device_ids)
        if ctx is None:
            th = _require_torch()
            orig_dev = th.cuda.current_device()
            try:
                ctx = MultiGpuTorchContext(device_ids, require_native_atomics=True, enable_p2p=True)
            finally:
                th.cuda.set_device(orig_dev)
            self._contexts[device_ids] = ctx
        return ctx

    def get_or_build(
        self,
        key: tuple[Any, ...],
        device_ids: tuple[int, ...],
        kernel_args: list[str],
        *,
        buf_bytes: int,
        num_signal_channels: int,
        max_ep_per_launch: int,
        extra_out_bytes: int | None = None,
        num_banks: int = 1,
        profile: str = DEFAULT_PROFILE,
    ) -> tuple[MultiGpuTorchContext, _CachedOpState]:
        if int(num_banks) < 1:
            raise MultiGpuPlanRejected(f"kcert_mgpu: num_banks must be >= 1, got {num_banks}")
        th = _require_torch()
        orig_dev = th.cuda.current_device()
        try:
            ctx = self.get_context(device_ids)
            cached = self._ops.get(key)
            if (
                cached is not None
                and not cached.loaded.unloaded
                and all(not ws.closed for ws in cached.workspaces)
            ):
                self._cache_hits += 1
                return ctx, cached
            if cached is not None:
                for ws in cached.workspaces:
                    if not ws.closed:
                        try:
                            ws.close()
                        except Exception:
                            pass

            core_path = _resolve_multigpu_core_path()
            build_dir = self._ensure_build_root() / f"op_{self._compile_count}_{kernel_args[1]}"
            receipt = compile_certified_multigpu_kernel(
                core_path,
                kernel_args,
                build_dir,
                profile=profile,
                disassemble=True,
                require_sync_manifest=True,
            )
            self._compile_count += 1

            binding = receipt["binding"]
            dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))
            loaded = ctx.load_cubin(
                Path(receipt["cubin_path"]),
                binding["entry_point"],
                expected_sha256=receipt["files"]["cubin"]["sha256"],
                dynamic_smem_bytes=dynamic_smem,
            )

            n_banks = int(num_banks)
            workspaces: list[MultiGpuWorkspace] = []
            out_bufs_banks: list[list[Any] | None] = []
            combined_tables_banks: list[dict[int, Any] | None] = []
            bank_events: list[list[Any]] = []
            try:
                for _ in range(n_banks):
                    ws = ctx.allocate_workspace(
                        buf_bytes=buf_bytes,
                        num_signal_channels=num_signal_channels,
                        max_ep_per_launch=max_ep_per_launch,
                        cooperative=bool(binding.get("cooperative", False)),
                    )
                    workspaces.append(ws)

                    out_bufs: list[Any] | None = None
                    combined_tables: dict[int, Any] | None = None
                    if extra_out_bytes is not None:
                        out_bufs = []
                        for dev in device_ids:
                            th.cuda.set_device(dev)
                            out_bufs.append(
                                th.empty(
                                    extra_out_bytes // 4, dtype=th.float32, device=f"cuda:{dev}"
                                )
                            )
                        combined_ptrs = [_ptr_to_signed_i64(p) for p in ws.payload_ptrs] + [
                            _ptr_to_signed_i64(int(t.data_ptr())) for t in out_bufs
                        ]
                        combined_tables = {}
                        for dev in device_ids:
                            th.cuda.set_device(dev)
                            combined_tables[dev] = th.tensor(
                                combined_ptrs, dtype=th.int64, device=f"cuda:{dev}"
                            )
                    evs = []
                    for dev in device_ids:
                        th.cuda.set_device(dev)
                        ev = th.cuda.Event()
                        ev.record(th.cuda.current_stream(dev))
                        evs.append(ev)

                    out_bufs_banks.append(out_bufs)
                    combined_tables_banks.append(combined_tables)
                    bank_events.append(evs)
            except Exception:
                for ws in workspaces:
                    try:
                        ws.close()
                    except Exception:
                        pass
                raise

            state = _CachedOpState(
                receipt=receipt,
                loaded=loaded,
                workspaces=workspaces,
                out_bufs_banks=out_bufs_banks,
                combined_peer_tables_banks=combined_tables_banks,
                bank_events=bank_events,
                bank_event_recorded=[True] * n_banks,
                next_bank=0,
            )
            self._ops[key] = state
            return ctx, state
        finally:
            th.cuda.set_device(orig_dev)

    def clear(self) -> None:
        """Close all cached workspaces and unload all cached cubins."""
        orig_dev: int | None = None
        if torch is not None and torch.cuda.is_available():
            try:
                orig_dev = int(torch.cuda.current_device())
            except Exception:
                orig_dev = None
        try:
            for state in self._ops.values():
                for ws in state.workspaces:
                    ws.close()
            self._ops.clear()
            for ctx in self._contexts.values():
                ctx.close()
            self._contexts.clear()
            if self._tmp_root is not None and self._owns_tmp_root:
                shutil.rmtree(self._tmp_root, ignore_errors=True)
            self._tmp_root = None
            self._owns_tmp_root = False
        finally:
            if orig_dev is not None and torch is not None:
                try:
                    torch.cuda.set_device(orig_dev)
                except Exception:
                    pass


_OP_CACHE = KCertMultiGpuOpCache()
atexit.register(_OP_CACHE.clear)
_KCERT_LIB: Any = None
_OPS_REGISTERED = False


def get_kcert_multigpu_op_cache() -> KCertMultiGpuOpCache:
    """Return the global ``KCertMultiGpuOpCache`` used by ``torch.ops.kcert_mgpu.*``."""
    return _OP_CACHE


def clear_kcert_multigpu_op_cache() -> None:
    """Clear all cached contexts, workspaces, and compiled cubins for ``kcert_mgpu`` ops."""
    _OP_CACHE.clear()


def _validate_tensor_list(
    tensors: Sequence[Any],
    name: str,
    *,
    expected_ndim: int | None = None,
    require_cuda: bool = True,
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    th = _require_torch() if require_cuda else torch
    if th is None:
        raise RuntimeError("multigpu_graphs requires PyTorch")
    if len(tensors) < 2 or len(tensors) > 8:
        raise MultiGpuPlanRejected(
            f"kcert_mgpu: {name} must contain between 2 and 8 tensors, got {len(tensors)}"
        )
    device_ids: list[int] = []
    ref_shape = tuple(int(d) for d in tensors[0].shape)
    if expected_ndim is not None and len(ref_shape) != expected_ndim:
        raise ValueError(
            f"kcert_mgpu: {name} elements must be {expected_ndim}D, got shape {ref_shape}"
        )
    for idx, t in enumerate(tensors):
        if require_cuda and not t.is_cuda:
            raise MultiGpuPlanRejected(f"kcert_mgpu: {name}[{idx}] must be a CUDA tensor")
        if t.dtype != th.float32:
            raise ValueError(f"kcert_mgpu: {name}[{idx}] must be float32, got {t.dtype}")
        if tuple(int(d) for d in t.shape) != ref_shape:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu: {name}[{idx}] shape {tuple(t.shape)} != {ref_shape}"
            )
        if require_cuda:
            dev_idx = int(t.device.index)
            device_ids.append(dev_idx)
    if require_cuda and len(set(device_ids)) != len(device_ids):
        raise MultiGpuPlanRejected(
            f"kcert_mgpu: {name} tensors must reside on distinct GPUs, got devices {tuple(device_ids)}"
        )
    return tuple(device_ids), ref_shape


def _wait_bank_ready(
    device_ids: tuple[int, ...],
    state: _CachedOpState,
    bank: int,
) -> None:
    """Enqueue GPU-side cross-device stream waits so bank ``bank`` cannot be overwritten
    before every peer has finished cloning its previous output from ``bank`` (zero host sync).
    """
    if not state.bank_event_recorded[bank]:
        return
    th = _require_torch()
    events = state.bank_events[bank]
    orig_dev = th.cuda.current_device()
    try:
        for dev in device_ids:
            th.cuda.set_device(dev)
            stream = th.cuda.current_stream(dev)
            for ev in events:
                stream.wait_event(ev)
    finally:
        th.cuda.set_device(orig_dev)


def _prepare_epoch_with_auto_reset(
    ctx: MultiGpuTorchContext,
    ws: MultiGpuWorkspace,
) -> int:
    try:
        _, epoch_base = ws.prepare_epoch()
        return int(epoch_base)
    except MultiGpuPlanRejected:
        ws.reset_epochs(ctx)
        _, epoch_base = ws.prepare_epoch()
        return int(epoch_base)


def register_kcert_multigpu_ops() -> Any:
    """Register certified KCert multi-GPU custom ops under ``torch.ops.kcert_mgpu`` (idempotent).

    Registered operators:
    - ``kcert_mgpu::twoshot_allreduce(Tensor[] inputs, int blocks=16, int threads=256) -> Tensor[]``
    - ``kcert_mgpu::ring_allgather(Tensor[] inputs, int blocks=16, int threads=256) -> Tensor[]``
    - ``kcert_mgpu::tp_gemm_reducescatter_tf32(Tensor[] a_list, Tensor[] b_list, int bm=64, int bn=64, int bk=32, int blocks=16) -> Tensor[]``
    - ``kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32(Tensor[] a_list, Tensor[] b_list, Tensor[] gamma_list, float eps=1e-5, int blocks=16) -> Tensor[]``
    """
    global _KCERT_LIB, _OPS_REGISTERED
    if torch is None:
        raise RuntimeError("register_kcert_multigpu_ops requires PyTorch")
    if _OPS_REGISTERED:
        return torch.ops.kcert_mgpu

    lib = torch.library.Library("kcert_mgpu", "DEF")
    lib.define("twoshot_allreduce(Tensor[] inputs, int blocks=16, int threads=256) -> Tensor[]")
    lib.define("ring_allgather(Tensor[] inputs, int blocks=16, int threads=256) -> Tensor[]")
    lib.define(
        "tp_gemm_reducescatter_tf32("
        "Tensor[] a_list, Tensor[] b_list, int bm=64, int bn=64, int bk=32, int blocks=16"
        ") -> Tensor[]"
    )
    lib.define(
        "tp_gemm_allreduce_rmsnorm_tf32("
        "Tensor[] a_list, Tensor[] b_list, Tensor[] gamma_list, float eps=1e-5, int blocks=16"
        ") -> Tensor[]"
    )

    @torch.library.impl(lib, "twoshot_allreduce", "CUDA")
    def _twoshot_allreduce_cuda(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        device_ids, shape = _validate_tensor_list(inputs, "inputs")
        w = len(inputs)
        blk_i, thr_i = int(blocks), int(threads)
        if blk_i <= 0 or thr_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::twoshot_allreduce requires blocks > 0 and threads > 0, "
                f"got blocks={blk_i}, threads={thr_i}"
            )
        contig = [t.contiguous() for t in inputs]
        n_total = int(contig[0].numel())
        if n_total <= 0 or n_total % (w * 4) != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::twoshot_allreduce requires numel > 0 and divisible by W*4={w * 4}, "
                f"got {n_total}"
            )

        key = ("twoshot_allreduce", device_ids, n_total, blk_i, thr_i)
        ctx, state = _OP_CACHE.get_or_build(
            key,
            device_ids,
            ["compile", "twoshot_allreduce", str(w), str(n_total), str(blk_i), str(thr_i)],
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            extra_out_bytes=n_total * 4,
            num_banks=2,
        )
        bank = state.next_bank
        ws = state.workspaces[bank]
        out_bufs = state.out_bufs_banks[bank]
        combined_tables = state.combined_peer_tables_banks[bank]
        assert out_bufs is not None and combined_tables is not None

        _wait_bank_ready(device_ids, state, bank)
        epoch_base = _prepare_epoch_with_auto_reset(ctx, ws)
        args_per_rank = [
            [
                ("pointer", int(contig[r].data_ptr())),
                ("pointer", int(out_bufs[r].data_ptr())),
                ("pointer", int(combined_tables[device_ids[r]].data_ptr())),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", epoch_base),
            ]
            for r in range(w)
        ]
        ctx.launch_kernel(
            state.loaded,
            state.receipt["binding"],
            args_per_rank,
            workspace=ws,
            synchronize=False,
        )
        ws.commit_epoch()

        orig_dev = torch.cuda.current_device()
        recorded_ranks = 0
        try:
            outputs = []
            for r, dev in enumerate(device_ids):
                torch.cuda.set_device(dev)
                outputs.append(out_bufs[r].view(shape).clone())
                state.bank_events[bank][r].record(torch.cuda.current_stream(dev))
                recorded_ranks = r + 1
            return outputs
        finally:
            for r_rem in range(recorded_ranks, len(device_ids)):
                dev_rem = device_ids[r_rem]
                torch.cuda.set_device(dev_rem)
                state.bank_events[bank][r_rem].record(torch.cuda.current_stream(dev_rem))
            state.bank_event_recorded[bank] = True
            state.next_bank = (bank + 1) % len(state.workspaces)
            torch.cuda.set_device(orig_dev)

    @torch.library.impl(lib, "twoshot_allreduce", "CPU")
    def _twoshot_allreduce_cpu(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        raise MultiGpuPlanRejected("kcert_mgpu::twoshot_allreduce requires CUDA tensors")

    @torch.library.impl(lib, "twoshot_allreduce", "Meta")
    def _twoshot_allreduce_meta(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        _, shape = _validate_tensor_list(inputs, "inputs", require_cuda=False)
        w = len(inputs)
        blk_i, thr_i = int(blocks), int(threads)
        if blk_i <= 0 or thr_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::twoshot_allreduce requires blocks > 0 and threads > 0, "
                f"got blocks={blk_i}, threads={thr_i}"
            )
        n_total = math.prod(shape) if shape else 1
        if n_total <= 0 or n_total % (w * 4) != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::twoshot_allreduce requires numel > 0 and divisible by W*4={w * 4}, "
                f"got {n_total}"
            )
        return [torch.empty_like(t) for t in inputs]

    @torch.library.impl(lib, "ring_allgather", "CUDA")
    def _ring_allgather_cuda(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        device_ids, shard_shape = _validate_tensor_list(inputs, "inputs")
        w = len(inputs)
        blk_i, thr_i = int(blocks), int(threads)
        if blk_i <= 0 or thr_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::ring_allgather requires blocks > 0 and threads > 0, "
                f"got blocks={blk_i}, threads={thr_i}"
            )
        contig = [t.contiguous() for t in inputs]
        shard_n = int(contig[0].numel())
        n_total = w * shard_n
        if shard_n <= 0 or n_total % (w * 4) != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::ring_allgather requires shard numel > 0 and divisible by 4, got {shard_n}"
            )
        out_shape = (
            (shard_shape[0] * w, *shard_shape[1:]) if len(shard_shape) >= 1 else (w,)
        )

        key = ("ring_allgather", device_ids, n_total, blk_i, thr_i)
        ctx, state = _OP_CACHE.get_or_build(
            key,
            device_ids,
            ["compile", "ring_allgather", str(w), str(n_total), str(blk_i), str(thr_i)],
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=_ring_allgather_max_ep_per_launch(w),
            num_banks=2,
        )
        bank = state.next_bank
        ws = state.workspaces[bank]

        _wait_bank_ready(device_ids, state, bank)
        epoch_base = _prepare_epoch_with_auto_reset(ctx, ws)
        args_per_rank = [
            [
                ("pointer", int(contig[r].data_ptr())),
                ("pointer", ws.peer_buf_table_ptrs[r]),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", epoch_base),
            ]
            for r in range(w)
        ]
        ctx.launch_kernel(
            state.loaded,
            state.receipt["binding"],
            args_per_rank,
            workspace=ws,
            synchronize=False,
        )
        ws.commit_epoch()

        orig_dev = torch.cuda.current_device()
        recorded_ranks = 0
        try:
            outputs = []
            for r, dev in enumerate(device_ids):
                torch.cuda.set_device(dev)
                out_view = ws.payload_bufs[r].view(torch.float32)[:n_total].view(out_shape)
                outputs.append(out_view.clone())
                state.bank_events[bank][r].record(torch.cuda.current_stream(dev))
                recorded_ranks = r + 1
            return outputs
        finally:
            for r_rem in range(recorded_ranks, len(device_ids)):
                dev_rem = device_ids[r_rem]
                torch.cuda.set_device(dev_rem)
                state.bank_events[bank][r_rem].record(torch.cuda.current_stream(dev_rem))
            state.bank_event_recorded[bank] = True
            state.next_bank = (bank + 1) % len(state.workspaces)
            torch.cuda.set_device(orig_dev)

    @torch.library.impl(lib, "ring_allgather", "CPU")
    def _ring_allgather_cpu(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        raise MultiGpuPlanRejected("kcert_mgpu::ring_allgather requires CUDA tensors")

    @torch.library.impl(lib, "ring_allgather", "Meta")
    def _ring_allgather_meta(
        inputs: list[Any], blocks: int = 16, threads: int = 256
    ) -> list[Any]:
        _, shard_shape = _validate_tensor_list(inputs, "inputs", require_cuda=False)
        w = len(inputs)
        blk_i, thr_i = int(blocks), int(threads)
        if blk_i <= 0 or thr_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::ring_allgather requires blocks > 0 and threads > 0, "
                f"got blocks={blk_i}, threads={thr_i}"
            )
        shard_n = math.prod(shard_shape) if shard_shape else 1
        n_total = w * shard_n
        if shard_n <= 0 or n_total % (w * 4) != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::ring_allgather requires shard numel > 0 and divisible by 4, got {shard_n}"
            )
        outputs = []
        for t in inputs:
            s = tuple(t.shape)
            out_s = (s[0] * w, *s[1:]) if len(s) >= 1 else (w,)
            outputs.append(torch.empty(out_s, dtype=t.dtype, device=t.device))
        return outputs

    @torch.library.impl(lib, "tp_gemm_reducescatter_tf32", "CUDA")
    def _tp_gemm_reducescatter_tf32_cuda(
        a_list: list[Any],
        b_list: list[Any],
        bm: int = 64,
        bn: int = 64,
        bk: int = 32,
        blocks: int = 16,
    ) -> list[Any]:
        a_devs, a_shape = _validate_tensor_list(a_list, "a_list", expected_ndim=2)
        b_devs, b_shape = _validate_tensor_list(b_list, "b_list", expected_ndim=2)
        if a_devs != b_devs:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 device mismatch: a={a_devs} vs b={b_devs}"
            )
        m, k = a_shape
        k2, n = b_shape
        if k != k2:
            raise ValueError(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 inner dim mismatch: A={a_shape}, B={b_shape}"
            )
        w = len(a_list)
        bm_i, bn_i, bk_i, blk_i = int(bm), int(bn), int(bk), int(blocks)
        if bm_i <= 0 or bn_i <= 0 or bk_i <= 0 or blk_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires bm, bn, bk, blocks > 0, "
                f"got bm={bm_i}, bn={bn_i}, bk={bk_i}, blocks={blk_i}"
            )
        if m <= 0 or n <= 0 or k <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires m, n, k > 0, "
                f"got (m={m}, n={n}, k={k})"
            )
        if bk_i not in (16, 32):
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires bk in (16, 32), got {bk_i}"
            )
        if m % (w * bm_i) != 0 or n % bn_i != 0 or k % bk_i != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 shape ({m}, {n}, {k}) incompatible with "
                f"W={w}, BM={bm_i}, BN={bn_i}, BK={bk_i}"
            )

        a_contig = [t.contiguous() for t in a_list]
        b_contig = [t.contiguous() for t in b_list]
        tiles_total = (m // bm_i) * (n // bn_i)
        staging_bytes = (m // w) * n * (w - 1) * 4

        if bk_i == 32:
            kernel_args = [
                "compile",
                "tp_gemm_rs_tf32_bk32",
                str(w),
                str(m),
                str(n),
                str(k),
                str(bm_i),
                str(bn_i),
                str(blk_i),
            ]
        else:
            kernel_args = [
                "compile",
                "tp_gemm_reducescatter_tf32",
                str(w),
                str(m),
                str(n),
                str(k),
                str(bm_i),
                str(bn_i),
                "16",
                str(blk_i),
            ]

        key = ("tp_gemm_reducescatter_tf32", a_devs, m, n, k, bm_i, bn_i, bk_i, blk_i)
        ctx, state = _OP_CACHE.get_or_build(
            key,
            a_devs,
            kernel_args,
            buf_bytes=staging_bytes,
            num_signal_channels=2 * tiles_total,
            max_ep_per_launch=2,
            num_banks=2,
        )

        bank = state.next_bank
        ws = state.workspaces[bank]
        _wait_bank_ready(a_devs, state, bank)

        orig_dev = torch.cuda.current_device()
        try:
            out_shards = []
            for dev in a_devs:
                torch.cuda.set_device(dev)
                out_shards.append(torch.empty((m // w, n), dtype=torch.float32, device=f"cuda:{dev}"))
        finally:
            torch.cuda.set_device(orig_dev)

        epoch_base = _prepare_epoch_with_auto_reset(ctx, ws)
        args_per_rank = [
            [
                ("pointer", int(a_contig[r].data_ptr())),
                ("pointer", int(b_contig[r].data_ptr())),
                ("pointer", int(out_shards[r].data_ptr())),
                ("pointer", ws.peer_buf_table_ptrs[r]),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", epoch_base),
            ]
            for r in range(w)
        ]
        ctx.launch_kernel(
            state.loaded,
            state.receipt["binding"],
            args_per_rank,
            workspace=ws,
            synchronize=False,
        )
        ws.commit_epoch()

        orig_dev = torch.cuda.current_device()
        try:
            for r, dev in enumerate(a_devs):
                torch.cuda.set_device(dev)
                state.bank_events[bank][r].record(torch.cuda.current_stream(dev))
        finally:
            torch.cuda.set_device(orig_dev)
        state.bank_event_recorded[bank] = True
        state.next_bank = (bank + 1) % len(state.workspaces)
        return out_shards

    @torch.library.impl(lib, "tp_gemm_reducescatter_tf32", "CPU")
    def _tp_gemm_reducescatter_tf32_cpu(
        a_list: list[Any],
        b_list: list[Any],
        bm: int = 64,
        bn: int = 64,
        bk: int = 32,
        blocks: int = 16,
    ) -> list[Any]:
        raise MultiGpuPlanRejected(
            "kcert_mgpu::tp_gemm_reducescatter_tf32 requires CUDA tensors"
        )

    @torch.library.impl(lib, "tp_gemm_reducescatter_tf32", "Meta")
    def _tp_gemm_reducescatter_tf32_meta(
        a_list: list[Any],
        b_list: list[Any],
        bm: int = 64,
        bn: int = 64,
        bk: int = 32,
        blocks: int = 16,
    ) -> list[Any]:
        _, a_shape = _validate_tensor_list(a_list, "a_list", expected_ndim=2, require_cuda=False)
        _, b_shape = _validate_tensor_list(b_list, "b_list", expected_ndim=2, require_cuda=False)
        if len(a_list) != len(b_list):
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 world_size mismatch: "
                f"len(a_list)={len(a_list)} vs len(b_list)={len(b_list)}"
            )
        m, k = a_shape
        k2, n = b_shape
        if k != k2:
            raise ValueError(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 inner dim mismatch: A={a_shape}, B={b_shape}"
            )
        w = len(a_list)
        bm_i, bn_i, bk_i, blk_i = int(bm), int(bn), int(bk), int(blocks)
        if bm_i <= 0 or bn_i <= 0 or bk_i <= 0 or blk_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires bm, bn, bk, blocks > 0, "
                f"got bm={bm_i}, bn={bn_i}, bk={bk_i}, blocks={blk_i}"
            )
        if m <= 0 or n <= 0 or k <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires m, n, k > 0, "
                f"got (m={m}, n={n}, k={k})"
            )
        if bk_i not in (16, 32):
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 requires bk in (16, 32), got {bk_i}"
            )
        if m % (w * bm_i) != 0 or n % bn_i != 0 or k % bk_i != 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_reducescatter_tf32 shape ({m}, {n}, {k}) incompatible with "
                f"W={w}, BM={bm_i}, BN={bn_i}, BK={bk_i}"
            )
        return [
            torch.empty((m // w, n), dtype=a_list[r].dtype, device=a_list[r].device)
            for r in range(w)
        ]

    @torch.library.impl(lib, "tp_gemm_allreduce_rmsnorm_tf32", "CUDA")
    def _tp_gemm_allreduce_rmsnorm_tf32_cuda(
        a_list: list[Any],
        b_list: list[Any],
        gamma_list: list[Any],
        eps: float = 1e-5,
        blocks: int = 16,
    ) -> list[Any]:
        if not math.isfinite(eps) or eps <= 0.0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires finite eps > 0, got {eps!r}"
            )
        a_devs, a_shape = _validate_tensor_list(a_list, "a_list", expected_ndim=2)
        b_devs, b_shape = _validate_tensor_list(b_list, "b_list", expected_ndim=2)
        g_devs, g_shape = _validate_tensor_list(gamma_list, "gamma_list", expected_ndim=1)
        if not (a_devs == b_devs == g_devs):
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 device mismatch: "
                f"a={a_devs}, b={b_devs}, gamma={g_devs}"
            )
        m, k = a_shape
        k2, n = b_shape
        if k != k2 or g_shape[0] != n:
            raise ValueError(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 shape mismatch: "
                f"A={a_shape}, B={b_shape}, gamma={g_shape}"
            )
        w = len(a_list)
        blk_i = int(blocks)
        if blk_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires blocks > 0, got {blk_i}"
            )
        if m <= 0 or n <= 0 or k <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires m, n, k > 0, "
                f"got (m={m}, n={n}, k={k})"
            )
        if m % (w * 64) != 0 or n % 64 != 0 or k % 32 != 0 or n > 16384:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 shape ({m}, {n}, {k}) violates "
                f"gate constraints (W={w}, M%(W*64)==0, N%64==0, N<=16384, K%32==0)"
            )

        a_contig = [t.contiguous() for t in a_list]
        b_contig = [t.contiguous() for t in b_list]
        g_contig = [t.contiguous() for t in gamma_list]
        staging_bytes = (m // w) * n * (w - 1) * 4

        key = ("tp_gemm_allreduce_rmsnorm_tf32", a_devs, m, n, k, blk_i)
        ctx, state = _OP_CACHE.get_or_build(
            key,
            a_devs,
            ["compile", "tp_gemm_allreduce_rmsnorm_tf32", str(w), str(m), str(n), str(k), str(blk_i)],
            buf_bytes=staging_bytes,
            num_signal_channels=1,
            max_ep_per_launch=2,
            extra_out_bytes=m * n * 4,
            num_banks=2,
        )
        bank = state.next_bank
        ws = state.workspaces[bank]
        out_bufs = state.out_bufs_banks[bank]
        combined_tables = state.combined_peer_tables_banks[bank]
        assert out_bufs is not None and combined_tables is not None

        _wait_bank_ready(a_devs, state, bank)
        epoch_base = _prepare_epoch_with_auto_reset(ctx, ws)
        args_per_rank = [
            [
                ("pointer", int(a_contig[r].data_ptr())),
                ("pointer", int(b_contig[r].data_ptr())),
                ("pointer", int(g_contig[r].data_ptr())),
                ("pointer", int(out_bufs[r].data_ptr())),
                ("pointer", int(combined_tables[a_devs[r]].data_ptr())),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("f32", float(eps)),
                ("i32", r),
                ("i32", epoch_base),
            ]
            for r in range(w)
        ]
        ctx.launch_kernel(
            state.loaded,
            state.receipt["binding"],
            args_per_rank,
            workspace=ws,
            synchronize=False,
        )
        ws.commit_epoch()

        orig_dev = torch.cuda.current_device()
        recorded_ranks = 0
        try:
            outputs = []
            for r, dev in enumerate(a_devs):
                torch.cuda.set_device(dev)
                outputs.append(out_bufs[r].view((m, n)).clone())
                state.bank_events[bank][r].record(torch.cuda.current_stream(dev))
                recorded_ranks = r + 1
            return outputs
        finally:
            for r_rem in range(recorded_ranks, len(a_devs)):
                dev_rem = a_devs[r_rem]
                torch.cuda.set_device(dev_rem)
                state.bank_events[bank][r_rem].record(torch.cuda.current_stream(dev_rem))
            state.bank_event_recorded[bank] = True
            state.next_bank = (bank + 1) % len(state.workspaces)
            torch.cuda.set_device(orig_dev)

    @torch.library.impl(lib, "tp_gemm_allreduce_rmsnorm_tf32", "CPU")
    def _tp_gemm_allreduce_rmsnorm_tf32_cpu(
        a_list: list[Any],
        b_list: list[Any],
        gamma_list: list[Any],
        eps: float = 1e-5,
        blocks: int = 16,
    ) -> list[Any]:
        raise MultiGpuPlanRejected(
            "kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires CUDA tensors"
        )

    @torch.library.impl(lib, "tp_gemm_allreduce_rmsnorm_tf32", "Meta")
    def _tp_gemm_allreduce_rmsnorm_tf32_meta(
        a_list: list[Any],
        b_list: list[Any],
        gamma_list: list[Any],
        eps: float = 1e-5,
        blocks: int = 16,
    ) -> list[Any]:
        if not math.isfinite(eps) or eps <= 0.0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires finite eps > 0, got {eps!r}"
            )
        _, a_shape = _validate_tensor_list(a_list, "a_list", expected_ndim=2, require_cuda=False)
        _, b_shape = _validate_tensor_list(b_list, "b_list", expected_ndim=2, require_cuda=False)
        _, g_shape = _validate_tensor_list(
            gamma_list, "gamma_list", expected_ndim=1, require_cuda=False
        )
        if not (len(a_list) == len(b_list) == len(gamma_list)):
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 world_size mismatch: "
                f"a={len(a_list)}, b={len(b_list)}, gamma={len(gamma_list)}"
            )
        m, k = a_shape
        k2, n = b_shape
        if k != k2 or g_shape[0] != n:
            raise ValueError(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 shape mismatch: "
                f"A={a_shape}, B={b_shape}, gamma={g_shape}"
            )
        w = len(a_list)
        blk_i = int(blocks)
        if blk_i <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires blocks > 0, got {blk_i}"
            )
        if m <= 0 or n <= 0 or k <= 0:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 requires m, n, k > 0, "
                f"got (m={m}, n={n}, k={k})"
            )
        if m % (w * 64) != 0 or n % 64 != 0 or k % 32 != 0 or n > 16384:
            raise MultiGpuPlanRejected(
                f"kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32 shape ({m}, {n}, {k}) violates "
                f"gate constraints (W={w}, M%(W*64)==0, N%64==0, N<=16384, K%32==0)"
            )
        return [
            torch.empty((m, n), dtype=a_list[r].dtype, device=a_list[r].device)
            for r in range(w)
        ]

    _KCERT_LIB = lib
    _OPS_REGISTERED = True
    return torch.ops.kcert_mgpu


__all__ = [
    "CUDA_KERNEL_NODE_PARAMS_v1",
    "CUDA_KERNEL_NODE_PARAMS_v2",
    "CUDA_MEMSET_NODE_PARAMS",
    "CU_GRAPH_NODE_TYPE_KERNEL",
    "CU_GRAPH_NODE_TYPE_MEMCPY",
    "CU_GRAPH_NODE_TYPE_MEMSET",
    "CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE",
    "CU_LAUNCH_ATTRIBUTE_COOPERATIVE",
    "CU_STREAM_CAPTURE_MODE_GLOBAL",
    "CU_STREAM_CAPTURE_MODE_RELAXED",
    "CU_STREAM_CAPTURE_MODE_THREAD_LOCAL",
    "CUlaunchAttributeValue",
    "KCertMultiGpuOpCache",
    "MultiGpuCapturedGraph",
    "MultiGpuGraphExecutor",
    "MultiGpuGraphHandle",
    "MultiGpuGraphRing",
    "clear_kcert_multigpu_op_cache",
    "get_kcert_multigpu_op_cache",
    "register_kcert_multigpu_ops",
]

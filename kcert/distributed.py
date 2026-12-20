"""Drop-in certified ``torch.distributed`` collective backend for KCert (Path B).

Backwards-compatible public facade re-exporting ``kcert.dist.*``:
- ``kcert.dist.pools``: ``_SymmetricStagingPool``, ``_IbgdaPool``, ``_KCertWork``, helpers
- ``kcert.dist.compiler``: rank-safe atomic disk cache, ``multigpu_core`` & fail-closed TV
- ``kcert.dist.launch``: unified CUDA memcpy shim & zero-overhead fastlaunch dispatch
- ``kcert.dist.collectives``: all 11 ``torch.distributed`` collectives, IBGDA & ``ProvenanceStats``
- ``kcert.dist.backend``: ``KCertDistributedBackend``, ``patch_torch_distributed``, autograd
"""
from __future__ import annotations

from kcert.dist import (
    BankPair,
    DEFAULT_PROFILE,
    HostStreamBankReuseGuard,
    KCertDistributedBackend,
    ProvenanceStats,
    _BaseStagingPool,
    _CORE_CAPABILITY_CACHE,
    _CompiledCollectiveArtifact,
    _CudaMemcpyHelper,
    _FastLaunchSpec,
    _IbgdaPool,
    _KCertWork,
    _ORIG_DIST_FUNCS,
    _ORIG_DIST_NN_FUNCS,
    _PATCHED_DIST_NAMES,
    _PATCHED_DIST_NN_NAMES,
    _StgOnlyBankPair,
    _SymmetricBankPair,
    _SymmetricStagingPool,
    _align_up,
    _choose_grid,
    _default_cache_dir,
    _ensure_aligned16_u8,
    _fastlaunch,
    _in_internal_dist,
    _internal_dist_guard,
    _is_f16_sum_reduction_args,
    _load_sync_verifier,
    _local_node_identity,
    _next_bucket_bytes,
    _reduce_op_name,
    _snapshot_original_dist,
    _typed_dtype_name,
    default_multigpu_core_path,
    get_default_backend,
    kcert_distributed_backend,
    patch_torch_distributed,
    probe_multigpu_core_subcommands,
)
from kcert.dist.cuda_graph import (
    CUDAGraphCollectiveRunner,
    cuda_graph_capture_mode,
)
from kcert.dist.pools import _GraphCollectiveSlot
from runtime.launch.multigpu_ibgda import (
    is_ibgda_available,
    load_or_compile_ibgda_cubin,
)
from runtime.launch.multigpu_ipc import supports_multicast
from kcert.generic_fusion import (
    AxisRole,
    AxisSpec,
    CompiledShardedFunction,
    FusionMode,
    GenericFusionPlan,
    compile_sharded_function,
    is_convex_fx_subgraph,
    kcert_torch_compile_backend,
    make_kcert_torch_compile_backend,
)

__all__ = [
    "AxisRole",
    "AxisSpec",
    "CUDAGraphCollectiveRunner",
    "CompiledShardedFunction",
    "FusionMode",
    "GenericFusionPlan",
    "KCertDistributedBackend",
    "ProvenanceStats",
    "_GraphCollectiveSlot",
    "compile_sharded_function",
    "cuda_graph_capture_mode",
    "default_multigpu_core_path",
    "get_default_backend",
    "is_convex_fx_subgraph",
    "kcert_distributed_backend",
    "kcert_torch_compile_backend",
    "make_kcert_torch_compile_backend",
    "patch_torch_distributed",
    "probe_multigpu_core_subcommands",
    "supports_multicast",
]

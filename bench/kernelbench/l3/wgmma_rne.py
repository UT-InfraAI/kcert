"""Hopper TF32 WGMMA GEMMs in the Level 3 tuner (#1426): the merged direct-RNE register-A placement of #1384.

On `h100@v0` the tf32 track may replace a GEMM stage by the compiler's registered `direct-staged` reduction
placement (runtime/compiler/pipeline.py `reduction_placement_artifact`, core WgmmaDirectRneGemm.drg_bind and, for
NN/TT and the batched NN form, WgmmaDirectRneGemmRs.drg_bind_rs), exactly as the GH200 L1 TF32-on runner does
(study/compiler_requests/gh200-l1-tf32-direct/l1_direct_gemm.py):

- the stage is the one-stage exact Hopper source pipeline of the ordered FP32 GEMM source of the layout
  (kernelbench_gemm_layouts LayoutShape; TN through kernelbench_l2_gemm.chain.gemm_stage), with the v2 value
  premise (finite, |x| < 2^54, no subnormal) on its two operands, as rne_compilers declares it;
- the proposal is {'kind': 'direct-staged', 'producer': 0, 'grid': G} plus the measured selectors
  ('k_unroll': 4, 'raster': 'column-first') and, for an NN source, 'operand_path': 'register-a';
- the placement is bound against the symbolic caller when the group is built (CPU, outside the GPU lock), its
  launches are built and receipt-verified, and when the group is launched it is re-bound against the caller of
  the group's resident storages (the real addresses); a placement that changes for that caller is refused;
- its launches take tensor maps, encoded once per launch plan for the resident caller and kept on the device.

Numerics: every output is the TF32 RNE product chain (tf32-rne/v1 operands, the placement's FP32 accumulation),
'tf32' (a declared TF32 class stage). The beam's tf32 model gate and the confirmation's premise check
(premise_check.py, from the contract's value premises on the operand views) apply unchanged.

The existing raw-GEMM tuning plan publishes a workspace, then applies the S=1 reduction in splitk.LinearSplit.
For a register-A NN/TT source containing a straight-line epilogue, the direct-staged placement can bind
WgmmaDirectRneGemmRs.drer_bind and publish the source FP32 tail from its register accumulators in one launch.

Gated by the profile: nothing here is offered on any profile but h100@v0 (and KCERT_L3_WGMMA=0 turns it off there),
so the a100@v0 search, its kernels and their emission are unchanged.
"""
from __future__ import annotations

import copy
import ctypes
import hashlib
import json
import os
from dataclasses import dataclass, field
from pathlib import Path

import lower
from bench.common import target as bench_target

PROFILE = 'h100@v0'


def enabled(target_profile=None):
    """Use the requested export target, or the tuner profile for legacy callers."""
    target = bench_target.PROFILE if target_profile is None else target_profile
    return target == PROFILE and os.environ.get('KCERT_L3_WGMMA', '1') == '1'

TF32_POLICY = 'a100-tf32-mma/v1'
# Selectors (measure-first prototype of #1426 at the Level 3 shapes, GH200, graph scope): the L1 records' column-first
# raster with K unroll 4 at grid 128 (#1384, #1412) is the fastest for K >= 4096 (1024 x 4096 x 9216: 1.00x of
# same-window TF32 torch) and required by the register-A (NN) path; without them ('plain') the K = 768 projections of
# #43/#44 run 0.84-0.86x instead of 0.70-0.73x; other grids measured no better (132, 256: within 0.1%).
SELECTORS = ({'k_unroll': 4, 'raster': 'column-first'}, {})
GRIDS = (128, 132, 256)
LAYOUTS = ('tn', 'nn')
PREMISE_POWER = 54
# The opt-in six-stage register operand ring (#1301; `operand_stages: 6`, narrow deep RNE with register publication,
# no K unroll or raster): the printer's `wd_rne_six_stageb` admits exactly the narrow M = 128 TN geometries with
# N = K = 32768 (L2 #55/#56/#59) and N = K = 16384 (L2 #66, #1448), where it measured 7-8% faster than the four-stage
# ring and cuBLAS addmm (317.6 against 345.4 and 350.5 us at M128/N16384/K16384). Offered only there (#1425 Wave C):
# the M = 128 layers of L3 #1 (16384 x 16384) and #2 (32768 x 32768).
SIX_STAGE = {'operand_stages': 6}
SIX_STAGE_SHAPES = ((128, 16384, 16384), (128, 32768, 32768))
SELECTOR_KEYS = ('k_unroll', 'raster', 'operand_stages', 'stream')
# The streaming 1x1 (#1517, WgmmaDirectRneGemmRs.drg_bind_stream; opt-in, KCERT_L3_STREAM_1X1=1): one register-A NN
# launch over all images of a 1x1 convolution, the source the batched-B NN with one shared A (W [OC, K]). A first
# launch pads W into a declared f32 scratch W' [Q'b, K'] (Q'b = up OC 256, K' = up K 128, residue-last); X is read in
# place through a rank-4 map and only the OC real rows of each image are published. Offered (`'stream': True`) only to
# callers that declare the scratch (conv_1x1_rne with a contiguous [B, OC, P] output), and only with the flag set.
STREAM = 'weight-stream'
STREAM_STAGE = 'stream_pad_weight'


def stream_enabled():
    return enabled() and os.environ.get('KCERT_L3_STREAM_1X1', '0') == '1'


def _up(x, q):
    return (x + q - 1) // q * q


def stream_words(oc, k):
    """The streaming 1x1's scratch: W' [up(OC, 256), up(K, 128)] words."""
    return _up(oc, 256) * _up(k, 128)


def proposal_of(plan, layout, workspace=None):
    proposal = {'kind': 'direct-staged', 'producer': 0, 'grid': plan['grid']}
    if layout != 'tn':
        proposal['operand_path'] = 'register-a'
    for key in SELECTOR_KEYS:
        if key != 'stream' and plan.get(key) is not None:
            proposal[key] = plan[key]
    if plan.get('stream'):
        proposal['workspace'] = workspace
        proposal['operand_pad'] = STREAM
    return proposal


def stream_plans():
    """The streaming 1x1 selector sets (#1517): the register-A column-first K4 schedule at every grid; empty unless
    KCERT_L3_STREAM_1X1=1 on h100@v0."""
    return [{'grid': g, **SELECTORS[0], 'stream': True} for g in GRIDS] if stream_enabled() else []


def plans_for(m, n, k, layout, batch_rows=0):
    """The RNE selector sets offered for a GEMM of this shape, the first one the starting move: {'grid': G} plus
    the selectors (the register-A path takes only the column-first K4 schedule; the six-stage ring only the TN
    geometries of SIX_STAGE_SHAPES). The compiler decides admissibility (a refused build fails its group, which the
    beam drops)."""
    if not enabled() or layout not in LAYOUTS or batch_rows and layout != 'nn':
        return []
    selectors = SELECTORS[:1] if layout == 'nn' else SELECTORS
    if layout == 'tn' and not batch_rows and (m, n, k) in SIX_STAGE_SHAPES:
        selectors = selectors + (SIX_STAGE,)
    return [{'grid': g, **sel} for sel in selectors for g in GRIDS]


def starts(offered):
    """The starting moves into the placement: each selector set at the first grid (a refused set must not hide
    the others, e.g. the column-first K4 schedule is refused for 1024 x 1024 tiles where the plain one is admitted).
    The streaming 1x1 starts at grid 132 (#1517: its fastest measured grid)."""
    return [p for p in offered if p['grid'] == (132 if p.get('stream') else GRIDS[0])]


def plan_moves(plan, offered, kind):
    """From an RNE plan of `kind`: every other offered selector set, keeping the plan's other parameters."""
    rest = {key: v for key, v in plan.items() if key not in ('kind', 'grid') + SELECTOR_KEYS}
    current = {key: plan[key] for key in ('grid',) + SELECTOR_KEYS if key in plan}
    return [{'kind': kind, **p, **rest} for p in offered if p != current]


# ---------------------------------------------------------------- the L1 chain of one GEMM stage

def source_tile(batch_rows):
    """The exact source stage's own tile for a shared-A (#1517) source: its tile rows must divide the batch rows
    (the ordered tile pass refuses a tile straddling two images: 672 rows take 32-row tiles). The stage is replaced
    by the placement and never launched; other sources keep problems.TILE."""
    from bench.kernelbench.l2.gemm import problems as P
    for rows in (128, 64, 32):
        if batch_rows % rows == 0:
            return (rows,) + tuple(P.TILE[1:])
    return tuple(P.SMALL_TILE)


def layout_stage(m, n, k, layout, batch_rows=0, shared_a=False):
    """The ordered FP32 GEMM source of the layout (l1_direct_gemm.layout_stage, without the triangular mask); with
    `shared_a` (#1517) one A [batch_rows, K] serves every batch."""
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    from bench.kernelbench.l2.gemm import problems as P
    from bench.kernelbench.l2.gemm.chain import GEMM_PASS, Stage, gemm_stage
    if layout == 'tn' and not batch_rows:
        return gemm_stage(m, n, k, P.TILE)
    shape = LayoutShape(m, n, k, 'gemm', a_transposed=layout in ('tt', 'nt'), b_transposed=layout in ('tt', 'tn'),
                        batch_rows=batch_rows, shared_a=shared_a)
    stage = Stage('gemm', 'gemm', shape.source(), 0, [('x', True, False), ('weight', True, False), ('gemm', False, True)],
                  [('gemm_rows', 0, m), ('gemm_columns', n, n), ('gemm_k', 0, k)],
                  [(GEMM_PASS, [], list(source_tile(batch_rows) if shared_a else P.TILE), [])])
    stage.layout = shape
    stage.spec = ('gemm', 'x', 'weight', 'gemm')
    return stage


def gemm_chain(m, n, k, layout, batch_rows=0, shared_a=False):
    from bench.kernelbench.l2.gemm import problems as P
    from bench.kernelbench.l2.gemm.chain import Chain
    batches = m // batch_rows if batch_rows else 1
    allocations = [('x', (batch_rows if shared_a else m) * k, 'input'), ('weight', batches * n * k, 'parameter'),
                   ('gemm', m * n, 'output')]
    chain = Chain(allocations, P.gemm_scalars(m, n, k), [layout_stage(m, n, k, layout, batch_rows, shared_a)], 'gemm')
    chain.stages[0].skip_if_zero = chain.stages[0].scalars[0][0]
    return chain


def premised_contract(contract):
    """rne_compilers' v2 contract: (finite, |x| < 2^54) and no-subnormal on the two operands."""
    contract = copy.deepcopy(contract)
    contract['schema'] = 'kcert.source-contract/v2'
    contract['values'] = [clause for argument in (0, 1) for clause in (
        {'argument': argument, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': PREMISE_POWER},
        {'argument': argument, 'kind': 'no-subnormal', 'format': 'f32'})]
    return contract


@dataclass
class RneKernel(lower.Kernel):
    """A GEMM stage lowered through the direct-RNE placement. `steps` hold the exact stage's own schedule; the
    placement (`proposal`, the layout and batch rows) is part of the build identity."""
    layout: str = 'tn'
    batch_rows: int = 0
    proposal: dict = field(default_factory=dict)
    shared_a: bool = False      # the streaming 1x1 (#1517); its proposal names the stream, so the key separates it

    def key(self):
        return hashlib.sha256(json.dumps([self.source.decode(), self.contract, self.witness, self.steps, self.policy,
                                          'direct-rne', self.layout, self.batch_rows, self.proposal],
                                         sort_keys=True).encode()).hexdigest()

    @property
    def builder(self):
        return RneBuild


def gemm_kernel(m, n, k, layout, a, b, out, plan, *, batch_rows=0, family='gemm_rne', notes=None, scratch=None):
    """C = A B (nn, B [K, N] or batched [M / RB, K, N]) or A B^T (tn, B [N, K]) into `out`, as one RneKernel.
    A 'stream' plan (#1517: nn, batched, A [RB, K] shared by every batch) also binds `scratch`, the storage of W'
    (stream_words words), as its last buffer argument: the placement's declared workspace."""
    stream = bool(plan.get('stream'))
    if stream and (layout != 'nn' or not batch_rows or scratch is None):
        raise lower.Unsupported(family, 'the streaming 1x1 needs a batched NN GEMM with a shared A and a declared scratch')
    chain = gemm_chain(m, n, k, layout, batch_rows, shared_a=stream)
    stage = chain.stages[0]
    contract = premised_contract(chain.contracts()[0])
    witness = chain.stage_witness(stage, chain.caller(chain.full_values()))
    arguments = [('buffer', *a), ('buffer', *b), ('buffer', *out), ('integer', m), ('integer', n), ('integer', k)]
    workspace = None
    if stream:
        workspace = {'argument': len(chain.caller()['arguments']), 'element': 'f32', 'words': stream_words(batch_rows, k)}
        arguments.append(('buffer', scratch, 0))
    return RneKernel(
        family=family, source=stage.source, contract=contract, witness=witness,
        steps=[tuple(step) for step in stage.plan], policy='exact', arguments=arguments,
        notes=dict(notes or {}, m=m, n=n, k=k, layout=layout, batch_rows=batch_rows, rne=dict(plan)),
        layout=layout, batch_rows=batch_rows, proposal=proposal_of(plan, layout, workspace), shared_a=stream)


def with_scratch(caller, words, base=None):
    """The chain caller plus the placement's declared f32 scratch (one more argument and allocation, not a source
    argument), as gh200-l1-tf32-direct/l1_direct_gemm.py declares it."""
    caller = copy.deepcopy(caller)
    identity = len(caller['allocations'])
    base = (identity + 1) << 36 if base is None else base
    caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base, 'size': 4 * words,
                                  'live': True, 'readable': True, 'writable': True,
                                  'buffer': {'kind': 'pattern', 'bytes': [0]}})
    caller['arguments'].append({'allocation': identity})
    return caller


# ---------------------------------------------------------------- build and launch

class _Resident:
    """What bench ResidentCheckedKernel needs of a resident: the driver, the module list and the map buffers."""

    def __init__(self, torch, cuda, check_cuda):
        self.torch, self.cuda, self.check_cuda = torch, cuda, check_cuda
        self.modules, self.map_buffers = [], {}


class RneBuild:
    """The checked placement of one RneKernel: bound and built on the CPU, loaded in a GPU phase, re-bound and
    launched on the group's resident storages. Interface of runner.Build that engine.py uses."""

    def __init__(self, torch, kernel: RneKernel):
        raise RuntimeError('RneBuild is retired; use kcert.Session and kcert.launch.CompiledPipeline')

    def symbolic_caller(self):
        """The chain caller, plus the declared scratch of a streaming 1x1 placement."""
        caller = self.chain.caller(self.values)
        workspace = self.kernel.proposal.get('workspace')
        return with_scratch(caller, workspace['words']) if workspace else caller

    def load(self, cuda, check_cuda):
        raise RuntimeError('RneBuild.load is retired; use kcert.launch.CompiledPipeline')

    def caller(self, addresses):
        """The chain caller with each allocation at the group's resident address, payload only (no guard)."""
        caller = self.chain.caller(self.values)
        workspace = self.kernel.proposal.get('workspace')
        sources = addresses[:-1] if workspace else addresses
        for entry, address in zip(caller['allocations'], sources, strict=True):
            entry['base'] = entry['virtual_base'] = address
            entry['size'] = entry['buffer']['segments'][0]['size']
            entry['buffer']['segments'] = entry['buffer']['segments'][:1]
        if workspace:                     # the scratch is the last buffer argument (gemm_kernel)
            caller = with_scratch(caller, workspace['words'], addresses[-1])
        return caller

    def launch_for(self, addresses):
        """One callable(stream) launching the placement on these storage addresses (the buffer arguments, in
        order). The placement is re-bound for that caller and must equal the built one."""
        from kcert.diagnostics import Rejected
        from runtime.search.reduction_placement import bind
        caller = self.caller(addresses)
        if bind(self.pipe, copy.deepcopy(caller), self.kernel.proposal, self.context) != self.placement:
            raise Rejected('direct RNE GEMM placement changed for the resident caller')
        # the streaming 1x1's W' pad launch takes no zero-row/zero-depth arguments
        calls = [kernel.bind(caller, launch.arguments,
                             **({} if launch.binding['entry_point'] == STREAM_STAGE else {'zero_rows': 3, 'zero_depth': 4}))
                 for kernel, launch in zip(self.kernels, self.launches)]

        def run(stream=None):          # each bound call launches on torch's current stream
            for call in calls:
                call()
        run.calls = calls
        return run

    def close(self):
        for compiler in getattr(self, 'compilers', ()):
            try:
                compiler.close()
            except Exception:
                pass
        self.compilers = []

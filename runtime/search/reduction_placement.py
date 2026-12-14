"""Propose reduction placements, check them, and replay measured choices.

The normalized source inspector proposes only parameters. Every accepted
alternative is reconstructed through the sealed binder for the current
caller. Measurements may affect which checked alternative is preferred.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import islice
import json
import math
from pathlib import Path
from statistics import median
from typing import Any, Sequence, TYPE_CHECKING

from kcert._mlir_parser import sha256
from kcert.diagnostics import Rejected


def encoded(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

if TYPE_CHECKING:
    from kcert.session import Session
    from kcert.subgraphs import SubgraphMatch

SOURCE = 'source'
RNE = 'tf32-rne/v1'
_STAGED = {'kind': 'source-staged'}
_CACHE = 'kcert.reduction-placement-tuning/v1'


@dataclass(frozen=True)
class Placement:
    proposal: dict
    stage_range: tuple[int, int]
    binding: dict | None
    identity: str

    @property
    def kind(self):
        return self.proposal['kind']


@dataclass(frozen=True)
class PlacementContext:
    precision: str = SOURCE
    operands: str = 'guarded'
    scope: str = 'graph'
    hardware: dict | None = None

    def __post_init__(self):
        if self.precision not in (SOURCE, RNE) or self.operands not in ('guarded', 'certified'):
            raise ValueError('invalid reduction precision or operand validation contract')
        if self.scope not in ('event', 'graph'):
            raise ValueError('invalid reduction timing scope')
        if self.hardware is not None:
            required = {'uuid', 'driver', 'profile'}
            if (not isinstance(self.hardware, dict) or set(self.hardware) != required
                    or any(not isinstance(value, str) or not value for value in self.hardware.values())):
                raise ValueError('a tuning hardware identity requires UUID, driver, and target profile')


@dataclass(frozen=True)
class PlacementSelection:
    selected: Placement
    viable: tuple[Placement, ...]
    refusals: tuple[tuple[dict, str], ...]
    context: PlacementContext
    key: str
    measured: bool


def _single_loop(operations):
    candidates = [operation for operation in operations if operation['name'] == 'scf.for']
    return candidates[0] if len(candidates) == 1 else None


def _body(loop):
    return loop['regions'][0]['operations'] if loop is not None else ()


def _walk(operations):
    for operation in operations:
        yield operation
        for region in operation['regions']:
            yield from _walk(region['operations'])


def _fold_shape(source):
    root = source['body']['operations']
    constants = {
        operation['results'][0][0]: operation['attributes']['value']['value']
        for operation in root if operation['name'] == 'arith.constant'
        and operation['results'][0][1] == 'index'
    }
    outer = _single_loop(root)
    columns = _single_loop(_body(outer))
    fold = _single_loop(_body(columns))
    if not (columns and fold and len(fold['results']) == 1
            and fold['results'][0][1] == 'f32' and not columns['results']):
        return None
    leaves, steps = (constants.get(loop['operands'][1][0]) for loop in (columns, fold))
    if type(leaves) is not int or type(steps) is not int:
        return None
    return leaves, steps


def _view_arguments(compiler, bindings, operators, position):
    by_id = {parameter[0]: binding.get('argument')
             for parameter, binding in zip(compiler.normalized['parameters'], bindings, strict=True)}
    return {by_id.get(operation['operands'][position][0])
            for operation in _walk(compiler.normalized['body']['operations'])
            if operation['name'] in operators} - {None}


def _stable_row_site(pipeline, consumer, matrix, partition):
    """Suggest source-derived fold geometry. Binding proves the exact scalar programs and order."""
    leaves, trips = partition
    chain = pipeline.stages[consumer:consumer + 4]
    if not (len(chain) == 4 and 32 <= leaves <= 1024 and leaves % 32 == 0 and 1 <= trips <= 32768 // leaves):
        return None
    shapes = [_fold_shape(compiler.normalized) for compiler, _ in chain]
    if shapes[1] is None:
        return None
    tile = shapes[1][0]
    if not (1 <= tile <= 32 and shapes == [partition, (tile, leaves), partition, (tile, leaves)]):
        return None
    writes = [_view_arguments(compiler, bindings, {'memref.store'}, 1) for compiler, bindings in chain]
    if any(len(output) != 1 for output in writes):
        return None
    max_leaf, max_row, exp_leaf, exp_row = (next(iter(output)) for output in writes)
    reads = [_view_arguments(compiler, bindings, {'memref.load'}, 0) for compiler, bindings in chain]
    if not ({max_leaf} <= reads[1] and {matrix, max_row} <= reads[2] and {exp_leaf} <= reads[3]):
        return None
    operations = [tuple(_walk(compiler.normalized['body']['operations'])) for compiler, _ in chain]
    if any(not {'arith.cmpf', 'arith.select'} <= {operation['name'] for operation in phase}
           for phase in operations[:2]):
        return None
    profiles = [operation['attributes']['kcert.arithmetic']['value'] for operation in operations[2]
                if operation['name'] == 'math.exp' and 'kcert.arithmetic' in operation['attributes']]
    if not profiles:
        return None
    final = consumer + 3
    discarded = [max_leaf, max_row, exp_leaf]
    finalization = 'logsumexp'
    if not any(operation['name'] == 'math.log' for operation in operations[3]):
        if final + 1 == len(pipeline.stages):
            return None
        compiler, bindings = pipeline.stages[final + 1]
        reads = _view_arguments(compiler, bindings, {'memref.load'}, 0)
        later = {operation['name'] for operation in _walk(compiler.normalized['body']['operations'])}
        if not ({matrix, max_row, exp_row} <= reads and {'math.exp', 'arith.divf'} <= later):
            return None
        final += 1
        discarded.append(exp_row)
        finalization = 'normalization'
    return {'consumer': consumer, 'final': final, 'discarded': discarded,
            'leaf_columns': leaves, 'row_tile': tile, 'exp_profile': profiles[-1],
            'order': 'source-left-fold', 'finalization': finalization}


def inspect_sites(pipeline):
    """Return source stage handles and static candidates for an optimizing agent."""
    sites = []
    for index, ((producer, producer_bindings), (leaf, leaf_bindings)) in enumerate(
            zip(pipeline.stages, pipeline.stages[1:])):
        partition = _fold_shape(leaf.normalized)
        if partition is None:
            continue
        produced = _view_arguments(producer, producer_bindings, {'memref.store'}, 1)
        leaf_reads = _view_arguments(leaf, leaf_bindings, {'memref.load'}, 0)
        leaf_writes = _view_arguments(leaf, leaf_bindings, {'memref.store'}, 1)
        if len(produced) != 1 or not produced <= leaf_reads or len(leaf_writes) != 1:
            continue
        leaves, steps = partition
        matrix = next(iter(produced))
        stable = _stable_row_site(pipeline, index + 1, matrix, partition)
        standard = 0 < leaves <= 4096 and leaves % 128 == 0 and 2 <= steps <= 32
        if not (stable or standard):
            continue
        site = {'producer': index, 'consumer': index + 1, 'leaf_columns': leaves, 'gemm_output': matrix,
                'leaf_output': next(iter(leaf_writes))}
        if stable is not None:
            site['stable_row'] = stable
        if standard:
            site['step_order'] = list(range(steps))
        if standard and index + 3 < len(pipeline.stages):
            suffix, bindings = pipeline.stages[index + 2]
            writes = _view_arguments(suffix, bindings, {'memref.store'}, 1)
            if len(writes) == 1:
                site['second_scratch'] = next(iter(writes))
        sites.append(site)
    return sites


def _column_batchnorm_suffix(pipeline):
    mean, centered, publish, apply = [compiler.normalized for compiler, _ in pipeline.stages[2:]]
    publication = tuple(_walk(publish['body']['operations']))
    return ([_fold_shape(stage) for stage in (mean, centered, publish)] == [(256, 512), (4096, 32), (256, 512)]
            and sum(operation['name'] == 'memref.store' for operation in publication) == 3
            and any(operation['name'] == 'math.sqrt' for operation in publication)
            and any(operation['name'] == 'arith.divf' for operation in _walk(apply['body']['operations'])))


def propose(pipeline, *, grids=(128,)):
    for site in inspect_sites(pipeline):
        producer = site['producer']
        columns = site['leaf_columns']
        column_batchnorm = (producer == 0 and len(pipeline.stages) == 6 and columns == 4096
                            and len(site.get('step_order', ())) == 32 and _column_batchnorm_suffix(pipeline))
        for grid in grids:
            base = {'producer': producer, 'grid': grid}
            if column_batchnorm:
                yield {'kind': 'wide-ordered-column-batchnorm', **base}
            yield {'kind': 'direct-staged', **base}
            if stable := site.get('stable_row'):
                yield {'kind': 'stable-row', **base, **{key: value for key, value in stable.items()
                                                      if key != 'finalization'}}
            if 'step_order' not in site:
                continue
            order = site['step_order']
            if len(pipeline.stages) == 6 and producer == 0 and columns == 256 and len(order) == 32:
                yield {'kind': 'wide-ordered-instance-norm', **base}
            leaf = {**base, 'leaf_columns': columns, 'step_order': order}
            yield {'kind': 'fused-leaf', **leaf, 'discarded': site['gemm_output']}
            if 'second_scratch' not in site:
                continue
            logical = columns // 128
            if logical <= 32 and not logical & (logical - 1):
                for physical in sorted({logical, max(1, logical // 2)}, reverse=True):
                    yield {'kind': 'wide-ordered-tree', **leaf, 'physical_warps': physical,
                           'discarded': [site['leaf_output'], site['second_scratch']]}
            if columns <= 512:
                for threads in (256, 128):
                    if columns % threads == 0:
                        yield {'kind': 'wide-serial-residual', **leaf, 'threads': threads}


def bind(pipeline, caller, draft, context):
    """Replay one proposal directly against the exact source and caller."""
    draft = json.loads(json.dumps(draft))
    kind = draft['kind']
    if kind == 'source-staged':
        if draft != _STAGED or context.precision != SOURCE or not pipeline.validate_caller(caller):
            raise Rejected('ordinary staging requires the requested source precision and a valid caller')
        return Placement(draft, (0, 0), None, pipeline.description['identity'])
    if context.precision != RNE:
        raise Rejected('this placement requires explicit TF32 RNE operand precision')
    producer = draft['producer']
    if kind == 'fused-leaf':
        binding = pipeline.strided_reduction_artifact(
            caller, producer=producer, consumer=producer + 1, discarded_argument=draft['discarded'],
            proposal={key: draft[key] for key in ('grid', 'leaf_columns', 'step_order')})
        stages = producer, producer + 2
    elif kind == 'stable-row':
        parameters = ('grid', 'leaf_columns', 'row_tile', 'exp_profile', 'order')
        if set(draft) != {'kind', 'producer', 'consumer', 'final', 'discarded', *parameters}:
            raise Rejected('stable row placement proposal fields differ from the checked schema')
        binding = pipeline.stable_row_pipeline_artifact(
            caller, producer=producer, consumer=draft['consumer'], final=draft['final'],
            discarded_arguments=draft['discarded'], proposal={key: draft[key] for key in parameters})
        stages = producer, draft['final'] + 1
    elif kind == 'wide-ordered-tree':
        binding = pipeline.ordered_row_pipeline_artifact(
            caller, producer=producer, consumer=producer + 1, lanes=producer + 2, tree=producer + 3,
            discarded_arguments=draft['discarded'],
            proposal={key: draft[key] for key in ('grid', 'leaf_columns', 'step_order', 'physical_warps')})
        stages = producer, producer + 4
    else:
        binding = pipeline.reduction_placement_artifact(caller, proposal=draft)
        stages = tuple(binding['stage_range'])
    return Placement(draft, stages, binding, binding['identity'])


def context_key(pipeline, caller, context):
    from runtime.backend import mlir_nvvm

    # The extent, strides, integer activity and alignment survive allocator
    # rebinding. The sealed check still runs on the actual current addresses.
    allocations = [{key: value for key, value in entry.items()
                    if key not in ('base', 'virtual_base', 'bytes', 'buffer', 'file', 'fill')}
                   | {'base_residue_256': entry.get('base', 0) % 256}
                   for entry in caller['allocations']]
    payload = {'schema': _CACHE, 'program': pipeline.description['identity'],
               'executable': pipeline.executable_hash, 'pins': pipeline.pins_hash,
               'backend': sha256(Path(mlir_nvvm.__file__).read_bytes()),
               'target': pipeline.device, 'profile': pipeline.profile,
               'arguments': caller['arguments'], 'allocations': allocations,
               'precision': context.precision, 'operands': context.operands,
               'scope': context.scope, 'hardware': context.hardware}
    return sha256(encoded(payload))


def _score(samples):
    if (not isinstance(samples, list) or not samples
            or any(type(sample) not in (int, float) or not math.isfinite(sample) or sample <= 0
                   for sample in samples)):
        return None
    return median(samples)


def _evidence(cache, key):
    if cache is None:
        return ()
    path = Path(cache) / (key + '.json')
    try:
        evidence = json.loads(path.read_text())
    except (OSError, ValueError):
        return ()
    if (not isinstance(evidence, dict) or evidence.get('schema') != _CACHE
            or evidence.get('key') != key or not isinstance(evidence.get('candidates'), list)):
        return ()
    return tuple(entry for entry in evidence['candidates'] if isinstance(entry, dict)
                 and entry.get('protocol') == 'checked-complete-device'
                 and isinstance(entry.get('identity'), str) and isinstance(entry.get('proposal'), dict)
                 and _score(entry.get('samples_ms')) is not None and _current_receipts(entry.get('receipts')))


def cached_choice(evidence, alternatives):
    viable = {alt.identity: alt for alt in alternatives}
    ranked = []
    for entry in evidence:
        identity = entry['identity']
        score = _score(entry['samples_ms'])
        if identity not in viable or score is None:
            continue
        if entry['proposal'] != viable[identity].proposal:
            continue
        ranked.append((score, identity))
    return viable[min(ranked)[1]] if ranked else None


def _current_receipts(receipts):
    if not isinstance(receipts, list) or not receipts:
        return False
    for receipt in receipts:
        if (not isinstance(receipt, dict) or set(receipt) != {'path', 'sha256'}
                or not isinstance(receipt['path'], str) or not isinstance(receipt['sha256'], str)):
            return False
        try:
            if sha256(Path(receipt['path']).read_bytes()) != receipt['sha256']:
                return False
        except OSError:
            return False
    return True


def _checked_context_key(pipeline, caller, context):
    if not pipeline.validate_caller(caller):
        raise Rejected('reduction planning caller rejected')
    if context.hardware is not None and context.hardware['profile'] != pipeline.profile:
        raise Rejected('reduction tuning hardware profile differs from the caller target')
    return context_key(pipeline, caller, context)


def alternatives(pipeline, caller, context, *, cache=None, agent=None):
    """Check proposed routes, retaining refusals even when none are legal."""
    key = _checked_context_key(pipeline, caller, context)
    if context.precision == SOURCE:
        staged = bind(pipeline, caller, _STAGED, context)
        return key, (staged,), (), ()
    sites = inspect_sites(pipeline)
    suggested = tuple(islice(agent(sites), 64)) if agent is not None else ()
    evidence = _evidence(cache, key) if context.hardware is not None else ()
    candidates = [*propose(pipeline), *suggested, *(item['proposal'] for item in evidence)]
    viable, refusals, seen = [], [], set()
    for draft in candidates:
        signature = sha256(encoded(draft))
        if signature in seen:
            continue
        seen.add(signature)
        try:
            viable.append(bind(pipeline, caller, draft, context))
        except (Rejected, KeyError, TypeError) as refused:
            refusals.append((draft, str(refused)))
    return key, tuple(viable), tuple(refusals), evidence


def plan(pipeline, caller, *, context=PlacementContext(), cache=None, agent=None, override=None):
    """Choose a legal complete schedule for the current specialization."""
    if override is not None:
        key = _checked_context_key(pipeline, caller, context)
        selected = bind(pipeline, caller, override, context)
        return PlacementSelection(selected, (selected,), (), context, key, False)
    key, viable, refusals, evidence = alternatives(pipeline, caller, context, cache=cache, agent=agent)
    if not viable:
        raise Rejected('no legal reduction placement implements the requested TF32 RNE precision')
    cached = cached_choice(evidence, viable)
    selected = cached or next((entry for entry in viable if entry.kind in (
        'wide-ordered-column-batchnorm', 'direct-staged')), viable[0])
    return PlacementSelection(selected, viable, refusals, context, key, cached is not None)


# ---------------------------------------------------------------------------
# kcert.Session-native external placement discovery & application
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SessionPlacementCandidate:
    """Untrusted placement candidate discovered from a `kcert.Session`.

    Must be checked through `apply_session_placement()` -> `session.lower()`,
    which runs the sealed Coq checker and records the verified step in
    `session.recipe()`.
    """

    family: str
    variant: str
    stages: tuple[str, ...]
    recommended_params: dict[str, Any]
    default_policy: str = "exact"


def _default_policy_for_match(family: str, variant: str) -> str:
    from kcert.subgraphs import SUBGRAPH_REGISTRY

    if family == "cta.stable_row" and variant != "tail":
        return RNE
    if family == "contraction.strided_leaf" and variant in ("wide_pointwise", "compact_volume"):
        return "a100-tf32-mma/v1"
    spec = SUBGRAPH_REGISTRY.get(family)
    return spec.default_policy if spec is not None else "exact"


def discover_session_placements(
    session: Session,
    *,
    families: Sequence[str] | None = None,
) -> list[SessionPlacementCandidate]:
    """Discover candidate multi-stage or single-stage placements for a `kcert.Session`.

    Strictly external to `kcert/` and strictly untrusted: backed by
    `kcert.subgraphs.discover_subgraphs(session)`. Every returned candidate
    must still be verified via `apply_session_placement(session, candidate)`.
    """
    from kcert.subgraphs import discover_subgraphs

    allowed_families = set(families) if families is not None else None
    candidates: list[SessionPlacementCandidate] = []
    for match in discover_subgraphs(session):
        if allowed_families is not None and match.family not in allowed_families:
            continue
        candidates.append(
            SessionPlacementCandidate(
                family=match.family,
                variant=match.variant,
                stages=tuple(match.stages),
                recommended_params=dict(match.inferred_params),
                default_policy=_default_policy_for_match(match.family, match.variant),
            )
        )
    return candidates


def apply_session_placement(
    session: Session,
    candidate: SessionPlacementCandidate | SubgraphMatch,
    *,
    names: Sequence[str] | None = None,
    policy: str | None = None,
    **overrides: Any,
) -> Session:
    """Apply a discovered placement candidate to an immutable `kcert.Session`.

    Delegates directly to `session.lower(candidate.stages, candidate.family, ...)`
    so the sealed Coq core validates the lowering and records it in the
    returned Session's `.recipe()`.
    """
    base = (
        candidate.recommended_params
        if isinstance(candidate, SessionPlacementCandidate)
        else candidate.inferred_params
    )
    params: dict[str, Any] = dict(base)
    params.update(overrides)
    if (
        candidate.variant
        and "variant" not in params
        and "mode" not in params
        and "kind" not in params
    ):
        params["variant"] = candidate.variant
    return session.lower(
        candidate.stages,
        candidate.family,
        names=names,
        policy=policy,
        **params,
    )

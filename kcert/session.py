"""Immutable KCert Session API (kcert.session/v1)."""
from __future__ import annotations

from contextlib import nullcontext
import copy
import os
from pathlib import Path
from typing import Any, Sequence

from runtime.toolchain import PINS as DEFAULT_PINS, ROOT

from kcert.build import BuildReceipt, build_session
from kcert.contract import load_json_or_dict, normalize_program_contract
from kcert.diagnostics import Rejected
from kcert.program import (
    LaunchShape,
    StageInfo,
    _analyze_stage_reads_writes,
    format_program_mlir,
    parse_program_mlir,
    parse_single_stage_mlir,
    resolve_buffer_info,
)
from kcert.recipe import build_recipe, cached_file_sha256, load_recipe, sha256_json, verify_blob
from kcert.subgraphs import SUBGRAPH_REGISTRY, validate_and_resolve_subgraph
from kcert.synthesize import EXPANDERS, SYNTHESIZERS

# Fusion families whose candidates the worker checks under another family's request.
_WIRE_FUSION_FAMILY = {"inline_producer": "same_index"}

# Budgeted 1 -> 1 source steps whose budget composes additively with a later lowering's
# (`numerical_stage_refines_trans`); the summary relation names both (#1618).
_CHAINED_STEP_POLICIES = frozenset({"tf32-rna/v1", "fp32-collapse-tf32-conv/v1"})
from kcert.synthesize.expand import _next_buffer_name, _next_internal_alloc_id
from kcert.worker import WorkerClient, shared_worker

_BF16_MMA_PREMISES = {
    ("a100@v0", "a100-mma-f32-bf16-m16n8k16-envelope/v1"): "a100_mma_bf16_numerical_conformance",
    ("h100@v0", "h100-wgmma-f32-bf16-m64n8k16-envelope/v1"): "h100_wgmma_bf16_numerical_conformance",
    ("h100@v0", "h100-wgmma-f32-e4m3-m64n8k32-envelope/v1"): "h100_wgmma_e4m3_numerical_conformance",
}
_CHECKED_NATIVE_POLICIES = ("bf16-dot-native/v1", "fp8-block-gemm-native/v1")


def _default_core_executable() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env).resolve()
    bundled = Path(__file__).resolve().parent / "_bin" / "source_core"
    if bundled.is_file():
        return bundled
    native = ROOT / "outputs/public-native/source_core"
    if native.exists():
        return native
    return ROOT / "outputs/public/source_core"


DEFAULT_CORE = _default_core_executable()


def _map_pass_params(pass_name: str, params: dict[str, Any]) -> tuple[list[int], list[str], int]:
    """Map ergonomic keyword parameters to KCert's typed (integers, strings, version)."""
    remaining = dict(params)
    version = int(remaining.pop("version", 1))
    if "integers" in remaining or "strings" in remaining:
        ints = [int(x) for x in remaining.pop("integers", [])]
        strs = [str(x) for x in remaining.pop("strings", [])]
        if remaining:
            raise Rejected(
                f"Unexpected parameters for {pass_name}: {sorted(remaining)}",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": f"Unknown params: {sorted(remaining)}"},
            )
        return ints, strs, version

    ints: list[int] = []
    strs: list[str] = []

    if pass_name == "loop.parallelize":
        if "grid" not in remaining or "block" not in remaining:
            raise Rejected(
                "loop.parallelize requires grid= and block= parameters",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Missing grid or block"},
            )
        ints = [int(remaining.pop("grid")), int(remaining.pop("block"))]
    elif pass_name == "loop.vectorize":
        if "width" not in remaining:
            raise Rejected(
                "loop.vectorize requires width= parameter",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Missing width"},
            )
        ints = [int(remaining.pop("width"))]
    elif pass_name == "loop.unroll_hint":
        if "count" not in remaining:
            raise Rejected(
                "loop.unroll_hint requires count= parameter",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Missing count"},
            )
        ints = [int(remaining.pop("count"))]
    elif pass_name in ("loop.tile_serial", "loop.tile_ordered"):
        if "tile" in remaining and "size" in remaining:
            raise Rejected(
                f"{pass_name} accepts either tile= or size=, not both",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Both tile and size provided"},
            )
        tile = remaining.pop("tile", None) if "tile" in remaining else remaining.pop("size", None)
        if tile is None:
            raise Rejected(f"{pass_name} requires tile= or size= parameter", code="invalid_params")
        ints = [int(x) for x in tile] if isinstance(tile, (list, tuple)) else [int(tile)]
    elif pass_name == "loop.map_group_pipeline":
        # integers = [threads, staged input position, pad width] (#1639); sites (at=) name the row loop.
        if "threads" not in remaining:
            raise Rejected(
                "loop.map_group_pipeline requires threads= parameter",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Missing threads"},
            )
        ints = [int(remaining.pop("threads")), int(remaining.pop("staged", 0)), int(remaining.pop("pad", 0))]
    elif pass_name.startswith("loop.map_output_folds"):
        for k in ("groups", "block", "tiles"):
            if k in remaining:
                ints.append(int(remaining.pop(k)))
    elif pass_name == "contraction.tf32_wgmma":
        if "grid" in remaining:
            ints.append(int(remaining.pop("grid")))
        if "k_unroll" in remaining:
            ints.append(int(remaining.pop("k_unroll")))
        if "variant" in remaining:
            strs.append(str(remaining.pop("variant")))
    elif pass_name == "memory.cache_hint":
        hints = remaining.pop("hints", None)
        if hints is None:
            raise Rejected(
                "memory.cache_hint requires hints= or strings= parameter",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": "Missing hints"},
            )
        strs = [str(x) for x in hints] if isinstance(hints, (list, tuple)) else [str(hints)]
    elif pass_name.startswith("contraction."):
        tile = remaining.pop("tile", None)
        if tile is not None:
            ints.extend([int(x) for x in tile] if isinstance(tile, (list, tuple)) else [int(tile)])
        if "grid" in remaining:
            ints.append(int(remaining.pop("grid")))
        if "block" in remaining:
            ints.append(int(remaining.pop("block")))
        if "variant" in remaining:
            strs.append(str(remaining.pop("variant")))

    if remaining:
        raise Rejected(
            f"Unsupported parameters for {pass_name}: {sorted(remaining)}",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "detail": f"Unknown params {sorted(remaining)} for {pass_name}"},
        )
    return ints, strs, version


_SLICE_ONLY_SYMBOL_VARIANTS = frozenset({
    "conv_nhwc_splitk", "nhwc_bn_stats", "krsc_pack", "stem_im2col",
    "direct_rne", "direct_rne_epilogue", "weight_stream_rne",
})


def _wire_subgraph_program(
    program_ir: dict[str, Any],
    contract: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    variant: str,
    *,
    sep_set: frozenset[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Wire payload for `check-subgraph-lower`: omits bulky `emission`/`description`/`launch`/`labels`
    from non-slice stages, and for non-discarding single-stage variants only transmits the slice's
    symbols and separations so repeated subgraph lowerings stay O(1) in MLIR & separation size."""
    slice_only = variant in _SLICE_ONLY_SYMBOL_VARIANTS and len(slice_stages) == 1
    drop_keys = (
        ("emission", "description", "launch", "labels", "schedule")
        if slice_only else ("emission", "description", "launch", "labels")
    )
    slice_ids = {st["id"] for st in slice_stages}
    slim_stages = []
    for st in program_ir["stages"]:
        if st["id"] in slice_ids:
            slim_stages.append(st)
        else:
            slim_stages.append({k: v for k, v in st.items() if k not in drop_keys})
    if slice_only:
        needed_syms = {st["symbol"] for st in slice_stages if "symbol" in st}
        symbols = {k: v for k, v in program_ir["symbols"].items() if k in needed_syms}
        bufs = program_ir["buffers"]
        slice_pub: set[int] = set()
        for st in slice_stages:
            for a in st.get("args", ()):
                if a.get("kind") == "buffer":
                    b_idx = int(a["buf"])
                    while 0 <= b_idx < len(bufs) and bufs[b_idx].get("kind") == "subview":
                        b_idx = int(bufs[b_idx]["base"])
                    if 0 <= b_idx < len(bufs) and bufs[b_idx].get("kind") == "public":
                        slice_pub.add(int(bufs[b_idx]["param"]))
        if sep_set is not None:
            sorted_pub = sorted(slice_pub)
            separations = [
                [a, b]
                for i, a in enumerate(sorted_pub)
                for b in sorted_pub[i + 1 :]
                if (a, b) in sep_set
            ]
        else:
            separations = [
                pair for pair in contract["separations"]
                if pair[0] in slice_pub and pair[1] in slice_pub
            ]
    else:
        symbols = program_ir["symbols"]
        separations = contract["separations"]
    return {
        "public_arity": program_ir["public_arity"],
        "buffers": program_ir["buffers"],
        "public_buffers": contract["buffers"],
        "scalars": contract["scalars"],
        "separations": separations,
        "values": contract.get("values", []),
        "stages": slim_stages,
        "symbols": symbols,
    }


def _wire_program_payload(program_ir: dict[str, Any], contract: dict[str, Any]) -> dict[str, Any]:
    return {
        "public_arity": program_ir["public_arity"],
        "buffers": program_ir["buffers"],
        "public_buffers": contract["buffers"],
        "scalars": contract["scalars"],
        "separations": contract["separations"],
        "values": contract.get("values", []),
        "stages": program_ir["stages"],
        "symbols": program_ir["symbols"],
    }


def _wire_single_stage_program(
    program_ir: dict[str, Any],
    contract: dict[str, Any],
    stage_id: str,
    *,
    stage_index: dict[str, int] | None = None,
    sep_set: frozenset[tuple[int, int]] | None = None,
    pub_buf_by_arg: dict[int, dict[str, Any]] | None = None,
    scalar_by_arg: dict[int, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Project a full program IR down to a self-contained 1-stage wire payload for
    single-stage operations (`check-stage-pass`, `emit-stage`).

    Preserves exact Coq `derive_stage_contract`, `derive_stage_values_clauses`,
    and `admit_stage` semantics in O(|stage_args|^2) instead of O(|program|).
    """
    stages = program_ir["stages"]
    if stage_index is not None:
        idx = stage_index.get(stage_id)
        st = stages[idx] if idx is not None else None
    else:
        st = next((s for s in stages if s["id"] == stage_id), None)
    if st is None:
        return {
            "public_arity": program_ir["public_arity"],
            "buffers": [],
            "public_buffers": [],
            "scalars": [],
            "separations": [],
            "values": [],
            "stages": [],
            "symbols": {},
        }
    if st.get("kind") == "native_launch":
        return {
            "public_arity": program_ir["public_arity"],
            "buffers": [],
            "public_buffers": [],
            "scalars": [],
            "separations": [],
            "values": [],
            "stages": [st],
            "symbols": {},
        }

    all_bufs = program_ir["buffers"]

    def _root(buf: int) -> int:
        while all_bufs[buf]["kind"] == "subview":
            buf = all_bufs[buf]["base"]
        return buf

    # Premise forwarding through a weight permutation (Program.derive_stage_values_clauses) reads the
    # stages that write an internal buffer this stage takes. Keep every such writer (in program order,
    # with its symbol) so the projected payload forwards exactly what the full program forwards; without
    # value premises nothing is forwarded and the payload is the stage alone.
    included = [st]
    if contract.get("values"):
        internal_roots = {
            _root(a["buf"]) for a in st["args"]
            if a["kind"] == "buffer" and all_bufs[_root(a["buf"])]["kind"] == "internal"
        }
        if internal_roots:
            def _writes_root(s: dict[str, Any]) -> bool:
                args = s.get("args", ())
                return any(
                    0 <= p < len(args) and args[p]["kind"] == "buffer" and _root(args[p]["buf"]) in internal_roots
                    for p in s.get("writes", ())
                )
            included = [
                s for s in stages
                if s is st or (s.get("kind") != "native_launch" and "symbol" in s and _writes_root(s))
            ]

    needed_bufs: set[int] = set()
    ref_scalar_params: set[int] = set()
    for a in (a for s in included for a in s["args"]):
        if a["kind"] == "buffer":
            cur = a["buf"]
            while cur not in needed_bufs:
                needed_bufs.add(cur)
                b = all_bufs[cur]
                if b["kind"] == "subview":
                    cur = b["base"]
                else:
                    break
        elif (a["kind"] == "index" and a["index_kind"] in ("arg", "scaled")) or a["kind"] == "float":
            ref_scalar_params.add(int(a["param"]))

    # Preserve ascending buffer index order so subview base < subview idx holds.
    sorted_buf_ids = sorted(needed_bufs)
    old_to_new = {old_id: new_id for new_id, old_id in enumerate(sorted_buf_ids)}
    proj_buffers: list[dict[str, Any]] = []
    ref_pub_params: set[int] = set()
    for old_id in sorted_buf_ids:
        b = all_bufs[old_id]
        if b["kind"] == "subview":
            nb = dict(b)
            nb["base"] = old_to_new[b["base"]]
            proj_buffers.append(nb)
        else:
            if b["kind"] == "public":
                ref_pub_params.add(int(b["param"]))
            proj_buffers.append(b)

    def _project(s: dict[str, Any]) -> dict[str, Any]:
        ps = dict(s)
        ps["args"] = [
            {"kind": "buffer", "buf": old_to_new[a["buf"]]} if a["kind"] == "buffer" else a
            for a in s["args"]
        ]
        return ps

    if pub_buf_by_arg is not None:
        proj_pub_bufs = [pub_buf_by_arg[p] for p in sorted(ref_pub_params) if p in pub_buf_by_arg]
    else:
        proj_pub_bufs = [b for b in contract["buffers"] if int(b["argument"]) in ref_pub_params]

    if scalar_by_arg is not None:
        proj_scalars = [scalar_by_arg[p] for p in sorted(ref_scalar_params) if p in scalar_by_arg]
    else:
        proj_scalars = [s for s in contract["scalars"] if int(s["argument"]) in ref_scalar_params]

    if sep_set is not None:
        pub_list = sorted(ref_pub_params)
        proj_seps: list[list[int]] = []
        for i, a in enumerate(pub_list):
            for b in pub_list[i + 1 :]:
                if (a, b) in sep_set:
                    proj_seps.append([a, b])
    else:
        proj_seps = [
            pair for pair in contract["separations"]
            if int(pair[0]) in ref_pub_params and int(pair[1]) in ref_pub_params
        ]

    raw_values = contract.get("values", [])
    proj_values = (
        [v for v in raw_values if int(v["argument"]) in ref_pub_params]
        if raw_values
        else []
    )
    return {
        "public_arity": program_ir["public_arity"],
        "buffers": proj_buffers,
        "public_buffers": proj_pub_bufs,
        "scalars": proj_scalars,
        "separations": proj_seps,
        "values": proj_values,
        "stages": [_project(s) for s in included],
        "symbols": {s["symbol"]: program_ir["symbols"][s["symbol"]] for s in included},
    }


def _stage_infos_from_worker(program_ir: dict[str, Any], worker_stages: list[dict[str, Any]]) -> tuple[StageInfo, ...]:
    buffers = program_ir["buffers"]
    out: list[StageInfo] = []
    for st_ir, ws in zip(program_ir["stages"], worker_stages):
        reads = tuple(
            buffers[st_ir["args"][p]["buf"]]["name"]
            for p in st_ir["reads"]
            if p < len(st_ir["args"]) and st_ir["args"][p]["kind"] == "buffer"
        )
        writes = tuple(
            buffers[st_ir["args"][p]["buf"]]["name"]
            for p in st_ir["writes"]
            if p < len(st_ir["args"]) and st_ir["args"][p]["kind"] == "buffer"
        )
        l = ws.get("launch")
        launch = (
            LaunchShape(
                grid=tuple(int(x) for x in l["grid"]),
                block=tuple(int(x) for x in l["block"]),
                dynamic_smem=int(l["dynamic_smem"]),
            )
            if isinstance(l, dict)
            else None
        )
        out.append(
            StageInfo(
                id=ws["id"],
                symbol=ws["symbol"],
                state=ws["state"],
                policy=ws["policy"],
                reads=reads,
                writes=writes,
                dead=bool(ws["dead"]),
                launch=launch,
                stage_identity=ws["stage_identity"],
            )
        )
    return tuple(out)


def _operand_ids(operations: list[dict[str, Any]]) -> set[Any]:
    """Every SSA id used as an operand in ``operations`` (nested regions included)."""
    out: set[Any] = set()
    for op in operations:
        for operand in op.get("operands", []):
            out.add(operand[0])
        for region in op.get("regions", []):
            out |= _operand_ids(region.get("operations", []))
    return out


# Floor of the per-request timeout for emit-stage requests (seconds); see Session._emit_answer.
_EMIT_REQUEST_TIMEOUT = 600.0


# The emission labels accepted by Session; every other label is unconditionally refused.
# The occupancy hint adds one scheduling attribute (nvvm.minctasm) to the text and no instruction.
# "async-sync-proved": the synchronisation of an async composite is proved, its arithmetic
# is trusted printer text; it is accepted, and always reported apart from "proved".
# "backend-proved": TileKernelIR-to-backend lowering, lifecycle/port/geometry safety, and HBM
# write-set containment are proved, while bounded source-to-TileKernelIR lowering is validated
# structurally + by simulator/hardware benchmarks; reported apart from end-to-end "proved".
VERIFIED_ASSURANCE = frozenset({"proved", "general", "proved+occupancy-hint", "general+occupancy-hint",
                                "async-sync-proved", "async-sync-proved+occupancy-hint",
                                "backend-proved"})


class Session:
    """Immutable verified compilation session for L1, L2, and L3 programs."""

    def __init__(
        self,
        mlir: bytes | str | Path,
        contract: dict[str, Any] | Path | str,
        *,
        witness: dict[str, Any] | Path | str | None = None,
        target: str = "h100@v0",
        device: str = "cuda:0",
        allowed_policies: tuple[str, ...] = ("exact",),
        executable: Path | str = DEFAULT_CORE,
        pins: Path | str = DEFAULT_PINS,
        request_timeout: float = 60.0,
        cache_capacity: int | None = None,
        _worker: WorkerClient | None = None,
    ) -> None:
        self._executable = Path(executable).resolve()
        self._pins = Path(pins).resolve()
        self._target = str(target)
        self._device = str(device)
        self._allowed_policies = tuple(str(p) for p in allowed_policies)
        self._request_timeout = float(request_timeout)
        self._worker = (
            _worker
            if _worker is not None
            else shared_worker(self._executable, timeout=self._request_timeout, cache_capacity=cache_capacity)
        )
        self._compiler_sha256 = cached_file_sha256(self._executable)
        self._pins_sha256 = cached_file_sha256(self._pins)

        raw_contract = load_json_or_dict(contract)
        scalar_bounds: dict[int, tuple[int, int]] = {}
        seen_scalars: set[int] = set()
        for entry in raw_contract.get("scalars", []) if isinstance(raw_contract, dict) else []:
            if isinstance(entry, dict) and {"argument", "lower", "upper"} <= entry.keys():
                try:
                    arg_i = int(entry["argument"])
                    lo_i = int(entry["lower"])
                    hi_i = int(entry["upper"])
                except (TypeError, ValueError):
                    continue
                if arg_i in seen_scalars:
                    scalar_bounds.pop(arg_i, None)
                else:
                    seen_scalars.add(arg_i)
                    if lo_i <= hi_i:
                        scalar_bounds[arg_i] = (lo_i, hi_i)

        program_ir, norm_receipt = parse_program_mlir(
            mlir, pins_path=self._pins, scalar_bounds=scalar_bounds
        )
        norm_contract = normalize_program_contract(raw_contract, program_ir["public_params"])
        prog_witness = load_json_or_dict(witness) if witness is not None else None

        self._initial_program = copy.deepcopy(program_ir)
        self._program = copy.deepcopy(program_ir)
        self._contract = norm_contract
        self._sep_set: frozenset[tuple[int, int]] = frozenset(
            (min(int(a), int(b)), max(int(a), int(b))) for a, b in norm_contract["separations"]
        )
        self._pub_buf_by_arg: dict[int, dict[str, Any]] = {
            int(b["argument"]): b for b in norm_contract["buffers"]
        }
        self._scalar_by_arg: dict[int, dict[str, Any]] = {
            int(s["argument"]): s for s in norm_contract["scalars"]
        }
        self._stage_index: dict[str, int] = {
            st["id"]: i for i, st in enumerate(self._program["stages"])
        }
        self._witness = prog_witness
        self._explicit_witness = witness is not None
        self._norm_receipt = norm_receipt
        self._generation = 0
        self._steps: tuple[dict[str, Any], ...] = ()
        self._blobs: dict[str, Any] = {}

        # Admit generation-0 program via sealed Coq worker
        admit = self._admit_current()
        self._problem_identity: str = admit["problem_identity"]
        self._build_identity: str = admit["build_identity"]
        self._worker_stages: tuple[dict[str, Any], ...] = tuple(admit["stages"])
        self._stage_infos: tuple[StageInfo, ...] = _stage_infos_from_worker(self._program, admit["stages"])
        self._candidate_identity: str = sha256_json(
            {
                "problem_identity": self._problem_identity,
                "stage_identities": [s.stage_identity for s in self._stage_infos],
                "stage_ids": [s.id for s in self._stage_infos],
            }
        )

    @classmethod
    def _derive(
        cls,
        parent: Session,
        *,
        next_program: dict[str, Any],
        next_worker_stages: list[dict[str, Any]],
        step: dict[str, Any],
        extra_blobs: dict[str, Any] | None = None,
    ) -> Session:
        child = object.__new__(cls)
        child._executable = parent._executable
        child._pins = parent._pins
        child._target = parent._target
        child._device = parent._device
        child._allowed_policies = parent._allowed_policies
        child._request_timeout = parent._request_timeout
        child._worker = parent._worker
        child._compiler_sha256 = parent._compiler_sha256
        child._pins_sha256 = parent._pins_sha256
        child._initial_program = parent._initial_program
        child._program = next_program
        child._contract = parent._contract
        child._sep_set = parent._sep_set
        child._pub_buf_by_arg = parent._pub_buf_by_arg
        child._scalar_by_arg = parent._scalar_by_arg
        child._stage_index = {st["id"]: i for i, st in enumerate(next_program["stages"])}
        child._witness = parent._witness
        child._explicit_witness = parent._explicit_witness
        child._norm_receipt = parent._norm_receipt
        child._problem_identity = parent._problem_identity
        child._build_identity = parent._build_identity
        child._generation = parent._generation + 1
        child._steps = parent._steps + (copy.deepcopy(step),)
        blobs = dict(parent._blobs)
        if extra_blobs:
            blobs.update(extra_blobs)
        child._blobs = blobs

        child._worker_stages = tuple(next_worker_stages)
        child._stage_infos = _stage_infos_from_worker(child._program, next_worker_stages)
        child._candidate_identity = sha256_json(
            {
                "problem_identity": child._problem_identity,
                "stage_identities": [s.stage_identity for s in child._stage_infos],
                "stage_ids": [s.id for s in child._stage_infos],
            }
        )
        return child

    def _attach_explicit_witness(
        self, req: dict[str, Any], *, program_ir: dict[str, Any] | None = None
    ) -> dict[str, Any]:
        if self._explicit_witness and self._witness is not None:
            req["witness"] = self._prepare_caller_with_internals(
                self._witness, program_ir=program_ir
            )
        return req

    def _admit_current(self) -> dict[str, Any]:
        req = self._attach_explicit_witness(
            {
                "operation": "admit-program",
                "profile": self._target,
                "device": self._device,
                "allowed_policies": list(self._allowed_policies),
                "program": _wire_program_payload(self._program, self._contract),
            }
        )
        return self._worker.request(req, timeout=self._request_timeout)

    # ------------------------------------------------------------------
    # Replay
    # ------------------------------------------------------------------
    @classmethod
    def replay(
        cls,
        mlir: bytes | str | Path,
        contract: dict[str, Any] | Path | str,
        recipe: dict[str, Any] | Path | str,
        *,
        witness: dict[str, Any] | Path | str | None = None,
        device: str = "cuda:0",
        executable: Path | str = DEFAULT_CORE,
        pins: Path | str = DEFAULT_PINS,
        request_timeout: float = 60.0,
        _worker: WorkerClient | None = None,
    ) -> Session:
        rec = load_recipe(recipe)
        cur = cls(
            mlir,
            contract,
            witness=witness,
            target=rec["target"],
            device=device,
            allowed_policies=tuple(rec.get("allowed_policies", ["exact"])),
            executable=executable,
            pins=pins,
            request_timeout=request_timeout,
            _worker=_worker,
        )
        if rec.get("problem_identity") and rec["problem_identity"] != cur.problem_identity:
            raise Rejected(
                "Replay problem_identity does not match input program/contract/target",
                code="replay_mismatch",
                diagnostic={
                    "code": "replay_mismatch",
                    "detail": f"Expected {rec['problem_identity']}, got {cur.problem_identity}",
                },
            )
        if rec.get("compiler_sha256") and rec["compiler_sha256"] != cur.compiler_sha256:
            raise Rejected(
                "Replay compiler_sha256 does not match active source_core binary",
                code="replay_mismatch",
                diagnostic={
                    "code": "replay_mismatch",
                    "detail": f"Expected compiler {rec['compiler_sha256']}, got {cur.compiler_sha256}",
                },
            )
        if rec.get("pins_sha256") and rec["pins_sha256"] != cur.pins_sha256:
            raise Rejected(
                "Replay pins_sha256 does not match active toolchain_pins.json",
                code="replay_mismatch",
                diagnostic={
                    "code": "replay_mismatch",
                    "detail": f"Expected pins {rec['pins_sha256']}, got {cur.pins_sha256}",
                },
            )
        blobs = rec.get("blobs", {})
        for step in rec["steps"]:
            op = step["op"]
            if op == "reorder":
                cur = cur.reorder(step["first"], step["second"])
            elif op == "prune_dead":
                cur = cur.prune_dead(step.get("stages"))
            elif op == "fuse" and "candidate_blobs" in step:
                cur = cur._fuse_inline_multi(
                    step["stages"][0],
                    list(step["stages"][1:]),
                    names=list(step["names"]),
                    candidates_ast=[verify_blob(blobs, d) for d in step["candidate_blobs"]],
                    fused_args_override=step.get("fused_args"),
                    precomputed_digests=list(step["candidate_blobs"]),
                )
            elif op == "fuse":
                blob_digest = step["candidate_blob"]
                cand_ast = verify_blob(blobs, blob_digest)
                modes = step.get("modes") or [step.get("mode")]
                cur = cur._fuse_pair(
                    step["stages"][0],
                    step["stages"][1],
                    via=step.get("via", "same_index"),
                    name=step["name"],
                    mode=modes[0] if modes else None,
                    candidate_ast=cand_ast,
                    fused_args_override=step.get("fused_args"),
                    precomputed_digest=blob_digest,
                )
            elif op == "drop_param":
                cur = cur.drop_param(
                    step["buffer"],
                    names=list(step["names"]),
                    candidates_ast=[verify_blob(blobs, d) for d in step["candidate_blobs"]],
                    precomputed_digests=list(step["candidate_blobs"]),
                )
            elif op == "expand":
                blob_digests = list(step["candidate_blobs"])
                names = list(step["names"])
                cand_args = step["candidate_args"]
                cand_reads = step.get("candidate_reads")
                cand_writes = step.get("candidate_writes")
                candidates: list[dict[str, Any]] = []
                for idx_c, (c_name, d, c_args) in enumerate(zip(names, blob_digests, cand_args)):
                    c_ast = verify_blob(blobs, d)
                    c_ast = copy.deepcopy(c_ast)
                    if step["via"] != "round_tf32_rna":  # keeps the original kernel symbol (#1618)
                        c_ast["kernel_symbol"] = c_name
                    if cand_reads is not None and cand_writes is not None:
                        r_list, w_list = list(cand_reads[idx_c]), list(cand_writes[idx_c])
                    else:
                        r_list, w_list = _analyze_stage_reads_writes(c_ast)
                    candidates.append(
                        {
                            "id": c_name,
                            "symbol": c_name,
                            "candidate": c_ast,
                            "args": copy.deepcopy(c_args),
                            "reads": r_list,
                            "writes": w_list,
                        }
                    )
                cur = cur._expand_checked(
                    stage=step["stage"],
                    via=step["via"],
                    policy=step["policy"],
                    checked_params=copy.deepcopy(step.get("params", {})),
                    new_buffers=copy.deepcopy(step.get("new_buffers", [])),
                    candidates=candidates,
                    precomputed_digests=blob_digests,
                    span=int(step.get("span", 1)),
                )
            elif op == "lower":
                stages = step["stages"]
                if "family" in step:
                    params = copy.deepcopy(step.get("params", {}))
                    cur = cur.lower(
                        stages,
                        step["family"],
                        names=step.get("names"),
                        policy=step.get("policy"),
                        version=step.get("version", 1),
                        **params,
                    )
                else:
                    if len(stages) != 1:
                        raise Rejected("Single-pass lower step expects exactly 1 stage", code="invalid_recipe")
                    params = copy.deepcopy(step.get("params", {}))
                    cur = cur.lower(
                        stages[0],
                        step["pass"],
                        at=step.get("sites"),
                        policy=step.get("policy"),
                        version=step.get("version", 1),
                        **params,
                    )
            else:
                raise Rejected(f"Unknown recipe step op {op!r}", code="invalid_recipe")
        return cur

    # ------------------------------------------------------------------
    # Layer 1: Source-to-Source Graph Rewrites (Serial -> Serial)
    # ------------------------------------------------------------------
    def reorder(self, first: str, second: str) -> Session:
        req = self._attach_explicit_witness(
            {
                "operation": "check-graph-rewrite",
                "rewrite": "reorder",
                "profile": self._target,
                "device": self._device,
                "program": _wire_program_payload(self._program, self._contract),
                "first": first,
                "second": second,
            }
        )
        self._worker.request(req, timeout=self._request_timeout)
        next_prog = dict(self._program)
        st_list = list(self._program["stages"])
        i1 = next(i for i, s in enumerate(st_list) if s["id"] == first)
        i2 = next(i for i, s in enumerate(st_list) if s["id"] == second)
        st_list[i1], st_list[i2] = st_list[i2], st_list[i1]
        next_prog["stages"] = st_list
        next_ws = list(self._worker_stages)
        next_ws[i1], next_ws[i2] = next_ws[i2], next_ws[i1]
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={"op": "reorder", "first": first, "second": second},
        )

    def drop_param(
        self,
        buffer: str,
        *,
        names: Sequence[str] | None = None,
        candidates_ast: list[dict[str, Any]] | None = None,
        precomputed_digests: list[str] | None = None,
    ) -> Session:
        """Remove the internal buffer ``buffer`` from every stage that binds it but never reads or writes it.

        Each such stage keeps its id and body; its parameters bound to ``buffer`` (and their arguments) are removed.
        Checked by Coq's ``program_drop_param_check`` (core/ProgramDropParam.v); relation ``bitwise/v1``. Afterwards
        no stage binds the buffer, so the launch glue does not reserve it (e.g. the intermediate of an unguarded
        ``fuse(..., via="inline_producer")``).
        """
        bufs = self._program["buffers"]
        k = next((i for i, b in enumerate(bufs) if b.get("name") == buffer), None)
        if k is None:
            raise Rejected(f"Unknown buffer {buffer!r}", code="unknown_buffer",
                           diagnostic={"code": "unknown_buffer", "buffer": buffer})
        if bufs[k].get("kind") != "internal":
            raise Rejected(f"Buffer {buffer!r} is not internal", code="template_refused",
                           diagnostic={"code": "template_refused", "family": "drop_param", "buffer": buffer})
        stages = self._program["stages"]
        binders = [i for i, st in enumerate(stages)
                   if any(a.get("kind") == "buffer" and a.get("buf") == k for a in st.get("args", []))]
        if not binders:
            raise Rejected(f"No stage binds {buffer!r}", code="template_refused",
                           diagnostic={"code": "template_refused", "family": "drop_param", "buffer": buffer})
        lowered = [stages[i]["id"] for i in binders if stages[i].get("kind") == "native_launch" or stages[i].get("schedule")]
        if lowered:
            raise Rejected("drop_param requires serial (unlowered) stages", code="already_lowered",
                           diagnostic={"code": "already_lowered", "stages": lowered})
        if names is None:
            names = [f"{stages[i]['symbol']}_d{k}" for i in binders]
        names = list(names)
        entries = []
        cands = []
        for n, i in enumerate(binders):
            st = stages[i]
            keep = [not (a.get("kind") == "buffer" and a.get("buf") == k) for a in st["args"]]
            if candidates_ast is None:
                src = self._program["symbols"][st["symbol"]]
                dropped = {p[0] for p, kp in zip(src["parameters"], keep) if not kp}
                used = _operand_ids(src["body"]["operations"]) & dropped
                if used:
                    raise Rejected(
                        f"Stage {st['id']!r} still uses {buffer!r}",
                        code="template_refused",
                        diagnostic={"code": "template_refused", "family": "drop_param", "reason": "buffer_used",
                                    "stage": st["id"], "buffer": buffer,
                                    "detail": "a stage that binds the buffer reads or writes it (a guarded inline "
                                              "consumer loads it in its else branch)"},
                    )
                cand = copy.deepcopy(src)
                cand["parameters"] = [p for p, kp in zip(cand["parameters"], keep) if kp]
                cand["body"]["arguments"] = [p for p, kp in zip(cand["body"]["arguments"], keep) if kp]
            else:
                cand = copy.deepcopy(candidates_ast[n])
            cand["kernel_symbol"] = names[n]
            args = [copy.deepcopy(a) for a, kp in zip(st["args"], keep) if kp]
            reads, writes = _analyze_stage_reads_writes(cand)
            entries.append({"stage": st["id"], "name": names[n], "candidate": cand, "args": args,
                            "reads": reads, "writes": writes})
            cands.append((i, cand, args, reads, writes))
        req = self._attach_explicit_witness(
            {
                "operation": "check-graph-rewrite",
                "rewrite": "drop_param",
                "profile": self._target,
                "device": self._device,
                "program": _wire_program_payload(self._program, self._contract),
                "buffer": k,
                "stages": entries,
            }
        )
        ans = self._worker.request(req, timeout=self._request_timeout)
        digests = (list(precomputed_digests) if precomputed_digests is not None
                   else [sha256_json(c) for _, c, _, _, _ in cands])
        next_prog = dict(self._program)
        next_prog["symbols"] = dict(self._program["symbols"])
        next_prog["stages"] = list(self._program["stages"])
        next_ws = [dict(w) for w in self._worker_stages]
        for (i, cand, args, reads, writes), name, info in zip(cands, names, ans["stages"]):
            next_prog["symbols"][name] = cand
            old = next_prog["stages"][i]
            next_prog["stages"][i] = {**old, "symbol": name, "args": args, "reads": reads, "writes": writes,
                                      "schedule": [], "labels": info.get("labels", old.get("labels", {}))}
            w = next_ws[i]
            w.update({"symbol": name, "stage_identity": info["stage_identity"],
                      "derived_contract": info["derived_contract"],
                      "labels": info.get("labels", {}),
                      "description": info["description"]})
        for w, dflag, prods in zip(next_ws, ans["dead_flags"], ans["producers"]):
            w["dead"] = bool(dflag)
            w["producers"] = prods
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={"op": "drop_param", "buffer": buffer, "names": names, "candidate_blobs": digests},
            extra_blobs={d: c for d, (_, c, _, _, _) in zip(digests, cands)},
        )

    def prune_dead(self, stages: Sequence[str] | None = None) -> Session:
        req: dict[str, Any] = {
            "operation": "check-graph-rewrite",
            "rewrite": "prune_dead",
            "profile": self._target,
            "device": self._device,
            "program": _wire_program_payload(self._program, self._contract),
        }
        if stages is not None:
            req["stages"] = list(stages)
        self._attach_explicit_witness(req)
        ans = self._worker.request(req, timeout=self._request_timeout)
        pruned = list(ans["pruned"])
        if not pruned:
            return self
        pruned_set = set(pruned)
        next_prog = dict(self._program)
        next_prog["stages"] = [s for s in self._program["stages"] if s["id"] not in pruned_set]
        next_ws = [dict(w) for w in self._worker_stages if w["id"] not in pruned_set]
        for w, dflag in zip(next_ws, ans["dead_flags"]):
            w["dead"] = bool(dflag)
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={"op": "prune_dead", "stages": pruned},
        )

    def _infer_fuse_intermediate_and_mode(
        self,
        st_a: dict[str, Any],
        st_b: dict[str, Any],
        later_stages: list[dict[str, Any]],
        requested_mode: str | None,
    ) -> tuple[int, int, str]:
        """Find (consumer_param_pos, intermediate_buf_id, mode) for fusing st_a -> st_b."""
        written_a = [
            st_a["args"][p]["buf"]
            for p in st_a["writes"]
            if p < len(st_a["args"]) and st_a["args"][p]["kind"] == "buffer"
        ]
        read_b_pairs = [
            (p, st_b["args"][p]["buf"])
            for p in st_b["reads"]
            if p < len(st_b["args"]) and st_b["args"][p]["kind"] == "buffer"
        ]
        written_b = [
            st_b["args"][p]["buf"]
            for p in st_b["writes"]
            if p < len(st_b["args"]) and st_b["args"][p]["kind"] == "buffer"
        ]
        matches = [(p_b, buf) for p_b, buf in read_b_pairs if buf in written_a]
        if not matches:
            raise Rejected(
                f"No shared intermediate buffer written by '{st_a['id']}' and read by '{st_b['id']}'",
                code="template_refused",
                diagnostic={
                    "code": "template_refused",
                    "stages": [st_a["id"], st_b["id"]],
                    "family": "same_index",
                    "detail": "Consumer does not read any buffer written by producer",
                },
            )
        cons_pos, inter_buf = matches[0]
        if requested_mode is not None:
            return cons_pos, inter_buf, requested_mode

        # Automatic mode inference:
        # 1. If consumer writes back into the exact same intermediate buffer -> inplace
        if inter_buf in written_b:
            return cons_pos, inter_buf, "inplace"
        # 2. If intermediate is internal and unread by any later stage -> drop
        rb = resolve_buffer_info(self._program["buffers"], inter_buf)
        later_reads = {
            st["args"][p]["buf"]
            for st in later_stages
            for p in st["reads"]
            if p < len(st["args"]) and st["args"][p]["kind"] == "buffer"
        }
        if rb["is_internal"] and inter_buf not in later_reads:
            return cons_pos, inter_buf, "drop"
        # 3. Otherwise keep intermediate store
        return cons_pos, inter_buf, "keep"

    def _fuse_pair(
        self,
        id_a: str,
        id_b: str,
        *,
        via: str,
        name: str,
        mode: str | None,
        candidate_ast: dict[str, Any] | None = None,
        fused_args_override: list[dict[str, Any]] | None = None,
        precomputed_digest: str | None = None,
    ) -> Session:
        if via not in SYNTHESIZERS:
            raise Rejected(
                f"Unsupported fusion family {via!r}",
                code="unknown_fusion_family",
                diagnostic={"code": "unknown_fusion_family", "detail": f"Registered: {sorted(SYNTHESIZERS)}"},
            )
        stages = self._program["stages"]
        idx_a = next((i for i, s in enumerate(stages) if s["id"] == id_a), None)
        idx_b = next((i for i, s in enumerate(stages) if s["id"] == id_b), None)
        if idx_a is None or idx_b is None:
            missing = id_a if idx_a is None else id_b
            raise Rejected(
                f"Unknown stage {missing!r}",
                code="unknown_stage",
                diagnostic={"code": "unknown_stage", "stage": missing},
            )
        if idx_b != idx_a + 1:
            intervening = [s["id"] for s in stages[idx_a + 1 : idx_b]] if idx_a < idx_b else []
            raise Rejected(
                f"Stages '{id_a}' and '{id_b}' are not adjacent",
                code="non_adjacent",
                diagnostic={
                    "code": "non_adjacent",
                    "stages": [id_a, id_b],
                    "intervening": intervening,
                    "conflicting_buffers": [],
                    "hint": "Call s.reorder(...) first so the stages are adjacent",
                },
            )
        st_a = stages[idx_a]
        st_b = stages[idx_b]
        if (
            st_a.get("kind") == "native_launch"
            or st_b.get("kind") == "native_launch"
            or st_a.get("schedule")
            or st_b.get("schedule")
        ):
            raise Rejected(
                "Source fusion requires serial (unlowered) stages",
                code="already_lowered",
                diagnostic={"code": "already_lowered", "stages": [id_a, id_b]},
            )
        later = stages[idx_b + 1 :]
        prod_norm = self._program["symbols"][st_a["symbol"]]
        cons_norm = self._program["symbols"][st_b["symbol"]]

        if via == "horizontal":
            eff_mode = mode or "horizontal"
            if candidate_ast is None:
                cand_norm, fused_args = SYNTHESIZERS[via](
                    prod_norm,
                    cons_norm,
                    fused_symbol=name,
                    a_args=st_a["args"],
                    b_args=st_b["args"],
                )
            else:
                cand_norm = copy.deepcopy(candidate_ast)
                cand_norm["kernel_symbol"] = name
                fused_args = (
                    copy.deepcopy(fused_args_override)
                    if fused_args_override is not None
                    else (copy.deepcopy(st_a["args"]) + copy.deepcopy(st_b["args"]))
                )
        elif via == "same_group":
            # Several intermediates (e.g. mean and denom) at the group index (#1639).
            _cons_pos, _inter_buf, eff_mode = self._infer_fuse_intermediate_and_mode(st_a, st_b, later, mode)
            if candidate_ast is None:
                cand_norm, fused_args = SYNTHESIZERS[via](
                    prod_norm,
                    cons_norm,
                    fused_symbol=name,
                    mode=eff_mode,
                    a_args=st_a["args"],
                    b_args=st_b["args"],
                )
            else:
                cand_norm = copy.deepcopy(candidate_ast)
                cand_norm["kernel_symbol"] = name
                fused_args = (
                    copy.deepcopy(fused_args_override)
                    if fused_args_override is not None
                    else (copy.deepcopy(st_a["args"]) + copy.deepcopy(st_b["args"]))
                )
        else:
            cons_pos, _inter_buf, eff_mode = self._infer_fuse_intermediate_and_mode(st_a, st_b, later, mode)
            if candidate_ast is None:
                cand_norm, fused_args = SYNTHESIZERS[via](
                    prod_norm,
                    cons_norm,
                    fused_symbol=name,
                    consumer_intermediate_param=cons_pos,
                    mode=eff_mode,
                    a_args=st_a["args"],
                    b_args=st_b["args"],
                )
            else:
                cand_norm = copy.deepcopy(candidate_ast)
                cand_norm["kernel_symbol"] = name
                fused_args = (
                    copy.deepcopy(fused_args_override)
                    if fused_args_override is not None
                    else (copy.deepcopy(st_a["args"]) + copy.deepcopy(st_b["args"]))
                )

        fused_reads, fused_writes = _analyze_stage_reads_writes(cand_norm)

        fuse_req = self._attach_explicit_witness(
            {
                "operation": "check-graph-rewrite",
                "rewrite": "fuse",
                # The worker knows the checked families "same_index" and "horizontal"; producer inlining
                # (forms F3/F3g) is checked by the same exported program_same_index_fuse_check2.
                "via": _WIRE_FUSION_FAMILY.get(via, via),
                "profile": self._target,
                "device": self._device,
                "program": _wire_program_payload(self._program, self._contract),
                "stages": [id_a, id_b],
                "name": name,
                "mode": eff_mode,
                "candidate": cand_norm,
                "fused_args": fused_args,
                "fused_reads": fused_reads,
                "fused_writes": fused_writes,
            }
        )
        try:
            ans = self._worker.request(fuse_req, timeout=self._request_timeout)
        except Rejected as error:
            if (via != "same_index" or candidate_ast is not None
                    or (error.diagnostic or {}).get("reason") != "same_index_check_refused"):
                raise
            # The exact in-place and destination-reading relations also accept the
            # original parameter lists. Keeping repeated bindings can be necessary
            # when the residual add reads its own output. Replay records the ABI
            # of the candidate that the worker actually accepted.
            full = SYNTHESIZERS[via](
                prod_norm, cons_norm, fused_symbol=name,
                consumer_intermediate_param=cons_pos, mode=eff_mode,
            )
            return self._fuse_pair(id_a, id_b, via=via, name=name, mode=eff_mode,
                                   candidate_ast=full)

        blob_digest = precomputed_digest if precomputed_digest is not None else sha256_json(cand_norm)
        next_prog = dict(self._program)
        next_prog["symbols"] = dict(self._program["symbols"])
        next_prog["symbols"][name] = cand_norm
        fused_stage = {
            "id": name,
            "symbol": name,
            "args": fused_args,
            "reads": fused_reads,
            "writes": fused_writes,
            "policy": "exact",
            "schedule": [],
            "labels": ans.get("labels", {}),
        }
        next_prog["stages"] = (
            self._program["stages"][:idx_a] + [fused_stage] + self._program["stages"][idx_b + 1 :]
        )
        fused_ws = {
            "id": name,
            "symbol": name,
            "state": "serial",
            "policy": "exact",
            "dead": False,
            "stage_identity": ans["stage_identity"],
            "launch": None,
            "derived_contract": ans["derived_contract"],
            "producers": [],
            "labels": ans.get("labels", {}),
            "description": ans["description"],
        }
        next_ws = (
            [dict(w) for w in self._worker_stages[:idx_a]]
            + [fused_ws]
            + [dict(w) for w in self._worker_stages[idx_b + 1 :]]
        )
        for w, dflag, prods in zip(next_ws, ans["dead_flags"], ans["producers"]):
            w["dead"] = bool(dflag)
            w["producers"] = copy.deepcopy(prods)
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={
                "op": "fuse",
                "via": via,
                "stages": [id_a, id_b],
                "name": name,
                "modes": [eff_mode],
                "fused_args": copy.deepcopy(fused_args),
                "candidate_blob": blob_digest,
                # #1637: scaled-slot premises the accepted check relies on (absent when none).
                **({"value_premises": copy.deepcopy(ans["value_premises"])}
                   if ans.get("value_premises") else {}),
            },
            extra_blobs={blob_digest: cand_norm},
        )

    def _gap(self, id_a: str, id_b: str) -> int:
        """Stage-index distance from ``id_a`` to ``id_b`` (0 when either is unknown)."""
        ids = [s["id"] for s in self._program["stages"]]
        return ids.index(id_b) - ids.index(id_a) if id_a in ids and id_b in ids else 0

    def _fuse_inline_multi(
        self,
        producer: str,
        consumers: list[str],
        *,
        names: list[str],
        candidates_ast: list[dict[str, Any]] | None = None,
        fused_args_override: list[list[dict[str, Any]]] | None = None,
        precomputed_digests: list[str] | None = None,
        guard: bool | None = None,
    ) -> Session:
        """Inline ``producer`` into every one of ``consumers`` and drop it and its intermediate in one checked step.

        ``[A; S1; ...; Sm] -> [S1'; ...; Sm']``: each listed consumer becomes an inline candidate (parameters of
        ``A`` then of the consumer); the stages between them are kept. Checked by Coq's ``program_inline_multi_check``
        (core/ProgramInlineMulti.v); relation ``bitwise-outside/v1``. See docs/passes/fuse.inline_producer.md.

        Candidates are first synthesized unguarded (form F3 at a runtime bound: no branch, no load of the
        intermediate); the checker accepts them only when it proves every inlined index below the producer's bound
        from the pipeline's scaled-argument table, and the step records the slot facts as ``value_premises``.
        On refusal the guarded F3g candidates (``e < N ? A(e) : T[e]``) are tried. ``guard`` forces one form.
        """
        if candidates_ast is None and guard is None:
            try:
                return self._fuse_inline_multi(producer, consumers, names=names, guard=False)
            except Rejected as e:
                if e.code != "template_refused":
                    raise
            return self._fuse_inline_multi(producer, consumers, names=names, guard=True)
        from kcert.synthesize.inline_producer import producer_intermediate_position

        stages = self._program["stages"]
        ids = [s["id"] for s in stages]
        for sid in [producer, *consumers]:
            if sid not in ids:
                raise Rejected(f"Unknown stage {sid!r}", code="unknown_stage",
                               diagnostic={"code": "unknown_stage", "stage": sid})
        if len(names) != len(consumers) or len(set(names)) != len(names) or set(names) & set(ids):
            raise Rejected(
                "inline_producer needs one fresh, distinct name per consumer",
                code="invalid_fuse_arity",
                diagnostic={"code": "invalid_fuse_arity", "stages": [producer, *consumers], "names": names},
            )
        idx_a = ids.index(producer)
        idx_c = [ids.index(c) for c in consumers]
        if any(i <= j for i, j in zip(idx_c, [idx_a, *idx_c[:-1]])):
            raise Rejected(
                "inline_producer consumers must follow the producer, in pipeline order",
                code="invalid_stage_order",
                diagnostic={"code": "invalid_stage_order", "stages": [producer, *consumers]},
            )
        window = stages[idx_a: idx_c[-1] + 1]
        lowered = [s["id"] for s in window if s.get("kind") == "native_launch" or s.get("schedule")]
        if lowered:
            raise Rejected(
                "Source fusion requires serial (unlowered) stages",
                code="already_lowered",
                diagnostic={"code": "already_lowered", "stages": lowered},
            )
        st_a = stages[idx_a]
        prod_norm = self._program["symbols"][st_a["symbol"]]
        p_t = producer_intermediate_position(prod_norm)
        inter = st_a["args"][p_t]
        if inter.get("kind") != "buffer":
            raise Rejected("producer intermediate is not a buffer", code="template_refused",
                           diagnostic={"code": "template_refused", "family": "inline_producer"})
        consumer_entries = []
        fused = []
        for k, (cid, i, fused_name) in enumerate(zip(consumers, idx_c, names)):
            st_c = stages[i]
            cons_pos = next(
                (p for p in st_c["reads"]
                 if p < len(st_c["args"]) and st_c["args"][p]["kind"] == "buffer"
                 and st_c["args"][p]["buf"] == inter["buf"]),
                None,
            )
            if cons_pos is None:
                raise Rejected(
                    f"Stage {cid!r} does not read the intermediate of {producer!r}",
                    code="template_refused",
                    diagnostic={"code": "template_refused", "family": "inline_producer", "stages": [producer, cid]},
                )
            if candidates_ast is None:
                cand_norm, fused_args = SYNTHESIZERS["inline_producer"](
                    prod_norm,
                    self._program["symbols"][st_c["symbol"]],
                    fused_symbol=fused_name,
                    consumer_intermediate_param=cons_pos,
                    mode="drop",
                    a_args=st_a["args"],
                    b_args=st_c["args"],
                    guard=bool(guard),
                )
            else:
                cand_norm = copy.deepcopy(candidates_ast[k])
                cand_norm["kernel_symbol"] = fused_name
                fused_args = (
                    copy.deepcopy(fused_args_override[k])
                    if fused_args_override is not None
                    else copy.deepcopy(st_a["args"]) + copy.deepcopy(st_c["args"])
                )
            fused_reads, fused_writes = _analyze_stage_reads_writes(cand_norm)
            consumer_entries.append({
                "stage": cid,
                "name": fused_name,
                "candidate": cand_norm,
                "fused_args": fused_args,
                "fused_reads": fused_reads,
                "fused_writes": fused_writes,
            })
            fused.append((i, cand_norm, fused_args, fused_reads, fused_writes))

        req = self._attach_explicit_witness(
            {
                "operation": "check-graph-rewrite",
                "rewrite": "fuse",
                "via": "inline_multi",
                "profile": self._target,
                "device": self._device,
                "program": _wire_program_payload(self._program, self._contract),
                "producer": producer,
                "producer_position": p_t,
                "mode": "drop",
                "consumers": consumer_entries,
            }
        )
        ans = self._worker.request(req, timeout=self._request_timeout)

        digests = (
            list(precomputed_digests)
            if precomputed_digests is not None
            else [sha256_json(cand) for _, cand, _, _, _ in fused]
        )
        next_prog = dict(self._program)
        next_prog["symbols"] = dict(self._program["symbols"])
        replaced: dict[int, dict[str, Any]] = {}
        replaced_ws: dict[int, dict[str, Any]] = {}
        for (i, cand, fargs, freads, fwrites), fname, info in zip(fused, names, ans["fused"]):
            next_prog["symbols"][fname] = cand
            replaced[i] = {
                "id": fname,
                "symbol": fname,
                "args": fargs,
                "reads": freads,
                "writes": fwrites,
                "policy": "exact",
                "schedule": [],
                "labels": info.get("labels", {}),
            }
            replaced_ws[i] = {
                "id": fname,
                "symbol": fname,
                "state": "serial",
                "policy": "exact",
                "dead": False,
                "stage_identity": info["stage_identity"],
                "launch": None,
                "derived_contract": info["derived_contract"],
                "producers": [],
                "labels": info.get("labels", {}),
                "description": info["description"],
            }
        window_end = idx_c[-1] + 1
        next_prog["stages"] = (
            self._program["stages"][:idx_a]
            + [replaced.get(i, self._program["stages"][i]) for i in range(idx_a + 1, window_end)]
            + self._program["stages"][window_end:]
        )
        next_ws = (
            [dict(w) for w in self._worker_stages[:idx_a]]
            + [replaced_ws.get(i, dict(self._worker_stages[i])) for i in range(idx_a + 1, window_end)]
            + [dict(w) for w in self._worker_stages[window_end:]]
        )
        for w, dflag, prods in zip(next_ws, ans["dead_flags"], ans["producers"]):
            w["dead"] = bool(dflag)
            w["producers"] = copy.deepcopy(prods)
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={
                "op": "fuse",
                "via": "inline_producer",
                "stages": [producer, *consumers],
                "names": list(names),
                "modes": ["drop"],
                "fused_args": [copy.deepcopy(fargs) for _, _, fargs, _, _ in fused],
                "candidate_blobs": digests,
                # #1638 part 2: scaled-slot premises of the unguarded consumers (absent when none).
                **({"value_premises": copy.deepcopy(ans["value_premises"])}
                   if ans.get("value_premises") else {}),
            },
            extra_blobs={d: cand for d, (_, cand, _, _, _) in zip(digests, fused)},
        )

    def fuse(
        self,
        stages: Sequence[str],
        *,
        via: str = "same_index",
        name: str | Sequence[str] | None = None,
        mode: str | None = None,
        candidate: bytes | str | dict[str, Any] | None = None,
        **params: Any,
    ) -> Session:
        stage_list = list(stages)
        if len(stage_list) < 2:
            raise Rejected(
                "fuse() requires at least 2 stage IDs",
                code="invalid_fuse_arity",
                diagnostic={"code": "invalid_fuse_arity", "stages": stage_list},
            )
        if candidate is not None and len(stage_list) != 2:
            raise Rejected(
                "Custom candidate= requires a 2-stage fuse([a, b]) call",
                code="invalid_fuse_arity",
                diagnostic={"code": "invalid_fuse_arity", "stages": stage_list},
            )
        cand_ast: dict[str, Any] | None = None
        if candidate is not None:
            if isinstance(candidate, dict):
                cand_ast = copy.deepcopy(candidate)
            else:
                _, cand_ast, _, _, _ = parse_single_stage_mlir(candidate, pins_path=self._pins)

        if via == "inline_producer" and (candidate is None or len(stage_list) > 2 or self._gap(stage_list[0], stage_list[1]) > 1):
            if mode not in (None, "drop"):
                raise Rejected(
                    f"inline_producer supports mode='drop' only, got {mode!r}",
                    code="invalid_mode",
                    diagnostic={"code": "invalid_mode", "family": "inline_producer"},
                )
            if candidate is not None:
                raise Rejected(
                    "Custom candidate= requires a 2-stage fuse([a, b]) call",
                    code="invalid_fuse_arity",
                    diagnostic={"code": "invalid_fuse_arity", "stages": stage_list},
                )
            consumers = stage_list[1:]
            if name is None:
                names = [f"{stage_list[0]}_{c}" for c in consumers]
            elif isinstance(name, str):
                names = [name] if len(consumers) == 1 else [f"{name}_{c}" for c in consumers]
            else:
                names = list(name)
            return self._fuse_inline_multi(stage_list[0], consumers, names=names)

        final_name = name or "_".join(stage_list)
        if len(stage_list) == 2:
            return self._fuse_pair(
                stage_list[0],
                stage_list[1],
                via=via,
                name=final_name,
                mode=mode,
                candidate_ast=cand_ast,
            )

        # Multi-stage chain fuse([s0, s1, s2, ...]): fold left-to-right
        cur = self
        left = stage_list[0]
        for idx, right in enumerate(stage_list[1:]):
            is_last = idx == len(stage_list) - 2
            step_name = final_name if is_last else f"{final_name}__step{idx}"
            cur = cur._fuse_pair(left, right, via=via, name=step_name, mode=mode)
            left = step_name
        return cur

    def _expand_checked(
        self,
        *,
        stage: str,
        via: str,
        policy: str,
        checked_params: dict[str, Any],
        new_buffers: list[dict[str, Any]],
        candidates: list[dict[str, Any]],
        precomputed_digests: list[str] | None = None,
        span: int = 1,
    ) -> Session:
        stages = self._program["stages"]
        idx = next((i for i, s in enumerate(stages) if s["id"] == stage), None)
        if idx is None:
            raise Rejected(
                f"Unknown stage {stage!r}",
                code="unknown_stage",
                diagnostic={"code": "unknown_stage", "stage": stage},
            )
        st_ir = stages[idx]
        if st_ir.get("kind") == "native_launch" or st_ir.get("schedule"):
            raise Rejected(
                f"Stage {stage!r} must be serial (unlowered) for expand()",
                code="already_lowered",
                diagnostic={"code": "already_lowered", "stage": stage},
            )
        expand_req = self._attach_explicit_witness(
            {
                "operation": "check-graph-rewrite",
                "rewrite": "expand",
                "profile": self._target,
                "device": self._device,
                "allowed_policies": list(self._allowed_policies),
                "program": _wire_program_payload(self._program, self._contract),
                "stage": stage,
                "via": via,
                "policy": policy,
                "params": checked_params,
                "new_buffers": new_buffers,
                "candidates": candidates,
                **({"span": span} if span != 1 else {}),
            },
            program_ir={
                "public_arity": self._program["public_arity"],
                "buffers": list(self._program["buffers"]) + list(new_buffers),
            },
        )
        ans = self._worker.request(expand_req, timeout=self._request_timeout)
        eff_policy = ans["policy"]
        # Checked by the worker from the same Coq candidate as the expand check (round_tf32_rna).
        numerical_step = ans.get("numerical_step") if isinstance(ans.get("numerical_step"), dict) else None
        if precomputed_digests is not None:
            digests = list(precomputed_digests)
        else:
            digests = [sha256_json(c["candidate"]) for c in candidates]

        next_prog = dict(self._program)
        next_prog["buffers"] = list(self._program["buffers"]) + copy.deepcopy(new_buffers)
        next_prog["symbols"] = dict(self._program["symbols"])
        new_stage_irs: list[dict[str, Any]] = []
        new_ws_items: list[dict[str, Any]] = []
        for c, ws_item in zip(candidates, ans["stages"]):
            next_prog["symbols"][c["symbol"]] = copy.deepcopy(c["candidate"])
            new_stage_irs.append(
                {
                    "id": c["id"],
                    "symbol": c["symbol"],
                    "args": copy.deepcopy(c["args"]),
                    "reads": list(c["reads"]),
                    "writes": list(c["writes"]),
                    "policy": eff_policy,
                    "schedule": [],
                    "labels": ws_item.get("labels", {}),
                }
            )
            ws_copy = dict(ws_item)
            ws_copy["policy"] = eff_policy
            if numerical_step is not None:
                ws_copy["numerical_steps"] = list(self._worker_stages[idx].get("numerical_steps", [])) + [
                    numerical_step
                ]
            new_ws_items.append(ws_copy)

        next_prog["stages"] = (
            self._program["stages"][:idx] + new_stage_irs + self._program["stages"][idx + span :]
        )
        next_ws = (
            [dict(w) for w in self._worker_stages[:idx]]
            + new_ws_items
            + [dict(w) for w in self._worker_stages[idx + span :]]
        )
        for w, dflag, prods in zip(next_ws, ans["dead_flags"], ans["producers"]):
            w["dead"] = bool(dflag)
            w["producers"] = copy.deepcopy(prods)

        extra_blobs = {d: copy.deepcopy(c["candidate"]) for d, c in zip(digests, candidates)}
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={
                "op": "expand",
                "via": via,
                "stage": stage,
                "names": [c["id"] for c in candidates],
                "policy": eff_policy,
                "params": copy.deepcopy(checked_params),
                "new_buffers": copy.deepcopy(new_buffers),
                "candidate_args": [copy.deepcopy(c["args"]) for c in candidates],
                "candidate_reads": [list(c["reads"]) for c in candidates],
                "candidate_writes": [list(c["writes"]) for c in candidates],
                "candidate_blobs": list(digests),
                **({"span": span} if span != 1 else {}),
            },
            extra_blobs=extra_blobs,
        )

    def expand(
        self,
        stage: str,
        *,
        via: str,
        names: Sequence[str] | None = None,
        policy: str | None = None,
        through: str | None = None,
        **params: Any,
    ) -> Session:
        """1 -> K source expansion of `stage`; with `through`, of the contiguous stages
        `stage .. through` (only `collapse_conv_transpose_mean`: the transposed convolution
        and its depth mean, #1636)."""
        if via not in EXPANDERS:
            raise Rejected(
                f"Unsupported expand strategy {via!r}",
                code="unknown_expand_family",
                diagnostic={"code": "unknown_expand_family", "via": via, "registered": sorted(EXPANDERS)},
            )
        stages = self._program["stages"]
        idx = next((i for i, s in enumerate(stages) if s["id"] == stage), None)
        if idx is None:
            raise Rejected(
                f"Unknown stage {stage!r}",
                code="unknown_stage",
                diagnostic={"code": "unknown_stage", "stage": stage},
            )
        stage_ir = stages[idx]
        if stage_ir.get("kind") == "native_launch" or stage_ir.get("schedule"):
            raise Rejected(
                f"Stage {stage!r} must be serial (unlowered) for expand()",
                code="already_lowered",
                diagnostic={"code": "already_lowered", "stage": stage},
            )
        span = 1
        if via == "collapse_conv_transpose_mean":
            t_idx = next((i for i, s in enumerate(stages) if s["id"] == through), None) if through else None
            if t_idx != idx + 1:
                raise Rejected(
                    "collapse_conv_transpose_mean needs through=<mean stage> immediately after the convolution",
                    code="non_adjacent",
                    diagnostic={"code": "non_adjacent", "stage": stage, "through": through},
                )
            t_ir = stages[t_idx]
            if t_ir.get("kind") == "native_launch" or t_ir.get("schedule"):
                raise Rejected(
                    f"Stage {through!r} must be serial (unlowered) for expand()",
                    code="already_lowered",
                    diagnostic={"code": "already_lowered", "stage": through},
                )
            params["through_ir"] = t_ir
            span = 2
        elif through is not None:
            raise Rejected(f"expand via {via!r} does not take through=", code="invalid_params")
        new_buffers, candidates, checked_params, default_pol = EXPANDERS[via](
            stage_ir,
            self._program,
            names=names,
            contract=self._contract,
            **params,
        )
        eff_policy = policy if policy is not None else default_pol

        # Coq-synthesized paths: winograd_f2x2 mode="direct", round_tf32_rna
        if candidates is None:
            synth_req = self._attach_explicit_witness(
                {
                    "operation": "check-graph-rewrite",
                    "rewrite": "expand",
                    "profile": self._target,
                    "device": self._device,
                    "allowed_policies": list(self._allowed_policies),
                    "program": _wire_program_payload(self._program, self._contract),
                    "stage": stage,
                    "via": via,
                    "policy": eff_policy,
                    "params": checked_params,
                }
            )
            synth = self._worker.request(synth_req, timeout=self._request_timeout)
            _, cons_norm, _, cons_reads, cons_writes = parse_single_stage_mlir(
                synth["consumer_mlir"], pins_path=self._pins
            )
            pack_mlir = synth.get("pack_mlir")
            if pack_mlir is None:
                suffix = "tf32_rna" if via == "round_tf32_rna" else "winograd"
                snames = list(names) if names else [f"{stage}_{suffix}"]
                if len(snames) != 1:
                    raise Rejected(
                        f"{via} expects 1 stage name, got {len(snames)}",
                        code="invalid_params",
                    )
                if via != "round_tf32_rna":
                    # round_tf32_rna keeps the kernel symbol: the candidate is re-admitted with the
                    # original's selector, which names the kernel (#1618).
                    cons_norm["kernel_symbol"] = snames[0]
                new_buffers = []
                candidates = [
                    {
                        "id": snames[0],
                        "symbol": snames[0],
                        "candidate": cons_norm,
                        "args": copy.deepcopy(stage_ir["args"]),
                        "reads": cons_reads,
                        "writes": cons_writes,
                    }
                ]
            else:
                snames = list(names) if names else [f"{stage}_pack", f"{stage}_winograd"]
                if len(snames) != 2:
                    raise Rejected(
                        f"winograd_f2x2 direct forward layout expects 2 stage names, got {len(snames)}",
                        code="invalid_params",
                    )
                _, pack_norm, _, pack_reads, pack_writes = parse_single_stage_mlir(
                    pack_mlir, pins_path=self._pins
                )
                ic, oc = int(synth["channels"][0]), int(synth["channels"][1])
                _inp_pos, wt_pos, _outp_pos, _rows_pos = (int(x) for x in synth["roles"])
                aid = _next_internal_alloc_id(self._program)
                pack_buf_idx = len(self._program["buffers"])
                new_buffers = [
                    {
                        "name": _next_buffer_name(self._program, f"{stage}_wg_packed"),
                        "kind": "internal",
                        "alloc_id": aid,
                        "elem": "f32",
                        "extent": 16 * ic * oc,
                    }
                ]
                pack_norm["kernel_symbol"] = snames[0]
                cons_norm["kernel_symbol"] = snames[1]
                pack_args = [copy.deepcopy(stage_ir["args"][wt_pos]), {"kind": "buffer", "buf": pack_buf_idx}]
                cons_args = copy.deepcopy(stage_ir["args"])
                cons_args[wt_pos] = {"kind": "buffer", "buf": pack_buf_idx}
                candidates = [
                    {
                        "id": snames[0],
                        "symbol": snames[0],
                        "candidate": pack_norm,
                        "args": pack_args,
                        "reads": pack_reads,
                        "writes": pack_writes,
                    },
                    {
                        "id": snames[1],
                        "symbol": snames[1],
                        "candidate": cons_norm,
                        "args": cons_args,
                        "reads": cons_reads,
                        "writes": cons_writes,
                    },
                ]

        return self._expand_checked(
            stage=stage,
            via=via,
            policy=eff_policy,
            checked_params=checked_params,
            new_buffers=new_buffers,
            candidates=candidates,
            precomputed_digests=None,
            span=span,
        )

    # ------------------------------------------------------------------
    # Layer 2: Lowering & GPU Passes (1 -> 1 passes & K -> M subgraphs)
    # ------------------------------------------------------------------
    def _lower_subgraph(
        self,
        target_list: list[str],
        family: str,
        *,
        at: str | Sequence[int] | None,
        names: Sequence[str] | None,
        policy: str | None,
        params: dict[str, Any],
    ) -> Session:
        if at is not None:
            raise Rejected(
                f"Subgraph lowering family {family!r} does not accept at= (operates on whole stage slice)",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "family": family, "stages": target_list},
            )
        if not target_list:
            raise Rejected("lower() requires at least 1 stage ID", code="invalid_params")
        stages = self._program["stages"]
        indices: list[int] = []
        for sid in target_list:
            idx = next((i for i, s in enumerate(stages) if s["id"] == sid), None)
            if idx is None:
                raise Rejected(
                    f"Unknown stage {sid!r}",
                    code="unknown_stage",
                    diagnostic={"code": "unknown_stage", "stage": sid},
                )
            indices.append(idx)
        start_idx = indices[0]
        for off, idx in enumerate(indices):
            if idx != start_idx + off:
                raise Rejected(
                    f"Subgraph stages {target_list} are not contiguous in @pipeline",
                    code="non_adjacent",
                    diagnostic={
                        "code": "non_adjacent",
                        "stages": target_list,
                        "hint": "Call s.reorder(...) so subgraph stages are contiguous",
                    },
                )
        slice_stages = stages[start_idx : start_idx + len(target_list)]
        for st in slice_stages:
            if st.get("kind") == "native_launch":
                raise Rejected(
                    f"Stage {st['id']!r} is already a native_launch",
                    code="already_lowered",
                    diagnostic={"code": "already_lowered", "stage": st["id"], "stages": target_list},
                )

        orig_params = copy.deepcopy(params)
        call_params = copy.deepcopy(params)
        version = int(call_params.pop("version", 1))
        variant, resolved_params, default_pol = validate_and_resolve_subgraph(
            self._program, slice_stages, family, call_params, contract=self._contract
        )
        eff_policy = policy if policy is not None else default_pol

        req: dict[str, Any] = {
            "operation": "check-subgraph-lower",
            "profile": self._target,
            "device": self._device,
            "allowed_policies": list(self._allowed_policies),
            "program": _wire_subgraph_program(
                self._program, self._contract, slice_stages, variant, sep_set=self._sep_set
            ),
            "stages": target_list,
            "family": family,
            "variant": variant,
            "params": resolved_params,
            "policy": eff_policy,
        }
        if names is not None:
            req["names"] = list(names)
        if self._explicit_witness:
            req["witness"] = self._prepare_caller_with_internals(self._witness)

        ans = self._worker.request(req, timeout=self._request_timeout)
        returned = list(ans["stages"])
        r_start, r_end = ans.get("replace_range", [start_idx, start_idx + len(target_list)])
        r_start, r_end = int(r_start), int(r_end)

        next_prog = dict(self._program)
        next_prog["stages"] = (
            self._program["stages"][:r_start]
            + returned
            + self._program["stages"][r_end:]
        )
        new_ws_items = [
            {
                "id": rs["id"],
                "symbol": rs["symbol"],
                "state": "lowered",
                "kind": "native_launch",
                "policy": rs["policy"],
                "relation": rs.get("relation", rs["policy"]),
                "device_premises": list(rs.get("device_premises", [])),
                "dead": False,
                "stage_identity": rs["stage_identity"],
                "launch": rs["launch"],
                "producers": [],
                "labels": {},
                "description": {},
            }
            for rs in returned
        ]
        next_ws = (
            [dict(w) for w in self._worker_stages[:r_start]]
            + new_ws_items
            + [dict(w) for w in self._worker_stages[r_end:]]
        )
        slice_only = (
            variant in _SLICE_ONLY_SYMBOL_VARIANTS
            and len(slice_stages) == 1
            and (r_end - r_start) == 1
            and bool(returned)
        )
        if slice_only:
            old_prods = self._worker_stages[r_start].get("producers", [])
            delta = len(returned) - 1
            last_new_idx = r_start + len(returned) - 1
            last_new_id = returned[-1]["id"]
            # Map each buffer written by `returned` to the last returned stage that writes it.
            buf_to_writer: dict[int, dict[str, Any]] = {}
            for k_off, rs in enumerate(returned):
                rs_args = rs.get("args", [])
                for wp in rs.get("writes", []):
                    if 0 <= wp < len(rs_args) and rs_args[wp].get("kind") == "buffer":
                        buf_to_writer[int(rs_args[wp]["buf"])] = {
                            "stage": rs["id"],
                            "index": r_start + k_off,
                        }
            # Build buffer-index -> producer map from the replaced stage's exact producers.
            old_st_args = self._program["stages"][r_start].get("args", [])
            buf_to_prod: dict[int, Any] = {}
            for p_entry in old_prods:
                pos = int(p_entry["argument"])
                if 0 <= pos < len(old_st_args) and old_st_args[pos].get("kind") == "buffer":
                    buf_to_prod[int(old_st_args[pos]["buf"])] = p_entry["producer"]
            for k_off, (ws_item, rs) in enumerate(zip(new_ws_items, returned)):
                rs_args = rs.get("args", [])
                rs_reads = rs.get("reads", [])
                item_prods = []
                for pos in rs_reads:
                    if 0 <= pos < len(rs_args) and rs_args[pos].get("kind") == "buffer":
                        b_idx = int(rs_args[pos]["buf"])
                        prod = buf_to_prod.get(b_idx, "caller")
                        # Check if produced by an earlier stage inside this same returned slice (e.g. Split-K workspace).
                        for prev_off in range(k_off - 1, -1, -1):
                            prev_rs = returned[prev_off]
                            prev_args = prev_rs.get("args", [])
                            if any(
                                0 <= wp < len(prev_args)
                                and prev_args[wp].get("kind") == "buffer"
                                and int(prev_args[wp]["buf"]) == b_idx
                                for wp in prev_rs.get("writes", [])
                            ):
                                prod = {"stage": prev_rs["id"], "index": r_start + prev_off}
                                break
                        item_prods.append({"argument": pos, "producer": prod})
                ws_item["producers"] = item_prods
            for w, dflag in zip(next_ws, ans["dead_flags"]):
                w["dead"] = bool(dflag)
            for idx_after in range(r_start + len(returned), len(next_ws)):
                prods = next_ws[idx_after].get("producers", [])
                after_args = next_prog["stages"][idx_after].get("args", [])
                updated_prods = []
                changed = False
                for p_entry in prods:
                    pr = p_entry.get("producer")
                    if isinstance(pr, dict):
                        pidx = int(pr["index"])
                        if pidx == r_start:
                            arg_pos = int(p_entry["argument"])
                            new_pr: dict[str, Any] = {"stage": last_new_id, "index": last_new_idx}
                            if 0 <= arg_pos < len(after_args) and after_args[arg_pos].get("kind") == "buffer":
                                b_idx = int(after_args[arg_pos]["buf"])
                                if b_idx in buf_to_writer:
                                    new_pr = buf_to_writer[b_idx]
                            updated_prods.append({
                                "argument": p_entry["argument"],
                                "producer": new_pr,
                            })
                            changed = True
                            continue
                        if pidx >= r_end and delta != 0:
                            updated_prods.append({
                                "argument": p_entry["argument"],
                                "producer": {"stage": pr["stage"], "index": pidx + delta},
                            })
                            changed = True
                            continue
                        if pidx < r_start:
                            arg_pos = int(p_entry["argument"])
                            if 0 <= arg_pos < len(after_args) and after_args[arg_pos].get("kind") == "buffer":
                                b_idx = int(after_args[arg_pos]["buf"])
                                if b_idx in buf_to_writer:
                                    updated_prods.append({
                                        "argument": p_entry["argument"],
                                        "producer": buf_to_writer[b_idx],
                                    })
                                    changed = True
                                    continue
                    elif pr == "caller":
                        arg_pos = int(p_entry["argument"])
                        if 0 <= arg_pos < len(after_args) and after_args[arg_pos].get("kind") == "buffer":
                            b_idx = int(after_args[arg_pos]["buf"])
                            if b_idx in buf_to_writer:
                                updated_prods.append({
                                    "argument": p_entry["argument"],
                                    "producer": buf_to_writer[b_idx],
                                })
                                changed = True
                                continue
                    updated_prods.append(p_entry)
                if changed:
                    next_ws[idx_after]["producers"] = updated_prods
        else:
            for w, dflag, prods in zip(next_ws, ans["dead_flags"], ans["producers"]):
                w["dead"] = bool(dflag)
                w["producers"] = prods

        orig_params.pop("version", None)
        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={
                "op": "lower",
                "stages": target_list,
                "family": family,
                "variant": ans.get("variant", variant),
                "version": version,
                "names": [rs["id"] for rs in returned],
                "params": orig_params,
                "policy": eff_policy,
            },
        )

    def lower_subgraph(
        self,
        family_or_stages: str | Sequence[str],
        family: str | None = None,
        *,
        stages: str | Sequence[str] | None = None,
        names: Sequence[str] | None = None,
        policy: str | None = None,
        **params: Any,
    ) -> Session:
        """Lower a stage or contiguous slice via a registered subgraph family (e.g. ``tile.compile``).

        Accepts either ``lower_subgraph("tile.compile", stages=..., ...)`` (defaulting to the
        sole stage when the session has 1 stage) or ``lower_subgraph(stage_id, "tile.compile", ...)``.
        For Trainium and TPU tile lowering, prefer the typed helper :func:`kcert.lower_tile`.
        """
        if family is not None:
            target_list = [family_or_stages] if isinstance(family_or_stages, str) else list(family_or_stages)
            fam = str(family)
        else:
            fam = str(family_or_stages)
            if stages is not None:
                target_list = [stages] if isinstance(stages, str) else list(stages)
            elif len(self._stage_infos) == 1:
                target_list = [self._stage_infos[0].id]
            else:
                raise Rejected(
                    f"lower_subgraph({fam!r}) requires stages=... when session has {len(self._stage_infos)} stages",
                    code="invalid_params",
                    diagnostic={"code": "invalid_params", "family": fam},
                )
        return self._lower_subgraph(
            target_list,
            fam,
            at=None,
            names=names,
            policy=policy,
            params=params,
        )

    def lower(
        self,
        target: str | Sequence[str],
        pass_or_family: str,
        *,
        at: str | Sequence[int] | None = None,
        names: Sequence[str] | None = None,
        policy: str | None = None,
        **params: Any,
    ) -> Session:
        if pass_or_family in SUBGRAPH_REGISTRY:
            target_list = [target] if isinstance(target, str) else list(target)
            return self._lower_subgraph(
                target_list,
                pass_or_family,
                at=at,
                names=names,
                policy=policy,
                params=params,
            )

        if not isinstance(target, str):
            target_list = list(target)
            if len(target_list) == 1:
                stage_id = target_list[0]
            else:
                raise Rejected(
                    f"Unknown subgraph lowering family {pass_or_family!r}",
                    code="unknown_subgraph_family",
                    diagnostic={
                        "code": "unknown_subgraph_family",
                        "stages": target_list,
                        "family": pass_or_family,
                        "registered": sorted(SUBGRAPH_REGISTRY),
                    },
                )
        else:
            stage_id = target

        if policy in _CHECKED_NATIVE_POLICIES and len(self._program["stages"]) != 1:
            raise Rejected("The checked BF16 and FP8 native policies require a single-stage Session",
                           code="invalid_native_policy_scope")
        ints, strs, version = _map_pass_params(pass_or_family, params)
        req: dict[str, Any] = {
            "operation": "check-stage-pass",
            "profile": self._target,
            "device": self._device,
            "allowed_policies": list(self._allowed_policies),
            "program": _wire_single_stage_program(
                self._program,
                self._contract,
                stage_id,
                stage_index=self._stage_index,
                sep_set=self._sep_set,
                pub_buf_by_arg=self._pub_buf_by_arg,
                scalar_by_arg=self._scalar_by_arg,
            ),
            "stage": stage_id,
            "pass": pass_or_family,
            "version": version,
            "integers": ints,
            "strings": strs,
        }
        if policy is not None:
            req["policy"] = policy
        if at is not None:
            req["at"] = at if isinstance(at, str) else [int(x) for x in at]
        self._attach_explicit_witness(req)

        ans = self._worker.request(req, timeout=self._request_timeout)
        st_idx = self._stage_index[stage_id]
        next_stages = list(self._program["stages"])
        st = copy.deepcopy(next_stages[st_idx])
        st["schedule"] = list(st.get("schedule", [])) + [ans["proposal"]]
        prior_policy = st.get("policy", "exact")
        upstream = list(st.get("upstream_policies", []))
        if prior_policy in _CHAINED_STEP_POLICIES and prior_policy != ans["policy"] and prior_policy not in upstream:
            # A budgeted source step (e.g. tf32-rna/v1) stays part of the stage's relation to its original
            # after a lowering under another policy; the budgets add (#1618).
            upstream.append(prior_policy)
        if upstream:
            st["upstream_policies"] = upstream
        st["policy"] = ans["policy"]
        st["launch"] = copy.deepcopy(ans["launch"])
        st["labels"] = copy.deepcopy(ans.get("labels", st.get("labels", {})))
        next_stages[st_idx] = st
        next_prog = dict(self._program)
        next_prog["stages"] = next_stages

        next_ws = list(self._worker_stages)
        ws = copy.deepcopy(next_ws[st_idx])
        ws["state"] = "lowered"
        ws["policy"] = ans["policy"]
        if upstream:
            ws["upstream_policies"] = list(upstream)
        ws["stage_identity"] = ans["stage_identity"]
        ws["launch"] = copy.deepcopy(ans["launch"])
        ws["labels"] = copy.deepcopy(ans.get("labels", ws.get("labels", {})))
        ws["description"] = copy.deepcopy(ans["description"])
        next_ws[st_idx] = ws

        recipe_params: dict[str, Any] = {}
        if ints:
            recipe_params["integers"] = ints
        if strs:
            recipe_params["strings"] = strs

        return self._derive(
            self,
            next_program=next_prog,
            next_worker_stages=next_ws,
            step={
                "op": "lower",
                "stages": [stage_id],
                "pass": pass_or_family,
                "version": version,
                "sites": list(ans["sites"]),
                "params": recipe_params,
                "policy": ans["policy"],
            },
        )

    def emit_proved(self, emitter: str, **params: Any):
        """Emit a proved kernel on this session's target profile via the extracted core."""
        from kcert.emitters import emit_proved as _emit_proved

        return _emit_proved(
            emitter,
            target=self._target,
            executable=self._executable,
            timeout=self._request_timeout,
            **params,
        )

    # ------------------------------------------------------------------
    # Read-Only Views
    # ------------------------------------------------------------------
    @property
    def target(self) -> str:
        return self._target

    @property
    def problem_identity(self) -> str:
        return self._problem_identity

    @property
    def candidate_identity(self) -> str:
        return self._candidate_identity

    @property
    def compiler_sha256(self) -> str:
        return self._compiler_sha256

    @property
    def pins_sha256(self) -> str:
        return self._pins_sha256

    @property
    def generation(self) -> int:
        return self._generation

    @property
    def normalization_receipt(self) -> dict[str, Any]:
        return copy.deepcopy(self._norm_receipt)

    def mlir(self, stage: str | None = None) -> str:
        stage_emissions: dict[str, str] = {}
        for st in self._program["stages"]:
            if stage is not None and st["id"] != stage:
                continue
            if st.get("kind") != "native_launch" and st.get("schedule"):
                stage_emissions[st["id"]] = self.emit_one(st["id"]).decode("ascii")
            elif st.get("kind") == "native_launch":
                self.emit_one(st["id"])
        return format_program_mlir(self._program, stage=stage, stage_emissions=stage_emissions or None)

    def stages(self) -> tuple[StageInfo, ...]:
        return self._stage_infos

    def labels(self, stage: str) -> dict[str, list[int]]:
        """Read-only view of the resolved {kcert.id} label map for one stage."""
        st = next((s for s in self._program["stages"] if s["id"] == stage), None)
        if st is None:
            raise Rejected(f"Unknown stage {stage!r}", code="unknown_stage", diagnostic={"code": "unknown_stage", "stage": stage})
        return copy.deepcopy(st.get("labels", {}))

    def summary(self) -> dict[str, Any]:
        stage_summaries = []
        any_budget = False
        device_premises: set[str] = set()
        for st_info, ws in zip(self._stage_infos, self._worker_stages):
            desc = ws.get("description", {})
            num = desc.get("numerical_contract", {})
            pol = st_info.policy
            for dp in (*ws.get("device_premises", []), *desc.get("device_premises", [])):
                device_premises.add(str(dp))
            if pol != "exact":
                any_budget = True
                if pol in ("a100-tf32-mma/v1", "tf32-rne/v1"):
                    device_premises.add("h100_mma_tf32_numerical_conformance" if self._target == "h100@v0" else "a100_mma_tf32_numerical_conformance")
                schedule = num.get("mma_schedule")
                if isinstance(schedule, dict):
                    premise = _BF16_MMA_PREMISES.get((self._target, schedule.get("target_envelope")))
                    if premise is not None:
                        device_premises.add(premise)
            if ws.get("kind") == "native_launch":
                rel = ws.get("relation", "bitwise/v1" if pol == "exact" else pol)
            else:
                rel = "bitwise/v1" if pol == "exact" else num.get("profile", pol)
            upstream = list(ws.get("upstream_policies", []))
            if upstream:
                any_budget = True
                rel = "+".join(upstream + ([] if pol == "exact" else [rel]))
            stage_summaries.append(
                {
                    "id": st_info.id,
                    "symbol": st_info.symbol,
                    "state": st_info.state,
                    "policy": pol,
                    "relation": rel,
                    "producers": copy.deepcopy(ws.get("producers", [])),
                    "dead": st_info.dead,
                    "stage_identity": st_info.stage_identity,
                    **(
                        {"numerical_steps": copy.deepcopy(ws["numerical_steps"])}
                        if ws.get("numerical_steps")
                        else {}
                    ),
                }
            )
        return {
            "schema": "kcert.session-summary/v1",
            "problem_identity": self._problem_identity,
            "candidate_identity": self._candidate_identity,
            "generation": self._generation,
            "target": self._target,
            "public_relation": "mixed-budget/v1" if any_budget else "bitwise-outside-internal/v1",
            "allowed_policies": list(self._allowed_policies),
            "device_premises": sorted(device_premises),
            "stages": stage_summaries,
        }

    def registry(self) -> dict[str, Any]:
        return self._worker.request({"operation": "registry"}, timeout=self._request_timeout)

    def _prepare_caller_with_internals(
        self, caller: dict[str, Any], program_ir: dict[str, Any] | None = None
    ) -> dict[str, Any]:
        """If caller supplies only public arguments, attach fresh internal allocations
        matching @pipeline's memref.alloc declarations (preserving persistent scratch semantics)."""
        c = copy.deepcopy(caller)
        prog = self._program if program_ir is None else program_ir
        pub_arity = prog["public_arity"]
        internal_bufs = [b for b in prog["buffers"] if b["kind"] == "internal"]
        if len(c["arguments"]) == pub_arity and internal_bufs:
            from kcert.contract import ELEM_BYTES

            max_id = max((int(a["identity"]) for a in c["allocations"]), default=-1)
            max_end = max((int(a["base"]) + int(a["size"]) for a in c["allocations"]), default=1 << 36)
            step = 1 << 36
            next_base = ((max_end + step - 1) // step) * step
            by_alloc_id = {int(ib["alloc_id"]): ib for ib in internal_bufs}
            max_aid = max(by_alloc_id)
            for aid in range(max_aid + 1):
                ib = by_alloc_id.get(aid)
                if ib is None:
                    c["arguments"].append({"integer": 0})
                    continue
                max_id += 1
                sz = max(32, int(ib["extent"]) * ELEM_BYTES[ib["elem"]])
                alloc: dict[str, Any] = {
                    "identity": max_id,
                    "base": next_base,
                    "virtual_base": next_base,
                    "size": sz,
                    "live": True,
                    "readable": True,
                    "writable": True,
                }
                if sz <= 1024:
                    alloc["bytes"] = [0] * sz
                else:
                    alloc["buffer"] = {"kind": "pattern", "bytes": [0]}
                c["allocations"].append(alloc)
                c["arguments"].append(
                    {"allocation": max_id, "offset": 0, "extent": int(ib["extent"]), "stride": 1}
                )
                next_base += step
        return c

    def validate_caller(self, caller: dict[str, Any]) -> bool:
        prepared = self._prepare_caller_with_internals(caller)
        req = self._attach_explicit_witness(
            {
                "operation": "verify-pipeline-caller",
                "profile": self._target,
                "device": self._device,
                "program": _wire_program_payload(self._program, self._contract),
                "caller": prepared,
            }
        )
        ans = self._worker.request(req, timeout=self._request_timeout)
        return ans.get("accepted") is True

    def stage_description(self, stage: str) -> dict[str, Any]:
        """Return the checked compiler description of a stage."""
        index = self._stage_index.get(stage)
        if index is None:
            raise Rejected(f"Unknown stage {stage!r}", code="unknown_stage")
        return copy.deepcopy(self._worker_stages[index]["description"])

    def output_budgets(self, stage: str, caller: dict[str, Any]) -> dict[str, Any]:
        """Get the checked numerical budget for a concrete stage-entry caller."""
        self.stage_description(stage)
        request = {
            "operation": "stage-output-budgets",
            "profile": self._target,
            "device": self._device,
            "program": _wire_program_payload(self._program, self._contract),
            "stage": stage,
            "caller": self._prepare_caller_with_internals(caller),
        }
        self._attach_explicit_witness(request)
        return self._worker.request(request, timeout=self._request_timeout)["output_budgets"]

    def execute(self, caller: dict[str, Any], *, original: bool = False) -> dict[str, Any]:
        prog = self._initial_program if original else self._program
        prepared = self._prepare_caller_with_internals(caller, program_ir=prog)
        req = self._attach_explicit_witness(
            {
                "operation": "execute-program",
                "profile": self._target,
                "device": self._device,
                "original": bool(original),
                "program": _wire_program_payload(prog, self._contract),
                "caller": prepared,
            },
            program_ir=prog,
        )
        ans = self._worker.request(req, timeout=self._request_timeout)
        obs = ans["observation"]
        # Return public allocations (matching caller's public allocation identities)
        pub_ids = {int(a["identity"]) for a in caller["allocations"]}
        return {
            "allocations": [a for a in obs["allocations"] if int(a["identity"]) in pub_ids],
            "all_allocations": obs["allocations"],
        }

    # ------------------------------------------------------------------
    # Export & Incremental Native Build
    # ------------------------------------------------------------------
    def recipe(self) -> dict[str, Any]:
        return build_recipe(
            problem_identity=self._problem_identity,
            compiler_sha256=self._compiler_sha256,
            pins_sha256=self._pins_sha256,
            target=self._target,
            allowed_policies=self._allowed_policies,
            blobs=self._blobs,
            steps=list(self._steps),
        )

    def emit_one(
        self,
        stage: str,
        *,
        argument_metadata: str = "contract-facts",
        min_blocks_per_sm: int | None = None,
    ) -> bytes:
        ans = self._emit_answer(stage, argument_metadata=argument_metadata, min_blocks_per_sm=min_blocks_per_sm)
        return ans["emission"].encode("ascii")

    def stage0_assurance(
        self,
        stage: str,
        *,
        argument_metadata: str = "contract-facts",
        min_blocks_per_sm: int | None = None,
    ) -> str | None:
        """The assurance of a `contraction.ordered_fp32_tiles` emission: "ots-proved" when the
        emitted text is the proved candidate of core/OrderedTileSyncEmission.v,
        "ots-proved+occupancy-hint" when that text carries an added `nvvm.minctasm` attribute (the theorem does
        not cover the attribute; the emitter adds the request's own blocks so a further min_blocks_per_sm
        request is refused), and "generic-serial" when argument_metadata "none", "contract-noalias", or
        "contract-bounds" printed the generic serial text instead of a tile kernel. None for every
        other stage, which makes no claim either way. `build()` records the same label in the stage's receipt."""
        ans = self._request_emission(stage, argument_metadata=argument_metadata, min_blocks_per_sm=min_blocks_per_sm)
        return ans.get("stage0_assurance")

    def emission_assurance(
        self,
        stage: str,
        *,
        argument_metadata: str = "contract-facts",
        min_blocks_per_sm: int | None = None,
    ) -> dict[str, str]:
        """Which printer produced the text `emit_one` returns for a stage, as the compiler reports it:
        {"label": "proved", "theorem": name} for the proved candidate of the named theorem (for loop.persistent_rnn
        also "supporting", the lemmas that connect it to the device premises), {"label": "async-sync-proved",
        "theorem": name} for a synchronization-proved async composite, or {"label": "general"} for the
        normalized printer's text of the stage source. A min_blocks_per_sm hint edits the text, adding
        "+occupancy-hint" to the label; contraction.ordered_fp32_conv adds such a hint by itself for most shapes.
        `build()` records the same label in the stage's receipt."""
        return self._request_emission(
            stage, argument_metadata=argument_metadata, min_blocks_per_sm=min_blocks_per_sm)["emission_assurance"]

    def _check_assurance(self, stage: str, assurance: dict[str, str]) -> None:
        """Unconditionally reject any emission whose label is outside VERIFIED_ASSURANCE."""
        if assurance["label"] not in VERIFIED_ASSURANCE:
            raise Rejected(
                f"Refusing the {assurance['label']} emission of stage {stage!r}",
                code="unverified_emission",
                diagnostic={
                    "code": "unverified_emission",
                    "stage": stage,
                    "assurance": dict(assurance),
                    "hint": "Lower the stage to a proved, backend-proved, async-sync-proved, or general kernel",
                },
            )

    def _emit_answer(
        self,
        stage: str,
        *,
        argument_metadata: str,
        min_blocks_per_sm: int | None,
    ) -> dict[str, Any]:
        ans = self._request_emission(stage, argument_metadata=argument_metadata, min_blocks_per_sm=min_blocks_per_sm)
        self._check_assurance(stage, ans["emission_assurance"])
        return ans

    def _request_emission(
        self,
        stage: str,
        *,
        argument_metadata: str,
        min_blocks_per_sm: int | None,
    ) -> dict[str, Any]:
        req: dict[str, Any] = {
            "operation": "emit-stage",
            "profile": self._target,
            "device": self._device,
            "program": _wire_single_stage_program(
                self._program,
                self._contract,
                stage,
                stage_index=self._stage_index,
                sep_set=self._sep_set,
                pub_buf_by_arg=self._pub_buf_by_arg,
                scalar_by_arg=self._scalar_by_arg,
            ),
            "stage": stage,
            "argument_metadata": argument_metadata,
        }
        if min_blocks_per_sm is not None:
            req["min_blocks_per_sm"] = int(min_blocks_per_sm)
        self._attach_explicit_witness(req)
        # An emit-stage request may build the proved stage-0 candidate (#1649) before the worker
        # caches it; give it at least _EMIT_REQUEST_TIMEOUT so a slow first build cannot turn into
        # a timeout where the legacy text used to come back.
        return self._worker.request(req, timeout=max(self._request_timeout, _EMIT_REQUEST_TIMEOUT))

    def emit(
        self,
        *,
        argument_metadata: str = "contract-facts",
        min_blocks_per_sm: int | None = None,
    ) -> dict[str, bytes]:
        return {
            st.id: self.emit_one(
                st.id,
                argument_metadata=argument_metadata,
                min_blocks_per_sm=min_blocks_per_sm,
            )
            for st in self._stage_infos
        }

    def build(
        self,
        out_dir: Path | str,
        *,
        cache_dir: Path | str | None = None,
        allow_serial: bool = False,
        argument_metadata: str = "contract-facts",
        min_blocks_per_sm: int | None = None,
        inspection_context: Any = nullcontext,
    ) -> BuildReceipt:
        return build_session(
            self,
            out_dir,
            cache_dir=cache_dir,
            allow_serial=allow_serial,
            argument_metadata=argument_metadata,
            min_blocks_per_sm=min_blocks_per_sm,
            inspection_context=inspection_context,
        )

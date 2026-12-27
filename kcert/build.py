"""Generic incremental content-addressed builder for KCert Session."""
from __future__ import annotations

from contextlib import nullcontext
import copy
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import re
import tempfile
from typing import TYPE_CHECKING, Any

from kcert.diagnostics import Rejected
from kcert.recipe import BUILD_RECEIPT_SCHEMA, BUILD_RECEIPT_SCHEMA_VERSION
from runtime.backend.mlir_nvvm import source_cooperative_launch, source_dynamic_shared_memory, validate_launch
from runtime.backend.mosaic_tpu import compile_mosaic_mlir
from runtime.backend.neuron_nki import compile_nki_source

if TYPE_CHECKING:
    from kcert.session import Session


def resolve_launch_shared_memory(launch: dict[str, Any], emission: bytes, target: str, *, native: bool = False) -> int:
    """Check the workgroup arena declared in the emitted kernel against its launch."""
    described = launch.get("dynamic_smem", 0)
    # Native subgraph binders can carry the exact arena in the checked launch.
    if native and described and b"// kcert.dynamic_smem_bytes" not in emission:
        validate_launch({"grid_dim": launch["grid"], "block_dim": launch["block"],
                         "dynamic_smem_bytes": described, "smem_optin": True}, target)
        return described
    size = source_dynamic_shared_memory(described, emission)
    if size != described:
        validate_launch({"grid_dim": launch["grid"], "block_dim": launch["block"],
                         "dynamic_smem_bytes": size, "smem_optin": True}, target)
    return size


def _emitted_entry_symbol(emission: bytes, fallback: str) -> str:
    """Return the actual gpu.func entry symbol present in the emitted MLIR."""
    text = emission.decode("ascii", errors="ignore")
    # 1. Custom MLIR syntax: gpu.func @<sym>(...)
    match = re.search(r"\bgpu\.func\s+@([A-Za-z0-9_$.-]+)\s*\(", text)
    if match:
        return match.group(1)
    # 2. Generic MLIR syntax with inherent sym_name on "gpu.func"
    match = re.search(r'"gpu\.func"\(\)\s*<\{[^}>\n]*\bsym_name\s*=\s*"([^"]+)"', text)
    if match:
        return match.group(1)
    # 3. Generic MLIR syntax with trailing attribute dictionary on "gpu.func"
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("})") and "gpu.kernel" in stripped:
            sym_match = re.search(r'\bsym_name\s*=\s*"([^"]+)"', stripped)
            if sym_match:
                return sym_match.group(1)
    return fallback


def _atomic_write_bytes(target: Path, data: bytes) -> None:
    """Atomically write bytes via a sibling temp file and os.replace."""
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=target.parent,
            prefix=f".{target.name}.",
            suffix=".tmp",
            delete=False,
        ) as fh:
            tmp_path = Path(fh.name)
            fh.write(data)
            fh.flush()
        os.replace(tmp_path, target)
    except BaseException:
        if tmp_path is not None:
            try:
                tmp_path.unlink(missing_ok=True)
            except OSError:
                pass
        raise


def _read_cached_emission(cached_file: Path) -> tuple[bytes, dict[str, Any]] | None:
    """A cached emission and its label record, or None (a miss) when the record is absent, incomplete or
    was written for other bytes."""
    try:
        emission = cached_file.read_bytes()
        record = json.loads(cached_file.with_suffix(".assurance.json").read_text(encoding="utf-8"))
        if record["emission_sha256"] != hashlib.sha256(emission).hexdigest():
            return None
        record["emission_assurance"]["label"], record["stage0_assurance"]
        return emission, record
    except (OSError, ValueError, KeyError, TypeError):
        return None


def _write_cached_emission(cached_file: Path, emission: bytes, labels: dict[str, Any]) -> None:
    record = {"emission_sha256": hashlib.sha256(emission).hexdigest(), **labels}
    _atomic_write_bytes(cached_file.with_suffix(".assurance.json"), (json.dumps(record) + "\n").encode("utf-8"))
    _atomic_write_bytes(cached_file, emission)


def _required_alignments(program: dict[str, Any]) -> dict[int, int]:
    """Alignment in bytes that native subgraph kernels need, by public parameter."""
    buffers = program.get("buffers", [])
    required: dict[int, int] = {}
    for stage in program["stages"]:
        alignment = (stage.get("subgraph_binding") or {}).get("required_alignment", 1)
        for arg in stage.get("args", []):
            if arg.get("kind") != "buffer":
                continue
            root = buffers[arg["buf"]]
            while root["kind"] == "subview":
                root = buffers[root["base"]]
            if root["kind"] == "public":
                required[root["param"]] = math.lcm(required.get(root["param"], 1), alignment)
    return required


def _receipt_contract(contract: dict[str, Any], required: dict[int, int]) -> dict[str, Any]:
    """The caller contract a launcher must establish (#1644): `kcert.launch` enforces it, other launchers must.

    `required` tightens the declared alignments to what the lowered kernels need.
    """
    return {
        "buffers": [
            {
                "argument": int(b["argument"]),
                # The larger of the two for powers of two.
                "alignment": math.lcm(max(1, int(b["alignment"])), required.get(int(b["argument"]), 1)),
                "readable": bool(b["readable"]),
                "writable": bool(b["writable"]),
            }
            for b in contract.get("buffers", [])
        ],
        "scalars": [
            {"argument": int(s["argument"]), "lower": int(s["lower"]), "upper": int(s["upper"])}
            for s in contract.get("scalars", [])
        ],
        "separations": [[int(a), int(b)] for a, b in contract.get("separations", [])],
        "values": copy.deepcopy(contract.get("values", [])),
    }


@dataclass(frozen=True)
class BuildReceipt:
    out_dir: Path
    problem_identity: str
    candidate_identity: str
    stages: tuple[dict[str, Any], ...]
    cache_hits: int
    cache_misses: int
    manifest_path: Path
    schema_version: int = BUILD_RECEIPT_SCHEMA_VERSION


def build_session(
    session: Session,
    out_dir: Path | str,
    *,
    cache_dir: Path | str | None = None,
    allow_serial: bool = False,
    argument_metadata: str = "contract-facts",
    min_blocks_per_sm: int | None = None,
    inspection_context: Any = nullcontext,
) -> BuildReceipt:
    """Incrementally emit and cache checked stage artifacts for a Session.

    Refuses unlowered serial stages by default (``allow_serial=False``) with
    ``Rejected(code="unlowered_stages")``.
    """
    stage_infos = session.stages()
    # Artifacts are keyed by stage id.
    ids = [st.id for st in stage_infos]
    repeated = sorted({i for i in ids if ids.count(i) > 1})
    if repeated:
        raise Rejected(
            f"Refusing to build stages that share an id: {', '.join(repeated)}",
            code="duplicate_stage",
            diagnostic={"code": "duplicate_stage", "stages": repeated,
                        "hint": "Pass distinct names to lower()"},
        )
    if not allow_serial:
        serial_ids = [st.id for st in stage_infos if st.state == "serial"]
        if serial_ids:
            raise Rejected(
                f"Refusing to build unlowered serial stages: {', '.join(serial_ids)}",
                code="unlowered_stages",
                diagnostic={
                    "code": "unlowered_stages",
                    "stages": serial_ids,
                    "detail": "Serial stages would emit 1x1x1 launches; lower them first or pass allow_serial=True",
                    "hint": "Call s.lower(stage_id, ...) on each serial stage before build()",
                },
            )

    out_path = Path(out_dir).resolve()
    out_path.mkdir(parents=True, exist_ok=True)
    cache_path = Path(cache_dir).resolve() if cache_dir is not None else None
    if cache_path is not None:
        cache_path.mkdir(parents=True, exist_ok=True)

    hits = 0
    misses = 0
    stage_records: list[dict[str, Any]] = []

    stage_by_id = {s["id"]: s for s in session._program["stages"]}
    ws_by_id = {w["id"]: w for w in session._worker_stages}
    mb_tag = "default" if min_blocks_per_sm is None else str(int(min_blocks_per_sm))
    with inspection_context():
        for st in stage_infos:
            raw_st = stage_by_id.get(st.id, {})
            is_nki = raw_st.get("backend") == "neuron-nki"
            is_tpu = raw_st.get("backend") == "mosaic-tpu"
            if is_nki:
                artifact_ext = str(raw_st.get("artifact_ext", ".nki.py"))
            elif is_tpu:
                artifact_ext = str(raw_st.get("artifact_ext", ".tpu.mlir"))
            else:
                artifact_ext = ".mlir"
            key_digest = hashlib.sha256(
                (
                    f"{session.compiler_sha256}:{session.pins_sha256}:"
                    f"{session._device}:{st.stage_identity}:{argument_metadata}:{mb_tag}"
                ).encode("utf-8")
            ).hexdigest()[:24]
            cache_key = f"{st.stage_identity}_{key_digest}{artifact_ext}"
            cached_file = (cache_path / cache_key) if cache_path is not None else None
            stage_out = out_path / f"{st.id}{artifact_ext}"

            cached = None if cached_file is None else _read_cached_emission(cached_file)
            if cached is not None:
                mlir_bytes, labels = cached
                session._check_assurance(st.id, labels["emission_assurance"])
                hits += 1
                from_cache = True
            else:
                answer = session._emit_answer(
                    st.id,
                    argument_metadata=argument_metadata,
                    min_blocks_per_sm=min_blocks_per_sm,
                )
                mlir_bytes = answer["emission"].encode("utf-8" if (is_nki or is_tpu) else "ascii")
                labels = {"emission_assurance": answer["emission_assurance"],
                          "stage0_assurance": answer.get("stage0_assurance")}
                if cached_file is not None:
                    _write_cached_emission(cached_file, mlir_bytes, labels)
                misses += 1
                from_cache = False

            _atomic_write_bytes(stage_out, mlir_bytes)
            ws_st = ws_by_id.get(st.id, {})
            ws_desc = ws_st.get("description", {}) if isinstance(ws_st, dict) else {}
            sym_ast = session._program.get("symbols", {}).get(st.symbol)
            fallback_symbol = (
                str(sym_ast["kernel_symbol"])
                if raw_st.get("kind") != "native_launch"
                and isinstance(sym_ast, dict)
                and sym_ast.get("kernel_symbol")
                else st.symbol
            )
            entry_symbol = str(raw_st.get("symbol", st.symbol)) if (is_nki or is_tpu) else _emitted_entry_symbol(mlir_bytes, fallback_symbol)
            rec: dict[str, Any] = {
                "id": st.id,
                "symbol": entry_symbol,
                "state": st.state,
                "policy": st.policy,
                "stage_identity": st.stage_identity,
                "artifact": str(stage_out),
                "cached": from_cache,
                # Which printer produced the artifact (#1704); see Session.emission_assurance.
                "emission_assurance": labels["emission_assurance"],
                "args": list(raw_st.get("args", [])),
                "launch": None
                if st.launch is None
                else {
                    "grid": list(st.launch.grid),
                    "block": list(st.launch.block),
                    "dynamic_smem": st.launch.dynamic_smem,
                },
            }
            if labels["stage0_assurance"] is not None:
                # Which kernel contraction.ordered_fp32_tiles printed (#1649); see Session.stage0_assurance.
                rec["stage0_assurance"] = labels["stage0_assurance"]
            if isinstance(ws_st, dict) and ws_st.get("numerical_steps"):
                # Budgeted source steps before the lowering (e.g. tf32-rna/v1, #1618); budgets add.
                rec["numerical_steps"] = json.loads(json.dumps(ws_st["numerical_steps"]))
                rec["relation"] = "+".join(
                    [str(step["policy"]) for step in ws_st["numerical_steps"]]
                    + ([] if st.policy == "exact" else [st.policy])
                )
            execution = ws_desc.get("numerical_evidence", {}).get("execution", {})
            if "operand_domain" in execution:
                rec["native_value_precondition"] = execution["operand_domain"]
            if is_nki:
                nki_text = mlir_bytes.decode("utf-8")
                stage_params = raw_st.get("subgraph_binding", {}).get("params", {}) if isinstance(raw_st, dict) else {}
                raw_manifest = raw_st.get("lifecycle_manifest")
                parsed_manifest: dict[str, Any] | None = None
                if isinstance(raw_manifest, dict):
                    parsed_manifest = raw_manifest
                elif isinstance(raw_manifest, str):
                    try:
                        loaded_manifest = json.loads(raw_manifest)
                        if isinstance(loaded_manifest, dict):
                            parsed_manifest = loaded_manifest
                    except json.JSONDecodeError:
                        parsed_manifest = None
                if parsed_manifest is not None and "sbuf_ssa_unpin" in parsed_manifest:
                    allow_unpinned_sbuf = bool(parsed_manifest.get("sbuf_ssa_unpin", False))
                else:
                    allow_unpinned_sbuf = bool(stage_params.get("sbuf_ssa_unpin", False))
                compile_receipt = compile_nki_source(
                    nki_text,
                    profile=session.target,
                    out_dir=out_path,
                    allow_unpinned_sbuf=allow_unpinned_sbuf,
                    manifest=raw_manifest,
                )
                rec["backend"] = "neuron-nki"
                rec["artifact_ext"] = artifact_ext
                rec["nki_source"] = nki_text
                rec["nki_sha256"] = compile_receipt["source_sha256"]
                rec["validation"] = compile_receipt["validation"]
                rec["compile_status"] = compile_receipt["status"]
                rec["neuron_compile"] = compile_receipt
                if raw_manifest is not None:
                    rec["lifecycle_manifest"] = (
                        parsed_manifest if parsed_manifest is not None else json.loads(raw_manifest)
                    )
            elif is_tpu:
                mosaic_text = mlir_bytes.decode("utf-8")
                raw_manifest = raw_st.get("lifecycle_manifest")
                compile_receipt = compile_mosaic_mlir(
                    mosaic_text,
                    profile=session.target,
                    out_dir=out_path,
                    manifest=raw_manifest,
                )
                rec["backend"] = "mosaic-tpu"
                rec["artifact_ext"] = artifact_ext
                rec["mosaic_source"] = mosaic_text
                rec["mosaic_sha256"] = compile_receipt["sha256"]
                rec["validation"] = compile_receipt["validation"]
                rec["compile_status"] = compile_receipt["status"]
                rec["tpu_compile"] = compile_receipt
                if raw_manifest is not None:
                    rec["lifecycle_manifest"] = (
                        json.loads(raw_manifest) if isinstance(raw_manifest, str) else raw_manifest
                    )
            elif st.launch is not None:
                rec["launch"]["dynamic_smem"] = resolve_launch_shared_memory(
                    rec["launch"], mlir_bytes, session.target, native=raw_st.get("kind") == "native_launch")
            if raw_st.get("kind") == "native_launch":
                rec["kind"] = "native_launch"
                if "argument_abi" in raw_st:
                    rec["argument_abi"] = list(raw_st["argument_abi"])
                if "bindings" in raw_st:
                    rec["bindings"] = raw_st["bindings"]
                if "tensor_maps" in raw_st:
                    rec["tensor_maps"] = raw_st["tensor_maps"]
                if "tensor_map_passing" in raw_st:
                    rec["tensor_map_passing"] = raw_st["tensor_map_passing"]
                if "subgraph_binding" in raw_st:
                    rec["subgraph_binding"] = raw_st["subgraph_binding"]
            else:
                rec["kind"] = "stage_launch" if st.state == "lowered" else "serial"
                if st.launch is not None:
                    if source_cooperative_launch(ws_desc, mlir_bytes):
                        rec["launch"]["cooperative"] = True
                if isinstance(ws_desc, dict) and "argument_abi" in ws_desc:
                    rec["argument_abi"] = list(ws_desc["argument_abi"])
                else:
                    rec["argument_abi"] = [
                        "pointer" if a.get("kind") == "buffer" else "index64"
                        for a in raw_st.get("args", [])
                    ]
                if isinstance(ws_desc, dict) and "tensor_maps" in ws_desc:
                    rec["tensor_maps"] = ws_desc["tensor_maps"]
                if isinstance(ws_desc, dict) and "tensor_map_passing" in ws_desc:
                    rec["tensor_map_passing"] = ws_desc["tensor_map_passing"]
            stage_records.append(rec)

    manifest = {
        "schema": BUILD_RECEIPT_SCHEMA,
        "schema_version": BUILD_RECEIPT_SCHEMA_VERSION,
        "problem_identity": session.problem_identity,
        "candidate_identity": session.candidate_identity,
        "compiler_sha256": session.compiler_sha256,
        "pins_sha256": session.pins_sha256,
        "target": session.target,
        "argument_metadata": argument_metadata,
        "public_params": list(session._program.get("public_params", [])),
        "buffers": list(session._program.get("buffers", [])),
        "contract": _receipt_contract(session._contract, _required_alignments(session._program)),
        "stages": stage_records,
    }
    manifest_path = out_path / "manifest.json"
    _atomic_write_bytes(
        manifest_path,
        (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8"),
    )

    return BuildReceipt(
        out_dir=out_path,
        problem_identity=session.problem_identity,
        candidate_identity=session.candidate_identity,
        stages=tuple(stage_records),
        cache_hits=hits,
        cache_misses=misses,
        manifest_path=manifest_path,
    )

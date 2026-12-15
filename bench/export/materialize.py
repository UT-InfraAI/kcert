"""Materialize full-size KCert pipelines (`source.mlir`, `contract.json`,
`pipeline.py`) per target and per config into benchmark problem folders:

    <problem_dir>/kcert/<target>/<config>/
        source.mlir
        contract.json
        pipeline.py
        recipe.json      (opt-in via --write-recipe; gitignored)
        optimized.mlir   (opt-in via --write-optimized; gitignored)

Usage:
    python3 -m bench.export.materialize --suite micro
    python3 -m bench.export.materialize --suite quant
    python3 -m bench.export.materialize --suite l1
    python3 -m bench.export.materialize --suite l2
    python3 -m bench.export.materialize --suite l3
    python3 -m bench.export.materialize --suite all
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import contextlib
import copy
from dataclasses import replace
import importlib
import inspect
import json
import os
from pathlib import Path
import re
import shutil
import sys
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.export import premises
from bench.export.l1 import L1StageSpec, export_l1_kernel, export_l1_stages
from bench.export.l2 import export_l2_chain, export_l2_gemm_problem, export_l2_pipeline
from bench.export.l3 import export_l3_model
from bench.export.quant import export_quant_problem
from kcert import Session
from kcert.program import format_stage_mlir, parse_single_stage_mlir
from kcert.synthesize.expand import EXPANDERS
from kcert.synthesize.same_index import synthesize_same_index_fusion
from runtime.export.program_builder import ExportedProgram

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

DEVICE_TAG = "kcert-materialize"

TARGETS: dict[str, str] = {
    "a100": "a100@v0",
    "h100": "h100@v0",
}


def _apply_step(
    sess: Session,
    sid: str,
    step: tuple[str, list[int], list[int], list[str]],
    policy: str = "exact",
) -> Session:
    name, sites, integers, strings = step
    kwargs: dict[str, Any] = {"at": list(sites)}
    if integers:
        kwargs["integers"] = list(integers)
    if strings:
        kwargs["strings"] = list(strings)
    if policy and policy != "exact":
        kwargs["policy"] = policy
    return sess.lower(sid, name, **kwargs)


def auto_lower_stage(sess: Session, sid: str) -> tuple[Session, str | None]:
    """Attempt to lower a single unlowered stage using standard registered passes."""
    labels = sess.labels(sid)
    first_label = next(iter(labels.keys()), None)
    at_outer: Any = first_label if first_label is not None else []

    attempts: list[tuple[str, Any, list[int], list[str]]] = [
        ("contraction.ordered_fp32_tiles", [], [128, 128, 16, 32, 64, 4, 2], []),
        ("contraction.ordered_fp32_tiles", [], [64, 128, 8, 32, 64, 4, 1], []),
        ("contraction.ordered_fp32_tiles", [], [32, 32, 8, 16, 16, 4, 1], []),
        ("contraction.ordered_fp32_tiles", [], [16, 16, 4, 8, 8, 2, 1], []),
        ("contraction.ordered_fp32_conv", [], [64, 64, 4, 32, 64, 2, 1], []),
        ("loop.parallelize", at_outer, [65535, 256], []),
        ("loop.parallelize", at_outer, [256, 256], []),
        ("loop.parallelize", at_outer, [64, 128], []),
        ("loop.map_output_folds", at_outer, [128, 128], []),
        ("loop.map_output_folds", at_outer, [32, 128], []),
        ("loop.map_output_folds", at_outer, [4, 32], []),
        ("loop.map_output_folds", at_outer, [1, 32], []),
        ("loop.parallelize", at_outer, [4, 64], []),
        ("loop.parallelize", at_outer, [1, 32], []),
        ("loop.output-group", at_outer, [1, 32], []),
        ("loop.map_rectangular", at_outer, [1, 32], []),
        ("loop.map_output_folds_tiled", at_outer, [1, 32, 1], []),
        ("loop.map_output_folds_tiled", at_outer, [1, 16, 1], []),
        ("loop.warp_row_layernorm", [], [32], []),
        ("loop.warp_row_softmax", [], [32], []),
        ("loop.reduce_i32_subgroup", [], [32], []),
    ]
    for name, at, ints, strs in attempts:
        try:
            kwargs: dict[str, Any] = {"at": at, "integers": ints}
            if strs:
                kwargs["strings"] = strs
            s2 = sess.lower(sid, name, **kwargs)
            if name == "loop.parallelize":
                # Follow flat loop.parallelize with width-4 vectorization whenever admitted
                try:
                    s2 = s2.lower(sid, "loop.vectorize", at=at, integers=[4])
                except Exception:
                    pass
            return s2, name
        except Exception:
            continue
    return sess, None


@contextlib.contextmanager
def _hopper_pingpong():
    """Enable Hopper WGMMA ping-pong conv strings during h100 spec construction."""
    prev = os.environ.get("KCERT_WGMMA_CONV_PINGPONG")
    os.environ["KCERT_WGMMA_CONV_PINGPONG"] = "1"
    try:
        yield
    finally:
        if prev is None:
            os.environ.pop("KCERT_WGMMA_CONV_PINGPONG", None)
        else:
            os.environ["KCERT_WGMMA_CONV_PINGPONG"] = prev


def _direct_gemm(
    exp: ExportedProgram,
    stages: set[str],
    variant: str,
    *,
    grid: int = 128,
    extra: dict[str, Any] | None = None,
) -> ExportedProgram:
    """Request the Hopper direct-RNE WGMMA kernel for the named GEMM stages."""
    params: dict[str, Any] = {"variant": variant, "grid": grid}
    if extra:
        params.update(extra)
    hints = tuple(
        replace(h, notes={**h.notes, "direct_tn": dict(params)}) if h.stage_id in stages else h
        for h in exp.stage_hints
    )
    return replace(exp, stage_hints=hints, allowed_policies=tuple(sorted({*exp.allowed_policies, "tf32-rne/v1"})))


def _guard_free_wgmma_conv(exp: ExportedProgram, *, pingpong: bool = True) -> ExportedProgram:
    """Request the Hopper guard-free (ping-pong -> premised) WGMMA convolution, keeping fallbacks."""
    hints = []
    for h in exp.stage_hints:
        if any(s[0] == premises.WGMMA_PASS and list(s[3]) in (["conv"], ["conv-premised"]) for s in h.steps):
            orig = tuple((*s[:3], ["conv"]) if s[0] == premises.WGMMA_PASS else s for s in h.steps)
            prem = tuple((*s[:3], ["conv-premised"]) if s[0] == premises.WGMMA_PASS else s for s in h.steps)
            if pingpong:
                pp = tuple((*s[:3], ["conv-pingpong"]) if s[0] == premises.WGMMA_PASS else s for s in h.steps)
                h = replace(h, steps=pp, notes={**h.notes, "fallback_steps_list": (prem, orig)})
            else:
                h = replace(h, steps=prem, notes={**h.notes, "fallback_steps": orig})
        hints.append(h)
    return replace(exp, stage_hints=tuple(hints))


def _with_stagger_k8(exp: ExportedProgram, stage_id: str = "gemm", *, strings: list[str] | None = None) -> ExportedProgram:
    """Attach a Hopper ordered_fp32_tiles schedule selector (default: stagger-k8)."""
    sel = list(strings) if strings is not None else ["stagger-k8"]
    hints = []
    for h in exp.stage_hints:
        if h.stage_id == stage_id:
            steps = tuple(
                (s[0], s[1], s[2], sel) if s[0] == "contraction.ordered_fp32_tiles" else s
                for s in h.steps
            )
            h = replace(h, steps=steps)
        hints.append(h)
    return replace(exp, stage_hints=tuple(hints))


def _with_stable_row_tail(exp: ExportedProgram, stage_ids: tuple[str, ...]) -> ExportedProgram:
    """Collapse a 5-stage stable softmax tail into one Hopper cta.stable_row launch."""
    hints = list(exp.stage_hints)
    if hints:
        h0 = hints[0]
        hints[0] = replace(h0, notes={**h0.notes, "stable_row_tail": list(stage_ids)})
    return replace(exp, stage_hints=tuple(hints))


def apply_hints_or_auto_lower(sess: Session, exp: ExportedProgram, *, strict_hints: bool = False) -> Session:
    """Apply ExportedProgram stage_hints where valid, then auto-lower any remaining serial stages."""
    from bench.export.l3_fusions import apply_fusion

    hint_by_id = {h.stage_id: h for h in exp.stage_hints}
    for hint in exp.stage_hints:
        sess = apply_fusion(sess, hint)
        if tail_ids := hint.notes.get("stable_row_tail"):
            sess = sess.lower(list(tail_ids), "cta.stable_row", variant="tail", vector_width=4)
        if tail := hint.notes.get("same_index_inplace_tail"):
            sess = sess.fuse([hint.stage_id, tail], name=hint.stage_id, mode="inplace")
            # Same-index fusion appends the consumer prefix before the shared loop.
            offset = hint_by_id[tail].steps[0][1][0]
            steps = tuple((name, [path[0] + offset, *path[1:]], ints, strs)
                          for name, path, ints, strs in hint.steps)
            hint_by_id[hint.stage_id] = replace(hint, steps=steps)
        if "score_producers" in hint.notes:
            eq, scale, fill = hint.notes["score_producers"]
            final = hint.stage_id + "_gathered"
            stages = [(scale, fill, final + "_scale"), (eq, final + "_scale", final + "_mask"),
                      (final + "_mask", hint.stage_id, final)]
            for (a, b, name), candidate in zip(stages, hint.notes["score_candidates"], strict=True):
                sess = sess.fuse([a, b], name=name, mode="drop", candidate=candidate)
            for step in hint.steps:
                sess = _apply_step(sess, final, step, policy=hint.policy)
        if "inplace_relu" in hint.notes:
            fusion = hint.notes["inplace_relu"]
            _, producer, _, _, _ = parse_single_stage_mlir(fusion["producer"])
            _, consumer, _, _, _ = parse_single_stage_mlir(fusion["consumer"])
            # Keep the two consumer parameters carried by the archived F1 ABI.
            candidate = synthesize_same_index_fusion(
                producer, consumer, fused_symbol=hint.stage_id, consumer_intermediate_param=0, mode="inplace",
            )
            sess = sess.fuse([hint.stage_id, fusion["consumer_stage"]], name=hint.stage_id,
                             mode="inplace", candidate=candidate)
            name, _, ints, strs = hint.steps[0]
            sess = _apply_step(sess, hint.stage_id, (name, [fusion["loop"]], ints, strs), policy=hint.policy)
            if name == "loop.parallelize" and len(hint.steps) > 1 and hint.steps[1][0] == "loop.vectorize":
                try:
                    sess = sess.lower(hint.stage_id, "loop.vectorize", at=[fusion["loop"] + 7], integers=[4])
                except Exception:
                    pass
    for st in list(sess.stages()):
        hint = hint_by_id.get(st.id)
        if hint and "direct_tn" in hint.notes:
            for step in hint.steps:
                sess = _apply_step(sess, st.id, step, policy=hint.policy)
            # A split-K request adds a partials stage, which needs its own name in each layer.
            names = {"names": [f"{st.id}_partials", st.id]} if "split_k" in hint.notes["direct_tn"] else {}
            sess = sess.lower(st.id, "contraction.strided_leaf", **names, **hint.notes["direct_tn"])
        elif hint and "conv_nhwc_splitk" in hint.notes:
            sess = sess.lower(st.id, "contraction.strided_leaf", policy=hint.policy, **hint.notes["conv_nhwc_splitk"])
        elif hint and "nhwc_bn_stats_cta" in hint.notes:
            sess = sess.lower(st.id, "cta.norm", policy=hint.policy, **hint.notes["nhwc_bn_stats_cta"])
        elif hint and "tf32_mma_bmm" in hint.notes:
            sess = sess.lower(st.id, "contraction.tf32_mma_bmm", policy=hint.policy, **hint.notes["tf32_mma_bmm"])
        elif hint and "krsc_pack_smem" in hint.notes:
            sess = sess.lower(st.id, "cta.norm", policy=hint.policy, **hint.notes["krsc_pack_smem"])
        elif hint and "stem_im2col_cta" in hint.notes:
            sess = sess.lower(st.id, "cta.norm", policy=hint.policy, **hint.notes["stem_im2col_cta"])
        elif hint and "small_tn" in hint.notes:
            for step in hint.steps:
                sess = _apply_step(sess, st.id, step, policy=hint.policy)
            sess = sess.lower(st.id, "contraction.strided_leaf", **hint.notes["small_tn"])
        elif hint and "pack_phase_blocktap" in hint.notes:
            grid = int(hint.notes["pack_phase_blocktap"])
            sess = sess.expand(st.id, via="pack_phase_weights")
            pack_id = f"{st.id}_pack_weights"
            packed_id = f"{st.id}_packed"
            pack_labels = sess.labels(pack_id)
            pack_at = next(iter(pack_labels.keys()), 0)
            sess = sess.lower(pack_id, "loop.parallelize", at=pack_at, integers=[65535, 256])
            sess = sess.lower(packed_id, "contraction.tf32_phase_blocktap", at=[], integers=[grid], policy="a100-tf32-mma/v1")
        elif hint and "weight_stream" in hint.notes:
            for step in hint.steps:
                sess = _apply_step(sess, st.id, step, policy=hint.policy)
            sess = sess.lower(st.id, "contraction.strided_leaf", variant="weight_stream_rne",
                              **hint.notes["weight_stream"])
        elif hint and hint.steps and "inplace_relu" not in hint.notes:
            ok = False
            last_err: Exception | None = None
            fallbacks = hint.notes.get("fallback_steps_list")
            if fallbacks is not None:
                step_candidates = (hint.steps, *fallbacks)
            elif "fallback_steps" in hint.notes:
                step_candidates = (hint.steps, hint.notes["fallback_steps"])
            else:
                step_candidates = (hint.steps,)
            for steps in filter(None, step_candidates):
                cur = sess
                try:
                    for step in steps:
                        cur = _apply_step(cur, st.id, step, policy=hint.policy)
                    # The compiler can accept a WGMMA request and print another kernel (bench/export/premises.py).
                    ok = (not premises.requests(steps, (premises.WGMMA_PASS,))
                          or premises.WGMMA_MARKER in cur.emit_one(st.id))
                except Exception as e:
                    last_err = e
                    continue
                if ok:
                    break
                last_err = RuntimeError("the WGMMA request printed no WGMMA instruction")
                if len(step_candidates) == 1:
                    raise RuntimeError(f"Stage {st.id}: {last_err}")
            if ok:
                sess = cur
                if hint.notes.get("try_vec4") and len(hint.steps) == 1 and hint.steps[0][0] == "loop.parallelize":
                    site = int(hint.steps[0][1][0])
                    try:
                        sess = sess.lower(st.id, "loop.vectorize", at=[site + 7], integers=[4])
                    except Exception:
                        pass
            elif strict_hints or hint.notes.get("required_schedule"):
                raise RuntimeError(f"Stage hint failed for {st.id} ({hint.steps}): {last_err}") from last_err
    for st in list(sess.stages()):
        if st.state != "lowered":
            sess, _ = auto_lower_stage(sess, st.id)
        hint = hint_by_id.get(st.id)
        if hint and (required := hint.notes.get("required_emission")):
            emission = sess.emit_one(st.id)
            missing = [marker for marker in required if marker.encode("ascii") not in emission]
            if missing:
                raise RuntimeError(f"Stage {st.id} lacks required native instructions or attributes {missing}")
    return sess


def render_pipeline_py(
    name: str,
    target_profile: str,
    config_name: str,
    recipe: dict[str, Any],
    *,
    synthesized_fusions: frozenset[tuple[str, ...]] = frozenset(),
) -> str:
    """Render a standalone runnable Python `kcert.Session` pass schedule (`pipeline.py`)."""
    allowed = tuple(recipe.get("allowed_policies", ("exact",)))
    steps = recipe.get("steps", [])
    blobs = recipe.get("blobs") or {}
    needed_blobs: list[str] = []
    seen_blobs: set[str] = set()
    for s in steps:
        if s.get("op") == "fuse" and "names" not in s and tuple(s["stages"]) not in synthesized_fusions:
            digest = s["candidate_blob"]
            if digest not in seen_blobs:
                seen_blobs.add(digest)
                needed_blobs.append(digest)

    lines: list[str] = [
        f'"""KCert pass schedule for {name} ({target_profile}, {config_name})."""',
        "from __future__ import annotations",
        "",
        "import json",
        "from pathlib import Path",
        "",
        "from kcert import Session",
        "",
        "HERE = Path(__file__).resolve().parent",
        f"TARGET = {target_profile!r}",
        f"ALLOWED_POLICIES = {allowed!r}",
    ]
    if needed_blobs:
        lines.extend(["", "CANDIDATES: dict[str, str] = {"])
        for digest in needed_blobs:
            blob = blobs[digest]
            mlir_text = "module {\n" + format_stage_mlir(blob["kernel_symbol"], blob) + "\n}\n"
            if '"""' not in mlir_text and "\\" not in mlir_text:
                lines.append(f'    {digest!r}: """\\\n{mlir_text}""",')
            else:
                lines.append(f"    {digest!r}: {mlir_text!r},")
        lines.append("}")
    lines.extend([
        "",
        "",
        "def apply(session: Session) -> Session:",
        '    """Apply the KCert optimization pass schedule."""',
    ])
    if not steps:
        lines.append("    return session")
    else:
        for st in steps:
            op = st.get("op", "lower")
            if op == "lower" and "family" in st:
                lines.append(
                    f"    session = session.lower({st['stages']!r}, {st['family']!r}, "
                    f"names={st['names']!r}, policy={st['policy']!r}, version={st['version']!r}, "
                    f"**{st['params']!r})"
                )
            elif op == "lower":
                stage_id = st["stages"][0]
                pname = st["pass"]
                sites = st.get("sites", [])
                params = st.get("params", {}) or {}
                pol = st.get("policy", "exact")
                arg_parts = [f"{stage_id!r}", f"{pname!r}", f"at={sites!r}"]
                if params.get("integers"):
                    arg_parts.append(f"integers={params['integers']!r}")
                if params.get("strings"):
                    arg_parts.append(f"strings={params['strings']!r}")
                if pol and pol != "exact":
                    arg_parts.append(f"policy={pol!r}")
                lines.append(f"    session = session.lower({', '.join(arg_parts)})")
            elif op == "prune_dead":
                lines.append("    session = session.prune_dead()")
            elif op == "reorder":
                lines.append(f"    session = session.reorder({st['first']!r}, {st['second']!r})")
            elif op == "drop_param":  # unused internal buffer (#1638): candidates synthesized again
                lines.append(f"    session = session.drop_param({st['buffer']!r})")
            elif op == "fuse" and "names" in st:  # multi-consumer inline_producer (#1638): synthesized again
                lines.append(
                    f"    session = session.fuse({st['stages']!r}, via={st['via']!r}, name={st['names']!r})"
                )
            elif op == "fuse":
                candidate = "" if tuple(st["stages"]) in synthesized_fusions else (
                    f", candidate=CANDIDATES[{st['candidate_blob']!r}]"
                )
                lines.append(
                    f"    session = session.fuse({st['stages']!r}, via={st['via']!r}, name={st['name']!r}, "
                    f"mode={st['modes'][0]!r}{candidate})"
                )
            elif op == "expand":
                stage_name = st.get("stage") or (st["stages"][0] if st.get("stages") else "")
                via = st["via"]
                ep_parts = [f"{stage_name!r}", f"via={via!r}"]
                if st.get("names"):
                    ep_parts.append(f"names={st['names']!r}")
                if st.get("policy") and st["policy"] != "exact":
                    ep_parts.append(f"policy={st['policy']!r}")
                expander = EXPANDERS.get(via)
                if expander is not None:
                    sig_params = inspect.signature(expander).parameters
                    accepts_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in sig_params.values())
                    allowed_keys = set(sig_params) - {"stage_ir", "prog_ir", "names", "contract", "through_ir"}
                else:
                    accepts_var_kw = True
                    allowed_keys = set()
                for k, v in (st.get("params") or {}).items():
                    if accepts_var_kw or k in allowed_keys:
                        ep_parts.append(f"{k}={v!r}")
                lines.append(f"    session = session.expand({', '.join(ep_parts)})")
        lines.append("    return session")

    lines.extend([
        "",
        "",
        'def run(*, executable: Path | str | None = None, device: str = "kcert-materialize") -> Session:',
        '    """Admit `source.mlir` + `contract.json` and apply the pass schedule."""',
        '    contract = json.loads((HERE / "contract.json").read_text(encoding="utf-8"))',
        '    kwargs = {"target": TARGET, "allowed_policies": ALLOWED_POLICIES, "device": device}',
        "    if executable is not None:",
        '        kwargs["executable"] = executable',
        '    session = Session(HERE / "source.mlir", contract, **kwargs)',
        "    return apply(session)",
        "",
        "",
        'if __name__ == "__main__":',
        "    print(run().mlir())",
        "",
    ])
    return "\n".join(lines)


def _render_recipe(recipe: dict[str, Any]) -> str:
    """Keep the schedule readable and serialize each content-addressed AST once on its own line."""
    fields = []
    for key, value in sorted(recipe.items()):
        if key == "blobs" and value:
            entries = [
                f"    {json.dumps(digest)}: {json.dumps(blob, sort_keys=True, separators=(',', ':'))}"
                for digest, blob in sorted(value.items())
            ]
            encoded = "{\n" + ",\n".join(entries) + "\n  }"
        else:
            encoded = json.dumps(value, indent=2, sort_keys=True).replace("\n", "\n  ")
        fields.append(f"  {json.dumps(key)}: {encoded}")
    return "{\n" + ",\n".join(fields) + "\n}\n"


def materialize_program(
    problem_dir: Path,
    target_key: str,
    config_name: str,
    exp: ExportedProgram,
    *,
    schedule_steps: list[tuple[str, str, Any, list[int], list[str], str]] | Any = None,
    verify_replay: bool = True,
    write_optimized_mlir: bool = False,
    write_recipe: bool = False,
) -> dict[str, Any]:
    """Admit, optimize, replay-verify, and write artifacts to `<problem_dir>/kcert/<target>/<config>/`."""
    target_profile = TARGETS[target_key]
    out_dir = problem_dir / "kcert" / target_key / config_name

    sess = exp.open_session(target=target_profile, device=DEVICE_TAG, executable=EXE)
    if callable(schedule_steps):
        sess = schedule_steps(sess)
    elif schedule_steps is not None:
        for sid, pname, at, ints, strs, pol in schedule_steps:
            eff_sid = sid or sess.stages()[0].id
            kwargs: dict[str, Any] = {"at": at}
            if ints:
                kwargs["integers"] = list(ints)
            if strs:
                kwargs["strings"] = list(strs)
            if pol and pol != "exact":
                kwargs["policy"] = pol
            sess = sess.lower(eff_sid, pname, **kwargs)
    else:
        sess = apply_hints_or_auto_lower(sess, exp)

    recipe = sess.recipe()
    optimized_mlir = sess.mlir() if write_optimized_mlir else ""

    replay_ok = False
    if verify_replay:
        replayed = Session.replay(
            exp.mlir,
            exp.contract,
            recipe,
            device=DEVICE_TAG,
            executable=EXE,
        )
        if replayed.candidate_identity != sess.candidate_identity:
            raise AssertionError(f"Replay identity mismatch in {out_dir}")
        if write_optimized_mlir and replayed.mlir() != optimized_mlir:
            raise AssertionError(f"Replay MLIR mismatch in {out_dir}")
        replay_ok = True

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "source.mlir").write_text(exp.mlir, encoding="utf-8")
    (out_dir / "contract.json").write_text(
        json.dumps(exp.contract, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    for legacy in ("pipeline.mlir", "pipeline_contract.json"):
        legacy_path = out_dir / legacy
        if legacy_path.exists():
            legacy_path.unlink()
    synthesized_fusions = set()
    for hint in exp.stage_hints:
        if "same_index_inplace_tail" in hint.notes:
            synthesized_fusions.add((hint.stage_id, hint.notes["same_index_inplace_tail"]))
        if "norm_clamp" in hint.notes:
            synthesized_fusions.add((hint.stage_id, hint.notes["norm_clamp"][0]))
        if "residual_normalizations" in hint.notes:
            (left, right, add, relu), _ = hint.notes["residual_normalizations"]
            synthesized_fusions.update(((left, add), ("residual_relu__step0", relu),
                                        (right, "residual_relu")))
    (out_dir / "pipeline.py").write_text(
        render_pipeline_py(exp.name, target_profile, config_name, recipe, synthesized_fusions=frozenset(synthesized_fusions)),
        encoding="utf-8",
    )
    recipe_path = out_dir / "recipe.json"
    if write_recipe:
        recipe_path.write_text(
            _render_recipe(recipe),
            encoding="utf-8",
        )
    elif recipe_path.exists():
        recipe_path.unlink()
    opt_path = out_dir / "optimized.mlir"
    if write_optimized_mlir:
        opt_path.write_text(optimized_mlir, encoding="utf-8")
    elif opt_path.exists():
        opt_path.unlink()

    stages = sess.stages()
    return {
        "dir": str(out_dir.relative_to(ROOT)),
        "target": target_profile,
        "config": config_name,
        "stages": len(stages),
        "lowered": sum(1 for s in stages if s.state == "lowered"),
        "steps": len(recipe.get("steps", [])),
        "replay": replay_ok,
    }


def _load_plan_steps(plan_path: Path) -> list[tuple[str, list[int], list[int], list[str]]]:
    data = json.loads(plan_path.read_text(encoding="utf-8"))
    out = []
    for p in data.get("passes", []):
        out.append((
            str(p["name"]),
            [int(x) for x in p.get("sites", [])],
            [int(x) for x in p.get("integers", [])],
            [str(x) for x in p.get("strings", [])],
        ))
    return out


# ---------------------------------------------------------------------------
# Parallel job runner
# ---------------------------------------------------------------------------

def _run_job_tuple(job: tuple[Any, ...]) -> tuple[bool, Any]:
    kind = job[0]
    try:
        if kind == "program":
            _, problem_dir, target_key, config_name, exp, schedule_steps = job[:6]
            write_opt = job[6] if len(job) > 6 else False
            write_recipe = job[7] if len(job) > 7 else False
            res = materialize_program(
                problem_dir,
                target_key,
                config_name,
                exp,
                schedule_steps=schedule_steps,
                write_optimized_mlir=write_opt,
                write_recipe=write_recipe,
            )
            return True, res
        raise ValueError(f"Unknown job kind: {kind}")
    except Exception as e:
        label = f"{job[1].relative_to(ROOT)}/{job[2]}/{job[3]}"
        return False, (label, f"{type(e).__name__}: {e}")


def _sanitize_job(job: tuple[Any, ...]) -> tuple[Any, ...]:
    if job[0] == "program" and job[4].consistent is not None:
        return (job[0], job[1], job[2], job[3], replace(job[4], consistent=None), *job[5:])
    return job


def _execute_jobs(jobs: list[tuple[Any, ...]], workers: int) -> tuple[list[dict[str, Any]], list[tuple[str, str]]]:
    results: list[dict[str, Any]] = []
    errors: list[tuple[str, str]] = []
    jobs = [_sanitize_job(j) for j in jobs]
    if workers <= 1 or len(jobs) <= 2:
        for job in jobs:
            ok, payload = _run_job_tuple(job)
            (results if ok else errors).append(payload)
        return results, errors
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_run_job_tuple, job) for job in jobs]
        for fut in as_completed(futs):
            ok, payload = fut.result()
            (results if ok else errors).append(payload)
    results.sort(key=lambda r: r["dir"])
    errors.sort(key=lambda e: e[0])
    return results, errors


def _clean_suite_kcert(suite_dir: Path) -> None:
    for kd in list(suite_dir.rglob("kcert")):
        if kd.is_dir():
            shutil.rmtree(kd)


# ---------------------------------------------------------------------------
# Suite 1: bench/micro/
# ---------------------------------------------------------------------------

def build_micro_jobs() -> tuple[list[tuple[Any, ...]], list[tuple[str, str]]]:
    jobs: list[tuple[Any, ...]] = []
    errors: list[tuple[str, str]] = []
    micro_root = ROOT / "bench/micro"

    items: list[tuple[Path, str, Path, Path, Path | None]] = [
        (micro_root / "compiler_m2/increment", "default", micro_root / "compiler_m2/increment/source.mlir", micro_root / "compiler_m2/increment/contract.json", micro_root / "compiler_m2/increment/plan.json"),
        (micro_root / "pointwise_fp32_add", "default", micro_root / "pointwise_fp32_add/source.mlir", micro_root / "pointwise_fp32_add/contract.json", None),
        (micro_root / "transpose_f32", "default", micro_root / "transpose_f32/source.mlir", micro_root / "transpose_f32/contract.json", micro_root / "transpose_f32/plan.json"),
    ]

    for pdir, cfg, src, ct_path, plan_path in items:
        ct = json.loads(ct_path.read_text())
        steps = _load_plan_steps(plan_path) if plan_path is not None else []
        exp = export_l1_kernel(src, ct, name=pdir.name, steps=steps)
        for tkey in ("a100", "h100"):
            jobs.append(("program", pdir, tkey, cfg, exp, None))

    return jobs, errors


# ---------------------------------------------------------------------------
# Suite 2: bench/quant/ (full benchmark sizes)
# ---------------------------------------------------------------------------

def _emitted_op_paths(mlir_text: str, op_name: str) -> list[list[int]]:
    """Locate nested operation site paths inside the emitted generic `gpu.func` body."""
    lines = mlir_text.splitlines()
    i = 0
    while i < len(lines) and '"gpu.func"' not in lines[i]:
        i += 1
    while i < len(lines) and not lines[i].lstrip().startswith("^bb0"):
        i += 1
    i += 1
    out: list[list[int]] = []
    stack: list[list[Any]] = [[[], 0, False, 0]]
    while i < len(lines) and stack:
        s = lines[i].strip()
        i += 1
        if not s or s.startswith("//"):
            continue
        if s.startswith("})"):
            stack.pop()
            if stack and stack[-1][2]:
                stack.pop()
            continue
        if s == "}, {":
            stack.pop()
            if_frame = stack[-1]
            if_frame[3] += 1
            stack.append([if_frame[0] + [if_frame[3]], 0, False, 0])
            continue
        if s.startswith("^bb"):
            continue
        m = re.match(r'(?:%[^\s=]+(?:\s*,\s*%[^\s=]+)*\s*=\s*)?"([^"]+)"\(', s)
        if not m:
            continue
        name = m.group(1)
        frame = stack[-1]
        path = frame[0] + [frame[1]]
        frame[1] += 1
        if name == op_name:
            out.append(path)
        if s.endswith("({"):
            if name == "scf.if":
                stack.append([path, 0, True, 0])
                stack.append([path + [0], 0, False, 0])
            else:
                stack.append([path, 0, False, 0])
    return out


def _awq_gemv_distributed_schedule(sess: Session) -> Session:
    """Verified 9-pass warp-parallel AWQ GEMV schedule (docs/AWQ_GEMV_REPORT.md)."""
    sid = sess.stages()[0].id
    sess = sess.lower(sid, "parallel-half-dot-fp16", at=[13, 2, 8], integers=[32], policy="fp16-rounded-dot/v1")
    sess = sess.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[8])
    loops = _emitted_op_paths(sess.emit_one(sid, argument_metadata="none").decode("utf-8"), "scf.for")
    sess = sess.lower(sid, "loop.unroll_hint", at=loops[1], integers=[32])
    sess = sess.lower(sid, "gpu.coarsen_participants", at=[], integers=[2])
    sess = sess.lower(sid, "loop.fuse_current_readonly_flat_members", at=[])
    while True:
        sites = _emitted_op_paths(sess.emit_one(sid, argument_metadata="none").decode("utf-8"), "arith.sitofp")
        positions = {tuple(site) for site in sites}
        eligible = [site for site in sites if tuple(site[:-1] + [site[-1] + 1]) in positions]
        applied = False
        for site in eligible:
            try:
                sess = sess.lower(sid, "integer.pack_int4_decode", at=site)
                applied = True
                break
            except Exception:
                continue
        if not applied:
            break
    loops = _emitted_op_paths(sess.emit_one(sid, argument_metadata="none").decode("utf-8"), "scf.for")
    sess = sess.lower(sid, "loop.tile_ordered", at=loops[0], integers=[16, 32])
    loops = _emitted_op_paths(sess.emit_one(sid, argument_metadata="none").decode("utf-8"), "scf.for")
    sess = sess.lower(sid, "loop.unroll_hint", at=loops[2], integers=[16])
    sess = sess.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[8])
    return sess


def _torque_awq_distributed_schedule(sess: Session) -> Session:
    """Verified 6-pass exact warp-distributed Torque AWQ 4096x4096 schedule."""
    sid = sess.stages()[0].id
    st = sess._program["stages"][0]
    fn = sess._program["symbols"][st["symbol"]]
    ops = fn["body"]["operations"]
    outer_site, outer = next((i, op) for i, op in enumerate(ops) if op["name"] == "scf.for")
    row_site, row = next((i, op) for i, op in enumerate(outer["regions"][0]["operations"]) if op["name"] == "scf.for")
    fold_site, fold = next(
        (i, op) for i, op in enumerate(row["regions"][0]["operations"])
        if op["name"] == "scf.for" and len(op["results"]) == 32
    )
    comp = fold["regions"][0]["operations"]
    assert comp[4]["name"] == "arith.shrui" and comp[9]["name"] == "arith.addi"
    group_op, shift_op = comp[9]["operands"][1][0], comp[4]["operands"][1][0]
    sess = sess.lower(sid, "loop.distribute_carries", at=[outer_site, row_site, fold_site], integers=[1, 4096, group_op, shift_op])
    sess = sess.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[8])
    sess = sess.lower(sid, "gpu.coarsen_participants", at=[], integers=[2])
    sess = sess.lower(sid, "loop.fuse_current_readonly_members", at=[])
    sess = sess.lower(sid, "integer.pack_int4_fp32", at=[])
    sess = sess.lower(sid, "memory.fp16.vector_load", at=[])
    return sess


def _torque_nf4_distributed_schedule(sess: Session) -> Session:
    """Verified 6-pass exact warp-distributed Torque NF4 4096x4096 schedule."""
    sid = sess.stages()[0].id
    st = sess._program["stages"][0]
    fn = sess._program["symbols"][st["symbol"]]
    ops = fn["body"]["operations"]
    outer_site, outer = next((i, op) for i, op in enumerate(ops) if op["name"] == "scf.for")
    row_site, row = next((i, op) for i, op in enumerate(outer["regions"][0]["operations"]) if op["name"] == "scf.for")
    fold_site, fold = next(
        (i, op) for i, op in enumerate(row["regions"][0]["operations"])
        if op["name"] == "scf.for" and len(op["results"]) == 32
    )
    component = fold["regions"][0]["operations"]
    sub = next(op for op in component if op["name"] == "scf.for")
    body = sub["regions"][0]["operations"]
    eight = body[0]["operands"][1][0]
    shift = next(op for op in body if op["name"] == "arith.shrui")["operands"][1][0]
    sess = sess.lower(
        sid,
        "loop.distribute_carries",
        at=[outer_site, row_site, fold_site],
        integers=[1, 4096, eight, shift, 0, 1, 8, 0, 1, 4],
    )
    paths = _emitted_op_paths(sess.emit_one(sid, argument_metadata="none").decode("utf-8"), "scf.for")
    leaves = [p for p in paths if not any(len(o) > len(p) and o[:len(p)] == p for o in paths)]
    for path in leaves:
        sess = sess.lower(sid, "loop.unroll_hint", at=path, integers=[4])
    sess = sess.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[8])
    sess = sess.lower(sid, "gpu.coarsen_participants", at=[], integers=[2])
    sess = sess.lower(sid, "loop.fuse_current_readonly_members", at=[])
    sess = sess.lower(sid, "memory.constant_lookup", at=[])
    return sess


def build_quant_jobs() -> tuple[list[tuple[Any, ...]], list[tuple[str, str]]]:
    jobs: list[tuple[Any, ...]] = []
    errors: list[tuple[str, str]] = []
    qroot = ROOT / "bench/quant"

    # 1. awq_dequantize: wide (full matrix FP16: loop.output-group [22] [8192, 256]) + f16 + f32
    for variant, site, ints in (("wide", [22], [8192, 256]), ("f16", [21], [4, 64]), ("f32", [21], [1, 32])):
        try:
            exp = export_quant_problem("awq_dequantize", variant=variant)
            steps = [("", "loop.output-group", site, ints, [], "exact")]
            for tkey in ("a100", "h100"):
                jobs.append(("program", qroot / "awq_dequantize", tkey, variant, exp, steps))
        except Exception as e:
            errors.append((f"bench/quant/awq_dequantize/{variant}", f"{type(e).__name__}: {e}"))

    # 2. awq_gemv: full 4096x4096 warp-parallel fused/tiled schedule + f16_rounded_dot
    try:
        exp_g_full = export_quant_problem("awq_gemv", variant="parametric", k=4096, columns=4096, policy="fp16-rounded-dot/v1")
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "awq_gemv", tkey, "full_4096x4096", exp_g_full, _awq_gemv_distributed_schedule))
    except Exception as e:
        errors.append(("bench/quant/awq_gemv/full_4096x4096", f"{type(e).__name__}: {e}"))
    try:
        exp_g_f16 = export_quant_problem("awq_gemv", variant="f16", policy="fp16-rounded-dot/v1")
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "awq_gemv", tkey, "f16_rounded_dot", exp_g_f16, [("", "parallel-half-dot-fp16", [13, 2, 8], [32], [], "fp16-rounded-dot/v1")]))
    except Exception as e:
        errors.append(("bench/quant/awq_gemv/f16_rounded_dot", f"{type(e).__name__}: {e}"))

    # 3. bitnet_ternary: full 2560x2560 with integer.ternary_dot16 + output_folds & subgroup_i32
    try:
        exp_bn = export_quant_problem("bitnet_ternary", n=2560, k=2560)
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "bitnet_ternary", tkey, "full_2560x2560", exp_bn, [
                ("", "integer.ternary_dot16", [], [], [], "exact"),
                ("", "loop.map_output_folds", "row", [80, 32], [], "exact"),
            ]))
            jobs.append(("program", qroot / "bitnet_ternary", tkey, "full_2560x2560_subgroup_i32", exp_bn, [
                ("", "loop.reduce_i32_subgroup", [], [32], [], "exact"),
            ]))
    except Exception as e:
        errors.append(("bench/quant/bitnet_ternary", f"{type(e).__name__}: {e}"))

    # 4. torque_awq: small full + 4096x4096 6-pass warp-distributed schedule
    try:
        exp_tawq = export_quant_problem("torque_awq")
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_awq", tkey, "full", exp_tawq, [
                ("", "integer.pack_int4_fp32", [], [], [], "exact"),
                ("", "loop.map_output_folds", "loop0", [128, 32], [], "exact"),
            ]))
    except Exception as e:
        errors.append(("bench/quant/torque_awq/full", f"{type(e).__name__}: {e}"))
    try:
        exp_tawq_4096 = export_quant_problem("torque_awq", k=4096, columns=4096)
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_awq", tkey, "full_4096x4096", exp_tawq_4096, _torque_awq_distributed_schedule))
    except Exception as e:
        errors.append(("bench/quant/torque_awq/full_4096x4096", f"{type(e).__name__}: {e}"))

    # 5. torque_gptq: full 4096x4096 pipeline with integer.pack_int4_fp32 + unroll(16) + 32x128/256x16 tiled folds
    try:
        from bench.quant.torque_gptq.suite import Shape as GptqShape
        shape = GptqShape(k=4096, columns=4096)
        exp_gptq = export_quant_problem("torque_gptq", variant="pipeline", k=4096, columns=4096)
        steps = [
            ("pass1", "integer.pack_int4_fp32", [], [], [], "exact"),
            ("pass1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("pass1", "loop.map_output_folds_tiled", "row", [shape.tiles, 32, 128], ["static_launch"], "exact"),
            ("reduce", "loop.map_output_folds_tiled", "row", [1, 256, 16], ["static_launch"], "exact"),
        ]
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_gptq", tkey, "full_4096x4096", exp_gptq, steps))
    except Exception as e:
        errors.append(("bench/quant/torque_gptq", f"{type(e).__name__}: {e}"))

    # 6. torque_nf4: full 4096x4096 6-pass warp-distributed schedule + constant_lookup
    try:
        exp_nf4 = export_quant_problem("torque_nf4", k=4096, columns=4096)
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_nf4", tkey, "full_4096x4096", exp_nf4, _torque_nf4_distributed_schedule))
    except Exception as e:
        errors.append(("bench/quant/torque_nf4/full_4096x4096", f"{type(e).__name__}: {e}"))
    try:
        exp_nf4_fp32 = export_quant_problem("torque_nf4_fp32", variant="full")
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_nf4", tkey, "full_fp32", exp_nf4_fp32, None))
    except Exception as e:
        errors.append(("bench/quant/torque_nf4/full_fp32", f"{type(e).__name__}: {e}"))
    try:
        exp_book = export_quant_problem("torque_nf4_lookup", variant="book-0")
        for tkey in ("a100", "h100"):
            jobs.append(("program", qroot / "torque_nf4", tkey, "lookup_book0", exp_book, [("", "memory.constant_lookup", [], [], [], "exact")]))
    except Exception as e:
        errors.append(("bench/quant/torque_nf4/lookup_book0", f"{type(e).__name__}: {e}"))

    return jobs, errors


# ---------------------------------------------------------------------------
# Suite 3: bench/kernelbench/l1/ (FULL KernelBench sizes)
# ---------------------------------------------------------------------------

def build_l1_jobs() -> tuple[list[tuple[Any, ...]], list[tuple[str, str]]]:
    jobs: list[tuple[Any, ...]] = []
    errors: list[tuple[str, str]] = []
    l1_root = ROOT / "bench/kernelbench/l1"
    handled: set[Path] = set()

    def _add(pdir: Path, tkeys: tuple[str, ...], cfg: str, exp: ExportedProgram, steps=None):
        handled.add(pdir)
        for tk in tkeys:
            jobs.append(("program", pdir, tk, cfg, exp, steps))

    # 1. All L1 folders with explicit `full/source.mlir` + `full/contract.json`
    _L1_FP32_GEMM_TILES: dict[str, list[int]] = {
        "square_matmul": [64, 128, 8, 32, 64, 4, 3],
        "standard_matmul": [48, 128, 8, 48, 32, 4, 3],
        "small_k_matmul": [64, 128, 8, 32, 64, 4, 3],
        "irregular_matmul": [48, 64, 8, 48, 64, 4, 8],
        "tall_skinny_matmul": [64, 128, 16, 32, 64, 4, 4],
        "tensor_3d_matmul": [64, 128, 8, 32, 64, 4, 2],
        "tensor_4d_matmul": [64, 128, 16, 32, 64, 4, 3],
        "symmetric_matmul": [64, 128, 8, 32, 64, 4, 3],
    }
    _L1_H100_FULL_STEPS: dict[str, tuple[tuple[str, list[int], list[int], list[str]], ...]] = {
        "square_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 16, 64, 64, 8, 2], []),),
        "standard_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 16, 64, 64, 8, 2], []),),
        "batched_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 16, 32, 64, 4, 2], []),),
        "irregular_matmul": (("contraction.ordered_fp32_tiles", [], [64, 128, 8, 32, 64, 4, 3], []),),
        "tensor_3d_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 8, 64, 64, 4, 2], []),),
        "symmetric_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 16, 64, 64, 8, 2], []),),
        "transposed_a_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 8, 64, 64, 4, 2], []),),
        "transposed_b_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 8, 64, 64, 4, 2], ["stagger-k8"]),),
        "transposed_both_matmul": (("contraction.ordered_fp32_tiles", [], [128, 128, 8, 64, 64, 4, 2], []),),
        "matrix_scalar": (("loop.parallelize", [2], [1048576, 256], []), ("loop.vectorize", [9], [4], [])),
        "avg_pool2d": (
            ("loop.unroll_hint", [13, 2, 0], [11], []),
            ("loop.map_output_folds_tiled", [13], [1024, 256, 16], ["static_launch"]),
        ),
    }
    _L1_CUSTOM_FULL = {"matvec", "large_k_matmul", "upper_triangular_matmul", "lower_triangular_matmul"}
    for cat in sorted(l1_root.iterdir()):
        if not cat.is_dir() or cat.name.startswith("_"):
            continue
        for d in sorted(cat.iterdir()):
            if not d.is_dir() or d.name.startswith("_") or d.name in _L1_CUSTOM_FULL:
                continue
            full_dir = d / "full"
            if (full_dir / "source.mlir").exists() and (full_dir / "contract.json").exists():
                try:
                    ct = json.loads((full_dir / "contract.json").read_text())
                    plan_p = full_dir / "plan.json"
                    steps = _load_plan_steps(plan_p) if plan_p.exists() else ()
                    if not steps and d.name in _L1_FP32_GEMM_TILES:
                        steps = (("contraction.ordered_fp32_tiles", [], _L1_FP32_GEMM_TILES[d.name], []),)
                    exp = export_l1_kernel(full_dir / "source.mlir", ct, name=f"{d.name}_full", steps=steps)
                    if d.name in _L1_H100_FULL_STEPS:
                        _add(d, ("a100",), "full", exp)
                        exp_h100 = export_l1_kernel(full_dir / "source.mlir", ct, name=f"{d.name}_full", steps=_L1_H100_FULL_STEPS[d.name])
                        _add(d, ("h100",), "full", exp_h100)
                    else:
                        _add(d, ("a100", "h100"), "full", exp)
                except Exception as e:
                    errors.append((f"{d.relative_to(ROOT)}/full", f"{type(e).__name__}: {e}"))

    # L1 #6 Large-K FP32 Matmul: 2-stage Split-K (S=512, KS=1024) + exact ordered FP32 reduce
    try:
        from bench.kernelbench.l1.gemm.large_k_matmul import split as lk_fp32_split
        d = l1_root / "gemm/large_k_matmul"
        if d.is_dir():
            sp6 = lk_fp32_split.ORIGINAL
            specs6 = [
                L1StageSpec(
                    "split_partials",
                    sp6.partials_source(),
                    sp6.partials_contract(),
                    ["a", "b", "w", ("const", sp6.rows), ("const", sp6.n), ("const", sp6.ks)],
                    policy="exact",
                    steps=(("contraction.ordered_fp32_tiles", [], [64, 128, 16, 32, 64, 4, 3], []),),
                ),
                L1StageSpec(
                    "split_reduce",
                    sp6.reduce_source(),
                    sp6.reduce_contract(),
                    ["w", "c", ("const", sp6.m)],
                    policy="exact",
                    steps=(
                        ("index.narrow_readonly", [6, 1, 0], [32], []),
                        ("loop.unroll_hint", [6, 1, 0], [16], []),
                        ("loop.map_output_folds", [6], [256, 256], []),
                    ),
                ),
            ]
            _add(d, ("a100", "h100"), "full", export_l1_stages(specs6, name="large_k_matmul_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/large_k_matmul/full", f"{type(e).__name__}: {e}"))

    # L1 #14, #15 Triangular FP32 Matmuls: masked contraction skipping zero tiles
    try:
        from bench.kernelbench.l1.gemm.gemm_masked.workload import MaskedShape as _TriMaskedShape
        for gname, tri in (("upper_triangular_matmul", "upper"), ("lower_triangular_matmul", "lower")):
            d = l1_root / "gemm" / gname
            if d.is_dir():
                sh_tri = _TriMaskedShape(4096, 4096, 4096, f"kernelbench_{gname}", triangle=tri)
                _add(
                    d,
                    ("a100", "h100"),
                    "full",
                    export_l1_kernel(
                        sh_tri.source(),
                        sh_tri.contract(),
                        name=f"{gname}_full",
                        steps=(("contraction.ordered_fp32_tiles", [], [64, 128, 8, 32, 64, 4, 3], []),),
                    ),
                )
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/triangular_matmul/full", f"{type(e).__name__}: {e}"))

    # 2. L1 activations with FULL in workload.py
    def _align16_contract(ct: dict[str, Any]) -> dict[str, Any]:
        out = copy.deepcopy(ct)
        out["buffers"] = [dict(b, alignment=max(int(b.get("alignment", 4)), 16)) for b in out.get("buffers", [])]
        return out

    act_root = l1_root / "activation"
    # elu_selu: guarded form with 16-byte alignment and width-4 vectorization
    try:
        m = importlib.import_module("bench.kernelbench.l1.activation.elu_selu.workload")
        d = act_root / "elu_selu"
        for prob in ("elu", "selu"):
            src, ct, _ = m.fixture(prob, m.FULL, form="guarded")
            ct16 = _align16_contract(ct)
            steps_a100 = (
                ("loop.parallelize", list(m.SOURCE_LOOP), [393216, 1024], []),
                ("loop.vectorize", list(m.MAPPED_LOOP), [4], []),
            )
            steps_h100 = (
                ("loop.parallelize", list(m.SOURCE_LOOP), [1572864, 256], []),
                ("loop.vectorize", list(m.MAPPED_LOOP), [4], []),
            )
            _add(d, ("a100",), f"{prob}_full", export_l1_kernel(src, ct16, name=f"{prob}_full", steps=steps_a100))
            _add(d, ("h100",), f"{prob}_full", export_l1_kernel(src, ct16, name=f"{prob}_full", steps=steps_h100))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/activation/elu_selu", f"{type(e).__name__}: {e}"))

    # Tuned vectorized activations (matching archive cells.json winning schedules)
    _VEC_ACT_CONFIGS: dict[str, tuple[dict[str, Any], list[int], tuple[list[int], list[int]] | None]] = {
        "sigmoid": ({"alignment": 16, "profile": "hw"}, [393216, 1024], None),
        "tanh": ({"form": "hw"}, [3145728, 128], None),
        "swish": ({"profile": "hw"}, [3145728, 128], None),
        "gelu": ({}, [3145728, 128], ([5], [12])),
        "softplus": ({"profile": "hw"}, [6291456, 64], None),
    }
    _VEC_ACT_H100_DIMS: dict[str, list[int]] = {
        "sigmoid": [1572864, 256],
        "softplus": [1572864, 256],
    }
    for name in ("gelu", "hardtanh", "leaky_relu", "new_gelu", "sigmoid", "softplus", "softsign", "swish", "tanh"):
        d = act_root / name
        if d in handled:
            continue
        try:
            m = importlib.import_module(f"bench.kernelbench.l1.activation.{name}.workload")
            if name in _VEC_ACT_CONFIGS:
                kw, par_dims, explicit_sites = _VEC_ACT_CONFIGS[name]
                src, ct, _ = m.fixture(m.FULL, **kw)
                ct16 = _align16_contract(ct)
                if explicit_sites is not None:
                    src_site, map_site = explicit_sites
                    exp_act = export_l1_kernel(
                        src, ct16, name=f"{name}_full",
                        steps=(("loop.parallelize", src_site, par_dims, []), ("loop.vectorize", map_site, [4], [])),
                    )
                    _add(d, ("a100", "h100"), "full", exp_act)
                else:
                    exp_act = export_l1_kernel(src, ct16, name=f"{name}_full")
                    sched_a100 = [
                        ("", "loop.parallelize", "elem", par_dims, [], "exact"),
                        ("", "loop.vectorize", "elem", [4], [], "exact"),
                    ]
                    if name in _VEC_ACT_H100_DIMS:
                        sched_h100 = [
                            ("", "loop.parallelize", "elem", _VEC_ACT_H100_DIMS[name], [], "exact"),
                            ("", "loop.vectorize", "elem", [4], [], "exact"),
                        ]
                        _add(d, ("a100",), "full", exp_act, steps=sched_a100)
                        _add(d, ("h100",), "full", exp_act, steps=sched_h100)
                    else:
                        _add(d, ("a100", "h100"), "full", exp_act, steps=sched_a100)
            else:
                src, ct, _ = m.fixture(m.FULL)
                _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name=f"{name}_full"))
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    # activation/relu (serial package)
    d = act_root / "relu"
    if (d / "serial/source.mlir").exists():
        try:
            ct = json.loads((d / "serial/contract.json").read_text())
            steps = _load_plan_steps(d / "serial/plan.json") if (d / "serial/plan.json").exists() else ()
            _add(d, ("a100", "h100"), "serial", export_l1_kernel(d / "serial/source.mlir", ct, name="relu_serial", steps=steps))
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    # 3. L1 conv_50..conv_80 (full KernelBench shapes from conv_standard.VARIANTS!)
    try:
        from bench.kernelbench.l1.conv.conv_standard import nhwc as cs_nhwc, wgmma_conv as cs_wg, workload as cs_wl
        for pid, v in sorted(cs_wl.VARIANTS.items()):
            d = l1_root / "conv" / f"conv_{pid}"
            if not d.is_dir():
                continue
            try:
                g = cs_wl.Conv(
                    v["batch"] * v["oc"], v["oc"], v["ic"],
                    tuple(v["spatial"]), tuple(v["kernel"]),
                    tuple(v["stride"]), tuple(v["padding"]), tuple(v["dilation"]),
                )
                src, ct = cs_wl.source(g), cs_wl.contract(g)
                exp = export_l1_kernel(src, ct, name=f"conv_{pid}_full")
                _add(d, ("a100", "h100"), "full", exp)
                # TF32 MMA conv (A100: NHWC 3-stage pipeline for #56, direct grid=216 otherwise; H100 grid=264)
                for tk, grd in (("a100", 216), ("h100", 264)):
                    if tk == "a100" and pid == 56:
                        gf56 = cs_nhwc.flattened(g)
                        tt56 = cs_nhwc.TRANSPOSE_TILE
                        tg56 = min(65535, -(-cs_nhwc.transpose_rows(g) // tt56))
                        wg56 = max(1, -(-g.weights // cs_nhwc.BLOCK))
                        specs56 = [
                            L1StageSpec("transpose", cs_nhwc.transpose_source(g), cs_nhwc.transpose_contract(g),
                                        ["x", "nhwc", ("scalar", "pixels")], policy="exact",
                                        steps=((cs_nhwc.TRANSPOSE_PASS, [], [tt56, tg56], []),)),
                            L1StageSpec("weight", cs_nhwc.weight_source(g, flipped=False), cs_nhwc.copy_contract(g.weights),
                                        ["w", "krsc"], policy="exact",
                                        steps=(("loop.parallelize", [cs_nhwc.weight_site(False)], [wg56, cs_nhwc.BLOCK], []),)),
                            L1StageSpec("conv", cs_wl.source(gf56), cs_wl.premised_contract(gf56, power=56),
                                        ["nhwc", "krsc", "out", ("scalar", "rows")], policy=cs_wl.POLICY,
                                        steps=((cs_wl.PASS, [], [216], []),)),
                        ]
                        exp_tf32 = export_l1_stages(specs56, name="conv_56_tf32_a100", preserve_premised_buffers=True)
                    else:
                        exp_tf32 = export_l1_kernel(
                            src, premises.premised(ct), name=f"conv_{pid}_tf32_{tk}", policy=cs_wl.POLICY,
                            steps=(("contraction.tf32_mma", [], [grd], []),),
                        )
                    _add(d, (tk,), "full_tf32_mma", exp_tf32)
            except Exception as e:
                errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

        # Hopper TMA WGMMA convs (all 10 supported problems in wgmma_conv.PROBLEMS)
        for pid in cs_wg.PROBLEMS:
            if pid == 80:
                continue  # width dilation > 1 unsupported by NHWC stage
            d = l1_root / "conv" / (f"conv_{pid}" if (l1_root / "conv" / f"conv_{pid}").is_dir() else f"conv_transpose_{pid}")
            if not d.is_dir():
                continue
            try:
                g = cs_wg.geometry(pid)
                gf = cs_nhwc.flattened(g)
                src = cs_wl.source(gf)
                tt = cs_wg.transpose_tile(g)
                conv_ct = cs_wl.premised_contract(gf, power=55)
                conv_ct["values"] = list(conv_ct["values"]) + [
                    {"argument": 0, "kind": "no-subnormal", "format": "f32"},
                    {"argument": 1, "kind": "no-subnormal", "format": "f32"},
                ]
                fl = cs_wg.flipped(pid)
                specs = [
                    L1StageSpec("transpose", cs_nhwc.transpose_source(g, rounded=True), cs_nhwc.transpose_contract(g), cs_wg.F_TRANSPOSE_BINDINGS, policy="exact", steps=((cs_nhwc.TRANSPOSE_PASS, [], [tt, cs_wg.transpose_grid(g, tt)], []),)),
                    L1StageSpec("krsc", cs_wg.krsc_source(g, flipped=fl), cs_nhwc.copy_contract(g.weights), cs_wg.F_KRSC_BINDINGS, policy="exact", steps=(("loop.parallelize", [cs_wg.krsc_site(fl)], [cs_wg.parallel_grid(g.weights), cs_wg.BLOCK], []),)),
                    L1StageSpec("conv", src, conv_ct, cs_wg.F_CONV_BINDINGS, policy=cs_wl.POLICY, steps=((cs_wg.PASS, [], [132], ["conv-pingpong"]),), notes={"fallback_steps_list": (((cs_wg.PASS, [], [132], ["conv-premised"]),), ((cs_wg.PASS, [], [132], ["conv"]),))}),
                ]
                _add(d, ("h100",), "full_wgmma_premised", export_l1_stages(specs, name=f"conv_{pid}_full_wgmma", preserve_premised_buffers=True))
            except Exception as e:
                errors.append((f"{d.relative_to(ROOT)}/full_wgmma_premised", f"{type(e).__name__}: {e}"))

        # conv_standard itself: full #55 exact + H100 wgmma_premised
        d = l1_root / "conv/conv_standard"
        g = cs_wg.geometry(55)
        gf = cs_nhwc.flattened(g)
        src, ct = cs_wl.source(gf), cs_wl.contract(gf)
        _add(d, ("a100", "h100"), "full_exact", export_l1_kernel(src, ct, name="conv_standard_full_exact"))
        tt = cs_wg.transpose_tile(g)
        conv_ct = cs_wl.premised_contract(gf, power=55)
        conv_ct["values"] = list(conv_ct["values"]) + [
            {"argument": 0, "kind": "no-subnormal", "format": "f32"},
            {"argument": 1, "kind": "no-subnormal", "format": "f32"},
        ]
        specs = [
            L1StageSpec("transpose", cs_nhwc.transpose_source(g, rounded=True), cs_nhwc.transpose_contract(g), cs_wg.F_TRANSPOSE_BINDINGS, policy="exact", steps=((cs_nhwc.TRANSPOSE_PASS, [], [tt, cs_wg.transpose_grid(g, tt)], []),)),
            L1StageSpec("krsc", cs_wg.krsc_source(g, flipped=False), cs_nhwc.copy_contract(g.weights), cs_wg.F_KRSC_BINDINGS, policy="exact", steps=(("loop.parallelize", [cs_wg.krsc_site(False)], [cs_wg.parallel_grid(g.weights), cs_wg.BLOCK], []),)),
            L1StageSpec("conv", src, conv_ct, cs_wg.F_CONV_BINDINGS, policy=cs_wl.POLICY, steps=((cs_wg.PASS, [], [16], ["conv-premised"]),), notes={"fallback_steps": ((cs_wg.PASS, [], [16], ["conv"]),)}),
        ]
        _add(d, ("h100",), "full_wgmma_premised", export_l1_stages(specs, name="conv_standard_full_wgmma", preserve_premised_buffers=True))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/conv_standard", f"{type(e).__name__}: {e}"))

    # 4. L1 conv_transpose_57..81 (full KernelBench shapes from conv_transpose_common.VARIANTS!)
    try:
        from bench.kernelbench.l1.conv.conv_transpose_common import (
            livephase as ctc_lp, prelayout as ctc_pre, wgmma_phase3d as ctc_w3d, workload as ctc_wl,
        )
        from bench.kernelbench.l1.conv.conv_standard import workload as std_wl
        from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
        _ORDERED_FP32_TCONV = {
            72: [8, 48, 8, 96, 9216],
            75: [8, 64, 12, 192, 33792],
        }
        for pid, v in sorted(ctc_wl.VARIANTS.items()):
            d = l1_root / "conv" / f"conv_transpose_{pid}"
            if not d.is_dir():
                continue
            try:
                g = ctc_wl.ConvTranspose(
                    v["batch"] * v["oc"], v["oc"], v["ic"],
                    tuple(v["spatial"]), tuple(v["kernel"]),
                    tuple(v["stride"]), tuple(v["padding"]), tuple(v.get("output_padding", (0,) * len(v["spatial"]))),
                    tuple(v.get("dilation", (1,) * len(v["spatial"]))),
                    int(v.get("groups", 1)),
                )
                if pid == 73:
                    # A100: TF32 staged phase conv; H100: stacked 4-pair volumetric WGMMA
                    src_r, ct_r = ctc_wl.source(g, rounded=True), ctc_wl.contract(g)
                    exp_a100 = export_l1_kernel(
                        src_r, ct_r, name=f"conv_transpose_{pid}_full",
                        policy="a100-tf32-mma/v1",
                        steps=[("contraction.tf32_phase_staged", [], [323], [])],
                    )
                    _add(d, ("a100",), "full", exp_a100)
                    sp_h100 = ctc_w3d.spec(73, grid=132)
                    exp_h100 = export_l2_pipeline(sp_h100, name=f"conv_transpose_{pid}_full", preserve_premised_buffers=True, premise_tf32=True)
                    _add(d, ("h100",), "full", exp_h100)
                elif pid in _ORDERED_FP32_TCONV:
                    # Grouped strided ConvTranspose (#72, #75): exact ordered FP32 phase conv
                    src_exact, ct_exact = ctc_wl.source(g, rounded=False), ctc_wl.contract(g)
                    exp_exact = export_l1_kernel(
                        src_exact, ct_exact, name=f"conv_transpose_{pid}_full",
                        policy="exact",
                        steps=[("contraction.ordered_fp32_conv", [], _ORDERED_FP32_TCONV[pid], [])],
                    )
                    _add(d, ("a100", "h100"), "full", exp_exact)
                elif (g.groups == 1 and g.strided and len(g.spatial) == 3
                      and all(dl % st == 0 for dl, st in zip(g.dilation, g.stride))):
                    # Single live-phase 3D ConvTranspose (#77): rounded prelayout + TF32 MMA direct conv + interleave
                    for tk, conv_grid in (("a100", 216), ("h100", 264)):
                        sp_lp = ctc_lp.pipeline_spec(g, conv_grid=conv_grid)
                        exp_lp = export_l2_pipeline(
                            sp_lp, name=f"conv_transpose_{pid}_full",
                            preserve_premised_buffers=True, premise_tf32=True,
                        )
                        _add(d, (tk,), "full", exp_lp)
                elif (g.groups == 1 and all(s == 1 for s in g.stride) and all(dl == 1 for dl in g.dilation)
                      and len(g.spatial) in (2, 3) and g.oc in (16, 24, 32, 48, 64, 128)):
                    # Stride-1 single-group 2D/3D: NHWC 3-stage on A100 for #69; rounded weight pre-layout + TF32 MMA otherwise
                    eq = g.equivalent_conv()
                    block = ctc_pre.PRELAYOUT_BLOCK
                    for tk in ("a100", "h100"):
                        if tk == "a100" and pid == 69:
                            gf69 = cs_nhwc.flattened(eq)
                            tt69 = cs_nhwc.TRANSPOSE_TILE
                            tg69 = min(65535, -(-cs_nhwc.transpose_rows(eq) // tt69))
                            wg69 = max(1, -(-eq.weights // cs_nhwc.BLOCK))
                            specs69 = [
                                L1StageSpec("transpose", cs_nhwc.transpose_source(eq), cs_nhwc.transpose_contract(eq),
                                            ["x", "nhwc", ("scalar", "pixels")], policy="exact",
                                            steps=((cs_nhwc.TRANSPOSE_PASS, [], [tt69, tg69], []),)),
                                L1StageSpec("weight", cs_nhwc.weight_source(eq, flipped=True), cs_nhwc.copy_contract(eq.weights),
                                            ["w", "krsc"], policy="exact",
                                            steps=(("loop.parallelize", [cs_nhwc.weight_site(True)], [wg69, cs_nhwc.BLOCK], []),)),
                                L1StageSpec("conv", std_wl.source(gf69), std_wl.premised_contract(gf69, power=56),
                                            ["nhwc", "krsc", "out", ("scalar", "rows")], policy=std_wl.POLICY,
                                            steps=((std_wl.PASS, [], [216], []),)),
                            ]
                            _add(d, (tk,), "full", export_l1_stages(specs69, name="conv_transpose_69_full", preserve_premised_buffers=True))
                            continue
                        conv_grid = 324 if (tk == "a100" and pid == 70) else (396 if (tk == "h100" and pid == 70) else 216)
                        w_stage = Stage(
                            "weight", ctc_pre.source(g, True), ctc_pre.contract(g), ["w", "prelaid"],
                            [("loop.parallelize", [ctc_pre.ROUNDED_SITE], [min(65535, -(-g.weights // block)), block], [])],
                        )
                        c_stage = Stage(
                            "conv", std_wl.source(eq), std_wl.contract(eq),
                            ["x", "prelaid", "out", ("scalar", "rows")],
                            [(std_wl.PASS, [], [conv_grid], [])],
                            policy=std_wl.POLICY,
                            producers=["caller", {"stage": 0}, None, None],
                        )
                        sp_pre = PipelineSpec(
                            [Allocation("x", g.inputs), Allocation("w", g.weights),
                             Allocation("prelaid", g.weights), Allocation("out", g.outputs)],
                            [("rows", g.rows)],
                            [w_stage, c_stage],
                        )
                        sp_pre.full = {"rows": g.rows}
                        exp_pre = export_l2_pipeline(sp_pre, name=f"conv_transpose_{pid}_full", preserve_premised_buffers=True, premise_tf32=True)
                        _add(d, (tk,), "full", exp_pre)
                elif g.groups == 1 and (len(g.spatial) == 1 or g.strided):
                    # 1D stride-1 (#64, #74) and strided phase-plan (#79, #81): guard-free TF32 MMA
                    src_r, ct_r = ctc_wl.source(g, rounded=True), premises.premised(ctc_wl.contract(g))
                    grids = (("a100", 324), ("h100", 324)) if g.strided else (("a100", 216), ("h100", 264))
                    for tk, grd in grids:
                        exp_mma = export_l1_kernel(
                            src_r, ct_r, name=f"conv_transpose_{pid}_full",
                            policy="a100-tf32-mma/v1",
                            steps=[("contraction.tf32_mma", [], [grd], [])],
                        )
                        _add(d, (tk,), "full", exp_mma)
                else:
                    src, ct = ctc_wl.source(g), ctc_wl.contract(g)
                    _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name=f"conv_transpose_{pid}_full"))
            except Exception as e:
                errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

        # conv_transpose_common itself: full #57
        d = l1_root / "conv/conv_transpose_common"
        v57 = ctc_wl.VARIANTS[57]
        g57 = ctc_wl.ConvTranspose(
            v57["batch"] * v57["oc"], v57["oc"], v57["ic"],
            tuple(v57["spatial"]), tuple(v57["kernel"]),
            tuple(v57["stride"]), tuple(v57["padding"]), tuple(v57.get("output_padding", (0, 0))),
            tuple(v57.get("dilation", (1, 1))), int(v57.get("groups", 1)),
        )
        src, ct = ctc_wl.source(g57), ctc_wl.contract(g57)
        _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name="conv_transpose_common_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/conv_transpose_common", f"{type(e).__name__}: {e}"))

    # 5. Other L1 conv folders (full sizes)
    try:
        from bench.kernelbench.l1.conv.conv1d import tf32_workload as c1d_tf, workload as c1d_wl
        d = l1_root / "conv/conv1d"
        src, ct, _ = c1d_wl.fixture(c1d_wl.ROWS, c1d_wl.OUT_CHANNELS, c1d_wl.IN_CHANNELS, c1d_wl.LENGTH)
        _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name="conv1d_full"))
        src_tf, ct_tf, _ = c1d_tf.tf32_fixture(c1d_wl.ROWS, c1d_wl.OUT_CHANNELS, c1d_wl.IN_CHANNELS, c1d_wl.LENGTH)
        for tk, grd in (("a100", 216), ("h100", 264)):
            _add(d, (tk,), "full_tf32_mma", export_l1_kernel(
                src_tf, premises.premised(ct_tf), name=f"conv1d_tf32_{tk}", policy="a100-tf32-mma/v1",
                steps=(("contraction.tf32_mma", [], [grd], []),),
            ))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/conv1d", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.conv.depthwise_conv2d import workload as dw_wl
        d = l1_root / "conv/depthwise_conv2d"
        src, ct, _ = dw_wl.fixture(dw_wl.PLANES, dw_wl.CHANNELS, dw_wl.HEIGHT, dw_wl.WIDTH)
        dw_steps = (
            ("index.narrow_readonly", [10, 4, 0], [32], []),
            ("loop.unroll_hint", [10, 4, 0], [9], []),
            ("loop.map_output_folds_tiled", [10], [1024, 1024, 1], ["static_launch"]),
        )
        _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name="depthwise_conv2d_full", steps=dw_steps))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/depthwise_conv2d", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.conv.depthwise_conv2d_variants import workload as dwv_wl
        d = l1_root / "conv/depthwise_conv2d_variants"
        dwv_scheds = {
            "83": (3, [512, 1024, 8]),
            "84": (9, [8192, 1024, 1]),
            "85": (21, [4096, 256, 1]),
        }
        for name_v in sorted(dwv_wl.VARIANTS.keys()):
            try:
                src, ct, _ = dwv_wl.variant_fixture(name_v, dwv_wl.original_shape(name_v))
                steps_v = ()
                if str(name_v) in dwv_scheds:
                    taps, tiled = dwv_scheds[str(name_v)]
                    steps_v = (
                        ("index.narrow_readonly", [10, 4, 0], [32], []),
                        ("loop.unroll_hint", [10, 4, 0], [taps], []),
                        ("loop.map_output_folds_tiled", [10], tiled, ["static_launch"]),
                    )
                _add(d, ("a100", "h100"), f"{name_v}_full", export_l1_kernel(src, ct, name=f"dw_{name_v}_full", steps=steps_v))
            except Exception as e:
                errors.append((f"bench/kernelbench/l1/conv/depthwise_conv2d_variants/{name_v}", f"{type(e).__name__}: {e}"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/depthwise_conv2d_variants", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.conv.depthwise_separable_conv2d import workload as dws_wl
        d = l1_root / "conv/depthwise_separable_conv2d"
        st = dws_wl.original_stages()
        specs = [
            L1StageSpec(
                "depthwise", st[0][0], st[0][1], ["x", "dw_weight", "mid", ("scalar", "planes")],
                steps=(
                    ("index.narrow_readonly", [11, 3, 0], [32], []),
                    ("loop.unroll_hint", [11, 3, 0], [9], []),
                    ("loop.map_output_folds_tiled", [11], [1024, 768, 1], ["static_launch"]),
                ),
            ),
            L1StageSpec(
                "pointwise", st[1][0], st[1][1], ["mid", "pw_weight", "out", ("scalar", "rows")],
                policy="a100-tf32-mma/v1",
                steps=(("contraction.tf32_mma", [], [16384], []),),
            ),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="depthwise_separable_conv2d_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/depthwise_separable_conv2d", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.conv.pointwise_conv2d import workload as pw_wl
        d = l1_root / "conv/pointwise_conv2d"
        src, ct, _ = pw_wl.original_fixture()
        _add(d, ("a100",), "full", export_l1_kernel(
            src, premises.premised(ct), name="pointwise_conv2d_full",
            policy="a100-tf32-mma/v1",
            steps=(("contraction.tf32_mma", [], [32768], []),),
        ))
        _add(d, ("h100",), "full", export_l1_kernel(
            src, premises.premised(ct), name="pointwise_conv2d_full",
            policy="a100-tf32-mma/v1",
            steps=(("contraction.tf32_mma", [], [528], []),),
        ))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/conv/pointwise_conv2d", f"{type(e).__name__}: {e}"))

    # 6. L1 workload-driven GEMMs (full KernelBench sizes!)
    try:
        from bench.kernelbench.l1.gemm.matvec import workload as mv_wl
        d = l1_root / "gemm/matvec"
        specs = [
            L1StageSpec(
                "partials",
                mv_wl.tree_partials_source(),
                mv_wl.tree_partials_contract(),
                ["a", "b", "partials", ("scalar", "chunks")],
                steps=(
                    ("loop.unroll_hint", [136, 2, 2], [64], []),
                    ("loop.warp_fold_tree", [], [32, 1], []),
                ),
            ),
            L1StageSpec(
                "rows",
                mv_wl.tree_rows_source(),
                mv_wl.tree_rows_contract(),
                ["partials", "c", ("scalar", "batches")],
                steps=(
                    ("index.narrow_readonly", [6, 2, 0], [32], []),
                    ("loop.unroll_hint", [6, 2, 0], [16], []),
                    ("loop.map_output_folds_tiled", [6], [1, 256, 8], ["static_launch"]),
                ),
            ),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="matvec_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/matvec", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
        d = l1_root / "gemm/gemm_layouts"
        sh = LayoutShape(2048, 2048, 2048, "l1_fp32_nn_full")
        steps = (("contraction.ordered_fp32_tiles", [], [128, 128, 16, 32, 64, 4, 2], []),)
        _add(d, ("a100", "h100"), "full_fp32_nn", export_l1_kernel(sh.source(), sh.contract(), name="gemm_layouts_full", policy="exact", steps=steps))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/gemm_layouts", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape
        d = l1_root / "gemm/gemm_epilogue"
        sh = EpilogueShape(
            2048, 2048, 2048, "gemm_epilogue_full",
            views=(("bias", "column"),),
            steps=(("load", "b", "bias", "column"), ("add", "out", "dot", "b")),
        )
        _add(d, ("a100", "h100"), "full_bias_add", export_l1_kernel(sh.source(), sh.contract(), name="gemm_epilogue_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/gemm_epilogue", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.gemm_masked.workload import MaskedShape
        d = l1_root / "gemm/gemm_masked"
        sh = MaskedShape(2048, 2048, 2048)
        _add(d, ("a100", "h100"), "full", export_l1_kernel(sh.source(), sh.contract(), name="gemm_masked_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/gemm_masked", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.gemm_preload import workload as gp_wl
        d = l1_root / "gemm/gemm_preload"
        for pname in sorted(gp_wl.PROBLEMS.keys()):
            sh = gp_wl.shape(pname)
            _add(d, ("a100", "h100"), f"{pname}_full", export_l1_kernel(sh.source(), sh.contract(), name=f"gemm_preload_{pname}_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/gemm_preload", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.split_tf32.workload import SplitShape
        d = l1_root / "gemm/split_tf32"
        sh = SplitShape(2048, 2048, 2048, "split_tf32_full")
        _add(d, ("a100", "h100"), "full", export_l1_kernel(sh.source(), sh.contract(), name="split_tf32_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/split_tf32", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
        from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
        d = l1_root / "gemm/tf32_wgmma"
        sh_a = Tf32Shape(2048, 2048, 2048, "l1_tf32_premised_full")
        ct_v2 = copy.deepcopy(sh_a.contract())
        ct_v2["schema"] = "kcert.source-contract/v2"
        ct_v2["values"] = [
            {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 0, "kind": "no-subnormal", "format": "f32"},
            {"argument": 1, "kind": "no-subnormal", "format": "f32"},
        ]
        exp_a = export_l1_kernel(
            sh_a.source(), ct_v2, name="tf32_mma_full", policy="a100-tf32-mma/v1",
            steps=(("contraction.tf32_mma_gemm", [], [108], []),),
        )
        _add(d, ("a100",), "full_tf32_mma", exp_a)

        sh_h = Tf32Shape(2048, 2048, 2048, "l1_wgmma_tma_full")
        exp_h = export_l1_kernel(
            sh_h.source(), sh_h.contract(), name="tf32_wgmma_tma_full", policy="a100-tf32-mma/v1",
            steps=(("contraction.tf32_wgmma", [], [132], ["tma"]),),
        )
        _add(d, ("h100",), "full_tf32_wgmma_tma", exp_h)

        # Full-size L1 GEMM TF32 MMA (A100) + WGMMA TMA (H100/GH200) variants
        l1_tf32_gemm_shapes = [
            ("square_matmul", 4096, 4096, 4096, False, False, 1024),
            ("standard_matmul", 2048, 4096, 8192, False, False, 512),
            ("small_k_matmul", 32768, 32768, 64, False, False, 16384),
            ("tall_skinny_matmul", 32768, 32768, 32, False, False, 65535),
            ("tensor_3d_matmul", 16384, 768, 2048, False, False, 768),
            ("tensor_4d_matmul", 1048576, 768, 256, False, False, 49152),
            ("symmetric_matmul", 4096, 4096, 4096, False, False, 1024),
            ("transposed_a_matmul", 2048, 4096, 8192, True, False, 512),
            ("transposed_b_matmul", 2048, 4096, 8192, False, True, 512),
            ("transposed_both_matmul", 2048, 4096, 8192, True, True, 512),
        ]
        for gname, gm, gn, gk, ta, tb, a100_grd in l1_tf32_gemm_shapes:
            gd = l1_root / "gemm" / gname
            if not gd.is_dir():
                continue
            try:
                gsh = Tf32Shape(gm, gn, gk, f"{gname}_tf32", a_transposed=ta, b_transposed=tb)
                gct = copy.deepcopy(gsh.contract())
                gct["schema"] = "kcert.source-contract/v2"
                gct["values"] = [
                    {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 0, "kind": "no-subnormal", "format": "f32"},
                    {"argument": 1, "kind": "no-subnormal", "format": "f32"},
                ]
                _add(gd, ("a100",), "full_tf32_mma", export_l1_kernel(
                    gsh.source(), gct, name=f"{gname}_tf32_mma", policy="a100-tf32-mma/v1",
                    steps=(("contraction.tf32_mma_gemm", [], [a100_grd], []),),
                ))
                if ta:
                    # contraction.tf32_wgmma needs a row-major A, so transposed-A GEMMs (#16, #18) also get
                    # a guard-free contraction.tf32_mma_gemm config on h100@v0.
                    _add(gd, ("h100",), "full_tf32_mma", export_l1_kernel(
                        gsh.source(), gct, name=f"{gname}_tf32_h100", policy="a100-tf32-mma/v1",
                        steps=(("contraction.tf32_mma_gemm", [], [264], []),),
                    ))
                if ta and not tb:
                    # L1 #16 transposed_a_matmul: 2-stage exact transpose A [8192,2048]->[2048,8192] + direct_rne_epilogue
                    from bench.kernelbench.l2.gemm import stages as _g_st
                    _views_tr = _g_st.Views([("a", gk * gm), ("at", gm * gk)], [])
                    _em_tr = _g_st.Emitter()
                    _n_tr = _em_tr.index(gm * gk)
                    _body_tr = [
                        f"%row = arith.divui %i, {_em_tr.index(gk)} : index",
                        f"%col = arith.remui %i, {_em_tr.index(gk)} : index",
                        f"%cb = arith.muli %col, {_em_tr.index(gm)} : index",
                        "%addr = arith.addi %cb, %row : index",
                        _views_tr.load("a", "%addr", "%v"),
                        _views_tr.store("at", "%i", "%v"),
                    ]
                    _root_tr = _em_tr.root()
                    _src_tr = _g_st.function(
                        "transpose_a", _views_tr, _root_tr,
                        f"      scf.for %i = %zero to {_n_tr} step %one {{\n" + _g_st.indent(_body_tr, 8) + "      }\n",
                    )
                    _ct_tr = {
                        "schema": "kcert.source-contract/v1",
                        "scalars": [],
                        "buffers": [
                            {"argument": 0, "alignment": 16, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * gm * gk]}]},
                            {"argument": 1, "alignment": 16, "readable": False, "writable": True, "initialized": []},
                        ],
                        "separations": [[0, 1]],
                    }
                    _dsh16 = EpilogueShape(gm, gn, gk, "gemm", views=(), steps=(("mul", "out", "dot", 1.0),), b_transposed=False)
                    _specs16 = [
                        L1StageSpec("transpose_a", _src_tr, _ct_tr, ["a", "at"], policy="exact",
                                    steps=(("loop.parallelize", [len(_root_tr)], [65535, 256], []),)),
                        L1StageSpec("gemm", _dsh16.source(), premises.premised(_dsh16.contract()),
                                    ["at", "b", "c", ("const", gm), ("const", gn), ("const", gk)],
                                    steps=(("contraction.ordered_fp32_tiles_epilogue", [], premises.DIRECT_TILE, []),)),
                    ]
                    _add(gd, ("h100",), "full_tf32_wgmma", _direct_gemm(
                        export_l1_stages(_specs16, name=f"{gname}_tf32_wgmma", preserve_premised_buffers=True),
                        {"gemm"}, "direct_rne_epilogue",
                    ))
                    continue
                if tb and not ta:
                    dsh, tile, variant = LayoutShape(gm, gn, gk, "gemm", b_transposed=True), "", "direct_rne"
                    extra_dr: dict[str, Any] | None = {"k_unroll": 4, "raster": "column-first"}
                else:
                    # The register-A kernel needs an in-loop tail. x * 1.0 is exact.
                    dsh = EpilogueShape(gm, gn, gk, "gemm", views=(), steps=(("mul", "out", "dot", 1.0),),
                                        a_transposed=ta, b_transposed=tb)
                    tile, variant = "_epilogue", "direct_rne_epilogue"
                    extra_dr = None
                _add(gd, ("h100",), "full_tf32_wgmma", _direct_gemm(export_l1_kernel(
                    dsh.source(), premises.premised(dsh.contract()), name=f"{gname}_tf32_wgmma", stage_id="gemm",
                    steps=((f"contraction.ordered_fp32_tiles{tile}", [], premises.DIRECT_TILE, []),),
                ), {"gemm"}, variant, extra=extra_dr))
            except Exception as e:
                errors.append((f"{gd.relative_to(ROOT)}/full_tf32", f"{type(e).__name__}: {e}"))

        # L1 #8 Irregular Matmul (8205 x 5921 x 2949): non-multiple-of-16/8/4 dims!
        # Guard-free TF32 MMA uses shifted boundary tiles (a100 & h100) and is 3.2x faster than
        # non-TMA plain-load WGMMA on GH200 when strides are not 16-byte aligned (2949 % 4 != 0).
        irr_dir = l1_root / "gemm/irregular_matmul"
        if irr_dir.is_dir():
            try:
                ish = Tf32Shape(8205, 5921, 2949, "irregular_matmul_tf32")
                ict = copy.deepcopy(ish.contract())
                ict["schema"] = "kcert.source-contract/v2"
                ict["values"] = [
                    {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 0, "kind": "no-subnormal", "format": "f32"},
                    {"argument": 1, "kind": "no-subnormal", "format": "f32"},
                ]
                for tk, grd in (("a100", 3055), ("h100", 264)):
                    _add(irr_dir, (tk,), "full_tf32_mma", export_l1_kernel(
                        ish.source(), ict, name=f"irregular_matmul_tf32_{tk}", policy="a100-tf32-mma/v1",
                        steps=(("contraction.tf32_mma_gemm", [], [grd], []),),
                    ))
                # Hopper 4-stage padded direct-RNE WGMMA (8205x5921x2949 -> 8448x6144x3072, grid=132)
                from bench.kernelbench.l2.gemm import stages as _irr_st
                def _irr_pad_stage(sname: str, src_n: str, dst_n: str, rows: int, cols: int, prows: int, pcols: int):
                    _v = _irr_st.Views([(src_n, rows * cols), (dst_n, prows * pcols)], [])
                    _e = _irr_st.Emitter()
                    _zf = _e.f32(0.0)
                    _tot = _e.index(prows * pcols)
                    _rm, _cm = _e.index(rows), _e.index(cols)
                    _bd = [
                        f"%row = arith.divui %i, {_e.index(pcols)} : index",
                        f"%col = arith.remui %i, {_e.index(pcols)} : index",
                        f"%ok_r = arith.cmpi ult, %row, {_rm} : index",
                        f"%ok_c = arith.cmpi ult, %col, {_cm} : index",
                        f"%r_cl = arith.remui %row, {_rm} : index",
                        f"%c_cl = arith.remui %col, {_cm} : index",
                        f"%rb = arith.muli %r_cl, {_cm} : index",
                        "%addr = arith.addi %rb, %c_cl : index",
                        _v.load(src_n, "%addr", "%raw"),
                        f"%v1 = arith.select %ok_r, %raw, {_zf} : f32",
                        f"%val = arith.select %ok_c, %v1, {_zf} : f32",
                        _v.store(dst_n, "%i", "%val"),
                    ]
                    _rt = _e.root()
                    _src = _irr_st.function(
                        sname, _v, _rt,
                        f"      scf.for %i = %zero to {_tot} step %one {{\n" + _irr_st.indent(_bd, 8) + "      }\n",
                    )
                    _ct = {
                        "schema": "kcert.source-contract/v1", "scalars": [],
                        "buffers": [
                            {"argument": 0, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * rows * cols]}]},
                            {"argument": 1, "alignment": 16, "readable": False, "writable": True, "initialized": []},
                        ],
                        "separations": [[0, 1]],
                    }
                    return _src, _ct, len(_rt)
                _vu = _irr_st.Views([("cp", 8448 * 6144), ("c", 8205 * 5921)], [])
                _eu = _irr_st.Emitter()
                _totu = _eu.index(8205 * 5921)
                _bdu = [
                    f"%row = arith.divui %i, {_eu.index(5921)} : index",
                    f"%col = arith.remui %i, {_eu.index(5921)} : index",
                    f"%rb = arith.muli %row, {_eu.index(6144)} : index",
                    "%addr = arith.addi %rb, %col : index",
                    _vu.load("cp", "%addr", "%v"),
                    _vu.store("c", "%i", "%v"),
                ]
                _rtu = _eu.root()
                _srcu = _irr_st.function(
                    "unpad_c", _vu, _rtu,
                    f"      scf.for %i = %zero to {_totu} step %one {{\n" + _irr_st.indent(_bdu, 8) + "      }\n",
                )
                _ctu = {
                    "schema": "kcert.source-contract/v1", "scalars": [],
                    "buffers": [
                        {"argument": 0, "alignment": 16, "readable": True, "writable": False,
                         "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * 8448 * 6144]}]},
                        {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []},
                    ],
                    "separations": [[0, 1]],
                }
                _pa_s, _pa_c, _pa_site = _irr_pad_stage("pad_a", "a", "ap", 8205, 2949, 8448, 3072)
                _pb_s, _pb_c, _pb_site = _irr_pad_stage("pad_b", "b", "bp", 2949, 5921, 3072, 6144)
                _dsh8 = EpilogueShape(8448, 6144, 3072, "gemm", views=(), steps=(("mul", "out", "dot", 1.0),), b_transposed=False)
                _specs8 = [
                    L1StageSpec("pad_a", _pa_s, _pa_c, ["a", "ap"], policy="exact", steps=(("loop.parallelize", [_pa_site], [65535, 256], []),)),
                    L1StageSpec("pad_b", _pb_s, _pb_c, ["b", "bp"], policy="exact", steps=(("loop.parallelize", [_pb_site], [65535, 256], []),)),
                    L1StageSpec("gemm", _dsh8.source(), premises.premised(_dsh8.contract()),
                                ["ap", "bp", "cp", ("const", 8448), ("const", 6144), ("const", 3072)],
                                steps=(("contraction.ordered_fp32_tiles_epilogue", [], premises.DIRECT_TILE, []),)),
                    L1StageSpec("unpad_c", _srcu, _ctu, ["cp", "c"], policy="exact", steps=(("loop.parallelize", [len(_rtu)], [65535, 256], []),)),
                ]
                _add(irr_dir, ("h100",), "full_tf32_wgmma", _direct_gemm(
                    export_l1_stages(_specs8, name="irregular_matmul_tf32_wgmma", preserve_premised_buffers=True),
                    {"gemm"}, "direct_rne_epilogue", grid=132,
                ))
            except Exception as e:
                errors.append((f"{irr_dir.relative_to(ROOT)}/full_tf32", f"{type(e).__name__}: {e}"))

        # L1 #6 Large-K Matmul (256 x 256 x 524288): verified 2-stage Split-K (128 slices, KS=4096 <= 16384)
        # using guard-free contraction.tf32_mma_gemm for batched partials + exact ordered FP32 reduce.
        lk_dir = l1_root / "gemm/large_k_matmul"
        if lk_dir.is_dir():
            try:
                from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import (
                    Tf32SplitK,
                    choose_split_k_slices,
                    reduce_plan as splitk_reduce_plan,
                )
                lk_slices = choose_split_k_slices(256, 256, 524288, k_limit=16384, target_tiles=512)
                lk_sp = Tf32SplitK(256, 256, 524288, slices=lk_slices, b_transposed=False)
                lk_p_ct = lk_sp.premised_contract(power=54)
                lk_r_ct = lk_sp.reduce_contract()
                lk_r_steps = tuple(splitk_reduce_plan(256, 256, lk_slices))
                for tk, grd in (("a100", 324), ("h100", 264)):
                    lk_specs = [
                        L1StageSpec(
                            stage_id="split_partials",
                            source=lk_sp.source(),
                            contract=lk_p_ct,
                            bindings=["a", "b", "w", ("const", lk_sp.rows), ("const", 256), ("const", lk_sp.ks)],
                            policy="a100-tf32-mma/v1",
                            steps=(("contraction.tf32_mma_gemm", [], [grd], []),),
                        ),
                        L1StageSpec(
                            stage_id="split_reduce",
                            source=lk_sp.reduce_source(),
                            contract=lk_r_ct,
                            bindings=["w", "c", ("const", 256)],
                            policy="exact",
                            steps=lk_r_steps,
                        ),
                    ]
                    _add(lk_dir, (tk,), "full_tf32_mma", export_l1_stages(
                        lk_specs, name=f"large_k_matmul_tf32_{tk}",
                    ))
            except Exception as e:
                errors.append((f"{lk_dir.relative_to(ROOT)}/full_tf32_mma", f"{type(e).__name__}: {e}"))

        # Special-shape L1 TF32 MMA GEMMs: #3 batched, #14 upper_triangular, #15 lower_triangular
        from bench.kernelbench.l1.gemm.tf32_mma_gemm.batched_workload import Tf32BatchedB
        from bench.kernelbench.l1.gemm.tf32_mma_gemm.masked_workload import Tf32MaskedShape
        for gname, gsh, a100_grd in [
            ("batched_matmul", Tf32BatchedB(65536, 2048, 1024, "batched_matmul_tf32", batch_rows=512), 216),
            ("upper_triangular_matmul", Tf32MaskedShape(4096, 4096, 4096, "upper_tri_tf32", triangle="upper"), 1024),
            ("lower_triangular_matmul", Tf32MaskedShape(4096, 4096, 4096, "lower_tri_tf32", triangle="lower"), 1024),
        ]:
            gd = l1_root / "gemm" / gname
            if not gd.is_dir():
                continue
            try:
                gct = copy.deepcopy(gsh.contract())
                gct["schema"] = "kcert.source-contract/v2"
                gct["values"] = [
                    {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                    {"argument": 0, "kind": "no-subnormal", "format": "f32"},
                    {"argument": 1, "kind": "no-subnormal", "format": "f32"},
                ]
                for tk, grd in (("a100", a100_grd), ("h100", 264)):
                    _add(gd, (tk,), "full_tf32_mma", export_l1_kernel(
                        gsh.source(), gct, name=f"{gname}_tf32_{tk}", policy="a100-tf32-mma/v1",
                        steps=(("contraction.tf32_mma_gemm", [], [grd], []),),
                    ))
                if gname == "batched_matmul":
                    _dsh3 = EpilogueShape(65536, 2048, 1024, "gemm", views=(), steps=(("mul", "out", "dot", 1.0),), b_transposed=False, batch_rows=512)
                    _add(gd, ("h100",), "full_tf32_wgmma", _direct_gemm(export_l1_kernel(
                        _dsh3.source(), premises.premised(_dsh3.contract()), name="batched_matmul_tf32_wgmma", stage_id="gemm",
                        steps=(("contraction.ordered_fp32_tiles_epilogue", [], premises.DIRECT_TILE, []),),
                    ), {"gemm"}, "direct_rne_epilogue"))
                elif gname in ("upper_triangular_matmul", "lower_triangular_matmul"):
                    from bench.kernelbench.l2.gemm import stages as _tri_st
                    _vt = _tri_st.Views([("raw", 4096 * 4096), ("c", 4096 * 4096)], [])
                    _et = _tri_st.Emitter()
                    _zft = _et.f32(0.0)
                    _n2t = _et.index(4096 * 4096)
                    _cmp = "uge" if gname.startswith("upper") else "ule"
                    _bdt = [
                        f"%row = arith.divui %i, {_et.index(4096)} : index",
                        f"%col = arith.remui %i, {_et.index(4096)} : index",
                        f"%keep = arith.cmpi {_cmp}, %col, %row : index",
                        _vt.load("raw", "%i", "%v"),
                        f"%out = arith.select %keep, %v, {_zft} : f32",
                        _vt.store("c", "%i", "%out"),
                    ]
                    _rtt = _et.root()
                    _srct = _tri_st.function(
                        "tri_mask", _vt, _rtt,
                        f"      scf.for %i = %zero to {_n2t} step %one {{\n" + _tri_st.indent(_bdt, 8) + "      }\n",
                    )
                    _ctt = {
                        "schema": "kcert.source-contract/v1", "scalars": [],
                        "buffers": [
                            {"argument": 0, "alignment": 16, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * 4096 * 4096]}]},
                            {"argument": 1, "alignment": 16, "readable": False, "writable": True, "initialized": []},
                        ],
                        "separations": [[0, 1]],
                    }
                    _dsht = EpilogueShape(4096, 4096, 4096, "gemm", views=(), steps=(("mul", "out", "dot", 1.0),), b_transposed=False)
                    _specst = [
                        L1StageSpec("gemm", _dsht.source(), premises.premised(_dsht.contract()),
                                    ["a", "b", "raw", ("const", 4096), ("const", 4096), ("const", 4096)],
                                    steps=(("contraction.ordered_fp32_tiles_epilogue", [], premises.DIRECT_TILE, []),)),
                        L1StageSpec("mask", _srct, _ctt, ["raw", "c"], policy="exact",
                                    steps=(("loop.parallelize", [len(_rtt)], [65535, 256], []),)),
                    ]
                    _add(gd, ("h100",), "full_tf32_wgmma", _direct_gemm(
                        export_l1_stages(_specst, name=f"{gname}_tf32_wgmma", preserve_premised_buffers=True),
                        {"gemm"}, "direct_rne_epilogue",
                    ))
            except Exception as e:
                errors.append((f"{gd.relative_to(ROOT)}/full_tf32_mma", f"{type(e).__name__}: {e}"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/tf32_wgmma", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.gemm.tf32_mma_gemm.epilogue_workload import Tf32EpilogueShape
        d = l1_root / "gemm/tf32_mma_gemm"
        sh = Tf32EpilogueShape(
            2048, 2048, 2048, "tf32_mma_epilogue_full",
            views=(("bias", "column"),),
            steps=(("load", "b", "bias", "column"), ("add", "out", "dot", "b")),
        )
        _add(d, ("a100", "h100"), "full_epilogue", export_l1_kernel(sh.source(), sh.contract(), name="tf32_mma_epilogue_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/gemm/tf32_mma_gemm", f"{type(e).__name__}: {e}"))

    # 7. L1 norms & pool_reduce (FULL / ORIGINAL KernelBench sizes!)
    _ARGEXT_STEPS = (
        ("loop.unroll_hint", [7, 2, 2], [64], []),
        ("loop.map_output_folds_tiled", [7], [128, 256, 16], []),
    )
    for rel, mod_path in (
        ("pool_reduce/argmax", "bench.kernelbench.l1.pool_reduce.argmax.workload"),
        ("pool_reduce/argmin", "bench.kernelbench.l1.pool_reduce.argmin.workload"),
    ):
        d = l1_root / rel
        if d in handled:
            continue
        try:
            m = importlib.import_module(mod_path)
            src, ct, _ = m.fixture(m.FULL, compact=True)
            _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name=f"{d.name}_full", steps=_ARGEXT_STEPS))
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.pool_reduce.avg_pool1d import workload as ap1_wl
        d = l1_root / "pool_reduce/avg_pool1d"
        src, ct, _ = ap1_wl.fixture(*ap1_wl.FULL, compact=True)
        ap1_steps = (
            ("index.narrow_readonly", [9, 2, 0], [32], []),
            ("loop.unroll_hint", [9, 2], [4], []),
            ("loop.map_output_folds_tiled", [9], [8192, 256, 32], ["static_launch"]),
        )
        _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name="avg_pool1d_full", steps=ap1_steps))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/pool_reduce/avg_pool1d", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.pool_reduce.cumsum import workload as cs_wl
        d = l1_root / "pool_reduce/cumsum"
        if d not in handled:
            src, ct, _ = cs_wl.fixture(cs_wl.ROWS, cs_wl.COLUMNS)
            for tk, ints in (("a100", [8, 2]), ("h100", [16, 2])):
                _add(
                    d,
                    (tk,),
                    "full",
                    export_l1_kernel(
                        src,
                        ct,
                        name="cumsum_full",
                        steps=(("loop.stage_row_scans", [4], ints, []),),
                    ),
                )
    except Exception as e:
        errors.append(("bench/kernelbench/l1/pool_reduce/cumsum", f"{type(e).__name__}: {e}"))

    for rel, mod_path in (
        ("pool_reduce/mean_reduction", "bench.kernelbench.l1.pool_reduce.mean_reduction.workload"),
        ("pool_reduce/sum_reduction", "bench.kernelbench.l1.pool_reduce.sum_reduction.workload"),
    ):
        d = l1_root / rel
        if d in handled:
            continue
        try:
            m = importlib.import_module(mod_path)
            src, ct, _ = m.fixture(m.ROWS, m.COLUMNS)
            _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name=f"{d.name}_full"))
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.pool_reduce.scans import workload as sc_wl
        d = l1_root / "pool_reduce/scans"
        for v in getattr(sc_wl, "VARIANTS", ("exclusive_cumsum", "reverse_cumsum", "cumprod")):
            src, ct, _ = sc_wl.fixture(v, sc_wl.ROWS, sc_wl.COLUMNS)
            target_plans = (("a100", [8, 4]), ("h100", [16, 4])) if v == "masked" else (("a100", [8, 2]), ("h100", [16, 2]))
            for tk, ints in target_plans:
                _add(
                    d,
                    (tk,),
                    f"{v}_full",
                    export_l1_kernel(
                        src,
                        ct,
                        name=f"scans_{v}_full",
                        steps=(("loop.stage_row_scans", [4], ints, []),),
                    ),
                )
    except Exception as e:
        errors.append(("bench/kernelbench/l1/pool_reduce/scans", f"{type(e).__name__}: {e}"))

    # Multi-stage losses (partials -> reduce1 -> reduce2 -> mean)
    _loss_scheds: dict[str, list[tuple[str, str, Any, list[int], list[str], str]]] = {
        "pool_reduce/hinge_loss": [
            ("partials", "index.narrow_readonly", "k", [32], [], "exact"),
            ("partials", "loop.unroll_hint", "k", [8], [], "exact"),
            ("partials", "loop.map_output_folds_tiled", "row", [128, 256, 32], ["static_launch"], "exact"),
            ("reduce1", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce1", "loop.map_output_folds_tiled", "row", [1, 256, 32], ["static_launch"], "exact"),
            ("reduce2", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce2", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce2", "loop.map_output_folds_tiled", "row", [1, 128, 1], ["static_launch"], "exact"),
            ("mean", "index.narrow_readonly", "k", [32], [], "exact"),
            ("mean", "loop.unroll_hint", "k", [16], [], "exact"),
            ("mean", "loop.map_output_folds_tiled", "row", [1, 32, 1], ["static_launch"], "exact"),
        ],
        "pool_reduce/huber_loss": [
            ("partials", "index.narrow_readonly", "k", [32], [], "exact"),
            ("partials", "loop.unroll_hint", "k", [16], [], "exact"),
            ("partials", "loop.map_output_folds_tiled", "row", [128, 256, 32], ["static_launch"], "exact"),
            ("reduce1", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce1", "loop.map_output_folds_tiled", "row", [1, 256, 32], ["static_launch"], "exact"),
            ("reduce2", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce2", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce2", "loop.map_output_folds_tiled", "row", [1, 128, 1], ["static_launch"], "exact"),
            ("mean", "index.narrow_readonly", "k", [32], [], "exact"),
            ("mean", "loop.unroll_hint", "k", [16], [], "exact"),
            ("mean", "loop.map_output_folds_tiled", "row", [1, 32, 1], ["static_launch"], "exact"),
        ],
        "pool_reduce/kl_div": [
            ("partials", "index.narrow_readonly", [11, 2, 1], [32], [], "exact"),
            ("partials", "loop.unroll_hint", [11, 2, 1], [4], [], "exact"),
            ("partials", "loop.map_output_folds_tiled", [11], [256, 128, 32], ["static_launch"], "exact"),
            ("reduce1", "index.narrow_readonly", [6, 2, 0], [32], [], "exact"),
            ("reduce1", "loop.unroll_hint", [6, 2, 0], [16], [], "exact"),
            ("reduce1", "loop.map_output_folds_tiled", [6], [1, 256, 16], ["static_launch"], "exact"),
            ("reduce2", "index.narrow_readonly", [6, 2, 0], [32], [], "exact"),
            ("reduce2", "loop.unroll_hint", [6, 2, 0], [16], [], "exact"),
            ("reduce2", "loop.map_output_folds_tiled", [6], [1, 64, 1], ["static_launch"], "exact"),
            ("mean", "index.narrow_readonly", [5, 1, 0], [32], [], "exact"),
            ("mean", "loop.unroll_hint", [5, 1, 0], [16], [], "exact"),
            ("mean", "loop.map_output_folds_tiled", [5], [1, 32, 1], ["static_launch"], "exact"),
        ],
        "pool_reduce/mse_loss": [
            ("partials", "index.narrow_readonly", "k", [32], [], "exact"),
            ("partials", "loop.unroll_hint", "k", [32], [], "exact"),
            ("partials", "loop.map_output_folds_tiled", "row", [128, 256, 32], ["static_launch"], "exact"),
            ("reduce1", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce1", "loop.map_output_folds_tiled", "row", [1, 256, 32], ["static_launch"], "exact"),
            ("reduce2", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce2", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce2", "loop.map_output_folds_tiled", "row", [1, 128, 1], ["static_launch"], "exact"),
            ("mean", "index.narrow_readonly", "k", [32], [], "exact"),
            ("mean", "loop.unroll_hint", "k", [16], [], "exact"),
            ("mean", "loop.map_output_folds_tiled", "row", [1, 32, 1], ["static_launch"], "exact"),
        ],
    }
    for rel, mod_path in (
        ("pool_reduce/hinge_loss", "bench.kernelbench.l1.pool_reduce.hinge_loss.workload"),
        ("pool_reduce/huber_loss", "bench.kernelbench.l1.pool_reduce.huber_loss.workload"),
        ("pool_reduce/kl_div", "bench.kernelbench.l1.pool_reduce.kl_div.workload"),
        ("pool_reduce/mse_loss", "bench.kernelbench.l1.pool_reduce.mse_loss.workload"),
    ):
        d = l1_root / rel
        if d in handled:
            continue
        try:
            m = importlib.import_module(mod_path)
            st = m.stages(*m.ORIGINAL)
            items = [st[k] for k in st] if isinstance(st, dict) else list(st)
            def _sc(item):
                return (item[0], item[1]) if (isinstance(item[0], (bytes, str)) and "gpu.func" in str(item[0])) else (item[1], item[2])
            s0, c0 = _sc(items[0])
            s1, c1 = _sc(items[1])
            s2, c2 = _sc(items[2])
            s3, c3 = _sc(items[3])
            specs = [
                L1StageSpec("partials", s0, c0, ["predictions", "targets", "p0", ("scalar", "groups")]),
                L1StageSpec("reduce1", s1, c1, ["p0", "p1", ("scalar", "r1")]),
                L1StageSpec("reduce2", s2, c2, ["p1", "p2", ("scalar", "r2")]),
                L1StageSpec("mean", s3, c3, ["p2", "out", ("scalar", "active")]),
            ]
            _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name=f"{d.name}_full"), steps=_loss_scheds.get(rel))
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    # Multi-stage frobenius_norm (partials -> reduce1 -> reduce2 -> norm -> normalize)
    try:
        from bench.kernelbench.l1.norm.frobenius_norm import workload as fn_wl
        d = l1_root / "norm/frobenius_norm"
        st = fn_wl.stages(*fn_wl.ORIGINAL)
        items = [st[k] for k in st] if isinstance(st, dict) else list(st)
        def _sc_fn(item):
            return (item[0], item[1]) if (isinstance(item[0], (bytes, str)) and "gpu.func" in str(item[0])) else (item[1], item[2])
        s0, c0 = _sc_fn(items[0])
        s1, c1 = _sc_fn(items[1])
        s2, c2 = _sc_fn(items[2])
        s3, c3 = _sc_fn(items[3])
        s4, c4 = _sc_fn(items[4])
        specs = [
            L1StageSpec("partials", s0, c0, ["x", "p0", ("scalar", "groups")]),
            L1StageSpec("reduce1", s1, c1, ["p0", "p1", ("scalar", "r1")]),
            L1StageSpec("reduce2", s2, c2, ["p1", "p2", ("scalar", "r2")]),
            L1StageSpec("norm", s3, c3, ["p2", "norm", ("scalar", "active")]),
            L1StageSpec("normalize", s4, c4, ["x", "norm", "y", ("scalar", "n")]),
        ]
        fn_sched = [
            ("partials", "index.narrow_readonly", "k", [32], [], "exact"),
            ("partials", "loop.unroll_hint", "k", [8], [], "exact"),
            ("partials", "loop.map_output_folds_tiled", "row", [224, 256, 32], ["static_launch"], "exact"),
            ("reduce1", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce1", "loop.map_output_folds_tiled", "row", [1, 256, 32], ["static_launch"], "exact"),
            ("reduce2", "index.narrow_readonly", "k", [32], [], "exact"),
            ("reduce2", "loop.unroll_hint", "k", [16], [], "exact"),
            ("reduce2", "loop.map_output_folds_tiled", "row", [1, 128, 1], ["static_launch"], "exact"),
            ("norm", "index.narrow_readonly", "k", [32], [], "exact"),
            ("norm", "loop.unroll_hint", "k", [16], [], "exact"),
            ("norm", "loop.map_output_folds_tiled", "row", [1, 32, 1], ["static_launch"], "exact"),
            ("normalize", "loop.parallelize", "elem", [458752, 1024], [], "exact"),
            ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="frobenius_norm_full"), steps=fn_sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/frobenius_norm", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.pool_reduce.triplet_margin_loss import workload as tml_wl
        d = l1_root / "pool_reduce/triplet_margin_loss"
        st = tml_wl.stages(32768, 8192, 32, 4, 0, 1, (1024, 32))
        specs = [
            L1StageSpec(
                "losses", st["losses"][0], st["losses"][1],
                ["anchor", "positive", "negative", "losses", ("scalar", "rows")],
                steps=(
                    ("loop.unroll_hint", [139, 2, 2], [64], []),
                    ("loop.warp_fold_tree", [], [32, 1], []),
                ),
            ),
            L1StageSpec(
                "sum1", st["sum1"][0], st["sum1"][1],
                ["losses", "s1", ("scalar", "batches1")],
                steps=(
                    ("index.narrow_readonly", [6, 2, 0], [32], []),
                    ("loop.unroll_hint", [6, 2, 0], [16], []),
                    ("loop.map_output_folds_tiled", [6], [1, 256, 4], ["static_launch"]),
                ),
            ),
            L1StageSpec(
                "sum2", st["sum2"][0], st["sum2"][1],
                ["s1", "s2", ("scalar", "batches2")],
                steps=(
                    ("index.narrow_readonly", [6, 2, 0], [32], []),
                    ("loop.unroll_hint", [6, 2, 0], [16], []),
                    ("loop.map_output_folds_tiled", [6], [1, 32, 1], ["static_launch"]),
                ),
            ),
            L1StageSpec(
                "mean", st["mean"][0], st["mean"][1],
                ["s2", "out", ("scalar", "active")],
                steps=(
                    ("index.narrow_readonly", [5, 1, 0], [32], []),
                    ("loop.unroll_hint", [5, 1, 0], [16], []),
                    ("loop.map_output_folds_tiled", [5], [1, 32, 1], ["static_launch"]),
                ),
            ),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="triplet_margin_loss_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/pool_reduce/triplet_margin_loss", f"{type(e).__name__}: {e}"))

    # Multi-stage norm/instance_norm (L1 #34: exact 13.25ms tuned schedule from README.md)
    try:
        from bench.kernelbench.l1.norm.instance_norm import workload as in_wl
        d = l1_root / "norm/instance_norm"
        srcs = in_wl.sources(*in_wl.ORIGINAL)
        cts = in_wl.contracts(*in_wl.ORIGINAL)
        specs = [
            L1StageSpec("moments", srcs[0], cts[0], ["x", "s1", "s2", ("scalar", "planes")]),
            L1StageSpec("combine", srcs[1], cts[1], ["s1", "s2", "t1", "t2", ("scalar", "planes")]),
            L1StageSpec("stats", srcs[2], cts[2], ["x", "t1", "t2", "mean", "denom", ("scalar", "planes")]),
            L1StageSpec("normalize", srcs[3], cts[3], ["x", "mean", "denom", "y", ("scalar", "count")]),
        ]
        sched = [
            ("moments", "index.narrow_readonly", "k", [32], [], "exact"),
            ("moments", "loop.unroll_hint", "k", [4], [], "exact"),
            ("moments", "loop.map_output_folds_tiled", "row", [7168, 256, 4], ["static_launch"], "exact"),
            ("combine", "index.narrow_readonly", "k", [32], [], "exact"),
            ("combine", "loop.unroll_hint", "k", [16], [], "exact"),
            ("combine", "loop.map_output_folds_tiled", "row", [7168, 32, 1], ["static_launch"], "exact"),
            ("stats", "index.narrow_readonly", "k", [32], [], "exact"),
            ("stats", "loop.unroll_hint", "k", [16], [], "exact"),
            ("stats", "loop.map_output_folds", "row", [7168, 32], [], "exact"),
            ("normalize", "loop.parallelize", "elem", [458752, 1024], [], "exact"),
            ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="instance_norm_full"), steps=sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/instance_norm", f"{type(e).__name__}: {e}"))

    # Multi-stage norm/group_norm (L1 #35: exact tuned schedule from README.md)
    try:
        from bench.kernelbench.l1.norm.group_norm import workload as gn_wl
        d = l1_root / "norm/group_norm"
        srcs = gn_wl.sources(*gn_wl.ORIGINAL)
        cts = gn_wl.contracts(*gn_wl.ORIGINAL)
        specs = [
            L1StageSpec("moments", srcs[0], cts[0], ["x", "s1", "s2", ("scalar", "slices")]),
            L1StageSpec("combine", srcs[1], cts[1], ["s1", "s2", "t1", "t2", ("scalar", "slices")]),
            L1StageSpec("merge", srcs[2], cts[2], ["t1", "t2", "u1", "u2", ("scalar", "slices")]),
            L1StageSpec("stats", srcs[3], cts[3], ["x", "u1", "u2", "mean", "denom", ("scalar", "slices")]),
            L1StageSpec("normalize", srcs[4], cts[4], ["x", "w", "b", "mean", "denom", "y", ("scalar", "count")]),
        ]
        sched = [
            ("moments", "index.narrow_readonly", "k", [32], [], "exact"),
            ("moments", "loop.unroll_hint", "k", [4], [], "exact"),
            ("moments", "loop.map_output_folds_tiled", "row", [896, 256, 32], ["static_launch"], "exact"),
            ("combine", "index.narrow_readonly", "k", [32], [], "exact"),
            ("combine", "loop.unroll_hint", "k", [16], [], "exact"),
            ("combine", "loop.map_output_folds_tiled", "row", [896, 256, 1], ["static_launch"], "exact"),
            ("merge", "index.narrow_readonly", "k", [32], [], "exact"),
            ("merge", "loop.unroll_hint", "k", [16], [], "exact"),
            ("merge", "loop.map_output_folds_tiled", "row", [896, 16, 1], ["static_launch"], "exact"),
            ("stats", "index.narrow_readonly", "k", [32], [], "exact"),
            ("stats", "loop.unroll_hint", "k", [16], [], "exact"),
            ("stats", "loop.map_output_folds", "row", [896, 32], [], "exact"),
            ("normalize", "loop.parallelize", "elem", [458752, 1024], [], "exact"),
            ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="group_norm_full"), steps=sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/group_norm", f"{type(e).__name__}: {e}"))

    # Multi-stage norm/batch_norm (L1 #33: exact tuned schedule from README.md)
    try:
        from bench.kernelbench.l1.norm.batch_norm import workload as bn_wl
        d = l1_root / "norm/batch_norm"
        srcs = bn_wl.sources(*bn_wl.ORIGINAL)
        cts = bn_wl.contracts(*bn_wl.ORIGINAL)
        specs = [
            L1StageSpec("moments", srcs[0], cts[0], ["x", "s1", "s2", ("scalar", "channels")]),
            L1StageSpec("combine1", srcs[1], cts[1], ["s1", "s2", "t1", "t2", ("scalar", "channels")]),
            L1StageSpec("combine2", srcs[2], cts[2], ["t1", "t2", "u1", "u2", ("scalar", "channels")]),
            L1StageSpec("stats", srcs[3], cts[3], ["x", "u1", "u2", "running_mean", "running_var", "mean", "denom", "new_mean", "new_var", ("scalar", "channels")]),
            L1StageSpec("normalize", srcs[4], cts[4], ["x", "mean", "denom", "y", ("scalar", "count")]),
        ]
        sched = [
            ("moments", "index.narrow_readonly", "k", [32], [], "exact"),
            ("moments", "loop.unroll_hint", "k", [2], [], "exact"),
            ("moments", "loop.map_output_folds_tiled", "row", [64, 128, 128], ["static_launch"], "exact"),
            ("combine1", "index.narrow_readonly", "k", [32], [], "exact"),
            ("combine1", "loop.unroll_hint", "k", [16], [], "exact"),
            ("combine1", "loop.map_output_folds_tiled", "row", [64, 256, 4], ["static_launch"], "exact"),
            ("combine2", "index.narrow_readonly", "k", [32], [], "exact"),
            ("combine2", "loop.unroll_hint", "k", [16], [], "exact"),
            ("combine2", "loop.map_output_folds_tiled", "row", [64, 64, 1], ["static_launch"], "exact"),
            ("stats", "index.narrow_readonly", "k", [32], [], "exact"),
            ("stats", "loop.unroll_hint", "k", [16], [], "exact"),
            ("stats", "loop.map_output_folds", "row", [64, 32], [], "exact"),
            ("normalize", "loop.parallelize", "elem", [262144, 1024], [], "exact"),
            ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="batch_norm_full"), steps=sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/batch_norm", f"{type(e).__name__}: {e}"))

    # Multi-stage norm/logsoftmax (L1 #24: exact tuned schedule from README.md)
    try:
        from bench.kernelbench.l1.norm.logsoftmax import workload as lsm_wl
        d = l1_root / "norm/logsoftmax"
        srcs = lsm_wl.sources(*lsm_wl.ORIGINAL)
        cts = lsm_wl.contracts(*lsm_wl.ORIGINAL)
        specs = [
            L1StageSpec("partial", srcs[0], cts[0], ["x", "pm", "ps", ("scalar", "rows")], policy="fp32-exp-approx/v1"),
            L1StageSpec("rowmax_a", srcs[1], cts[1], ["pm", "q", ("scalar", "rows")]),
            L1StageSpec("rowmax_b", srcs[2], cts[2], ["q", "maximum", ("scalar", "rows")]),
            L1StageSpec("sum_a", srcs[3], cts[3], ["pm", "ps", "maximum", "t", ("scalar", "rows")], policy="fp32-exp-approx/v1"),
            L1StageSpec("sum_b", srcs[4], cts[4], ["t", "logsum", ("scalar", "rows")], policy="fp32-log-approx/v1"),
            L1StageSpec("normalize", srcs[5], cts[5], ["x", "maximum", "logsum", "y", ("scalar", "count")]),
        ]
        sched = [
            ("partial", "index.narrow_readonly", [25, 2, 1], [32], [], "exact"),
            ("partial", "loop.unroll_hint", [25, 2, 1], [4], [], "exact"),
            ("partial", "loop.map_output_folds_tiled", [25], [4096, 256, 6], ["static_launch"], "exact"),
            ("rowmax_a", "index.narrow_readonly", [7, 2, 0], [32], [], "exact"),
            ("rowmax_a", "loop.unroll_hint", [7, 2, 0], [16], [], "exact"),
            ("rowmax_a", "loop.map_output_folds_tiled", [7], [4096, 64, 1], ["static_launch"], "exact"),
            ("rowmax_b", "index.narrow_readonly", [7, 2, 0], [32], [], "exact"),
            ("rowmax_b", "loop.unroll_hint", [7, 2, 0], [16], [], "exact"),
            ("rowmax_b", "loop.map_output_folds", [7], [4096, 32], [], "exact"),
            ("sum_a", "index.narrow_readonly", [7, 2, 1], [32], [], "exact"),
            ("sum_a", "loop.unroll_hint", [7, 2, 1], [16], [], "exact"),
            ("sum_a", "loop.map_output_folds_tiled", [7], [4096, 64, 1], ["static_launch"], "exact"),
            ("sum_b", "index.narrow_readonly", [7, 2, 0], [32], [], "exact"),
            ("sum_b", "loop.unroll_hint", [7, 2, 0], [16], [], "exact"),
            ("sum_b", "loop.map_output_folds", [7], [4096, 32], [], "exact"),
            ("normalize", "loop.parallelize", "elem", [393216, 1024], [], "exact"),
            ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="logsoftmax_full"), steps=sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/logsoftmax", f"{type(e).__name__}: {e}"))

    # Multi-stage pool_reduce/cross_entropy (L1 #95: exact tuned schedule from README.md)
    try:
        from bench.kernelbench.l1.pool_reduce.cross_entropy import workload as ce_wl
        d = l1_root / "pool_reduce/cross_entropy"
        srcs = ce_wl.sources(*ce_wl.ORIGINAL)
        cts = ce_wl.contracts(*ce_wl.ORIGINAL)
        specs = [
            L1StageSpec("partial", srcs[0], cts[0], ["x", "target", "pm", "ps", "px", ("scalar", "groups")], policy="fp32-exp-approx/v1"),
            L1StageSpec("loss", srcs[1], cts[1], ["target", "pm", "ps", "px", "loss", "weight", ("scalar", "groups")], policy="fp32-log-approx/v1"),
            L1StageSpec("sum1", srcs[2], cts[2], ["loss", "weight", "a1", "b1", ("scalar", "active")]),
            L1StageSpec("sum2", srcs[3], cts[3], ["a1", "b1", "a2", "b2", ("scalar", "active")]),
            L1StageSpec("mean", srcs[4], cts[4], ["a2", "b2", "out", ("scalar", "active")]),
        ]
        sched = [
            ("partial", "index.narrow_readonly", [22, 3, 10], [32], [], "exact"),
            ("partial", "loop.unroll_hint", [22, 3, 10], [4], [], "exact"),
            ("partial", "loop.map_output_folds_tiled", [22], [2048, 256, 1], ["static_launch"], "exact"),
            ("loss", "index.narrow_readonly", [11, 1, 3], [32], [], "exact"),
            ("loss", "loop.unroll_hint", [11, 1, 3], [16], [], "exact"),
            ("loss", "loop.map_output_folds", [11], [1024, 32], [], "exact"),
            ("sum1", "index.narrow_readonly", [5, 1, 0], [32], [], "exact"),
            ("sum1", "loop.unroll_hint", [5, 1, 0], [16], [], "exact"),
            ("sum1", "loop.map_output_folds_tiled", [5], [1, 256, 4], ["static_launch"], "exact"),
            ("sum2", "index.narrow_readonly", [5, 1, 0], [32], [], "exact"),
            ("sum2", "loop.unroll_hint", [5, 1, 0], [16], [], "exact"),
            ("sum2", "loop.map_output_folds_tiled", [5], [1, 32, 1], ["static_launch"], "exact"),
            ("mean", "index.narrow_readonly", [5, 1, 0], [32], [], "exact"),
            ("mean", "loop.unroll_hint", [5, 1, 0], [16], [], "exact"),
            ("mean", "loop.map_output_folds_tiled", [5], [1, 32, 1], ["static_launch"], "exact"),
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="cross_entropy_full"), steps=sched)
    except Exception as e:
        errors.append(("bench/kernelbench/l1/pool_reduce/cross_entropy", f"{type(e).__name__}: {e}"))

    for rel, mod_path, mid_fn, unroll_k in (
        ("norm/l1norm", "bench.kernelbench.l1.norm.l1norm.workload", "mean_source", 16),
        ("norm/l2norm", "bench.kernelbench.l1.norm.l2norm.workload", "norm_source", 4),
    ):
        d = l1_root / rel
        try:
            m = importlib.import_module(mod_path)
            r, f, c = m.ROWS, m.FOLDS, m.COLUMNS
            cts = m.contracts(r, f, c)
            c0 = cts["partial"] if isinstance(cts, dict) else cts[0]
            c1 = cts["mean" if mid_fn == "mean_source" else "norm"] if isinstance(cts, dict) else cts[1]
            c2 = cts["normalize"] if isinstance(cts, dict) else cts[2]
            specs = [
                L1StageSpec("partial", m.partial_source(r, f, c), c0, ["x", "partials", ("scalar", "rows")]),
                L1StageSpec("reduce", getattr(m, mid_fn)(r, f, c), c1, ["partials", "scale", ("scalar", "rows")]),
                L1StageSpec("normalize", m.normalize_source(r, f, c), c2, ["x", "scale", "y", ("scalar", "count")]),
            ]
            sched = [
                ("partial", "index.narrow_readonly", "k", [32], [], "exact"),
                ("partial", "loop.unroll_hint", "k", [unroll_k], [], "exact"),
                ("partial", "loop.map_output_folds", "row", [32768, 256], [], "exact"),
                ("reduce", "loop.map_output_folds", "row", [32768, 32], [], "exact"),
                ("normalize", "loop.parallelize", "elem", [524280, 1024], [], "exact"),
                ("normalize", "loop.vectorize", "elem", [4], [], "exact"),
            ]
            _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name=f"{d.name}_full"), steps=sched)
        except Exception as e:
            errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.norm.rmsnorm import workload as rms_wl
        d = l1_root / "norm/rmsnorm"
        src = rms_wl.source(rms_wl.BATCHES, rms_wl.FEATURES, rms_wl.COLUMNS)
        ct = rms_wl.contract(rms_wl.BATCHES, rms_wl.FEATURES, rms_wl.COLUMNS)
        steps = (
            ("index.narrow_readonly", [71, 1, 0], [32], []),
            ("loop.unroll_hint", [71, 1, 0], [64], []),
            ("loop.map_output_folds_tiled", [71], [112, 128, 2048], ["static_launch"]),
        )
        _add(d, ("a100", "h100"), "full", export_l1_kernel(src, ct, name="rmsnorm_full", steps=steps))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/rmsnorm", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.norm.layernorm.shifted import workload as ln_wl
        d = l1_root / "norm/layernorm"
        srcs = ln_wl.sources(*ln_wl.ORIGINAL)
        cts = ln_wl.contracts(*ln_wl.ORIGINAL)
        ln_map = {i: n for i, n in enumerate(ln_wl.NAMES)}
        ln_map[ln_wl.SLICES_ARGUMENT] = ("scalar", "slices")
        ln_map[ln_wl.COUNT_ARGUMENT] = ("scalar", "count")
        ln_steps = {
            "moments": (
                ("index.narrow_readonly", [11, 2, 2], [32], []),
                ("loop.unroll_hint", [11, 2, 2], [4], []),
                ("loop.map_output_folds_tiled", [11], [16, 256, 128], ["static_launch"]),
            ),
            "combine": (
                ("index.narrow_readonly", [6, 2, 0], [32], []),
                ("loop.unroll_hint", [6, 2, 0], [16], []),
                ("loop.map_output_folds_tiled", [6], [16, 256, 8], ["static_launch"]),
            ),
            "merge": (
                ("index.narrow_readonly", [6, 2, 0], [32], []),
                ("loop.unroll_hint", [6, 2, 0], [16], []),
                ("loop.map_output_folds_tiled", [6], [16, 64, 1], ["static_launch"]),
            ),
            "stats": (
                ("index.narrow_readonly", [7, 2, 1], [32], []),
                ("loop.unroll_hint", [7, 2, 1], [16], []),
                ("loop.map_output_folds", [7], [16, 32], []),
            ),
            "normalize": (
                ("loop.parallelize", [3], [1024, 1024], []),
                ("loop.vectorize", [3], [4], []),
            ),
        }
        specs = [
            L1StageSpec(name, srcs[i], cts[i], [ln_map[b] for b in bind], steps=ln_steps[name])
            for i, (name, bind) in enumerate(zip(ln_wl.STAGES, ln_wl.BINDINGS))
        ]
        _add(d, ("a100",), "full", export_l1_stages(specs, name="layernorm_full"))
        ln_steps_h100 = dict(ln_steps)
        ln_steps_h100["normalize"] = (
            ("loop.parallelize", [3], [1024, 1024], []),
            ("loop.vectorize", [10], [4], []),
        )
        specs_h100 = [
            L1StageSpec(name, srcs[i], cts[i], [ln_map[b] for b in bind], steps=ln_steps_h100[name])
            for i, (name, bind) in enumerate(zip(ln_wl.STAGES, ln_wl.BINDINGS))
        ]
        _add(d, ("h100",), "full", export_l1_stages(specs_h100, name="layernorm_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/layernorm", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l1.norm.softmax.online import workload as sm_wl
        d = l1_root / "norm/softmax"
        srcs = sm_wl.sources(*sm_wl.ORIGINAL)
        cts = [copy.deepcopy(c) for c in sm_wl.contracts(*sm_wl.ORIGINAL)]
        # Ensure 16-byte alignment on x and y so normalize admits width-4 vectorization
        for b in cts[-1].get("buffers", []):
            if int(b["argument"]) in (0, 3):
                b["alignment"] = max(int(b.get("alignment", 4)), 16)
        sm_map = {i: n for i, n in enumerate(sm_wl.NAMES)}
        sm_map[sm_wl.ROWS_ARGUMENT] = ("scalar", "rows")
        sm_map[sm_wl.COUNT_ARGUMENT] = ("scalar", "count")
        sm_steps = {
            "partial": (
                ("index.narrow_readonly", [25, 2, 1], [32], []),
                ("loop.unroll_hint", [25, 2, 1], [4], []),
                ("loop.map_output_folds_tiled", [25], [4096, 256, 6], ["static_launch"]),
            ),
            "rowmax_a": (
                ("index.narrow_readonly", [7, 2, 0], [32], []),
                ("loop.unroll_hint", [7, 2, 0], [16], []),
                ("loop.map_output_folds_tiled", [7], [4096, 64, 1], ["static_launch"]),
            ),
            "rowmax_b": (
                ("index.narrow_readonly", [7, 2, 0], [32], []),
                ("loop.unroll_hint", [7, 2, 0], [16], []),
                ("loop.map_output_folds", [7], [4096, 32], []),
            ),
            "sum_a": (
                ("index.narrow_readonly", [7, 2, 1], [32], []),
                ("loop.unroll_hint", [7, 2, 1], [16], []),
                ("loop.map_output_folds_tiled", [7], [4096, 64, 1], ["static_launch"]),
            ),
            "sum_b": (
                ("index.narrow_readonly", [7, 2, 0], [32], []),
                ("loop.unroll_hint", [7, 2, 0], [16], []),
                ("loop.map_output_folds", [7], [4096, 32], []),
            ),
            "normalize": (
                ("loop.parallelize", [3], [3145728, 128], []),
                ("loop.vectorize", [10], [4], []),
            ),
        }
        specs = [
            L1StageSpec(name, srcs[i], cts[i], [sm_map[b] for b in bind], steps=sm_steps[name])
            for i, (name, bind) in enumerate(zip(sm_wl.STAGES, sm_wl.BINDINGS))
        ]
        _add(d, ("a100", "h100"), "full", export_l1_stages(specs, name="softmax_full"))
    except Exception as e:
        errors.append(("bench/kernelbench/l1/norm/softmax", f"{type(e).__name__}: {e}"))

    # 8. Fallback for any remaining L1 folder not yet handled (e.g. diagonal_matmul, layernorm, max/min_reduction, pools without full/)
    for cat in sorted(l1_root.iterdir()):
        if not cat.is_dir() or cat.name.startswith("_"):
            continue
        for d in sorted(cat.iterdir()):
            if not d.is_dir() or d.name.startswith("_") or d in handled or d.name == "softmax":
                continue
            if (d / "source.mlir").exists() and (d / "contract.json").exists():
                try:
                    ct = json.loads((d / "contract.json").read_text())
                    _add(d, ("a100", "h100"), "default", export_l1_kernel(d / "source.mlir", ct, name=d.name))
                except Exception as e:
                    errors.append((str(d.relative_to(ROOT)), f"{type(e).__name__}: {e}"))

    return jobs, errors


# ---------------------------------------------------------------------------
# Suite 4: bench/kernelbench/l2/ (FULL KernelBench sizes & tuned stage_hints!)
# ---------------------------------------------------------------------------

def build_l2_jobs() -> tuple[list[tuple[Any, ...]], list[tuple[str, str]]]:
    jobs: list[tuple[Any, ...]] = []
    errors: list[tuple[str, str]] = []
    l2_root = ROOT / "bench/kernelbench/l2"

    # 1. bench/kernelbench/l2/gemm/ — all 30 GEMM-chain problems at FULL prob.dims!
    from dataclasses import replace as _dc_replace
    from bench.kernelbench.l2.gemm import problems as GEMM_P, tf32mma as GEMM_TF32

    def _to_h100_wgmma(
        chain: Any,
        name: str,
        *,
        extra: dict[str, Any] | None = None,
        stable_row: bool = False,
    ) -> ExportedProgram:
        """The chain with each GEMM on the direct-RNE WGMMA kernel."""
        gemms = {s.name for s in chain.stages if s.kind == "gemm"}
        exp = _direct_gemm(export_l2_chain(chain, name=name), gemms, "direct_rne", extra=extra)
        if stable_row:
            exp = _with_stable_row_tail(exp, ("rowmax_partial", "rowmax_final", "rowsum_partial", "rowsum_final", "normalize"))
        return exp

    def _export_h100_l2_gemm_fp32(pid: int) -> ExportedProgram:
        prob = GEMM_P.PROBLEMS[pid]
        if pid in (55, 56, 59):
            tile = (128, 128, 8, 32, 64, 4, 2)
            stagger = False
        elif pid == 68:
            tile = (64, 128, 8, 32, 64, 4, 3)
            stagger = False
        else:
            tile = (128, 128, 8, 64, 64, 4, 2)
            stagger = True
        ch = GEMM_P.chain_of(prob, tile, dims=tuple(prob.dims))
        exp_h = export_l2_chain(ch, name=f"l2_gemm_{pid}")
        if stagger:
            exp_h = _with_stagger_k8(exp_h, "gemm")
        elif pid == 68:
            exp_h = _with_stagger_k8(exp_h, "gemm", strings=["ffma-serpentine"])
        if pid in (84, 99):
            exp_h = _with_stable_row_tail(exp_h, ("rowmax_partial", "rowmax_final", "rowsum_partial", "rowsum_final", "normalize"))
        return exp_h

    gemm_dir = l2_root / "gemm"
    _L2_GEMM_TF32_A100_GRID: dict[int, int] = {39: 864, 41: 864, 51: 432, 53: 432}
    _L2_GEMM_TF32_A100_SLICES: dict[int, int] = {68: 4}
    _L2_GEMM_CF4_EXTRA: dict[str, Any] = {"k_unroll": 4, "raster": "column-first"}
    _L2_GEMM_SIX_STAGE_EXTRA: dict[str, Any] = {"operand_stages": 6}
    for pid in sorted(GEMM_P.PROBLEMS.keys()):
        try:
            exp_a100 = export_l2_gemm_problem(pid)  # default = full prob.dims & A100 tile!
            jobs.append(("program", gemm_dir, "a100", f"p{pid}", exp_a100, None))
            jobs.append(("program", gemm_dir, "h100", f"p{pid}", _export_h100_l2_gemm_fp32(pid), None))
            prob = GEMM_P.PROBLEMS[pid]
            ch_base = GEMM_P.chain_of(prob, tuple(prob.tile), dims=tuple(prob.dims))
            r_kw_h100 = {"slices": GEMM_TF32.choose_slices(*prob.dims), "flush": pid == 45}
            r_kw_a100 = {"slices": _L2_GEMM_TF32_A100_SLICES.get(pid, GEMM_TF32.choose_slices(*prob.dims)), "flush": pid == 45}
            for tkey, grd, r_kw in (
                ("a100", _L2_GEMM_TF32_A100_GRID.get(pid, 216), r_kw_a100),
                ("h100", 264, r_kw_h100),
            ):
                ch_tf = GEMM_TF32.route(ch_base, grid=grd, **r_kw)
                exp_tf = export_l2_chain(ch_tf, name=f"l2_gemm_{pid}_tf32_{tkey}")
                jobs.append(("program", gemm_dir, tkey, f"p{pid}_tf32", exp_tf, None))
            if pid in (55, 56, 59):
                # Narrow M=128, N=K=32768: Hopper direct-RNE WGMMA
                ch_6s = GEMM_P.chain_of(prob, (128, 128, 8, 32, 64, 4, 2), dims=tuple(prob.dims))
                exp_6s = export_l2_chain(ch_6s, name=f"l2_gemm_{pid}_wgmma")
                exp_6s = replace(exp_6s, contract=premises.premised(exp_6s.contract))
                exp_6s = _direct_gemm(exp_6s, {"gemm"}, "direct_rne")
                jobs.append(("program", gemm_dir, "h100", f"p{pid}_wgmma", exp_6s, None))
            elif prob.dims[2] <= 16384:
                ch_wg = GEMM_TF32.route(ch_base, grid=128, direct=True, **r_kw_h100)
                wg_extra = None if pid == 68 else _L2_GEMM_CF4_EXTRA
                exp_wg = _to_h100_wgmma(ch_wg, f"l2_gemm_{pid}_wgmma", extra=wg_extra, stable_row=(pid in (84, 99)))
                jobs.append(("program", gemm_dir, "h100", f"p{pid}_wgmma", exp_wg, None))
        except Exception as e:
            errors.append((f"bench/kernelbench/l2/gemm/p{pid}", f"{type(e).__name__}: {e}"))

    # 2. l2_45, l2_80, l2_98 at FULL prob.dims!
    for pid in (45, 80, 98):
        pdir = l2_root / f"l2_{pid}"
        try:
            exp_a100 = export_l2_gemm_problem(pid)
            jobs.append(("program", pdir, "a100", "full", exp_a100, None))
            jobs.append(("program", pdir, "h100", "full", _export_h100_l2_gemm_fp32(pid), None))
            prob = GEMM_P.PROBLEMS[pid]
            ch_base = GEMM_P.chain_of(prob, tuple(prob.tile), dims=tuple(prob.dims))
            r_kw = {"slices": GEMM_TF32.choose_slices(*prob.dims), "flush": pid == 45}
            for tkey, grd in (("a100", 216), ("h100", 264)):
                ch_tf = GEMM_TF32.route(ch_base, grid=grd, **r_kw)
                exp_tf = export_l2_chain(ch_tf, name=f"l2_{pid}_tf32_{tkey}")
                jobs.append(("program", pdir, tkey, "full_tf32", exp_tf, None))
            ch_wg = GEMM_TF32.route(ch_base, grid=128, direct=True, **r_kw)
            exp_wg = _to_h100_wgmma(ch_wg, f"l2_{pid}_wgmma", extra=_L2_GEMM_CF4_EXTRA)
            jobs.append(("program", pdir, "h100", "full_wgmma", exp_wg, None))
        except Exception as e:
            errors.append((f"bench/kernelbench/l2/l2_{pid}", f"{type(e).__name__}: {e}"))

    # 3. All PipelineSpec L2 modules at default FULL KernelBench sizes!
    l2_specs: list[tuple[str, str, Callable[[], Any]]] = []

    zero_arg = [
        "l2_6", "l2_8", "l2_10", "l2_13", "l2_21", "l2_23", "l2_24", "l2_27",
        "l2_38", "l2_42", "l2_43", "l2_49", "l2_50", "l2_54", "l2_58", "l2_65",
        "l2_71", "l2_72", "l2_82", "l2_85", "l2_89", "l2_90", "l2_91", "l2_92",
        "l2_96", "l2_dropout", "l2_dropout66",
    ]
    for mod in zero_arg:
        l2_specs.append((mod, "full", lambda _m=mod: importlib.import_module(f"bench.kernelbench.l2.{_m}.workload").spec()))

    multi = [
        ("l2_11_19", "workload", (11, 19)),
        ("l2_25_87", "workload", (25, 87)),
        ("l2_3d", "workload", (48, 60)),
        ("l2_3d_activations", "workload", (7, 47)),
        ("l2_57_69", "workload", (57, 69)),
        ("l2_61_77", "workload", (61, 77)),
        ("l2_67_73", "workload", (67, 73)),
        ("l2_activation_conv", "workload", (4, 35, 46)),
        ("l2_activation_gemm", "workload", (29, 81, 95)),
        ("l2_conv_norm", "workload", (17, 52)),
        ("l2_gemm_groupnorm", "workload", (37, 88, 94)),
        ("l2_layernorm_transposed", "workload", (3, 34)),
        ("l2_phase_activations", "workload", (2, 5, 16)),
        ("l2_phase_gelu", "workload", (36, 93)),
        ("l2_tconv", "stages", (2, 20, 26, 44, 74, 78, 100)),
    ]
    for mod, sub, pids in multi:
        for p in pids:
            l2_specs.append((mod, f"p{p}", lambda _m=mod, _s=sub, _p=p: importlib.import_module(f"bench.kernelbench.l2.{_m}.{_s}").spec(_p)))

    # Additional regime variants (strict / tf32 / wgmma / fused) where supported by spec()
    regime_specs: list[tuple[str, str, tuple[str, ...], Callable[[], Any]]] = [
        # H100/GH200 WGMMA variants
        ("l2_25_87", "p25_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_25_87.workload").spec(25, wgmma=132, pair=True, fold=True)),
        ("l2_54", "full_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_54.workload").spec(wgmma=132)),
        ("l2_activation_conv", "p4_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.workload").spec(4, wgmma=132)),
        ("l2_activation_conv", "p35_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.workload").spec(35, wgmma=132)),
        ("l2_activation_conv", "p46_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.workload").spec(46, wgmma=132)),
        ("l2_conv_norm", "p17_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_norm.workload").spec(17, wgmma=132)),
        ("l2_conv_norm", "p52_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_norm.workload").spec(52, wgmma=132)),
        # TF32 variants where default is strict FP32
        ("l2_25_87", "p25_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_25_87.workload").spec(25, tf32=True)),
        ("l2_25_87", "p87_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_25_87.workload").spec(87, tf32=True)),
        ("l2_25_87", "p87_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_25_87.workload").spec(87, tf32=True, grid=264, rational=True, split_slots=256)),
        ("l2_67_73", "p67_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_67_73.workload").spec(67, tf32=True)),
        ("l2_67_73", "p67_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_67_73.workload").spec(67, tf32=True, grid=264, guard_free_direct=True, tanh_gelu=True)),
        ("l2_67_73", "p73_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_67_73.workload").spec(73, tf32=True)),
        ("l2_92", "full_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_92.workload").spec(tf32=True)),
        ("l2_dropout66", "full_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_dropout66.workload").spec(tf32=True)),
        ("l2_dropout66", "full_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_dropout66.workload").spec(sms=132, fp32_tile=(64, 128, 8, 32, 64, 4, 3))),
        # Strict FP32 variants where default is TF32
        ("l2_27", "full_strict", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_27.workload").spec(strict=True)),
        # Additional L2 WGMMA / Fused / Direct-TF32 / Aligned variants
        ("l2_10", "full_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_10.wgmma").spec()),
        ("l2_11_19", "p11_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_11_19.wgmma").spec(problem=11, grid=264)),
        ("l2_11_19", "p19_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_11_19.wgmma").spec(problem=19, grid=132)),
        ("l2_32", "full_fold", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_32.fold").spec()),
        ("l2_32", "full_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_32.wgmma").spec()),
        ("l2_57_69", "p57_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_57_69.workload").spec(57, direct_tf32=True)),
        ("l2_57_69", "p69_tf32", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_57_69.workload").spec(69, direct_tf32=True)),
        ("l2_91", "full_direct_phase", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_91.direct_phase").spec()),
        ("l2_91", "full_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_91.wgmma").spec(grid=264, fused_softmax=True)),
        ("l2_activation_conv", "p4_fused", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.fused").spec(4)),
        ("l2_activation_conv", "p4_fused_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.fused_wgmma").spec(4)),
        ("l2_conv_epilogue", "p1_fused", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_epilogue.fused").spec(1)),
        ("l2_conv_epilogue", "p31_fused", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_epilogue.fused").spec(31)),
        ("l2_conv_epilogue", "p1_fused_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_epilogue.fused_wgmma").spec(1)),
        ("l2_conv_epilogue", "p31_fused_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_epilogue.fused_wgmma").spec(31)),
        ("l2_conv_norm", "p52_fused", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_norm.fused").spec(52)),
        ("l2_conv_norm", "p52_fused_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_conv_norm.fused").spec(52, wgmma=132, words="hardware", running_in_place=True, combine_unroll=16)),
        ("l2_phase_activations", "p2_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.wgmma").spec(2, grid=264)),
        ("l2_phase_activations", "p5_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.wgmma").spec(5, grid=264)),
        ("l2_phase_activations", "p16_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.wgmma").spec(16, grid=264)),
        ("l2_phase_gelu", "p36_aligned", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.aligned").spec(36, shared_inputs=True)),
        ("l2_phase_gelu", "p93_aligned", ("a100", "h100"), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.aligned").spec(93, direct=True, packed=True, tail="tiled", trimmed=True, phase_align=2, conditional_load=True, tail_unroll=4, grid=216)),
        ("l2_phase_gelu", "p36_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.wgmma").spec(36, grid=264, phase_fold=True, hardware_erf=True)),
        ("l2_phase_gelu", "p93_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.wgmma").spec(93, grid=264)),
        # L2 activation_gemm & gemm_groupnorm TF32 MMA variants
        ("l2_activation_gemm", "p29_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(29, tf32_grid=216)),
        ("l2_activation_gemm", "p81_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(81, tf32_grid=216)),
        ("l2_activation_gemm", "p95_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(95, tf32_grid=216)),
        ("l2_activation_gemm", "p29_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(29, tf32_grid=264)),
        ("l2_activation_gemm", "p81_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(81, tf32_grid=264)),
        ("l2_activation_gemm", "p95_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(95, tf32_grid=264)),
        ("l2_gemm_groupnorm", "p37_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(37, tf32_grid=216)),
        ("l2_gemm_groupnorm", "p88_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(88, tf32_grid=216)),
        ("l2_gemm_groupnorm", "p94_tf32", ("a100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(94, tf32_grid=216)),
        ("l2_gemm_groupnorm", "p37_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(37, tf32_grid=264)),
        ("l2_gemm_groupnorm", "p88_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(88, tf32_grid=264)),
        ("l2_gemm_groupnorm", "p94_tf32", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(94, tf32_grid=264)),
        # L2 activation_gemm & gemm_groupnorm Hopper direct-RNE WGMMA variants (column-first K4 + warp epilogue)
        ("l2_activation_gemm", "p29_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(29, tf32_grid=128, direct=True)),
        ("l2_activation_gemm", "p81_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(81, tf32_grid=128, direct=True)),
        ("l2_activation_gemm", "p95_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(95, tf32_grid=128, direct=True)),
        ("l2_gemm_groupnorm", "p37_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(37, tf32_grid=128, direct=True, warp_epilogue=8, warp_lanes=32, warp_hardware_swish=True)),
        ("l2_gemm_groupnorm", "p88_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(88, tf32_grid=128, direct=True, warp_epilogue=8, warp_lanes=32, warp_fuse_post=True)),
        ("l2_gemm_groupnorm", "p94_wgmma", ("h100",), lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(94, tf32_grid=128, direct=True, warp_epilogue=8, warp_lanes=32)),
    ]

    def _attach_tf32_premises(exp: ExportedProgram, args: tuple[int, ...] = (0, 1)) -> ExportedProgram:
        contract = copy.deepcopy(exp.contract)
        values = list(contract.get("values", []))
        existing = {(int(v["argument"]), v["kind"]) for v in values}
        for arg in args:
            if (arg, "finite-magnitude") not in existing:
                values.append({"argument": arg, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 55})
            if (arg, "no-subnormal") not in existing:
                values.append({"argument": arg, "kind": "no-subnormal", "format": "f32"})
        contract["values"] = values
        policies = tuple(dict.fromkeys([*exp.allowed_policies, "a100-tf32-mma/v1"]))
        return replace(exp, contract=contract, allowed_policies=policies)

    def _attach_blocktap(exp: ExportedProgram, *, stage_id: str = "conv", grid: int = 216) -> ExportedProgram:
        exp = _attach_tf32_premises(exp, (0, 1))
        new_hints = []
        for h in exp.stage_hints:
            if h.stage_id == stage_id:
                notes = dict(h.notes)
                notes["pack_phase_blocktap"] = grid
                new_hints.append(replace(h, notes=notes))
            else:
                new_hints.append(h)
        return replace(exp, stage_hints=tuple(new_hints))

    def _l2_47_h100_wgmma_spec() -> Any:
        from bench.kernelbench.l2.common import wgmma_volume as WV
        from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
        from bench.kernelbench.l2.l2_3d_activations import volume47 as V47, workload as W3D
        g = W3D.geometry(47)
        stages = [
            WV.transpose_stage(g.batches, g.ic, g.spatial),
            WV.direct_weight_stage(g),
            WV.conv_stage(g, "volume", 132, ["ndhwc", "krsc", "y", ("scalar", "rows")],
                          [{"stage": 0}, {"stage": 1}, None, None]),
            V47.finish(g, 192, 4),
        ]
        alloc = [Allocation(name, n) for name, n in [
            ("x", g.inputs), ("w", g.weights), ("conv_bias", g.oc),
            ("y", g.outputs), ("out", g.outputs), ("ndhwc", g.inputs), ("krsc", g.weights),
        ]]
        s = PipelineSpec(alloc, [("rows", 0), ("count", 0), ("pixels", 0)], stages)
        s.geometry, s.problem, s.rows_capacity = g, 47, g.rows
        s.full = V47.active(s, dict(rows=g.rows, count=g.outputs))
        s.consistent = lambda v: v["count"] <= v["rows"] * g.out_plane and v == V47.active(s, v)
        return s

    # Target-specific ConvTranspose2d/3d overrides (Issue #1744):
    # (folder, cfg, target_key) -> (spec_fn, post_export_fn | None)
    target_l2_overrides: dict[tuple[str, str, str], tuple[Callable[[], Any], Callable[[ExportedProgram], ExportedProgram] | None]] = {
        # L2 #44: proved algebraic global-mean identity (Mean44Policy.v)
        ("l2_tconv", "p44", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.mean44").spec(), None),
        ("l2_tconv", "p44", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.mean44").spec(), None),
        # L2 #100: 8-phase row-run (RowRunPolicy.v; A100 grid=216, H100 archived conv-grid264)
        ("l2_tconv", "p100", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.rowrun100").spec(), None),
        ("l2_tconv", "p100", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.rowrun100").spec(grid=264), None),
        # L2 #20, #26: A100 pack_phase_weights + tf32_phase_blocktap; H100 8-phase volumetric WGMMA
        ("l2_tconv", "p20", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.stages").spec(20), lambda e: _attach_blocktap(e, grid=216)),
        ("l2_tconv", "p20", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.wgmma3d").spec(20, grid=132), _attach_tf32_premises),
        ("l2_tconv", "p26", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.stages").spec(26), lambda e: _attach_blocktap(e, grid=216)),
        ("l2_tconv", "p26", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.wgmma3d").spec(26, grid=132), _attach_tf32_premises),
        # L2 #2 (tconv + phase_activations): A100 & H100 fused interleave row-run
        ("l2_tconv", "p2", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(2), None),
        ("l2_tconv", "p2", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(2, grid=264), None),
        ("l2_tconv", "p78", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.stages").spec(78, phase_staged=True, conv_grid=1295), None),
        ("l2_tconv", "p78", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_tconv.stages").spec(78, phase_staged=True, conv_grid=1295), None),
        # L2 #2, #5, #16 (phase_activations): A100 & H100 fused interleave row-run
        ("l2_phase_activations", "p2", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(2), None),
        ("l2_phase_activations", "p2", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(2, grid=264), None),
        ("l2_phase_activations", "p5", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(5, words="hardware", exact=True), None),
        ("l2_phase_activations", "p5", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(5, words="hardware", exact=True, grid=264), None),
        ("l2_phase_activations", "p16", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(16, words="hardware"), None),
        ("l2_phase_activations", "p16", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_activations.interleave").spec(16, words="hardware", grid=264), None),
        # L2 #3, #34 (layernorm_transposed): #3 blocktap (A100 grid=216, H100 grid=264); #34 H100 8-phase volumetric WGMMA G=8 fused tail
        ("l2_layernorm_transposed", "p3", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_layernorm_transposed.workload").spec(3, fuse_bias=True, fuse_pool=True), lambda e: _attach_blocktap(e, grid=216)),
        ("l2_layernorm_transposed", "p3", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_layernorm_transposed.workload").spec(3, fuse_bias=True, fuse_pool=True), lambda e: _attach_blocktap(e, grid=264)),
        ("l2_layernorm_transposed", "p34", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_layernorm_transposed.workload").spec(34, fuse_bias=True), lambda e: _attach_blocktap(e, grid=216)),
        ("l2_layernorm_transposed", "p34", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_layernorm_transposed.wgmma3d").spec(34, grid=132, fused_tail=8, warps=4), _attach_tf32_premises),
        # L2 #49: blocktap (A100 grid=216, H100 grid=264; unfused statistics+finish beats 16-CTA fused softmax_finish)
        ("l2_49", "full", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_49.workload").spec(), lambda e: _attach_blocktap(e, grid=216)),
        ("l2_49", "full", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_49.workload").spec(), lambda e: _attach_blocktap(e, grid=264)),
        # L2 #38: A100 phase_staged + constant_shift + vectorized finish; H100 8-phase volumetric WGMMA (ec5 tuned)
        ("l2_38", "full", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_38.workload").spec(phase_staged=True, constant_shift=True, sum_unroll=4, finish_vectorize=True, grid=323), None),
        ("l2_38", "full", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_38.wgmma3d").spec(grid=132, phase_order=32, phase_unroll=8, finish_block=256), _attach_tf32_premises),
        # L2 #61, #77: A100 direct volume for #61; H100 direct volumetric WGMMA for #61 and #77
        ("l2_61_77", "p61", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_61_77.workload").spec(61, mapping="volume", grid=216), None),
        ("l2_61_77", "p61", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_61_77.workload").spec(61, mapping="wgmma3d", grid=132), _attach_tf32_premises),
        ("l2_61_77", "p77", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_61_77.workload").spec(77, mapping="wgmma3d", grid=132), _attach_tf32_premises),
        # L2 #36, #93: H100 4-phase 2D WGMMA (phase_fold + hardware_erf for #36, pingpong grid=264)
        ("l2_phase_gelu", "p36", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.wgmma").spec(36, grid=264, phase_fold=True, hardware_erf=True), _attach_tf32_premises),
        ("l2_phase_gelu", "p93", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_phase_gelu.wgmma").spec(93, grid=264), _attach_tf32_premises),
        # L2 #4: A100 archived grid=431 + vectorized activation (vector=4)
        ("l2_activation_conv", "p4", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_conv.workload").spec(4, grid=431, vector=4), None),
        # L2 #21: fused sigmoid + GroupNorm (A100 default, H100 archive moment_unroll=4 out_block=128)
        ("l2_21", "full", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_21.workload").spec(fused=True), None),
        ("l2_21", "full", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_21.workload").spec(fused=True, moment_unroll=4, out_block=128), None),
        # L2 #47: A100 direct packed 3D volume (grid=324); H100 volumetric 3D WGMMA (grid=132) + hardware Mish/Tanh tail
        ("l2_3d_activations", "p47", "a100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_3d_activations.volume47").spec(47, grid=324, block=192, vector=4), None),
        ("l2_3d_activations", "p47", "h100"): (_l2_47_h100_wgmma_spec, _attach_tf32_premises),
        # L2 #66: H100 strict FP32 GEMM (sms=132, GH200 tile 64x128x8 + ffma-serpentine)
        ("l2_dropout66", "full", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_dropout66.workload").spec(sms=132, fp32_tile=(64, 128, 8, 32, 64, 4, 3)), lambda e: _with_stagger_k8(e, "gemm", strings=["ffma-serpentine"])),
        # L2 #29, #81, #95 & #37, #88, #94: H100 strict FP32 GEMM with stagger-k8
        ("l2_activation_gemm", "p29", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(29, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
        ("l2_activation_gemm", "p81", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(81, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
        ("l2_activation_gemm", "p95", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_activation_gemm.workload").spec(95, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
        ("l2_gemm_groupnorm", "p37", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(37, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
        ("l2_gemm_groupnorm", "p88", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(88, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
        ("l2_gemm_groupnorm", "p94", "h100"): (lambda: importlib.import_module("bench.kernelbench.l2.l2_gemm_groupnorm.workload").spec(94, split_grid=0, tile=(128, 128, 8, 64, 64, 4, 2)), _with_stagger_k8),
    }

    for folder, cfg, spec_fn in l2_specs:
        pdir = l2_root / folder
        default_exp: ExportedProgram | None = None
        for tkey in ("a100", "h100"):
            override = target_l2_overrides.get((folder, cfg, tkey))
            try:
                if override is not None:
                    ov_spec_fn, post_fn = override
                    with (_hopper_pingpong() if tkey == "h100" else contextlib.nullcontext()):
                        sp = ov_spec_fn()
                    exp = export_l2_pipeline(sp, name=f"{folder}_{cfg}", preserve_premised_buffers=True, premise_tf32=True)
                    if post_fn is not None:
                        exp = post_fn(exp)
                    if tkey == "h100":
                        exp = _guard_free_wgmma_conv(exp, pingpong=True)
                    jobs.append(("program", pdir, tkey, cfg, exp, None))
                else:
                    if default_exp is None:
                        sp = spec_fn()
                        # Keep preserve_premised_buffers=True so v2 finite-magnitude / no-subnormal
                        # premises stay attached and TF32/WGMMA convs emit real mma.sync/wgmma ops!
                        default_exp = export_l2_pipeline(sp, name=f"{folder}_{cfg}", preserve_premised_buffers=True, premise_tf32=True)
                    jobs.append(("program", pdir, tkey, cfg, default_exp, None))
            except Exception as e:
                errors.append((f"bench/kernelbench/l2/{folder}/{cfg}/{tkey}", f"{type(e).__name__}: {e}"))

    for folder, cfg, tkeys, spec_fn in regime_specs:
        pdir = l2_root / folder
        try:
            use_pp = tkeys == ("h100",)
            with (_hopper_pingpong() if use_pp else contextlib.nullcontext()):
                sp = spec_fn()
            exp = export_l2_pipeline(sp, name=f"{folder}_{cfg}", preserve_premised_buffers=True, premise_tf32=True)
            if cfg.endswith("_wgmma") or (folder == "l2_32" and cfg == "full_fold"):
                if folder in ("l2_activation_gemm", "l2_gemm_groupnorm"):
                    exp = _direct_gemm(exp, {"gemm"}, "direct_rne", extra=_L2_GEMM_CF4_EXTRA)
                elif folder == "l2_dropout66":
                    exp = replace(exp, contract=premises.premised(exp.contract))
                    exp = _direct_gemm(exp, {"gemm"}, "direct_rne")
                guard_free = _guard_free_wgmma_conv(exp, pingpong=True)
                if guard_free != exp:
                    exp = _attach_tf32_premises(guard_free)
            for tkey in tkeys:
                jobs.append(("program", pdir, tkey, cfg, exp, None))
        except Exception as e:
            errors.append((f"bench/kernelbench/l2/{folder}/{cfg}", f"{type(e).__name__}: {e}"))

    # 4. Special full-size L2 folders: l2_32, l2_conv_epilogue, l2_norm_chain
    try:
        from bench.kernelbench.l1.conv.conv_standard import nhwc as l2_32_nhwc, workload as l2_32_std
        from bench.kernelbench.l2.common.pipeline import Allocation as L2Alloc, PipelineSpec as L2PSpec, Stage as L2Stage
        from bench.kernelbench.l2.l2_32 import workload as w32
        g = w32.geometry()
        gf32 = l2_32_nhwc.flattened(g)
        tt32 = l2_32_nhwc.TRANSPOSE_TILE
        tgrid32 = min(65535, -(-l2_32_nhwc.transpose_rows(g) // tt32))
        wgrid32 = max(1, -(-g.weights // l2_32_nhwc.BLOCK))
        sp32 = L2PSpec(
            [L2Alloc("x", g.inputs), L2Alloc("w", g.weights), L2Alloc("b0", g.oc),
             L2Alloc("nhwc", g.inputs), L2Alloc("krsc", g.weights), L2Alloc("conv", g.outputs),
             L2Alloc("out", g.batches * g.out_plane)],
            [("rows", g.rows), ("pixels", g.batches * g.plane), ("images", g.batches)],
            [
                L2Stage("transpose", l2_32_nhwc.transpose_source(g), l2_32_nhwc.transpose_contract(g),
                        ["x", "nhwc", ("scalar", "pixels")], [(l2_32_nhwc.TRANSPOSE_PASS, [], [tt32, tgrid32], [])]),
                L2Stage("weight", l2_32_nhwc.weight_source(g), l2_32_nhwc.copy_contract(g.weights),
                        ["w", "krsc"], [("loop.parallelize", [l2_32_nhwc.weight_site(False)], [wgrid32, l2_32_nhwc.BLOCK], [])]),
                L2Stage("conv", l2_32_std.source(gf32), l2_32_std.premised_contract(gf32, power=56),
                        ["nhwc", "krsc", "conv", ("scalar", "rows")], [(l2_32_std.PASS, [], [216], [])],
                        policy=l2_32_std.POLICY, producers=[{"stage": 0}, {"stage": 1}, None, None]),
                L2Stage("min", w32.min_source(g), w32.min_contract(g),
                        ["conv", "b0", "out", ("scalar", "images")],
                        [("loop.map_output_folds_tiled", [w32.MIN_PREFIX], [g.batches, w32.MIN_BLOCK, w32.min_tiles(g)], ["static_launch"])]),
            ],
        )
        sp32.full = {"rows": g.rows, "pixels": g.batches * g.plane, "images": g.batches}
        exp32_full = export_l2_pipeline(sp32, name="l2_32_full", preserve_premised_buffers=True, premise_tf32=True)
        jobs.append(("program", l2_root / "l2_32", "a100", "full", exp32_full, None))
        exp = export_l1_kernel(w32.min_source(g), w32.min_contract(g), name="l2_32_full_min")
        for tkey in ("a100", "h100"):
            jobs.append(("program", l2_root / "l2_32", tkey, "full_min_stage", exp, None))
    except Exception as e:
        errors.append(("bench/kernelbench/l2/l2_32", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l2.l2_conv_epilogue import workload as wce
        g = wce.geometry()
        for pid, info in sorted(wce.VARIANTS.items()):
            exp = export_l1_kernel(wce.epilogue_source(g, info["ops"]), wce.epilogue_contract(g), name=f"l2_conv_epilogue_p{pid}_full")
            for tkey in ("a100", "h100"):
                jobs.append(("program", l2_root / "l2_conv_epilogue", tkey, f"p{pid}", exp, None))
    except Exception as e:
        errors.append(("bench/kernelbench/l2/l2_conv_epilogue", f"{type(e).__name__}: {e}"))

    try:
        from bench.kernelbench.l2.l2_norm_chain import workload as wnc
        sp = wnc.spec79()
        exp = export_l2_pipeline(sp, name="l2_norm_chain_p79_full", premise_tf32=True)
        for tkey in ("a100", "h100"):
            jobs.append(("program", l2_root / "l2_norm_chain", tkey, "p79", exp, None))
    except Exception as e:
        errors.append(("bench/kernelbench/l2/l2_norm_chain", f"{type(e).__name__}: {e}"))

    return jobs, errors


# ---------------------------------------------------------------------------
# Suite 5: bench/kernelbench/l3/
# ---------------------------------------------------------------------------

def build_l3_jobs(max_models: int = 50, *, filter_pattern: str | None = None) -> tuple[list[tuple[Any, ...]], list[tuple[str, str]]]:
    """Export the canonical schedules for each target and precision regime."""
    jobs: list[tuple[Any, ...]] = []
    errors: list[tuple[str, str]] = []
    l3_root = ROOT / "bench/kernelbench/l3"
    constructions = Path(os.environ.get("KCERT_L3_CONSTRUCTIONS", ROOT / "outputs/l3-source-constructions")) / "models"
    graphs = Path(os.environ.get("KCERT_L3_GRAPHS", ROOT / "outputs/l3-cpu-start/graphs"))
    pat = re.compile(filter_pattern) if filter_pattern else None
    if not constructions.is_dir() or not graphs.is_dir():
        return jobs, [("bench/kernelbench/l3", "Missing outputs/l3-source-constructions or outputs/l3-cpu-start/graphs")]

    # Operands measured in PyTorch TF32 over two seeds break the premise only here: #30 has subnormal
    # softmax outputs, #48 and #49 have values above 2^54.
    unpremised = {30, 48, 49}
    a100_tf32_schedules = {
        5: {"nhwc_graph": True},
        7: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        9: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        10: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        11: {"nhwc_graph": True, "hopper_gemv_classifier": True, "use_tf32_mma_bmm": True},
        12: {"a100_vgg_schedule": "periodic", "fresh_workspaces": False, "hopper_gemv_classifier": True, "use_tf32_mma_bmm": True},
        13: {"premised_intermediates": False},  # the guarded kernel measures 4% faster
        15: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        16: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        18: {"nhwc_graph": True, "a100_nhwc_force": True, "auto_vec4": True},
        20: {"nhwc_graph": True, "hopper_depthwise_nhwc": True, "hopper_gemv_classifier": True},
        22: {"nhwc_graph": True, "hopper_depthwise_nhwc": True, "hopper_gemv_classifier": True},
        23: {"nhwc_graph": True, "hopper_depthwise_nhwc": True, "hopper_gemv_classifier": True},
        27: {"nhwc_graph": True, "hopper_gemv_classifier": True},
        28: {"auto_inline": True, "auto_vec4": True, "hopper_gemv_classifier": True},
        29: {"auto_inline": True, "auto_vec4": True, "hopper_gemv_classifier": True, "use_tf32_mma_bmm": True},
        30: {"premised_intermediates": True, "unpremised_ops": ("softmax",), "auto_inline": True, "auto_inline_min_elements": 500000, "hopper_gemv_classifier": True},
        32: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True, "hopper_gemv_classifier": True},
        43: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        44: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        45: {"nhwc_graph": True, "use_tf32_mma_bmm": True},
        46: {"auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        47: {"auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        48: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        49: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        50: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
    }
    h100_wgmma_schedules = {
        1: {"use_archived_standing": False, "hopper_direct_tn": True},
        2: {"hopper_direct_tn": True},
        3: {"use_archived_standing": False, "hopper_direct_tn": True},
        5: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_direct_tn": True},
        6: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True},
        7: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "nhwc_stem_max_rows": 200000, "hopper_gemv_classifier": True},
        8: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True},
        9: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True},
        10: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        11: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        12: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        13: {"hopper_bn_schedule": "shifted_relu_vec4_conv1728"},
        14: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True},
        15: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        16: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        18: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "nhwc_stem_max_rows": 5000000, "auto_vec4": True},
        21: {"stream_1x1": True},
        27: {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
        28: {"auto_vec4": True, "hopper_gemv_classifier": True, "hopper_direct_tn": True},
        29: {"auto_inline": True, "auto_vec4": True, "hopper_gemv_classifier": True, "hopper_direct_tn": True, "use_tf32_mma_bmm": True},
        30: {"premised_intermediates": True, "unpremised_ops": ("softmax",), "hopper_gemv_classifier": True, "hopper_direct_tn": True, "use_tf32_mma_bmm": True},
        31: {"hopper_direct_tn": True},
        32: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True, "hopper_gemv_classifier": True},
        33: {"hopper_direct_tn": True},
        43: {"use_archived_standing": False, "hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        44: {"hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        46: {"auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        47: {"auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        48: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        49: {"use_tf32_mma_bmm": True, "auto_inline": True, "auto_vec4": True},
        50: {"hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True},
    }
    for mid in range(1, max_models + 1):
        src_gz = constructions / f"{mid:02d}-sources.json.gz"
        grp_gz = graphs / f"{mid:02d}-graph.json.gz"
        if not src_gz.is_file() or not grp_gz.is_file():
            continue
        is_rnn = 35 <= mid <= 42
        gathered = {"gathered_softmax": True} if mid in (43, 44) else {}
        # Export strict FP32 (a100 + h100, each using its archived standing config),
        # TF32 MMA (a100), and WGMMA (h100).
        strict_a100 = {
            "tf32": False, "prefer_wgmma": False, "target_profile": "a100@v0",
            "use_archived_standing": True, "apply_a100_mlp_tuning": mid == 1, **gathered,
        }
        strict_h100 = {
            "tf32": False, "prefer_wgmma": False, "target_profile": "h100@v0",
            "use_archived_standing": True, **gathered,
        }
        regime_cfgs: list[tuple[str, tuple[str, ...], dict[str, Any]]] = [
            ("", ("a100",), strict_a100),
            ("", ("h100",), strict_h100),
            ("_tf32", ("a100",), {
                "tf32": True, "prefer_wgmma": False, "target_profile": "a100@v0",
                "use_archived_standing": True,
                "premised_intermediates": mid not in unpremised,
                "apply_a100_mlp_tuning": mid == 1, **a100_tf32_schedules.get(mid, {}), **gathered,
            }),
            ("_wgmma", ("h100",), {
                "tf32": True, "prefer_wgmma": True, "target_profile": "h100@v0",
                "use_archived_standing": True, "premised_intermediates": mid not in unpremised,
                **h100_wgmma_schedules.get(mid, {}), **gathered,
            }),
        ]
        for suffix, tkeys, kw in regime_cfgs:
            if pat is not None and not any(
                pat.search(f"{l3_root}/{tkey}/model_{mid:02d}{suffix}") or pat.search(f"{l3_root}/{tkey}/model_{mid:02d}{suffix}_seg0")
                for tkey in tkeys
            ):
                continue
            try:
                res = export_l3_model(
                    mid,
                    allow_partition=True,
                    apply_persistent_rnn=is_rnn,
                    **kw,
                )
                if isinstance(res, ExportedProgram):
                    for tkey in tkeys:
                        jobs.append(("program", l3_root, tkey, f"model_{mid:02d}{suffix}", res, None, False))
                elif isinstance(res, list):
                    seg_idx = 0
                    for seg in res:
                        if isinstance(seg, ExportedProgram):
                            for tkey in tkeys:
                                jobs.append(("program", l3_root, tkey, f"model_{mid:02d}{suffix}_seg{seg_idx}", seg, None, False))
                            seg_idx += 1
            except Exception as e:
                errors.append((f"bench/kernelbench/l3/model_{mid:02d}{suffix}", f"{type(e).__name__}: {e}"))

    return jobs, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("micro", "quant", "l1", "l2", "l3", "all"), required=True)
    parser.add_argument("--workers", type=int, default=24)
    parser.add_argument("--clean", action="store_true", help="Remove existing kcert/ dirs in selected suites before materializing")
    parser.add_argument("--filter", default=None, help="Only run jobs whose path/target/config matches this regex")
    parser.add_argument("--write-recipe", action="store_true", help="Also write generated recipe.json alongside pipeline.py")
    parser.add_argument("--write-optimized", action="store_true", help="Also write generated optimized.mlir alongside pipeline.py")
    args = parser.parse_args(argv)

    jobs: list[tuple[Any, ...]] = []
    build_errors: list[tuple[str, str]] = []

    if args.suite in ("micro", "all"):
        if args.clean:
            _clean_suite_kcert(ROOT / "bench/micro")
        j, e = build_micro_jobs()
        jobs.extend(j)
        build_errors.extend(e)
    if args.suite in ("quant", "all"):
        if args.clean:
            _clean_suite_kcert(ROOT / "bench/quant")
        j, e = build_quant_jobs()
        jobs.extend(j)
        build_errors.extend(e)
    if args.suite in ("l1", "all"):
        if args.clean:
            _clean_suite_kcert(ROOT / "bench/kernelbench/l1")
        j, e = build_l1_jobs()
        jobs.extend(j)
        build_errors.extend(e)
    if args.suite in ("l2", "all"):
        if args.clean:
            _clean_suite_kcert(ROOT / "bench/kernelbench/l2")
        j, e = build_l2_jobs()
        jobs.extend(j)
        build_errors.extend(e)
    if args.suite in ("l3", "all"):
        if args.clean:
            _clean_suite_kcert(ROOT / "bench/kernelbench/l3")
        j, e = build_l3_jobs(filter_pattern=args.filter)
        jobs.extend(j)
        build_errors.extend(e)

    jobs = [(*j[:6], bool(args.write_optimized), bool(args.write_recipe)) for j in jobs]
    if args.filter:
        pat = re.compile(args.filter)
        jobs = [j for j in jobs if pat.search(f"{j[1]}/{j[2]}/{j[3]}")]
    print(f"Dispatching {len(jobs)} jobs with {args.workers} workers ({len(build_errors)} export errors)...")
    res, run_errors = _execute_jobs(jobs, workers=args.workers)
    all_err = build_errors + run_errors

    total_stages = sum(r["stages"] for r in res)
    total_lowered = sum(r["lowered"] for r in res)
    print(f"Materialized {len(res)} target/config entries ({total_lowered}/{total_stages} stages lowered), {len(all_err)} errors.")
    for item in res[:25]:
        print(f"  OK  {item['dir']} [{item['target']}] stages={item['stages']} lowered={item['lowered']} steps={item['steps']} replay={item['replay']}")
    if len(res) > 25:
        print(f"  ... ({len(res) - 25} more OK entries)")
    for path, err in all_err:
        print(f"  ERR {path}: {err}")
    return 1 if all_err else 0


if __name__ == "__main__":
    raise SystemExit(main())

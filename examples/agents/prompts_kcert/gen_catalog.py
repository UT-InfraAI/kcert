"""Generate prompts_kcert/catalog.md from ``kcert.Session.registry()``.

Run:  KCERT_SOURCE_CORE=<source_core> python -m examples.agents.prompts_kcert.gen_catalog
The checked-in catalog.md is the output; ``--check`` exits non-zero if it is stale.

Everything that exists in the registry (pass names/versions, graph rewrites, fusion/expand families,
subgraph lowerings, target launch/resource limits) and in ``kcert.subgraphs.SUBGRAPH_REGISTRY``
(variants, arity, default policy, allowed params) is read programmatically. Keyword-parameter
spellings are not exposed by the registry (they live in ``kcert.session._map_pass_params`` and
docs/pipeline-session.md), so ``PARAM_HINTS`` below records them; the generator asserts every hinted
pass exists in the live registry, and any pass without a hint accepts raw ``integers=[...]`` /
``strings=[...]``.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

OUT = Path(__file__).with_name("catalog.md")
DEFAULT_PIPELINE = REPO_ROOT / "bench/kernelbench/l1/activation/gelu/kcert/a100/full"

# Source: kcert/session.py::_map_pass_params + docs/ORDERED_TILE_GEMM.md + docs/TF32_MMA_CONTRACTION.md
PARAM_HINTS = {
    "loop.parallelize": "at=<loop label>; grid=int (up to 2147483647), block=int (64..1024) — unmodified flat serial loop only; NO prior loop.unroll_hint",
    "loop.vectorize": "at=[initial_serial_site+7] (AFTER loop.parallelize only; width=4 or 8; refuses math.sqrt, math.fma, casts, nested scf.for)",
    "loop.unroll_hint": "at=<inner serial loop before loop.map_output_folds* ONLY>; count=2..64 (NEVER before loop.parallelize or contraction.*)",
    "loop.tile_serial": "at=<serial loop>; integers=[width, stride] (exact 2 ints, width 2..64)",
    "loop.map_rectangular": "at=<outer loop>; integers=[grid_x, block_x] (2 independent serial loops with readonly row setup, NO inner iter_args fold)",
    "loop.output-group": "at=<row loop>; integers=[grid_x, block_x] (independent serial rows with affine grouped stores row*width+lane)",
    "loop.register_product": "at=<mapped outer loop>; integers=[member_rows, member_cols, max_rows, max_cols] (product <= 64; after 2D mapped output loop)",
    "loop.map_output_folds": "at=<outermost output loop label>; groups=int, block=int (exact 2 ints; row-major stores ONLY — refuses strided/multi-slot stores, use loop.map_output_folds_tiled instead)",
    "loop.map_output_folds_tiled": "at=<outermost output loop label>; integers=[groups, block, column_tiles], optional strings=['static_launch'|'static_grid'|'static_block'] (accepts BOTH row-major and strided/multi-slot stores (S*P)*row+k*P+col; use integers=[...] when strings is set)",
    "loop.map_output_folds_lanes": "at=<outermost output loop label>; integers=[row_groups, column_tiles, row_lanes, column_lanes] (e.g. [32,32,1,256]; row-major stores only)",
    "loop.reduce_i32_subgroup": "(i32-only)",
    "loop.warp_fold_tree": "at=[]; integers=[32, warps] (lanes=32 first, warps 1..32)",
    "loop.warp_row_softmax": "at=[]; integers=[lanes, warps] (1..32), strings=['tree'|'single']",
    "loop.warp_row_layernorm": "at=[]; integers=[lanes, warps] (1..32)",
    "contraction.ordered_fp32_tiles": "(GEMM) at=[]; policy='exact'; integers=[BM, BN, BK, WM, WN, LM, blocks] e.g. [128,128,16,32,64,4,2], [64,64,16,32,32,4,1], or small [16,64,8,16,64,2,1]",
    "contraction.ordered_fp32_tiles_balanced": "(GEMM balanced last wave, 13 ints) at=[]; policy='exact'; integers=[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2] e.g. [64,128,8,32,64,4,3,31,64,64,32,32,4]",
    "contraction.ordered_fp32_tiles_epilogue": "(GEMM+epilogue) at=[]; policy='exact'; integers=[BM, BN, BK, WM, WN, LM, blocks] e.g. [64,64,16,32,32,4,1]",
    "contraction.ordered_fp32_conv": "(conv) at=[]; policy='exact'; 7-int [BM,BN,BK,WM,WN,LM,blocks] (direct 2D/3D) | 5-int [MB,C,TR,NT,grid] e.g. [8,32,8,256,216] (phase gather) | 3-int [TR,GROUPS,GRID] (Winograd) | 2-int [TP,grid] e.g. [128,16384] (transpose)",
    "contraction.ordered_fp32_conv_epilogue": "(conv+epilogue) at=[]; policy='exact'; integers=[BM, BN, BK, WM, WN, LM, blocks] e.g. [64,64,40,16,64,2,1]",
    "contraction.ordered_fp32_conv_tail": "(conv+affine tail) at=[]; policy='exact'; integers=[BM, BN, BK, WM, WN, LM, blocks]",
    "contraction.tf32_mma": "(single-TF32 conv1d / unit-stride unpadded 2D/3D / strided transposed phase conv; 1 FMA/k-step) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (1..65535, e.g. [216])",
    "contraction.tf32_mma_gemm": "(single-TF32 GEMM; 1 FMA/k-step) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [108] or [216]); optional strings=['steady-peel'|'tail-128x128'|'wide-128x256'|'staged-cs'|'small-64x64w2']",
    "contraction.tf32_mma_gemm_epilogue": "(single-TF32 GEMM+epilogue) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (optional strings=['steady-peel']), or [grid, width] (width in 16/32/64, GEMM+GroupNorm partials only)",
    "contraction.split_tf32_mma": "(3-FMA split-TF32 precision GEMM with arith.subf hi/lo split, NOT single-TF32) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [216])",
    "contraction.split_tf32_conv": "(3-FMA split-TF32 conv with arith.subf hi/lo split) at=[]; policy='a100-tf32-mma/v1'; integers=[grid, slots] (exact 2 ints; slots=128 or 256)",
    "contraction.tf32_phase_staged": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [216])",
    "contraction.tf32_phase_blocktap": "(3x faster phase conv after expand(conv, via='pack_phase_weights') on '<conv>_packed') at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [216] or [432])",
    "contraction.tf32_phase_epilogue": "(conv+epilogue) at=[]; policy='a100-tf32-mma/v1'; integers=[grid]",
    "contraction.tf32_row_packed": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [216])",
    "contraction.tf32_row_conv_epilogue": "(conv+epilogue) at=[]; policy='a100-tf32-mma/v1'; integers=[grid]",
    "contraction.tf32_row_conv_interleave": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid]",
    "contraction.tf32_window_narrow": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [216])",
    "contraction.tf32_window_prerounded": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [432])",
    "contraction.tf32_window_prerounded_periodic": "(conv) at=[]; policy='a100-tf32-mma/v1'; integers=[grid] (e.g. [432])",
    "contraction.tf32_wgmma": "(H100 only — refused on A100) at=[]; grid=int, k_unroll=int, variant=str",
    "floating.ordered_max": "at=<inner max-reduction loop>; no params (max-pool/max-reduce)",
    "floating.pack_half2": "(FP16-only)",
    "floating.half-dot.fma": "(FP16-only)",
    "index.narrow_readonly": "at=<inner serial loop before loop.map_output_folds* ONLY>; integers=[32], optional strings=['wide_sums'] (refuses if no narrowable index ops or has stores/nested loops; NEVER before loop.parallelize or contraction.*)",
    "integer.pack_int4_decode": "(int4-quantized only)",
    "integer.pack_int4_fp32": "(int4-quantized only)",
    "integer.ternary_dot16": "(ternary-quantized only)",
    "integer.packed_dot4": "(int4-quantized only)",
    "memory.fp16.pack": "(FP16-only)",
    "memory.fp16.vector_load": "(FP16-only)",
}
CONTRACTION_HINT = "ALL contraction.* passes require at=[] on an UNMODIFIED serial stage (NO prior hint passes); pass integers=[...] (or grid=int for 1-int TF32 passes)"
# Active A100 passes dispatched by source_core but omitted from Session.registry()["passes"]:
EXTRA_ACTIVE_PASSES = [
    ("loop.stage_row_scans", "at=<outer row loop, e.g. 'row' or [4]>; integers=[rows_per_wg, chunks_per_tile] (1<=rows<=16, 1<=chunks<=8, rows*chunks<=64, cols%(32*chunks)==0; masked_cumsum REQUIRES chunks in {4,8} e.g. [8,4])"),
    ("loop.persistent_rnn", "at=[]; integers=[units, groups, threads] (0<units,groups<=threads<=1024; e.g. [4,2,256] GRU, [4,5,256] LSTM)"),
]
# Source: docs/pipeline-session.md section 4 + kcert/synthesize/expand.py
EXPAND_PARAMS = {
    "round_tf32_rna": "no params; auto-finds the contraction FMA and inserts TF32 RNA operand rounding (replaces stage with a new stage id!) so `contraction.tf32_mma*` can lower a plain-FP32 stage [requires tf32-rna/v1 — available in tf32, unavailable in strict fp32]",
    "split_k": "slices; optional m,n,k,body,transposed,b_transposed [requires fp32-split-k/v1 — available in tf32, unavailable in strict fp32]",
    "nhwc_layout": "b,ic,oc,h,w,kh,kw; optional sh,sw,ph,pw,dh,dw,keep_nhwc_output,rounded [requires fp32-reassociated-conv/v1 unless ic==1 — available in tf32]",
    "bn_split_stats": "split, moments('two_pass'|'shifted'), chunking('contiguous'|'strided'); optional c,d,eps,fused_update [requires fp32-reassociated-stats/v1 — available in tf32, unavailable in strict fp32]",
    "winograd_f2x2": "mode('gemm'|'direct'), b,ic,oc,h,w,ph,pw [requires fp32-winograd-f2x2/v1 — available in tf32, unavailable in strict fp32]",
    "space_to_depth": "b,ic,oc,h,w,kh,kw,s=2,ph,pw [requires fp32-reassociated-conv/v1 — available in tf32, unavailable in strict fp32]",
    "collapse_conv_transpose_mean": "collapses conv_transpose + mean [requires fp32-collapse-tf32-conv/v1 — available in tf32]",
    "pack_phase_weights": "no params (policy='exact'); splits a TF32 phase conv into `<conv>_pack_weights` (lower with loop.parallelize) and `<conv>_packed` (lower with contraction.tf32_phase_blocktap, 3x faster than tf32_phase_staged)",
}
SUBGRAPH_WARNINGS = {
    "cta.stable_row": " [H100-only — ALWAYS refused on a100@v0]",
    "cta.norm": " [H100-only — ALWAYS refused on a100@v0]",
    "contraction.strided_leaf": " [H100-only — ALWAYS refused on a100@v0]",
    "attention.online_softmax": " [A100+H100; policy='fp32-online-softmax/v1'; 3-stage softmax/log_softmax or 2-stage logsumexp; mode='row', optional kind/rows/width/steps/lanes/rows2/exp_profile]",
    "reduction.cta_row_reduce": " [A100+H100; policy='fp32-reassociated-stats/v1'; 1 fold stage or 2-8 adjacent elementwise/fold stages (e.g. residual+rmsnorm, permute+bias+softmax, jsd); optional warps, vector_width (1|4), rows_per_block]",
    "contraction.tf32_mma_bmm": " [A100; policy='a100-tf32-mma/v1' (+'tf32-rna/v1' for FP32 source); batched TF32 MMA with shared-group B (g>=1); variant='guarded'|'premised', schedule='auto'|'default'|'small-64x64w2', grid=int; do NOT inline_producer into it]",
}


def _session(pipeline_dir: Path):
    from kcert import Session
    contract = json.loads((pipeline_dir / "contract.json").read_text())
    return Session(pipeline_dir / "source.mlir", contract, target="a100@v0", allowed_policies=("exact",))


def render(pipeline_dir: Path = DEFAULT_PIPELINE) -> str:
    from kcert.subgraphs import SUBGRAPH_REGISTRY
    reg = _session(pipeline_dir).registry()
    names = {p["name"] for p in reg["passes"]}
    for k in PARAM_HINTS:
        assert k in names, f"PARAM_HINTS names pass {k!r} missing from the live registry"
    L = ["# KCert pass catalog (generated by gen_catalog.py from Session.registry(); do not edit)", ""]
    L += ["## Graph rewrites (serial -> serial)", "- " + ", ".join(reg["graph_rewrites"]),
          "- fuse via: " + ", ".join(reg["fusion_families"]), "", "## expand(stage, via=...) families"]
    for fam in reg["expand_families"]:
        L.append(f"- `{fam}`: {EXPAND_PARAMS.get(fam, '(see docs)')}")
    L += ["", "## lower(stage(s), family, ...) certified subgraph lowerings"]
    for fam in reg["subgraph_lowerings"]:
        s = SUBGRAPH_REGISTRY.get(fam)
        warn = SUBGRAPH_WARNINGS.get(fam, "")
        if s is None:
            L.append(f"- `{fam}`{warn}")
            continue
        L.append(f"- `{fam}`: variants={list(s.variants)}; stage arity={list(s.stage_arity)}; "
                 f"default policy={s.default_policy}; params={sorted(s.allowed_params)}{warn}")
    L += ["", "## lower(stage, pass, at=..., ...) single-stage passes (name@version)"]
    groups: dict[str, list[str]] = defaultdict(list)
    for p in reg["passes"]:
        groups[p["name"].split(".", 1)[0]].append(p)
    for g in sorted(groups):
        L.append(f"- {g}:" + (f" (default params: {CONTRACTION_HINT})" if g == "contraction" else ""))
        for p in groups[g]:
            hint = PARAM_HINTS.get(p["name"])
            L.append(f"  - `{p['name']}`@{p['version']}" + (f" ({hint})" if hint else ""))
    L += ["", "## Additional active A100 passes (dispatched by source_core, not listed in Session.registry())"]
    for name, hint in EXTRA_ACTIVE_PASSES:
        L.append(f"  - `{name}`@1 ({hint})")
    L += ["", "Passes without a listed spelling take raw `\"integers\": [..]` / `\"strings\": [..]` in `params`.",
          "", "## Targets"]
    for prof in reg["profiles"]:
        if prof["profile"] != "a100@v0":
            continue
        t = prof["targets"][0]
        L.append(f"- {prof['profile']}: launch limits {json.dumps(t['launch_limits'])}; "
                 f"resources {json.dumps(t['resource_limits'])}; tf32 envelope {prof.get('tf32_mma_envelope')}")
    return "\n".join(L) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--pipeline-dir", type=Path, default=DEFAULT_PIPELINE)
    a = ap.parse_args(argv)
    text = render(a.pipeline_dir)
    if a.check:
        return 0 if OUT.exists() and OUT.read_text() == text else 1
    OUT.write_text(text)
    print(f"wrote {OUT} ({len(text)} chars)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

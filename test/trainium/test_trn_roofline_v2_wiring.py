#!/usr/bin/env python3
"""End-to-end Roofline V2 emitter wiring tests for AWS Trainium (trn1@v0 & trn2@v0).

Verifies that all 5 formally proved Roofline V2 passes are wired through:
  Coq TrainiumNkiPrinter.v -> OCaml subgraphs.ml -> kcert Session/build ->
  runtime/backend/neuron_nki.py AST validator -> NeuronCoreSim execution:
1. trn.bmm_softmax  (Pass V2-1: 50/50 dual-engine VE+SE PSUM->SBUF drain)
2. trn.adamw        (Pass V2-2: Scalar Engine offloaded nl.square, nl.sqrt, nl.copy)
3. trn.rope         (Pass V2-3: 128-partition packed RoPE (128, tile_l))
4. trn.swiglu       (Pass V2-4: SBUF-resident W_gate/W_up/W_down + dual-engine PSUM drains)
5. trn.mamba_scan   (Pass V2-5: SE fused activation(nl.exp, scale=a) + partition-0 nc_stream_shuffle)

Also verifies backward compatibility when roofline_v2=False (and omitted), plus
compatibility with sbuf_ssa_unpin=True.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import types
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))

from kcert import Session  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from runtime.backend.neuron_nki import validate_nki_source  # noqa: E402
import nki_isa_sim as sim  # noqa: E402

EXECUTABLE = ROOT / "outputs/public/source_core"

ALL_V2_POLICIES = (
    "exact",
    "trn1-bmm-softmax/v1",
    "trn1-swiglu/v1",
    "trn1-rope/v1",
    "trn1-adamw/v1",
    "trn1-mamba-scan/v1",
)

TARGETS = [
    ("trn1@v0", "trn1:0", "nc_v2"),
    ("trn2@v0", "trn2:0", "nc_v3"),
]


def _contract_for_roles(roles: list[str]) -> dict[str, Any]:
    inputs = [i for i, r in enumerate(roles) if r == "input"]
    outputs = [i for i, r in enumerate(roles) if r == "output"]
    seps = [[i, o] for i in inputs for o in outputs]
    for idx_a in range(len(outputs)):
        for idx_b in range(idx_a + 1, len(outputs)):
            seps.append([outputs[idx_a], outputs[idx_b]])
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": r, "alignment": 16} for i, r in enumerate(roles)],
        "scalars": [],
        "separations": seps,
    }


def _store_stmt(val: str, buf: str, idx: str, extent: int, out_dtype: str) -> str:
    if out_dtype == "bf16":
        return (
            f"        %out_bf = arith.truncf {val} : f32 to bf16\n"
            f"        memref.store %out_bf, {buf}[{idx}] : memref<{extent}xbf16>"
        )
    return f"        memref.store {val}, {buf}[{idx}] : memref<{extent}xf32>"


def _minimal_mlir(
    sym: str,
    arg_specs: list[tuple[str, int, str]],
    body_ops: str,
    out_buf: str,
    out_extent: int,
    out_dtype: str = "f32",
) -> bytes:
    args_str = ", ".join(f"%{name}: memref<{ext}x{dt}>" for name, ext, dt in arg_specs)
    store = _store_stmt("%res", f"%{out_buf}", "%i", out_extent, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}({args_str}) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cn = arith.constant {out_extent} : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      scf.for %i = %c0 to %cn step %c1 {{
{body_ops}
{store}
      }}
      gpu.return
    }}
  }}
}}
""".encode("utf-8")


def _exec_nki(source: str, sym: str):
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit
    nl_mod = types.ModuleType("nki.language")
    for k, v in vars(sim.nl).items():
        setattr(nl_mod, k, v)
    nisa_mod = types.ModuleType("nki.isa")
    for k, v in vars(sim.nisa).items():
        setattr(nisa_mod, k, v)
    nki_mod.language = nl_mod
    nki_mod.isa = nisa_mod

    saved = {k: sys.modules.get(k) for k in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nl_mod
    sys.modules["nki.isa"] = nisa_mod
    ns: dict[str, Any] = {}
    try:
        exec(compile(source, f"<{sym}>", "exec"), ns)
    finally:
        for k, v in saved.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
    return ns[sym]


def _lower_and_build(
    mlir: bytes,
    roles: list[str],
    family: str,
    params: dict[str, Any],
    *,
    target: str,
    device: str,
) -> tuple[str, dict[str, Any]]:
    s = Session(
        mlir,
        _contract_for_roles(roles),
        target=target,
        device=device,
        allowed_policies=ALL_V2_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(family, **params)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        stage = receipt.stages[0]
        return stage["nki_source"], stage


# ---------------------------------------------------------------------------
# 1. Pass V2-1: trn.bmm_softmax (50/50 dual-engine VE+SE PSUM->SBUF drain)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("target,device,nc_arch", TARGETS)
def test_v2_1_bmm_softmax_wired_end_to_end(target: str, device: str, nc_arch: str) -> None:
    B, M, N, K = 2, 128, 1024, 128
    sym = "bmm_softmax_v2"
    body = (
        f"        %a = memref.load %q[%c0] : memref<{B * M * K}xf32>\n"
        f"        %b = memref.load %k[%c0] : memref<{B * K * N}xf32>\n"
        "        %p = arith.mulf %a, %b : f32\n"
        "        %s = arith.addf %p, %zero : f32\n"
        '        %e = math.exp %s {kcert.arithmetic = "fp32-exp-approx/v1"} : f32\n'
        "        %res = arith.divf %e, %one : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("q", B * M * K, "f32"), ("k", B * K * N, "f32"), ("out", B * M * N, "f32")],
        body,
        "out",
        B * M * N,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "output"],
        "trn.bmm_softmax",
        {
            "batch": B,
            "m": M,
            "n": N,
            "k": K,
            "scale_num": 1,
            "scale_den": 8,
            "symbol": sym,
            "roofline_v2": True,
        },
        target=target,
        device=device,
    )
    assert stage["roofline_v2"] is True
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_dual_engine_psum_drain_refined"
    )
    assert "nisa.activation(s_sbuf, op=nl.copy, data=s_psum, scale=1.0, engine=nisa.engine.scalar)" in src
    val = validate_nki_source(src, nc_arch=nc_arch)
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2101)
    q = rng.standard_normal((B, M, K)).astype(np.float32) * 0.25
    k = rng.standard_normal((B, K, N)).astype(np.float32) * 0.25
    scale = 1.0 / 8.0

    # Reference
    scores = np.matmul(q, k) * scale
    scores = scores - np.max(scores, axis=-1, keepdims=True)
    exp_s = np.exp(scores)
    ref = exp_s / np.sum(exp_s, axis=-1, keepdims=True)

    fn = _exec_nki(src, sym)
    core = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core.activate():
        out_hbm = fn(sim.as_hbm_tensor(q, sim.nl.bfloat16), sim.as_hbm_tensor(k, sim.nl.bfloat16))
        got = sim.to_numpy_fp32(out_hbm)
        assert all(st in ("EMPTY", "DRAINED") for st in core.psum_state)

    np.testing.assert_allclose(got, ref, rtol=3e-2, atol=2e-3)


# ---------------------------------------------------------------------------
# 2. Pass V2-2: trn.adamw (Scalar Engine offloaded nl.square/nl.sqrt/nl.copy)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("target,device,nc_arch", TARGETS)
def test_v2_2_adamw_wired_end_to_end(target: str, device: str, nc_arch: str) -> None:
    M, N = 160, 512  # includes 128-row tail peeling
    sym = "adamw_v2"
    ext = M * N
    body = (
        f"        %a = memref.load %p[%i] : memref<{ext}xf32>\n"
        f"        %b = memref.load %g[%i] : memref<{ext}xf32>\n"
        "        %prod = arith.mulf %a, %b : f32\n"
        "        %res = arith.addf %prod, %one : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("p", ext, "f32"), ("g", ext, "f32"), ("m", ext, "f32"), ("v", ext, "f32"), ("out", ext, "f32")],
        body,
        "out",
        ext,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "input", "input", "output"],
        "trn.adamw",
        {
            "m": M,
            "n": N,
            "eps_num": 1,
            "eps_den": 100000,
            "symbol": sym,
            "roofline_v2": True,
        },
        target=target,
        device=device,
    )
    assert stage["roofline_v2"] is True
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_vec_to_scalar_offload_adamw_refined"
    )
    assert "op=nl.square" in src
    assert "op=nl.sqrt, data=v_sbuf, scale=inv_bc2" in src
    assert "op=nl.copy" in src
    val = validate_nki_source(src, nc_arch=nc_arch)
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2102)
    p0 = rng.standard_normal((M, N)).astype(np.float32) * 0.5
    g = rng.standard_normal((M, N)).astype(np.float32) * 0.1
    m0 = rng.standard_normal((M, N)).astype(np.float32) * 0.05
    v0 = np.abs(rng.standard_normal((M, N))).astype(np.float32) * 0.02 + 1e-4

    lr, beta1, beta2, wd = 1e-3, 0.9, 0.999, 1e-2
    step = 4
    bc1 = 1.0 - beta1**step
    bc2 = 1.0 - beta2**step
    eps = 1e-5

    m_ref = beta1 * m0 + (1.0 - beta1) * g
    v_ref = beta2 * v0 + (1.0 - beta2) * (g * g)
    denom_ref = np.sqrt(v_ref / bc2) + eps
    p_ref = (1.0 - lr * wd) * p0 - (lr / bc1) * m_ref / denom_ref

    fn = _exec_nki(src, sym)
    core = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core.activate():
        p_out, m_out, v_out = fn(
            sim.as_hbm_tensor(p0, sim.nl.float32),
            sim.as_hbm_tensor(g, sim.nl.float32),
            sim.as_hbm_tensor(m0, sim.nl.float32),
            sim.as_hbm_tensor(v0, sim.nl.float32),
            lr,
            beta1,
            beta2,
            wd,
            bc1,
            bc2,
        )
        p_got = sim.to_numpy_fp32(p_out)
        m_got = sim.to_numpy_fp32(m_out)
        v_got = sim.to_numpy_fp32(v_out)
        assert all(st == "EMPTY" for st in core.psum_state)

    assert core.op_counts.get("activation", 0) >= 16
    np.testing.assert_allclose(m_got, m_ref, rtol=1e-5, atol=1e-6)
    np.testing.assert_allclose(v_got, v_ref, rtol=1e-5, atol=1e-6)
    np.testing.assert_allclose(p_got, p_ref, rtol=1e-5, atol=1e-6)


# ---------------------------------------------------------------------------
# 3. Pass V2-3: trn.rope (128-partition packed RoPE (128, tile_l))
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("target,device,nc_arch", TARGETS)
def test_v2_3_rope_wired_end_to_end(target: str, device: str, nc_arch: str) -> None:
    M, D = 192, 128  # exercises full 128-pack (2x64) + 64-row tail
    half_d = D // 2
    sym = "rope_v2"
    body = (
        f"        %a = memref.load %x[%i] : memref<{M * D}xf32>\n"
        "        %p = arith.mulf %a, %one : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("x", M * D, "f32"), ("cos", M * half_d, "f32"), ("sin", M * half_d, "f32"), ("out", M * D, "f32")],
        body,
        "out",
        M * D,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.rope",
        {"m": M, "n": D, "symbol": sym, "roofline_v2": True},
        target=target,
        device=device,
    )
    assert stage["roofline_v2"] is True
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_partition_pack_128_rope_refined"
    )
    assert "x0_pack = nl.ndarray((128, 512)" in src
    val = validate_nki_source(src, nc_arch=nc_arch)
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2103)
    x = rng.standard_normal((M, D)).astype(np.float32)
    angles = rng.uniform(-np.pi, np.pi, size=(M, half_d)).astype(np.float32)
    c = np.cos(angles).astype(np.float32)
    s_arr = np.sin(angles).astype(np.float32)

    x0, x1 = x[:, :half_d], x[:, half_d:]
    ref = np.concatenate([x0 * c - x1 * s_arr, x0 * s_arr + x1 * c], axis=1)

    fn = _exec_nki(src, sym)
    core = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core.activate():
        out_hbm = fn(
            sim.as_hbm_tensor(x, sim.nl.float32),
            sim.as_hbm_tensor(c, sim.nl.float32),
            sim.as_hbm_tensor(s_arr, sim.nl.float32),
        )
        got = sim.to_numpy_fp32(out_hbm)
        assert all(st == "EMPTY" for st in core.psum_state)

    np.testing.assert_allclose(got, ref, rtol=1e-5, atol=1e-6)
    # Check 2D Givens Euclidean norm preservation
    norm_in = x0**2 + x1**2
    norm_out = got[:, :half_d] ** 2 + got[:, half_d:] ** 2
    np.testing.assert_allclose(norm_out, norm_in, rtol=1e-5, atol=1e-5)


# ---------------------------------------------------------------------------
# 4. Pass V2-4: trn.swiglu (SBUF-resident W_gate/W_up/W_down + dual-engine drains)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("target,device,nc_arch", TARGETS)
def test_v2_4_swiglu_wired_end_to_end(target: str, device: str, nc_arch: str) -> None:
    M, N, K = 256, 256, 128  # 2 M-tiles so hoisting eliminates weight reloads
    sym = "swiglu_v2"
    body = (
        f"        %a = memref.load %x[%c0] : memref<{M * K}xf32>\n"
        f"        %b = memref.load %wg[%c0] : memref<{K * N}xf32>\n"
        "        %p = arith.mulf %a, %b : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("x", M * K, "f32"), ("wg", K * N, "f32"), ("wu", K * N, "f32"), ("out", M * N, "f32")],
        body,
        "out",
        M * N,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.swiglu",
        {"m": M, "n": N, "k": K, "symbol": sym, "roofline_v2": True},
        target=target,
        device=device,
    )
    assert stage["roofline_v2"] is True
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_swiglu_all_weights_sbuf_refined"
    )
    assert "w_down_sbuf = nl.ndarray" in src
    assert "nisa.activation(up_sbuf, op=nl.copy, data=up_psum, scale=1.0, engine=nisa.engine.scalar)" in src
    val = validate_nki_source(src, nc_arch=nc_arch)
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2104)
    x = rng.standard_normal((M, K)).astype(np.float32) * 0.2
    wg = rng.standard_normal((K, N)).astype(np.float32) * 0.2
    wu = rng.standard_normal((K, N)).astype(np.float32) * 0.2
    wd = rng.standard_normal((N, K)).astype(np.float32) * 0.2

    gate = x @ wg
    up = x @ wu
    hid_ref = (gate / (1.0 + np.exp(-gate))) * up
    down_ref = hid_ref @ wd

    fn = _exec_nki(src, sym)

    # Mode A: 3-arg dual-projection SwiGLU (hoisted W_gate + W_up)
    core_a = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core_a.activate():
        out_a = fn(
            sim.as_hbm_tensor(x, sim.nl.bfloat16),
            sim.as_hbm_tensor(wg, sim.nl.bfloat16),
            sim.as_hbm_tensor(wu, sim.nl.bfloat16),
        )
        got_a = sim.to_numpy_fp32(out_a)
        assert all(st in ("EMPTY", "DRAINED") for st in core_a.psum_state)
    np.testing.assert_allclose(got_a, hid_ref, rtol=3e-2, atol=2e-2)

    # Mode B: 4-arg full SwiGLU with W_gate + W_up + W_down hoisted outside M-tile loop
    core_b = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core_b.activate():
        out_b = fn(
            sim.as_hbm_tensor(x, sim.nl.bfloat16),
            sim.as_hbm_tensor(wg, sim.nl.bfloat16),
            sim.as_hbm_tensor(wu, sim.nl.bfloat16),
            sim.as_hbm_tensor(wd, sim.nl.bfloat16),
        )
        got_b = sim.to_numpy_fp32(out_b)
        assert all(st in ("EMPTY", "DRAINED") for st in core_b.psum_state)
    np.testing.assert_allclose(got_b, down_ref, rtol=4e-2, atol=2e-2)
    # 2 weight loads (W_gate, W_up) + 2 W_down chunks + 2*(1 X load + 1 out store) = 8 DMA copies total
    assert core_b.op_counts.get("dma_copy", 0) == 8


def test_v2_4_swiglu_k_gt_512_tiled_down_proj_and_k_gt_6144_rejected() -> None:
    # Test K = 640 > 512 (k_out_tiles = 2: 512 + 128) for 4-arg SwiGLU V2
    M, N, K = 128, 256, 640
    sym = "swiglu_v2_k640"
    body = (
        f"        %a = memref.load %x[%c0] : memref<{M * K}xf32>\n"
        f"        %b = memref.load %wg[%c0] : memref<{K * N}xf32>\n"
        "        %p = arith.mulf %a, %b : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("x", M * K, "f32"), ("wg", K * N, "f32"), ("wu", K * N, "f32"), ("out", M * N, "f32")],
        body,
        "out",
        M * N,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.swiglu",
        {"m": M, "n": N, "k": K, "symbol": sym, "roofline_v2": True},
        target="trn2@v0",
        device="trn2:0",
    )
    assert stage["roofline_v2"] is True
    assert "for ko in nl.affine_range(k_out_tiles):" in src
    val = validate_nki_source(src, nc_arch="nc_v3")
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2144)
    x = rng.standard_normal((M, K)).astype(np.float32) * 0.12
    wg = rng.standard_normal((K, N)).astype(np.float32) * 0.12
    wu = rng.standard_normal((K, N)).astype(np.float32) * 0.12
    wd = rng.standard_normal((N, K)).astype(np.float32) * 0.12

    gate = x @ wg
    up = x @ wu
    down_ref = ((gate / (1.0 + np.exp(-gate))) * up) @ wd

    fn = _exec_nki(src, sym)
    core = sim.NeuronCoreSim(nc_arch="nc_v3")
    with core.activate():
        out = fn(
            sim.as_hbm_tensor(x, sim.nl.bfloat16),
            sim.as_hbm_tensor(wg, sim.nl.bfloat16),
            sim.as_hbm_tensor(wu, sim.nl.bfloat16),
            sim.as_hbm_tensor(wd, sim.nl.bfloat16),
        )
        got = sim.to_numpy_fp32(out)
        assert all(st in ("EMPTY", "DRAINED") for st in core.psum_state)
    np.testing.assert_allclose(got, down_ref, rtol=5e-2, atol=3e-2)

    # Fail-closed check: K = 6272 > 6144 must be rejected when roofline_v2=True
    M2, N2, K2 = 128, 128, 6272
    body2 = (
        f"        %a = memref.load %x[%c0] : memref<{M2 * K2}xf32>\n"
        f"        %b = memref.load %wg[%c0] : memref<{K2 * N2}xf32>\n"
        "        %p = arith.mulf %a, %b : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir2 = _minimal_mlir(
        "swiglu_oob",
        [("x", M2 * K2, "f32"), ("wg", K2 * N2, "f32"), ("wu", K2 * N2, "f32"), ("out", M2 * N2, "f32")],
        body2,
        "out",
        M2 * N2,
    )
    with pytest.raises(Rejected):
        _lower_and_build(
            mlir2,
            ["input", "input", "input", "output"],
            "trn.swiglu",
            {"m": M2, "n": N2, "k": K2, "symbol": "swiglu_oob", "roofline_v2": True},
            target="trn2@v0",
            device="trn2:0",
        )


def test_bench_nkibench_trn2_unit_parser_and_lnc_scaling() -> None:
    sys.path.insert(0, str(ROOT / "bench" / "trainium"))
    import bench_nkibench_trn2 as b2

    summary_txt = """
    total_active_time: 1.25 ms
    total_time: 2500 us
    tensor_engine_active_time: 0.001 s
    vector_engine_active_time: 500000 ns
    scalar_engine_active_time: 250 µs
    dma_active_time: 0.75 ms
    gpsimd_active_time: 10000 ns
    """
    parsed = b2.parse_neuron_explorer_summary(summary_txt)
    assert parsed["active_ms"] == pytest.approx(1.25)
    assert parsed["total_ms"] == pytest.approx(2.5)
    assert parsed["te_ms"] == pytest.approx(1.0)
    assert parsed["ve_ms"] == pytest.approx(0.5)
    assert parsed["se_ms"] == pytest.approx(0.25)
    assert parsed["dma_ms"] == pytest.approx(0.75)
    assert parsed["gpsimd_ms"] == pytest.approx(0.01)

    rep_lnc1 = b2.run_benchmark(lnc=1, dry_run=True, smoke=True)
    rep_lnc2 = b2.run_benchmark(lnc=2, dry_run=True, smoke=True)
    assert rep_lnc1["peak_fp8_tflops"] == pytest.approx(b2.NCV3_PEAK_FP8_TFLOPS_LNC1)
    assert rep_lnc2["peak_fp8_tflops"] == pytest.approx(b2.NCV3_PEAK_FP8_TFLOPS_LNC2)
    assert rep_lnc2["peak_fp8_tflops"] == pytest.approx(2.0 * rep_lnc1["peak_fp8_tflops"])


# ---------------------------------------------------------------------------
# 5. Pass V2-5: trn.mamba_scan (SE fused exp(scale=a) + partition-0 shuffle)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("target,device,nc_arch", TARGETS)
def test_v2_5_mamba_scan_wired_end_to_end(target: str, device: str, nc_arch: str) -> None:
    D, L, N_STATE = 128, 640, 8  # multi-tile L (512 + 128) to test carry_all across l_tiles
    sym = "mamba_scan_v2"
    body = (
        f"        %d = memref.load %delta[%c0] : memref<{D * L}xf32>\n"
        f"        %u = memref.load %u_buf[%c0] : memref<{D * L}xf32>\n"
        '        %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32\n'
        "        %p = arith.mulf %e, %u : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [
            ("delta", D * L, "f32"),
            ("u_buf", D * L, "f32"),
            ("a", D * N_STATE, "f32"),
            ("b", N_STATE * L, "f32"),
            ("c", N_STATE * L, "f32"),
            ("out", D * L, "f32"),
        ],
        body,
        "out",
        D * L,
    )
    src, stage = _lower_and_build(
        mlir,
        ["input", "input", "input", "input", "input", "output"],
        "trn.mamba_scan",
        {"m": D, "n": L, "k": N_STATE, "symbol": sym, "roofline_v2": True},
        target=target,
        device=device,
    )
    assert stage["roofline_v2"] is True
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_mamba_fused_exp_scale_refined"
    )
    assert "nisa.activation(dA_sbuf, op=nl.exp, data=delta_sbuf, scale=a_sbuf, engine=nisa.engine.scalar)" in src
    assert "src=b_bulk, shuffle_mask=[ni_loc] * 32" in src
    val = validate_nki_source(src, nc_arch=nc_arch)
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(2105)
    delta = rng.uniform(0.01, 0.15, size=(D, L)).astype(np.float32)
    u = rng.standard_normal((D, L)).astype(np.float32) * 0.3
    a = -rng.uniform(0.5, 2.0, size=(D, N_STATE)).astype(np.float32)
    b = rng.standard_normal((N_STATE, L)).astype(np.float32) * 0.25
    c = rng.standard_normal((N_STATE, L)).astype(np.float32) * 0.25

    ref = np.zeros((D, L), dtype=np.float32)
    for s in range(N_STATE):
        dA = np.exp(delta * a[:, s : s + 1])
        dBu = delta * b[s : s + 1, :] * u
        h = np.zeros((D,), dtype=np.float32)
        scan = np.zeros((D, L), dtype=np.float32)
        for t in range(L):
            h = dA[:, t] * h + dBu[:, t]
            scan[:, t] = h
        ref += scan * c[s : s + 1, :]

    fn = _exec_nki(src, sym)
    core = sim.NeuronCoreSim(nc_arch=nc_arch)
    with core.activate():
        out_hbm = fn(
            sim.as_hbm_tensor(delta, sim.nl.float32),
            sim.as_hbm_tensor(u, sim.nl.float32),
            sim.as_hbm_tensor(a, sim.nl.float32),
            sim.as_hbm_tensor(b, sim.nl.float32),
            sim.as_hbm_tensor(c, sim.nl.float32),
        )
        got = sim.to_numpy_fp32(out_hbm)
        assert all(st == "EMPTY" for st in core.psum_state)

    np.testing.assert_allclose(got, ref, rtol=1e-4, atol=1e-4)


# ---------------------------------------------------------------------------
# 6. Backward compatibility (roofline_v2=False / omitted) & sbuf_ssa_unpin=True
# ---------------------------------------------------------------------------
def test_roofline_v2_false_backward_compatible_and_unpin() -> None:
    M, D = 128, 128
    half_d = D // 2
    sym = "rope_compat"
    body = (
        f"        %a = memref.load %x[%i] : memref<{M * D}xf32>\n"
        "        %p = arith.mulf %a, %one : f32\n"
        "        %res = arith.addf %p, %zero : f32"
    )
    mlir = _minimal_mlir(
        sym,
        [("x", M * D, "f32"), ("cos", M * half_d, "f32"), ("sin", M * half_d, "f32"), ("out", M * D, "f32")],
        body,
        "out",
        M * D,
    )
    src_default, st_default = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.rope",
        {"m": M, "n": D, "symbol": sym},
        target="trn1@v0",
        device="trn1:0",
    )
    src_false, st_false = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.rope",
        {"m": M, "n": D, "symbol": sym, "roofline_v2": False},
        target="trn1@v0",
        device="trn1:0",
    )
    assert st_default["roofline_v2"] is False
    assert st_false["roofline_v2"] is False
    assert src_default == src_false
    assert "Pass 6 0-PSUM 2-stage SBUF streaming RoPE" in src_default

    # Combined roofline_v2=True + sbuf_ssa_unpin=True
    src_unpin, st_unpin = _lower_and_build(
        mlir,
        ["input", "input", "input", "output"],
        "trn.rope",
        {"m": M, "n": D, "symbol": sym, "roofline_v2": True, "sbuf_ssa_unpin": True},
        target="trn2@v0",
        device="trn2:0",
    )
    assert st_unpin["roofline_v2"] is True
    assert "x0_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf)" in src_unpin
    val = validate_nki_source(src_unpin, nc_arch="nc_v3", allow_unpinned_sbuf=True)
    assert val["kernel_name"] == sym

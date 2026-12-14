"""Small Hopper direct-RNE plans for dense TN addmm and batched BMM groups."""
from __future__ import annotations

TILES = ((64, 64), (64, 128), (128, 64))


def admits(info, tile, public_inputs):
    if info["family"] not in ("gemm", "bmm") or not info["b_transposed"]:
        return False
    if info.get("pack") or info.get("a_pitch") or info.get("per_batch"):
        return False
    if not {info["a"][0], info["b"][0]} <= public_inputs:
        return False
    m, n, k = info["m"], info["n"], info["k"]
    bm, bn = tile
    rows = info.get("batch_rows") or m
    group_rows = bm if n % (2 * bn) == 0 else 2 * bm
    return (m > 0 and rows > 0 and m % rows == 0 and rows % group_rows == 0 and n > 0
            and n % bn == 0 and 0 < k <= 16384 and k % 32 == 0 and m < 2**31 and m // rows * n < 2**31)


def kernels(info, tile, tail, out):
    import plans
    import wgmma_rne

    m, n, k = info["m"], info["n"], info["k"]
    if info["family"] == "gemm":
        # The source addmm's bias remains in the checked, single-partial publication.
        result, workspaces = plans.kernels(info, {"kind": "gemm_rne", "grid": 128, "block": 256}, tail, out)
    else:
        if tail:
            raise ValueError("Small TN BMM requires a bare contraction")
        result = [wgmma_rne.gemm_kernel(m, n, k, "tn", info["a"], info["b"], out,
                                        {"grid": 128}, batch_rows=info["batch_rows"], family="bmm")]
        workspaces = {}
    bm, bn = tile
    rows = info.get("batch_rows") or m
    # The exact ordered source tile also has to fit a batch and its output columns.
    source_rows = 128 if rows % 128 == 0 else 64
    source_cols = 128 if n % 128 == 0 else 64
    source_tile = [source_rows, source_cols, 16, min(32, source_rows), min(64, source_cols), 4, 2]
    if source_cols == 64:
        source_tile[3:5] = [min(64, source_rows), 32]
    result[0].steps = [("contraction.ordered_fp32_tiles", [], source_tile, [])]
    result[0].proposal.update(tile_rows=bm, tile_columns=bn)
    result[0].notes["small_tn"] = {"variant": "direct_rne", "tile_rows": bm, "tile_columns": bn, "grid": 128}
    return result, workspaces

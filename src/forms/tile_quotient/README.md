# Factor a quotient inside an ordered tile

`index.factor_tiled_quotient/v1` replaces a repeated unsigned index division with the current full-tile counter. Apply this exact pass after `loop.tile_ordered/v1` and before workgroup coalescing or loop hints.

For a tile width of four and a worker stride of 32, the generated row is:

```text
row = lane + group * 128 + offset * 32
0 <= lane < 32
0 <= offset < 4
```

Each row in that full tile has `row / 128 = group`. The pass changes the division to an index addition of `group` and zero. It retains the result identity. A later backend can remove the addition. The cleanup loop retains the original division.

## Use the pass

The request has three integers: tile width, worker stride, and the SSA identity of the original divisor. The path selects the outer tile wrapper. Obtain paths and identities from the current emitted MLIR.

```python
from runtime.search.source_structure import emitted_loop_paths

compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8], integers=[32]))
compiler.apply(compiler.propose("loop.tile_ordered", emitted_loop_paths(compiler.emit())[0],
                               integers=[4, 32]))
# In this AWQ source, %v16 is the constant index 128.
compiler.apply(compiler.propose("index.factor_tiled_quotient",
                               emitted_loop_paths(compiler.emit())[0],
                               integers=[4, 32, 16]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
emission, receipt = compiler.artifact(argument_metadata="contract-facts")
```

The pass entered numerical execution catalog version 9. The current catalog is `kcert.nested-numerical-execution/v10`. It retains the earlier pass entries. The pass adds a zero contribution to the current error recipe and keeps its original source anchor, selected limit, and output policy.

## What the compiler checks

The finite constructor reconstructs the original worker loop from the actual wrapper and cleanup. It compares the entire decoded source instruction with the canonical tile. It then checks the original index ranges, tile limits, carry types, and flat callback body. The divisor must have the exact range `[width * stride, width * stride + 1)` in the checked setup facts.

The constructor compares the actual candidate with the complete factored tile and derives candidate admission under the original caller contract. A mismatch returns a refusal. The source can have empty or partial reductions. Full groups use the proved quotient law; cleanup rows keep the original callback. No caller supplies a semantic proof.

## Shared proof structure

- `analyses/tiling/TileQuotientLocal.v` proves the scalar replacement and its relation to the executed affine prefix.
- `analyses/tiling/TileQuotientCallbacks.v` proves complete callback comparison with independent source and candidate budgets.
- `analyses/tiling/TileQuotientLoops.v`, `TileQuotientRegion.v`, and `TileQuotientScoped.v` lift that result through the inner loop, group loop, cleanup, and wrapper.
- `forms/tile_quotient/Checked.v` constructs the local certificate from finite checks. `Rewrite.v` proposes normalized MLIR.
- `forms/tile_quotient/TileQuotientRegisteredPass.v` registers the exact step through the [shared local replacement interface](../../../docs/LOCAL_REPLACEMENT_PASSES.md).

The current integration supports the same one-barrier worker publication fragment as ordered tiling. The quotient theorem alone does not authorize a memory load to move. Readonly load reuse also needs defined accesses, invariant operands, and stable memory.

## Checks

Run `make tile-quotient-regression` with the pinned Rocq toolchain. Run `test/compiler/test_tile_quotient_source_api.py` after building both sealed backends. The tests cover acceptance, bad width and stride, changed divisor facts, changed candidates, stale requests, receipt replay, coalescing, and complete source observations.

## AWQ result

For K=N=4096 and group size 128, quotient factoring produces identical PTX, SASS, and cubin to the retained four-row tile with checked native facts. The backend already loads one zero point and one scale per four-row group. Keep the shorter schedule for this case. The shared pass remains available for other backend behavior and later transformations that need the group identity in source MLIR.

Inspect load addresses within the relevant loop before choosing a data-reuse pass. Static instruction counts for the complete kernel also include cleanup and fallback code.

# Checked native modular i32 subgroup reduction

`loop.reduce_i32_subgroup/v1` partitions each readonly i32 fold over a full
32-lane warp and emits four outputs per 128-thread block. It accepts a checked
sixteen-product ternary dot or a distinct readonly i32-load sum. The original
signed conversion and two separately rounded FP32 multiplications remain in
their original order. The source stage retains its scalar reference.

```python
c.apply(c.propose('loop.reduce_i32_subgroup', [], integers=[32]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

The current source form has five arguments: a flat global i8 activation view,
a flat global i32 weight view, FP32 scales, FP32 output, and an index-valued
active-group count. Output geometry and K count are source constants. The
i32-load body can leave the activation view unused and supports zero K work.
The output extent is a positive multiple of four; the column count divides
it. Native emission requires 64-bit indices, checked target capabilities,
output/input allocation separation, and a nonnegative group bound, all derived
from the immutable caller contract. Widths 8 and 16 are refused by this version.

Native selection reconstructs its scalar reference from the same normalized
setup, word body, and epilogue used by the renderer. The decoded reference must
match the session's immutable admitted original body and parameter signature.
Explicit false/false overflow properties can be removed through a proved
execution equality. Requested properties and unsupported operations are
refused. A different original body, missing metadata, or incompatible source
form retains ordinary source emission. Fresh replay repeats these checks.

The native loop initializes each lane's partial to zero, visits K words at
`lane + 32*j`, and executes the original readonly word body. The five descending
XOR offsets come directly from `subgroup_full32`, with member mask `0xffffffff`
and clamp 31. Lane zero adds the original initial accumulator once and runs
the original epilogue. Every warp runs the five exchanges; a warp without an
output exchanges zeros and stores nothing. The emitted text is the proved warp
program of `core/WarpSubgroupEmission.v` (label `proved`).
The grid is `N/4`, with 128 threads per block and one writer per output.

`SubgroupSourceRecipe.v` checks reconstruction against the actual decoder.
`SubgroupSourceWord.v` derives both word-body summaries from checked source
instructions. `SubgroupCallerViews.v`, `SubgroupRootCaptures.v`, and
`SubgroupContractInputs.v` derive typed captures, literals, and immutable input
frames from source executions and caller clauses. `SubgroupEventWrites.v`
derives each actual output store; `SubgroupKernelWrites.v` composes them.
`SubgroupNativeKernel.v` proves complete allocation observations, including
inactive outputs and guards, for finished subgroup launches.

`SubgroupNativeLane.v` connects actual lane-strided reference-loop execution
to the modeled partials and proves uniform physical guards.
`SubgroupGlobalContext.v` transports global input observations across lanes
and blocks. `SubgroupNativePhysical.v` establishes grid capacity and physical
completion. `SourceSubgroupAdmission.v` obtains reference completion from the
public API's original source admission, constructs a complete physical
schedule for every valid caller, and proves that every finite maximal modeled
physical execution produces the original allocation bytes. The caller supplies
no term function, output trace, epilogue callback, or correctness flag.

The versioned PTX shuffle correspondence and the existing scalar/vector
instruction, MLIR/LLVM, PTXAS, and CUDA backend correspondence remain the native
execution boundary. Shuffles provide register exchange and rendezvous;
readonly inputs and allocation separation supply the memory frame.

Run the proof and executing checker regressions with:

```bash
make i32-subgroup-native-regression
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core \
  python3 -m unittest discover -s test/compiler -p test_i32_subgroup_source_api.py
```

The public API tests exercise both bodies, empty work, nonzero initialization,
partial blocks, independent replay, stale proposals, and refused requests.
The dedicated Rocq audit closes 180 declarations without axioms and covers the complete native analysis, renderer,
metadata, and public admission bridge. The source and native checker fixtures
exercise actual decoding and original-body matching.

Exact GPU checks acquire the cooperative GPU1 lock separately for each build
and validation operation. The script owns that lock:

```bash
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/bitnet_ternary/subgroup_checks.py \
  --executable outputs/public-native/source_core --resume
```

Production validation and timing compare the registered kernel to the pinned
Torque Microsoft/v2 references. Timing requires an idle GPU1 and the external
cooperative lease; validation-only runs permit shared use:

```bash
CUDA_VISIBLE_DEVICES=1 flock -n /tmp/kdv-a100-gpu1-timing.lock \
  python3 bench/problems/bitnet_ternary/native.py --subgroup --all-codes \
  --iterations 200 --seed 731 --torque /path/to/pinned/Torque \
  --output outputs/bitnet-209/production
```

Add `--validate-only` to collect exact comparisons without warmups or timings.
The runner checks that five shuffles and four signed dots were selected.
The literal prototype remains a separately identified experimental artifact.

The [saved final validation](validation/i32_subgroup/README.md) records exact
GPU checks for 88 fixture cases and all eight production shapes, fresh replay,
both public compiler backends, and the matched A100 timing samples. The
registered chain beats the better Microsoft/v2 FP32 reference on every shape,
with a 1.318× geometric mean speedup.

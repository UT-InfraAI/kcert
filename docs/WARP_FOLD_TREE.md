# Checked warp-cooperative FP32 fold trees

`loop.warp_fold_tree/v1` maps
each output of a strict FP32 row reduction to one 32-lane warp. Lane `j` runs
component `j` of the source fold, and the source's own power-of-two tree runs as
XOR shuffles. The result is bitwise equal to the admitted source for every caller.

```python
c.apply(c.propose('loop.warp_fold_tree', [], integers=[32, warps]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

## Source form

The admitted source has one GPU function. Its root holds index constants and
FP32 literals. It has one output loop over `rows` (an index argument bounded by
the caller contract) and one inner loop over a constant number of columns per
row. Inside them it has:

- a row prefix, a column prefix, and one readonly fold over a constant step
  count. The fold has `F` families of 32 FP32 carries.
- Carry `32f + j` belongs to component `j` of family `f`. The fold body is a
  shared prefix followed by 32 segments. Segment `j` is the positional renaming
  of segment 0. It reads only its own carries, readonly loads, and root
  constants of the form `raw0 + scale*j`. Every carry's yield is its own
  component's update.
- after the fold, every family is combined by the explicit tree
  `s[j] = s[j] + s[j + h]` for `h = 16, 8, 4, 2, 1`, with operands in source order.
- a lane-uniform scalar epilogue over the `F` roots, ending in one FP32 store
  at `row*columns + column`.

`warps` (1 to 32) sets the number of warps per block. The pass checks the
source and then applies the proved `loop.map_output_folds` mapping, with a
32-thread owner per output, so the stage keeps its scalar reference.
`test/compiler/warp_fold_cases.py` generates sources with `F = 1`
(sum of squares), `F = 2` (triplet distances) and `F = 3` (three moments).

Refusals: any lane count other than 32, a warp count outside 1 to 32, string
parameters, 16 components, non-power-of-two or sequential trees, a tree node
whose operands are swapped, dependent carries, stale proposals, and stages that
are already mapped. Index narrowing before the pass keeps the scalar mapped
emission. `loop.unroll_hint` on the fold before the pass is kept in the warp
kernel.

## Native kernel

With contract-facts metadata, the emitter checks that the current mapped
function reconstructs the session's immutable original body and signature
(`wf_check_recipe`, `wf_origin_matchesb`). It also requires 64-bit indices, a
no-alias output flag, and a caller bound on `rows` whose output area fits the
grid. It then prints:

- `output = W*block_id + thread_id/32` and `lane = thread_id % 32`, with a
  warp-uniform `output < rows*columns` guard;
- the row and column prefixes, the lane's captures `raw0 + scale*lane`, and one
  `scf.for` with the shared prefix and segment 0 over the `F` lane carries;
- for each family in order, five `nvvm.shfl.sync bfly` steps with offsets 16,
  8, 4, 2 and 1 (mask `-1`, clamp 31), each followed by `own + received`;
- the epilogue and the single store, at lane 0 only.

Any other stage keeps the ordinary emission.

## Proof

`spec/machine/OrderedWarpFold.v` defines the full-warp machine: per-lane loops,
family-major exchange epochs with `subgroup_peer`, lane-0 publication, and the
`W`-warp launch with its physical decode. The analyses in `analyses/warpfold`
prove:

- the lane-0 value is the source tree root (`warp_fold_roots_source_trees`);
- every finite maximal launch finishes and publishes each active output once
  (`warp_fold_physical_bytes`);
- the checked source facts give each lane's loop the values of its component
  of the actual source execution (`wf_iteration`, `wf_fold_lanes`), and each
  source output event writes the machine payload (`wf_event_writes`);
- the complete kernel byte refinement (`wf_kernel_launch_bytes`).

`framework/SourceWarpFoldAdmission.v` proves
`source_api_warp_fold_physical_admission` from the public session admission.
For every caller accepted by the immutable contract, the selected plan's
physical machine has a finished execution. Every finite maximal execution
leaves the original source's final allocation bytes, including inactive
outputs. The caller supplies no term function, trace or correctness flag. The
strict audit closes every declaration listed for this pass without axioms.

The PTX shuffle correspondence and the existing scalar instruction,
MLIR/LLVM, PTXAS and CUDA backend correspondence stay the native execution
boundary, as for `loop.reduce_i32_subgroup`.

## Checks

```bash
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core \
  python3 test/compiler/test_warp_fold_tree_source_api.py
CUDA_VISIBLE_DEVICES=1 flock /tmp/kdv-a100-gpu1-timing.lock \
  python3 test/local/check_warp_fold_native.py --output outputs/warp-fold-native
```

The native matrix covers `F = 1, 2, 3`, one and four warps per block, and two
shapes, at activity 0, 1, `rows - 1` and `rows`. It compares every allocation
and guard byte with the modeled source. Finite and finite-special callers
(signed zeros, subnormals) use exact bytes. Callers with infinities and NaN
payloads use the arithmetic NaN relation of
[FLOATING_NAN_CONTRACT.md](FLOATING_NAN_CONTRACT.md), where the source fragment
supports it.

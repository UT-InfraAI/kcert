# Rectangular loop mapping

The registered `loop.map_rectangular/v1` pass maps source rows to blocks and source columns to threads. Each loop
uses a residue lower bound and its launch dimension as the stride. Each thread
repeats readonly row setup before it executes its columns.

For example, the source can scale each matrix row:

```mlir
scf.for %i = %zero to %rows step %one {
  %scale = memref.load %a[%i] : memref<4xf32>
  %row = arith.muli %i, %width : index
  scf.for %j = %zero to %width step %one {
    %k = arith.addi %row, %j : index
    %x = memref.load %b[%k] : memref<16xf32>
    %y = arith.mulf %scale, %x : f32
    memref.store %y, %c[%k] : memref<16xf32>
  }
}
```

The candidate starts `%i` at `gpu.block_id x` and steps by `gpu.grid_dim x`.
It starts `%j` at `gpu.thread_id x` and steps by `gpu.block_dim x`. For a
`2 x 2` launch, block zero executes rows zero and two. Thread zero executes
columns zero and two. The retained source instructions compute each result.

The implementation has these components:

| File | Purpose |
| --- | --- |
| `Rewrite.v` | Build the normalized candidate and retain source code. |
| `Decoded.v` | Check exact correspondence with the actual decoded bodies. |
| `Refinement.v` | Apply shared complete-launch refinement to the checked bodies. |
| `Preparation.v` | Collect source, caller, access, admission, and launch checks. |
| `Initialization.v` | Prove initialization, residual safety, completion, and canonical refinement. |
| `Structure.v` | Derive the structural premises of shared nested invariants. |
| `Admission.v` | Establish ownership, index facts, independence, and phase order for all schedules. |
| `SourceRefinement.v` | Extend canonical source equality to all complete candidate schedules. |
| `Extension.v` | Return the checked source step to the public compiler. |

The shared analyses supply these checks:

| Analysis | Purpose |
| --- | --- |
| `SerialRectangularForm.v` | Check the source structure and induction identities. |
| `RectangularCallerIdentities.v` | Derive initial identity freshness from the signature. |
| `PurePrefixFacts.v` | Compose registered rules and obtain source prefix facts. |
| `RectangularBounds.v` | Obtain loop bounds from constants and caller ranges. |
| `RectangularAccessPlan.v` | Derive row and element access positions from source arithmetic. |
| `RectangularIndependence.v` | Check access pairs and caller write separation. |
| `NormalizedSourceRewrite.v` | Supply common normalized rewrite operations. |

The first source form has a scalar prefix, two zero-based unit-step loops,
readonly row setup, and a straight element body. The loops share their zero
and unit-step identities. The loops and terminators have no carried results.
The access plan uses a positive constant pitch, row reads in setup, and
row-major element accesses. The capacity check requires the row upper bound
in the initial caller facts.

If the caller contract permits `%rows` from zero through four and the source
sets `%width` to four, the bound checker obtains both ranges. It checks room
for each loop's final mapped step. The caller contract also specifies input
initialization, output permissions, and separation of accesses that include
writes. Preparation preserves the source signature and uses
`CompleteLaunchParticipants`. It does not enumerate threads to establish
launch coverage.

Run `make nested-mapping-baseline-regression` to check source fixtures,
preparation, refinement, extraction, and MLIR round trips. The tests use
integer addition and FP32 multiplication. They include an A100 `108 x 256`
launch. All current proof assumptions are closed.

Use the public compiler to select the outer loop and launch dimensions:

```python
compiler.apply(compiler.propose("loop.map_rectangular", [3], integers=[2, 2]))
emitted, receipt = compiler.artifact()
assert fresh_compiler.replay(receipt) == emitted
```

Path `[3]` selects the outer loop in both study fixtures. The path can differ
in another source. Version one accepts one top-level site, two positive
integer dimensions, and an empty string list. It accepts a checked serial
stage. An already mapped stage requires another pass.

The phase certificate derives safety and nonconflict for every reachable
state. The canonical execution theorem constructs one complete mapped trace
with the exact source memory. Shared collective confluence then proves
source-stage refinement for every complete mapped schedule. These proofs
quantify over valid caller inputs. The supplied witness establishes that the
caller contract has at least one input.

The reproduction script
executes both actual source fixtures with registered operand passes and
rectangular mapping. It checks complete caller allocations and replays each
receipt in a new compiler session. It writes accepted artifacts under
`outputs/nested-mapping/public-regression/`.

Reductions, writable row setup, loop-carried values, dynamic pitch, general
affine accesses, and vectorization of the nested mapped form require more
shared pass support.

Run `python3 study/compiler_requests/mapping-nested-loops/native_smoke.py` on
the pinned A100 test host. Both accepted mappings build and pass binary-resource
checks. The integer fixture passes four native caller cases through the
production wrapper. The FP32 fixture passes nine cases through that wrapper.
They include arithmetic NaNs, infinities, signed zeros, subnormals, inactive
rows, and aliased inputs. The source supplies the active arithmetic output
interval as `rows*pitch`. Other initialized bytes and non-NaN results retain
exact checks. The native record
gives fixture hashes, receipt hashes, and launch dimensions.
The full-workload report
records completed A100 timings. The selected `4096 x 512` launch has an event
median of 0.096256 ms, with overlapping sample ranges relative to resident
PyTorch. All 24 complete native confirmation checks pass.

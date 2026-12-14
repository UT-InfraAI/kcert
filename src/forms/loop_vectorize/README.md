# Width-four and width-eight vectorization

The public registry includes `loop.vectorize/v1`.
The closed proof package derives universal collective admission and complete observation refinement under the original caller contract.
The rewrite produces full groups and a separate scalar tail.
Actual group, tail, and return execution uses compiled shared theorems.
Formal, public API, pinned lowering, and actual native caller gates pass for ReLU and integer increment.

The compiler-driven full-workload ReLU feedback experiment also passes complete comparisons and final timing confirmation.
Its selected launch and measurements are recorded in `bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md`.

## Request schema

| Field | Required value |
| --- | --- |
| Name | `loop.vectorize` |
| Version | `1` |
| Stage | `normalized-gpu` |
| Sites | One top-level mapped loop position: `[site]` |
| Integers | `[4]` or `[8]` |
| Strings | `[]` |

Instruction positions start at zero in the current candidate.
The pass requires an admitted one-dimensional mapped launch with complete-launch participants.
It retains the launch plan, including grid, block, and dynamic workgroup bytes.
It accepts widths four and eight.

## Usage example

Build the public compiler with the [pinned tools](../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
make source-public-regression
```

Run this complete Python example from the repository root:

```python
import copy
import json
from pathlib import Path
from runtime.compiler.source import Compiler

package = Path("bench/problems/kernelbench_relu/serial")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
compiler = Compiler(source, contract, witness, device="m2-a100-test")

# Parallelization supplies the mapped launch stage required by vectorization.
compiler.apply(compiler.propose("loop.parallelize", [3], integers=[2, 8]))
parallel_mlir = compiler.emit()
compiler.apply(compiler.propose("loop.vectorize", [10], integers=[4]))
assert compiler.emit() != parallel_mlir
assert compiler.description["grid_dim"] == [2, 1, 1]
assert compiler.description["block_dim"] == [8, 1, 1]

# Check a full group, scalar-only work, empty work, and incomplete groups.
for count in (0, 3, 4, 19, 256):
    caller = copy.deepcopy(witness)
    caller["arguments"][2]["integer"] = count
    assert compiler.execute(caller) == compiler.execute_original(caller)

emission, replay = compiler.artifact()
assert b"vector.load " in emission
assert b"vector.store " in emission
assert b"memref.extract_aligned_pointer_as_index " in emission
fresh = Compiler(source, contract, witness, device="m2-a100-test")
assert fresh.replay(replay) == emission
```

The symbolic device label permits modeled checks without a CUDA context.
Paths `[3]` and `[10]` apply to this unchanged ReLU fixture only.
The parallel rewrite inserts seven instructions before its loop.
The unchanged integer increment source uses the same loop paths.

## Structural fragment and conditions

The request selects one mapped loop site and specifies the group width `W`, four or eight.
The selected loop retains its launch dimensions, owner index, and grid stride.
Each full group contains `W` consecutive original source elements.
The text below describes width four; [width eight](#width-eight) uses the same fragment and laws.

The initial memory fragment has rank-one identity-layout global views with `i32` or `f32` elements.
Grouped vector transport requires the original induction variable as the direct memory index.
Integer binary arithmetic can also read the induction, for example a row quotient
`%row = arith.divui %i, %width` or a column remainder. Each lane copy renames every
local identifier, including the induction, and the lane prefix binds lane `k`'s
induction to `4*g+k`; the lane therefore recomputes the quotient of its own element
index. Casts and other operation families that read the induction still refuse.
See the lane-index request.
Admitted rank-one loads at another index remain four renamed scalar lane
operations, except [modular-consecutive views](#modular-consecutive-readonly-views). They do not consume transport descriptors or acquire an alignment
requirement beyond their original scalar load. The shared dependence checker
requires separation from potentially conflicting writes. This supports runtime
scalar broadcasts for both multiplication and bias-add; it does not hoist reads
or specialize scalar values. See issue #156.
The body has primitive instructions and an empty `scf.yield` terminator.
Floating operations include addition, multiplication, ordered comparison, and select semantics.
`arith.bitcast` between `f32` and `i32` is eligible as well (the pre-split stage's tf32-rna integer graph,
h100-presplit-prepass). It is a pure primitive
that never reads the induction, so each lane copy is the renamed scalar instruction, executed by the existing
primitive semantics. The lane proofs are generic in the primitive (as for the software unaries); no proof changed.
The explicitly declared FP32 `fp32-exp-software/v2` unary is also eligible.
So is its lazy guarded conditional (see the [scalar control guide](../../../docs/SCALAR_CONTROL_GUIDE.md#run-a-declared-software-unary-only-when-necessary)).
The rewrite prints four renamed copies of that conditional, and each copy uses its own lane's condition.
Its condition and operand must not read the induction.
Its four scalar lane instructions retain the original arithmetic profile and
each prints the existing checked strict expansion in its own private branch
scope. The single true helper dominates all lane expansions and the scalar
tail. This uses the existing generic bounded-floating-instruction renaming,
execution and source-step proofs; it changes neither exp's scalar contract nor
the original source's numerical policy. Native graph correspondence remains
the one derived for the software primitive from ordinary strict operations.
The arithmetic output-group classifier permits this unary as a FP32
intermediate while retaining the requirement that each final store comes from
a supported binary arithmetic result. Public bitcasts remain outside arithmetic
observation. This eligibility change does not add sqrt or FMA vector support.
The software-vector request
contains pointwise and flat-normalization reuse gates.
Floating constants must remain in the checked common prefix.
Nested control, loop-carried values, and arbitrary vector MLIR intake are unsupported.

The mapped descriptor requires all original body identifiers below the GPU prefix base.
This bounds operands and results and can reject body passes that introduce later identifiers.

The quotient loop uses the existing unsigned scalar division semantics.
It computes `q = n / 4` and handles groups below `q`.
The scalar tail starts at `4*q + owner` and uses the unchanged source body.
Incomplete groups never enter a four-access transport macro.
The checker must establish portable bounds for inactive starts and final induction updates.
Contracts whose maximum excludes full groups can fail the nonempty static body-range check.

The rewrite retains parameter identifiers and allocates new identifiers above the original maximum.
Each lane receives separate identifiers for original body results.
Each memory macro reserves six additional arithmetic identifiers.
The decoder checks the complete ten-operation scalar expansion.
Its computed memory indices must equal the corresponding lane induction values.

Native transport requires a checked target capability and an actual-address alignment guard.
The A100 capability requires sixteen-byte alignment for four 32-bit elements.
Each view has its own guard and scalar fallback.
Identity-layout admission establishes descriptor offset zero and stride one.
The original four-byte caller alignment guarantee remains unchanged.

Transport preserves exact scalar lane bytes and permits unspecified independent lane access order.
It supplies no additional atomicity guarantee.
Existing scalar comparison and select operations retain the original NaN and signed-zero behavior.
Binary arithmetic retains deterministic modeled results in each scalar lane.
Native arithmetic NaN comparisons use the source-bound observation policy.
The existing external printer and native lowering correspondence boundary still applies.
Transport fixture evidence does not establish a public vectorized candidate.

## MLIR before and after

These readable function-body excerpts omit the unchanged GPU mapping prefix and module wrappers.
The actual emitted program includes complete per-view bounds and alignment guards.

Before:

```mlir
scf.for %i = %owner to %n step %stride {
  %x = memref.load %input[%i] : memref<256xf32>
  %nonpositive = arith.cmpf ole, %x, %zero : f32
  %y = arith.select %nonpositive, %zero, %x : f32
  memref.store %y, %output[%i] : memref<256xf32>
}
```

After, shown as a control and transport excerpt:

```mlir
%four = arith.constant 4 : index
%q = arith.divui %n, %four : index
%tail_base = arith.muli %q, %four : index
%tail_start = arith.addi %tail_base, %owner : index
scf.for %g = %owner to %q step %stride {
  %base = arith.muli %g, %four : index
  // Define four lane indices: base, base+1, base+2, and base+3.
  // Define input_guard from input bounds and its actual-address alignment.
  %packet = scf.if %input_guard -> (vector<4xf32>) {
    %wide = vector.load %input[%base] {alignment = 16 : i64}
        : memref<256xf32>, vector<4xf32>
    scf.yield %wide : vector<4xf32>
  } else {
    // Load the same four scalar lanes and construct a vector.from_elements.
    // Yield that packet; the tutorial shows the complete fallback.
  }
  // Extract four scalar values with vector.extract.
  // Apply the original comparison and selection separately to each lane.
  // Define output_guard independently from output bounds and alignment.
  scf.if %output_guard {
    // Construct %results from the four scalar result values.
    vector.store %results, %output[%base] {alignment = 16 : i64}
        : memref<256xf32>, vector<4xf32>
  } else {
    // Store the same four scalar lanes separately.
  }
}
scf.for %i = %tail_start to %n step %stride {
  %x = memref.load %input[%i] : memref<256xf32>
  %nonpositive = arith.cmpf ole, %x, %zero : f32
  %y = arith.select %nonpositive, %zero, %x : f32
  memref.store %y, %output[%i] : memref<256xf32>
}
```

This excerpt omits guard definitions, lane computation, and fallback instructions; it is not a standalone program.
See [tutorial step four](../../../docs/GETTING_STARTED.md#4-apply-vectorization) for those expansions.
[NormalizedPrinter.v](../../emit/NormalizedPrinter.v) emits the complete guarded transport text.

For `n = 19`, there are four full groups and three scalar tail elements.
Owners zero through three process one full group each with the `[2, 8]` launch.
Owners zero through two process tail indices 16, 17, and 18.
The comparisons and selections retain scalar semantics, including NaN and signed-zero behavior.
The native guard requires sixteen-byte alignment for each four-element access.

## Width eight

Width eight groups eight consecutive elements. Every direct owner-indexed load or store of the
original body becomes two consecutive four-lane transports of the same view: packet zero at the
group element index `8*g` and packet one at lane four's renamed induction, which holds `8*g+4`.
Both transports of a load precede every lane computation, and both transports of a store follow
it, so the fast arm issues both sixteen-byte loads of a view before any computation or store.
Each packet keeps its own sixteen-byte alignment and bounds guard and its scalar fallback; the
emission contains only `vector<4xf32>` or `vector<4xi32>` accesses, so the checked target
capability (sixteen-byte packets of four 32-bit elements) is unchanged and no 32-byte access is
emitted. Width-four emission is unchanged byte for byte.

The fresh identifiers of width `W` are the constants `0..W` at `fresh..fresh+W`, then the
quotient, tail base, tail start, group induction and element index at `fresh+W+1..fresh+W+5`,
the lane names from `fresh+W+6`, and six arithmetic identifiers per transport above
`fresh+W+6+W*bound`. Width four gives the original layout.

The proof uses no new law. Lanes are generic: the template checker consumes one transport per four
lane copies, the scalar expansion of the two transports is the operation-major schedule of the
eight lanes, and checked source independence restores the iteration-major reference exactly as for
width four. The transport law (exact scalar lane bytes, unspecified independent lane access order)
applies to each packet. The refinement theorem is the same theorem, with the width taken from the
checked request; it covers complete caller memory with exact lane bytes for both widths.

On H100 (`h100@v0`, `sm_90a`) the width-eight ReLU fast arm compiles to two `LDG.E.128` per view
before the first `STG.E.128`, without spills; the width-four kernel issues one load, then its store.

## Modular-consecutive readonly views

A load `v[r]` with `r = arith.remui %i, %d`, where `%i` is the induction and `%d` is an index
`arith.constant D` of the function prefix with `0 < D < 2^31` and `D mod 4 = 0`, also moves as
packets. This is the LayerNorm affine pattern `w[i mod D]` and `b[i mod D]`.

Every packet starts at an element index `b` that is a multiple of four: `W*g` or `W*g+4`. Four divides
both `b` and `D`, so the four lane remainders are `m, m+1, m+2, m+3` with `m = b mod D` and `m+3 < D`.
Width eight needs only four, not eight, to divide `D`.

Each packet computes its index with five fresh index operations:

```mlir
%c4 = arith.constant 4 : index
%cq = arith.constant <D/4> : index
%q = arith.divui %b, %c4 : index
%r = arith.remui %q, %cq : index
%m = arith.muli %r, %c4 : index        // = b mod D
```

The transport then starts at `%m`. The candidate's interval admission bounds `%m` by `[0, D-3)`, so it
bounds the transport's `%m+3` below `D`. It cannot do this for a lane remainder itself, whose interval
is `[0, D)`. The five operations take the identifiers `t-5..t-1` below the transport base `t`.
`vector_macro_orderb` reserves them for any transport whose index is `t-1`. A direct transport never
has that index. Each packet keeps the actual-address sixteen-byte guard, the bounds guard and the
scalar fallback. The printer is unchanged, since its guard text is generic in the transport index.

The decoder checks every divisibility fact; none is assumed:

- `D` comes from `index_prefix_constants` of the original common prefix, filtered by `0<D<2^31` and
  `D mod 4 = 0` (`vector_decoded_divisors`).
- In the template, a lane copy `r = remui c, p` records the fact `(r, k, D)` only when `c` is lane `k`'s
  canonical induction and `p` is a checked divisor (`vector_extend_facts`).
- A modular packet needs facts at lanes `offset..offset+3` with one `D` and `offset mod 4 = 0`.
  It also needs the five index operations exactly as above, with `b` the packet's element index
  (`vector_packet_plan`).

A non-direct load tries this expansion only when the candidate's next transport is a modular transport
of the same view. Otherwise, or if the check fails, it stays renamed scalar lanes as before. Other loads,
including `i div P`, are unchanged, and so is any `D` that is not a multiple of four.

The proof uses no new law. The template carries the facts as an index. `vector_modular_invariant` states
that every recorded fact and every divisor binding holds in the merged environment. Each remainder lane
step extends it through the existing unsigned remainder semantics. The index operations add the fact
`(m, offset, D)` (`vector_modular_index_values`, using `4*((b/4) mod (D/4)) = b mod D`). The four alias
values of a packet are then consecutive (`vector_packet_lane_values`), so the macro aliases agree exactly
as for direct packets. The saved group parent also records the divisor bindings, which come from the actual
prefix execution. The transport law (exact scalar lane bytes, unspecified independent lane access order)
and the refinement theorem are unchanged.

The emission of every source without such a load is byte-identical at both widths. A source with
`v[i mod D]` and four dividing `D` now gets packets for `v`. Besides LayerNorm, the `column-remainder`
body of `test_vector_lane_index_source_api.py` is one. See
test_vector_modular_source_api.py.

## Rocq proof structure

This commented pseudocode omits dependent arguments:

```coq
match prepare_vector_source target source selector schema checked parameters with
| Some prepared =>
    (* Check the mapped stage, width, scope, source independence, and rewrite.
       Decode every transport macro to its checked scalar expansion.
       Certify full-group execution, tail execution, and final returns. *)
    Some {| step_source := vector_next_source prepared;
            step_checked := LaunchedSourceStage
                              (prepared_vector_admitted prepared);
            step_parameters := vector_parameters_equal prepared;
            step_refinement := prepared_vector_refines prepared |}
| None => None
end.
(* Lane projections recover four original scalar iteration environments.
   Independence permits the rewritten operation-major order.
   Group and tail proofs connect actual candidate transitions to the reference.
   Admission and confluence extend refinement to admitted complete schedules. *)
```

| Source | Responsibility |
| --- | --- |
| [Rewrite.v](Rewrite.v) | Construct group/tail loops, lane identities, and transport macros |
| [Preparation.v](Preparation.v) | Check requests, mapped form, decoding, execution, launch, and emission |
| [Execution.v](Execution.v) and [Collective.v](Collective.v) | Connect actual grouped, tail, and collective execution to the reference |
| [Admission.v](Admission.v) | Construct universal collective admission and the phase certificate |
| [Refinement.v](Refinement.v) | Prove complete observation refinement against the prior mapped stage |
| [Extension.v](Extension.v) | Register the checked source step |

## Execution and admission evidence

The main execution proof uses existing scalar interpreter and thread-step operations.
Fresh lane projections retain actual runtime values in the merged environment.
Checked source independence justifies exchanges between different logical lanes.
The full-group proof covers the operation-major order produced by the rewrite.
The two-loop theorem composes actual group execution, shifted scalar tail entry, and final returns.
The saved parent predicate retains checked prefix bindings without requiring uniform GPU identity values.

The memory predicate retains original allocation headers through byte-equivalent execution.
The admission proof tracks active group and tail accesses through partial body execution.
Original checked independence and source access origins establish the complete candidate phase certificate.
The refinement package connects this certificate to the existing registered source step.
Actual completed source and candidate schedules share the original scalar reference.
The existing candidate confluence certificate covers other admitted completed schedules.

## Rejection cases

These cases return `unproved-premise`:

| Request or source condition | Failed condition |
| --- | --- |
| Serial source, including direct application at `[3]` | Admitted mapped launch requirement |
| Width two or any width other than four and eight, missing width, extra integers, or nonempty strings | Width request schema |
| Wrong loop position or nested path | Selected mapped loop |
| Nested control, carried values, indirect indices, or unsupported memory types | Supported elementwise body |
| Body identities outside the mapped descriptor's allowed scope | Static identifier scope check |
| A second vectorization request on the grouped result | Original single mapped-loop form |

When every permitted count is below the vector width, the group loop is empty and the checked scalar tail executes all iterations.
A fixed count divisible by the vector width leaves the tail empty.
Four-byte-aligned callers do not fail solely because their addresses lack sixteen-byte alignment.
The emitted scalar fallback handles that condition.
Rejection preserves the current candidate and schedule.
See the [pass catalogue](../../../docs/VERIFIED_PASSES.md#understand-rejection) for name, version, stage, and stale-candidate errors.

## Validation

Run the formal and public checks with the pinned toolchain:

```sh
make vector-regression vector-public-regression
```

test_vector_source_api.py covers emitted changes, exact replay, tails, inactive bytes, misalignment, and atomic rejection.
The [validation guide](../../../docs/REPRODUCTION_GUIDE.md#native-correctness) provides native ReLU and integer transport checks.
External compiler and device correspondence remain [explicit premises](../../../docs/COMPILER_REFERENCE.md#correctness-boundary).

## Glossary

**Group:** Four or eight consecutive original source iterations.

**Packet:** Four consecutive lanes of a group; each transport moves one packet.

**Lane:** One original source iteration within a group.

**Macro:** A typed normalized transport node with a checked scalar expansion.

**Projection:** The original lane environment reconstructed from fresh identifiers in the merged environment.

**Tail:** Original scalar iterations after the final complete group.

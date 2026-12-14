# Numerical budget recipes

A numerical pass proves an error contribution for each source output.
Several passes can add their contributions. The compiler must keep enough
data to record that sum and reconstruct the proof during replay.
[NumericalBudgetRecipe.v](../src/framework/NumericalBudgetRecipe.v) supplies a shared
first-order representation and its correspondence proofs.
[NestedHalfDotCompiledContext.v](../src/domains/halfdot/NestedHalfDotCompiledContext.v)
constructs the original-source context for every allowed caller and observed
output slot from an admitted session and checked source controls and stores.
[NestedHalfDotContextInitialization.v](../src/domains/halfdot/NestedHalfDotContextInitialization.v)
checks the concrete source site and initializes this context.

## A concrete original-source output law

[OriginalParallelActiveOutput.v](../src/numerics/output/OriginalParallelActiveOutput.v)
connects the checked parallel reduction to the compiled original observer.
For each original output slot, the theorem derives these facts:

```text
allowed original caller + prepared candidate + checked original slot
  -> complete original execution
  -> original stored half and original operand-derived receipt budget
  -> actual candidate half in every complete candidate schedule
  -> FP16 budget relation between the two halves
```

The finite numerical entry checks literal values, source-name freshness,
source column pitch, the terminal post region, and the reduction limit.
The compiler derives each execution and each memory fact from those checks
and the original caller contract.

For example, the AWQ GEMV source permits a reduction count from 0 through 256.
The root prefix reads that count and the active row count. The candidate keeps
those values while it adds owned workgroup buffers. Each lane publishes an
FP32 partial and a Boolean word. After release, the exact publication claims
supply the leader's readable arrays and numerical operands. A false flag runs
the complete original ordered FP32 reduction. The final store writes FP16.

The shared proof also covers a caller that has already initialized its output
buffer. Scratch publication preserves all caller bytes before the first
release. The output proof uses that frame and the immutable original operand
observer.

Whole-output refinement still needs a frame outside active original slots.
For a zero-row caller, that frame must cover every caller byte. The selected
guard proof already retains active coordinate bounds. Collective transport of
that proof, whole-output assembly, and public pass registration remain open.

## Recipe forms

| Recipe | Meaning |
| --- | --- |
| `RecipeZero` | An exact pass adds zero error |
| `RecipeAdd a b` | Add two successfully evaluated contributions |
| `RecipeRoundedDot profile path` | Use the existing scalar FP16 or FP32 dot bound for the original source site |
| `RecipeGuarded path yes no` | Evaluate the selected branch contribution |

The recipe contains finite data. It has no function fields.
Its context contains the immutable original normalized source, source-site
count and norm entries, and source-site Boolean guard entries.
Lookup uses the first matching key. Missing selected data and negative norms
return `None`.

A guarded half-dot contribution can have this form:

```text
RecipeGuarded dot_path
  (RecipeRoundedDot DotFP16 dot_path)
  RecipeZero
```

On guard success, the FP16 branch uses the source-derived count and norm.
On guard failure, the complete original fallback has zero contribution.
The unselected branch need not have a defined budget. For example, a failed
guard can select zero when the original operands contain infinities or NaNs
and their finite norm is undefined.

## Bind data to the actual source computation

A source path identifies a location. The context proof must also establish
the original program, input invocation, and output slot. For a dot product,
it must connect each term to the original source's operand computation.
The norm is the sum of the absolute exact operand products for that output.

`source_indexed_recipe_context` requires both original-source equality and a
compiled meaning proof. `numerical_recipe_evidence` then proves successful
evaluation and equality with the existing numerical step or candidate budget
for every allowed caller and observed output slot.
The generic layer provides these obligations as explicit proof fields.
A concrete compiled context producer must discharge them.
Public JSON cannot supply a trusted norm, tolerance, or meaning callback.

Exact source steps lift with `RecipeZero`. Composition produces `RecipeAdd`
and transports the caller domain through checked signature equality.
The acceptance theorem requires successful evaluation of both the contribution
and the policy limit, followed by their proved inequality. The total helper
`numerical_recipe_value` returns zero on `None`; this helper alone supplies
no acceptance evidence.

The represented step and candidate records still contain internal functional
budgets and semantic evidence. Serialization must retain only first-order
data and replay instructions. Replay must rebuild the candidate from the
immutable source, compiled catalog, selected policy, and schedule.

## Shared guards for the first FP16 accumulation pass

[HalfDotRuntimeGuards.v](../src/spec/numerics/HalfDotRuntimeGuards.v) proves a
two-comparison guard from actual instruction outcomes. It widens both half
operands, computes their exact FP32 product, and checks:

```mlir
%lower_ok = arith.cmpf ole, %negative_128, %product : f32
%upper_ok = arith.cmpf ole, %product, %positive_128 : f32
```

If both comparisons return true, the theorem derives finite half operands
and an exact product with magnitude at most 128. It includes arbitrary runtime
bindings. Finiteness is a conclusion of the successful guard.
NaNs and infinities fail the guard. Zero times infinity also fails.
Finite large operands whose exact product is zero can pass.
The same module connects actual FP16 FMA execution to the existing local error
bound when the checked headroom condition holds.

[GuardedHalfDotBounds.v](../src/analyses/halfdot/GuardedHalfDotBounds.v) proves static
headroom for at most 256 such products. The worst permitted absolute-product
sum is 32768. The FP16 sum-plus-error bound is about 37129.876, below 65504.
This cap justifies headroom. Each accepted output budget must still use that
input's actual original-source norm.
Proof integers can exceed signed 64-bit transport. The native guard uses FP32
constants of minus 128 and plus 128; it does not emit the large proof-unit cap.

These guards and recipes add no new mathematical foundation. Their numerical
audit keeps the exact dependency subsets of the four existing reviewed
foundations. They establish prerequisites for a transformation. Registering
that transformation still requires the actual two-carry fold proof, original
operand transport, complete lazy fallback, output framing, source context,
policy containment, public numerical handles, and receipt replay.

The scalar guarded candidate still processes each output's reduction in order.
It pays for a product guard at each step. A timing experiment must determine
whether it helps. Lane-parallel reduction and MMA remain subsequent verified
passes toward the vLLM reference.

## From actual instructions to a guarded fold

[GuardedHalfDotSyntax.v](../src/analyses/halfdot/GuardedHalfDotSyntax.v) constructs the unchanged
operand prefix, the widened product, both ordered comparisons, both Boolean
updates, and the half FMA. The FMA operand order follows the original multiply.
[GuardedHalfDotTailExecution.v](../src/analyses/halfdot/GuardedHalfDotTailExecution.v) reads
actual successful SSA execution and derives that step trace. Its premises require
defined raw half bindings, typed constants, and the checked source suffix.
Every raw half pattern is permitted. Guard success supplies numerical finiteness.

[ReadonlyPrefixReadSetTransport.v](../src/analyses/readonly/ReadonlyPrefixReadSetTransport.v)
derives the same ordered operands after a carry-type change and fresh guard
bindings. A backward read-set calculation identifies the parent bindings needed
by the original prefix. The memory premise preserves source load byte ranges.
It permits separate output bytes in the same allocation. Shared write and trace
lemmas discharge that premise from nonconflicting accesses. The present query
conservatively covers all valid loads from each listed original view.

[GuardedHalfDotFold.v](../src/analyses/numerics/GuardedHalfDotFold.v) extracts an actual
two-carry trace from `run_runtime_for`. A true final flag implies that every term
passed its product guard. The numerical induction uses those actual terms and
their actual norm. The static cap supplies overflow headroom. A false flag stays
false, and speculative results remain typed until the full fallback replaces
them. This fold proof uses the same four reviewed numerical foundations.

## Complete lazy output syntax

[GuardedHalfDotOutput.v](../src/analyses/halfdot/GuardedHalfDotOutput.v) constructs the complete
local candidate. Four typed constants precede the two-carry fast loop. A constant
one-iteration wrapper then selects its FP16 carry or the full original FP32 loop
and truncation. The false branch uses the original seed. The shared Boolean
selection lemmas prove that only the selected callback executes.

The [actual execution examples](../test/ir/GuardedHalfDotOutputRegression.v) cover
normal results, NaNs, infinities, zero times infinity, signed zero, failed product
guards, zero terms, and 256 terms. Syntax construction and these examples still
require the complete pass refinement and public registration described below.

## Internal numerical handles and replay data

The internal typed API has five shared modules:

| Module | Responsibility |
| --- | --- |
| [SourceNumericalContext.v](../src/framework/SourceNumericalContext.v) | Immutable original-source, input, output-slot, dot, and guard meaning; selected policy limit |
| [SourceNumericalHandle.v](../src/framework/SourceNumericalHandle.v) | Candidate admission, represented contribution, composition, completion, and policy containment |
| [NumericalExecutionCatalog.v](../src/framework/NumericalExecutionCatalog.v) | One compiled numerical execution catalog for description, application, and replay; exact extensions add zero |
| [SourceStageApi.v](../src/framework/SourceStageApi.v) | Current admitted-stage emission, model execution, launch, and resource methods |
| [RegisteredNestedGateway.v](../src/numerics/registry/RegisteredNestedGateway.v) | Public tracked catalog generated from the pass records, with gateway and finite receipt/replay projection |

For a dot policy, the limit recipe checks the original finite-source guard and
uses the selected profile's formula with the original count and norm. Exceptional
source operands select zero and require exact fallback. The candidate may have a
separate, stricter runtime guard for its product and headroom limits.

A handle includes a universal proof that its accumulated recipe fits this limit
on every original caller and output slot. Each transition supplies admission,
source refinement, recipe meaning, and policy containment. Exact handles embed
with zero error and retain their source, stage, and generation. Existing exact
public methods remain unchanged.

Receipts contain finite source, selector, contract, target, candidate, launch,
generation, recipe, limit, descriptor, policy, catalog and foundation data. Replay
also contains the schedule. Internal context producers and functional budgets
stay inside compiled proof constructors. A source/build identity must bind the
public projection when wrapper integration is complete.

These modules provide interfaces for a concrete approximate pass. They do not
register one. The concrete source-site context, full source-to-candidate output
proof, public wrapper, tamper tests, and native observation certificate remain
required. The current recipe context supports exact and ordinary FP16/FP32 dot
profiles. It refuses the MMA profile; the existing exact MMA-selected interface
continues to operate through its existing route.

Run the internal proof regressions with the pinned toolchain:

```sh
make guarded-dot-refinement-regression
```

## Original source operands and complete output memory

[HalfDotSourceContextTrace.v](../src/analyses/halfdot/HalfDotSourceContextTrace.v) computes
each original dot's ordered half operands, count and sum of absolute products.
It executes the carry-independent operand prefixes at the original indices.
This host context calculation retains the original quantization rounding.
The native candidate's normal path still uses its single guarded half fold.

For example, the ordered dot `1 + 2^-11 + 2^-11` has three terms. Its original
FP32 accumulation stores half bits 15361. Sequential FP16 accumulation stores
half bits 15360. The norm is `1 + 2^-11 + 2^-11`; cancellation in other dots
does not reduce their sum of absolute products. The context records this
actual norm in integer units of `2^-48`.

[HalfDotSourceNumericalContext.v](../src/domains/halfdot/HalfDotSourceNumericalContext.v)
binds the local producer to a decoded source site and actual execution through
its prefix, zero-seeded loop, truncation and store. It derives the original
fold from the actual For execution. Its frame contains no trusted norm or
numerical accuracy premise. The direct producer covers a top-level dot.
[NestedHalfDotSourceFocus.v](../src/domains/halfdot/NestedHalfDotSourceFocus.v) now binds the
actual nested output-loop site. The shared source observer constructs reached
row and column frames from complete original execution. Each frame supplies
the actual operand prefix, reduction, truncation and store.

[RectangularSourceSlots.v](../src/domains/halfdot/RectangularSourceSlots.v) derives complete,
unique active original output slots. For example, a two-by-three output has
six slots, even if its allocation has unused capacity. Zero active rows or
columns give an empty slot list. Slots come from actual source coordinates.
Callers supply their ordinary buffer and scalar contract data.

[NestedHalfDotSourceSlots.v](../src/domains/halfdot/NestedHalfDotSourceSlots.v) derives the
row-major store address from executed SSA affine facts. For a normalized
rank-one FP16 identity type, ordinary type admission implies element Store16,
offset zero and stride one. The proof does not require a new caller witness.
The initial checked shape requires the column bound before row setup.

[GuardedHalfDotOutputCorrectness.v](../src/analyses/numerics/GuardedHalfDotOutputCorrectness.v)
derives the complete FP16 output relation from actual source and guarded
candidate folds on the same ordered raw samples. A true final guard supplies
finite products and headroom for counts from zero through 256. The exact
lazy fallback theorem preserves original bits when the guard fails. Source
and candidate sample identity is derived by the paired execution modules
below. Complete canonical candidate execution must still instantiate them.

[NumericalOutputStore.v](../src/analyses/memory/NumericalOutputStore.v) lifts a local
floating result bound through actual output stores. It tracks **processed
original output slots**. This permits ordinary callers with uninitialized
output buffers:

```text
Before any output: exact initial memories, processed slots = []
After output 0:    bound for slot 0, processed slots = [0]
After output 1:    bounds for slots 0 and 1, processed slots = [1, 0]
After completion: checked coverage identifies all active original slots
```

Each actual store derives initialization for its new slot. A checked
disjointness fact preserves previous output values. Exact framing preserves
all input and guard bytes outside the processed slots. Source and candidate
access contexts and views can differ if they resolve to the same original
allocation and offset. Input and output views can share an allocation when
their accessed byte ranges are disjoint.

[GuardedHalfDotMemory.v](../src/analyses/numerics/GuardedHalfDotMemory.v) composes the
actual dot arithmetic proof with paired source and candidate stores. The
budget comes from the original source terms and selected policy. Paired
sample coupling and original slot coverage now have shared constructors.
The complete outer source/candidate store induction and registered replay
must still assemble the full candidate proof.

## Native candidate observations for scalar branches and carries

[StructuredArithmeticProvenance.v](../src/analyses/execution/StructuredArithmeticProvenance.v)
checks arithmetic provenance through readonly `scf.if` and multiple scalar
loop carries. Both branches must supply safe floating results. Loops must
have safe floating seeds as well as safe yields; this covers zero trips.
Loaded raw NaNs retain their exact bits. Floating selects require both arms
to meet the arithmetic scope rule.

[StructuredFoldObservation.v](../src/analyses/execution/StructuredFoldObservation.v)
derives a complete serial output scope from the actual candidate AST,
checked stores, source row count and source pitch.
[StructuredObservationApi.v](../src/core/StructuredObservationApi.v) supplies
internal checked-source helpers. The scope describes candidate arithmetic
NaN outcomes. Finite candidate results still require exact native agreement.
Original-to-candidate accuracy uses the separate source-bound numerical
budget. Direct derivation from a launched AST remains refused. The checked
mapping transport below carries the actual serial certificate to its mapped
candidate. A complete numerical-stage constructor must use that transport.

Run the focused integrated examples with:

```sh
make guarded-dot-output-binding-regression
```

These modules provide shared source, memory and observation proof components for public approximate pass registration and A100 validation.

## Derive shared samples from actual paired loops

[GuardedHalfDotLoopCoupling.v](../src/analyses/halfdot/GuardedHalfDotLoopCoupling.v)
derives one ordered operand list from actual original and candidate loops.
The original carry has type FP32. The candidate carries have types FP16 and
i1. Their values can differ. The checked backward read set preserves each
operand prefix's live inputs, and fresh result identities permit its replay.
The proof then reads both actual tails and constructs their step traces.

Its general theorems permit different source and candidate memories;
the one-memory results are their special case. Earlier output stores can
have different numerical values. Exact allocation headers and unchanged
input read events preserve the next dot's operands. Each readonly dot keeps
its own memory unchanged. This also covers disjoint input and output bytes
inside one allocation.

The stronger endpoint returns the actual original observer result. The
shared samples therefore identify the executable source context, count and
norm. Equality of numerical traces alone would leave the operand list
unbound to that producer.

[GuardedHalfDotMemoryNumerics.v](../src/analyses/numerics/GuardedHalfDotMemoryNumerics.v)
uses those actual runs to derive the original finite flag, original norm,
and complete FP16 output error. Exact lazy recomputation preserves the
original modeled output for exceptional values and failed product guards.

For example, a finite original product can have magnitude 200. It fails the
native product guard of 128, so the candidate runs the exact fallback. The
original context's finite flag remains true. The current finite-only recipe
can still charge a nonnegative FP16 contribution on that fallback. Its true
error is zero. A receipt can charge zero on every failed native guard after
a distinct original-source product/count key is proved equal to native
selection. The candidate's flag cannot supply this original-source evidence.

## Carry a serial observation through checked mapping

[StructuredMappedObservation.v](../src/core/StructuredMappedObservation.v)
retains the actual output-fold preparation and a fresh scope from the
actual serial candidate. Its identity contains the actual modules, decoded
bodies, target, contract, output order, pitch and launch. Replay rebuilds the
proof record from those inputs and compares finite identity data.

The exact mapping theorem transports complete observations and framing.
The serial certificate remains the source of candidate arithmetic scope.
An internal exact-session adapter also checks the actual launched stage,
complete participant plan and zero dynamic scratch. A numerical handle can
use the generic checked-stage certificate.

[StructuredObservationSlots.v](../src/analyses/execution/StructuredObservationSlots.v)
provides an optional diagnostic decoder for canonical rank-one global output
views. It is partial for general admitted layouts. A universal numerical
constructor must derive the required layout from actual admission or support
the actual general addresses. The event-to-slot theorem also requires the
owned index bound; complete reachable-state assembly remains required.

The [fresh normalized proposal](../src/forms/guarded_half_dot/README.md) and these
proof slices do not register an approximate pass. The complete local syntax
endpoint is described below. Its universal structural coupling, outer
processed-slot induction, checked context and recipe containment, public
receipts, and native validation remain required.

Run this integrated slice with the pinned toolchain:

```sh
make guarded-dot-loop-coupling-regression
```

## Performance path for AWQ GEMV

The first guarded FP16 pass supplies shared numerical integration. Measured
optimization must then compare alternatives from the exact original-source
handle. Exact layout and scheduling passes add zero error. Each approximate
reduction alternative must fit the selected original-source budget.

A parallel-K pass can reduce the long serial dependency chain. The A100
model already supplies block barriers and typed workgroup memory. The compiler
now has the internal scratch producer described below. Phased admission and
launched-stage integration must connect it to cross-thread partial sums. The first design uses FP32 partials and joins,
a complete block per output, and lazy exact fallback. A generic tree theorem
must prove that this candidate fits the existing FP16 default.

Compiler-owned scratch, the parallel-K pass and proof, operand reuse, unrolling,
and the separate opt-in MMA path build on these components as measured candidates.
Current proof counts and successful admission checks do not establish a
latency improvement.

## Derive control facts from source admission

[OriginalSourceControls.v](../src/analyses/correspondence/OriginalSourceControls.v) checks the
origin of each loop control. A source literal and a generated scalar interval
have separate origins. For AWQ GEMV, the existing contract lets `%rows` range
from 0 to 256. Admission generates `AdmissionIndex 0 257`. The new constructor
reads that fact and the actual source parameter identity. It refuses an
invented interval or a foreign source literal.

[NestedHalfDotSourceAdmission.v](../src/domains/halfdot/NestedHalfDotSourceAdmission.v) constructs
the complete original source focus for every input allowed by the existing
contract. It derives actual row, column and reduction counts, zero lower
bounds, unit steps, the FP32 zero seed, output layout and all reached output
bodies. The constructor supplies complete unique active slots. Output storage
can begin uninitialized. The initial applicability checker requires the
column bound before row setup and a rank-one FP16 identity output parameter.

For example, an input with `%rows = 0` produces an empty reduction. An input
with `%rows = 256` uses the same source-derived interval and constructor.
The proof of complete source execution comes from ordinary source admission.
The kernel caller supplies its buffers and scalar arguments through the
existing contract.

## Execute the complete local guarded output

[GuardedHalfDotOutputExecution.v](../src/domains/halfdot/GuardedHalfDotOutputExecution.v)
reads the actual constants, speculative loop, one-trip selection wrapper and
selected branch. Source and candidate fuel values can differ. The boundary
preserves every original parent binding for the following output Store.

[GuardedHalfDotConstructorCoupling.v](../src/domains/halfdot/GuardedHalfDotConstructorCoupling.v)
contains the internal structural obligations. They establish original read-set
agreement, fresh prefix results, defined raw half operands and unchanged
input read events. The pass constructor must derive them for all admitted
states. They carry no sample list, norm or numerical observation premise.

[GuardedHalfDotOutputNumerics.v](../src/numerics/output/GuardedHalfDotOutputNumerics.v)
proves the complete local result. It derives the immutable original operand
list and its count, finite flag and norm. A successful fast path fits
`DotFP16`. Failed guards select the complete original FP32 computation from
its original zero seed. The original result bits are preserved on that path.

A regression sums 17 FP16 products of 1 and 0.1. The original stored result
has bits 16076; the guarded candidate has bits 16074. The endpoint derives
their permitted error from actual execution. Other examples cover exceptional
values, zero trips, count 256, fuel exhaustion and prior output stores that
differ between the two memories.

## Construct internal workgroup scratch

[OwnedScratchConstruction.v](../src/analyses/correspondence/OwnedScratchConstruction.v) builds a
static workgroup allocation plan from typed declarations and a complete
launch. It checks capacity, layout, alignment and ownership. On invocation,
scratch identities start above all caller allocation identities. The same
plan works for every finite global caller table allowed by the contract.

[SourceOwnedScratch.v](../src/analyses/correspondence/SourceOwnedScratch.v) realizes that plan for the
actual decoded candidate. It proves complete initialization of the invocation
and preserves caller allocations. Scratch bytes begin uninitialized. Actual
stores must establish the defined bytes needed by later loads. Retirement
preserves the caller memory projection. The empty plan recovers the existing
invocation behavior.

For the first parallel-K candidate, 32 lanes publish 32 FP32 partials and 32
integer validity flags. An empty lane publishes zero and true. All lanes
reach one block barrier. The leader then reads the published data, combines
the partials and writes the output, or runs the lazy exact fallback. The
allocation plan and initialization proof are shared compiler components.
The phase proof must connect these components to actual Store, barrier and
Load events. The initial plan materializes complete owners; compact larger
launches need a later extension.

## Bound a reordered reduction tree

[RoundedReductionTree.v](../src/analyses/base/RoundedReductionTree.v) proves an integer
error bound for any finite binary reduction tree. Its leaves retain original
product units. Each join supplies a local rounding inequality. A permutation
preserves the exact sum and sum of absolute products. The theorem then shows
that FP32 tree accumulation fits the FP16 accumulation allowance for those
original terms.

For example, the original order can be `[1, 16777216, 1]`. A tree can first
combine the two ones, then add 16777216. The generic proof uses the original
sum and norm across both orders. The pass must derive each local inequality
from the actual floating instruction, prove finite headroom and account for
the final FP16 Store. An abstract tree bound alone does not establish complete
kernel acceptance.

Run the combined constructor examples with:

```sh
make owned-dot-constructor-regression
```

## Build the context from the admitted original source

[NestedHalfDotContextObserver.v](../src/domains/halfdot/NestedHalfDotContextObserver.v)
constructs ordered operand observations for every active original output.
[NestedHalfDotContextStores.v](../src/domains/halfdot/NestedHalfDotContextStores.v)
connects each observation to its reached original Store and physical FP16
address. [NestedHalfDotCompiledContext.v](../src/domains/halfdot/NestedHalfDotCompiledContext.v)
then constructs the numerical context for the selected existing policy.

For example, the source has one row, 16 columns and a reduction count of 256.
The existing input contract admits its buffers and count. The source checker
finds the dot site and checks zero lower bounds, unit steps, the FP32 zero
seed and the output Store pitch. The compiled constructor derives 16 unique
output slots. For each slot, it derives 256 ordered raw FP16 operand pairs
from the actual original prefix. Those operands include FP16 dequantization
rounding. Their integer products determine the original norm.

The caller supplies buffers and scalar arguments. The compiler derives the
source execution, operand list, count, norm and complete output coverage.
The static site, controls and Store objects belong to the compiled proof
constructor. A public request cannot supply a different norm or output list.

A NaN or infinity operand makes the original finite guard false. The existing
selected limit is then zero. The candidate must preserve the corresponding
original behavior. An empty reduction has count zero, norm zero and a true
finite guard. Original output cells can begin uninitialized; actual stores
establish their values.

This observer runs in host or proof machinery. It can recover original row
and column memories by executing the modeled original source. The native
candidate fast path executes its generated instructions. The diagnostic
context functions can recompute the observer on separate slot requests. A
host cache is a later improvement.

The initial context checker accepts a rank-one identity FP16 output and a
literal column pitch checked against the actual source body. It supports the
existing exact, FP16 and FP32 dot profiles. The MMA profile requires its own
context constructor.

## Connect the tree bound to actual floating instructions

[FloatingReductionTree.v](../src/analyses/numerics/FloatingReductionTree.v)
records actual FP16 operand extensions, FP32 multiplies and FP32 adds.
Each leaf is an executed product. Each join is an executed add with finite
headroom. The shared theorem derives the integer rounding trace from these
instructions, then applies the reordered-tree bound. It also accounts for
the actual final FP16 truncation.

For example, three original products can be partitioned as `[1]` and `[1,1]`.
The candidate computes the two-product subtree and joins it with the other
product. The theorem relates the actual stored candidate value to the
original ordered FP32 fold and FP16 Store. Its error uses the original count
and sum of absolute products, through the existing FP16 policy.

The pass must derive its partition permutation, finite headroom, actual local
execution and complete output stores. It must also account for zero seeds
and empty lanes. The present nonempty tree has one fewer join than products.
An empty reduction uses the original zero result. Publication, all-schedule
completion, owned-stage preparation and public pass registration are separate
compiler obligations.

Run both integrated example groups with:

```sh
make nested-context-tree-regression
```

## Carry local arithmetic through complete output stores

A dot-product theorem gives a relation between two scalar results. The
compiler must carry that relation through the actual stores for all outputs.
[PairedOutputStoreLoop.v](../src/domains/halfdot/PairedOutputStoreLoop.v) supplies this
induction for a unit-step output loop.
[PairedRectangularOutputLoop.v](../src/domains/halfdot/PairedRectangularOutputLoop.v)
extends it to row and column loops.

Consider an output buffer with two rows and 16 columns:

```mlir
scf.for %row = %zero to %rows step %one {
  scf.for %column = %zero to %columns step %one {
    %value = /* original or transformed dot */
    %row_base = arith.muli %row, %columns : index
    %index = arith.addi %row_base, %column : index
    memref.store %value, %output[%index] : memref<?xf16>
  }
}
```

After each store, the shared proof retains the numerical relation for the
processed output slots, their defined source bytes, unchanged allocation
headers and a memory frame outside those slots. The row proof derives complete
row-major coverage. The source and candidate can use different execution fuel.
Output bytes may be uninitialized before the first store.

The internal `paired_output_store_constructor` is the local law that a
registered pass must prove for its generated body. It covers every reached
iteration and actual source/candidate execution. The public API has no field
for this law. The concrete local constructor and decoded outer-body assembly
are still being connected to the pass catalog.

Previous output stores can make the two memories differ. For a dot whose
inputs are direct function parameters, the existing contract can establish
that each input allocation is disjoint from the output allocation.
[DirectParameterReadFraming.v](../src/analyses/memory/DirectParameterReadFraming.v)
checks the read origins and derives their allocation identities.
[ProcessedOutputReadFraming.v](../src/domains/halfdot/ProcessedOutputReadFraming.v)
then derives equal source-input reads across the two processed memories.
These checks use the existing allocation contract and actual parameter
bindings. A caller supplies no read-framing callback.

[CanonicalGuardedDotStore.v](../src/numerics/CanonicalGuardedDotStore.v) connects
actual FP16 stores to the memory observation. The arithmetic endpoint is in
[CanonicalGuardedDotStoreNumerics.v](../src/numerics/output/CanonicalGuardedDotStoreNumerics.v).
[CompiledHalfDotSlotBudget.v](../src/domains/halfdot/CompiledHalfDotSlotBudget.v) derives
the equality between each original context recipe and that reached dot's
local numerical budget. A norm of zero in a request cannot replace the
actual original operand norm. A finite product above the native guard cap
still has an original-source budget; the candidate takes the exact fallback.

## Prepare compiler-owned launches and publish partials

[OwnedEntryBindings.v](../src/analyses/correspondence/OwnedEntryBindings.v) checks the actual
scratch entry types and attribution bindings.
[OwnedSourcePreparation.v](../src/framework/OwnedSourcePreparation.v) builds a
separate preparation path for a candidate with static owned scratch. It keeps
the original caller values and allocation table. The compiler derives the
complete launch participants and fresh per-block scratch instances.

For example, a candidate can declare one 32-element FP32 buffer and one
32-element i32 buffer per block. The declarations require 256 bytes per
block. Scratch begins with undefined bytes. The same static plan works for
every caller allocation table permitted by the original contract. Source
signature equality transports that caller domain to the prepared candidate.
Native binding checks the selected kernel, target, launch shape, digest and
resource receipt, then preserves the actual prepared invocation. A different
digest, symbol or target is refused.

The first parallel reduction uses this phase sequence:

```text
Each lane: compute readonly local partial and validity flag.
Each lane: store its FP32 partial and i32 flag in its own two words.
All lanes: arrive at one unconditional block barrier.
Leader:    read all published words, reduce, then store the output
           or execute the complete original fallback.
```

[OwnedBlockLocalAdmission.v](../src/analyses/admission/OwnedBlockLocalAdmission.v) uses
ordinary instruction admission for the readonly local region and its typed
two-value result. [ScopedWordPublication.v](../src/analyses/publication/ScopedWordPublication.v)
and [OwnedBlockWordPublication.v](../src/analyses/publication/OwnedBlockWordPublication.v) derive
actual word-store totality and initialized bytes from owned scratch bindings.
[BlockPhaseExecution.v](../src/analyses/collective/BlockPhaseExecution.v) connects actual
lane execution, complete participant arrivals and barrier release.

The regression executes a complete 32-lane publication and leader read on
initially uninitialized scratch. It refuses reads before publication,
incomplete arrival sets and reads after scratch retirement. This finite
execution is useful validation. General source admission also needs safety,
progress and conflict ordering for every permitted interleaving. That
universal phase certificate and the complete owned-stage API integration
remain under development.

Run the integrated examples with the pinned toolchain:

```sh
make owned-phase-framing-regression
```

The validation record
binds this checkpoint to the compiler source identity. No approximate pass or
new GPU performance result is included in this checkpoint.

## Apply constructor laws on reached iterations

Source admission establishes facts on the indices that a loop reaches. For
example, a source loop from zero to `%count` needs its operand-load laws at
`0 <= index < count`. A transformation can use those facts even when its
speculative accumulator has a different type or a dead original carry has
no defined value.

[ReadonlyPrefixAdmissionFacts.v](../src/analyses/readonly/ReadonlyPrefixAdmissionFacts.v)
certifies the actual readonly prefix with the existing instruction checker.
Its reference-state theorem derives raw FP16 operands from an admitted
reference and transports the required reads to the actual changed carry.
Raw FP16 includes initialized NaNs and infinities. Numerical finiteness comes
from the executed product guard later.

[ReachedHalfDotLoopCoupling.v](../src/domains/halfdot/ReachedHalfDotLoopCoupling.v)
restricts the internal body law to reached indices. The proof-only restriction
preserves actual loop execution and original operand observation.
[ReachedGuardedDotConstructorCoupling.v](../src/domains/halfdot/ReachedGuardedDotConstructorCoupling.v)
retains the structural obligations for that range. The existing unrestricted
constructor has a proved specialization to this representation.
[ReachedGuardedHalfDotOutputNumerics.v](../src/numerics/output/ReachedGuardedHalfDotOutputNumerics.v)
then derives the complete local stored-output relation, including exact full
recomputation on guard failure.

The source contract keeps its existing domain. This range is derived from
source execution. The pass must still construct the admitted reference,
fresh names and required read facts for each reached source site. Root, row
and column prefix assembly remain compiler obligations.

## Use the shared owned-stage execution path

[OwnedSourceStage.v](../src/framework/OwnedSourceStage.v) combines static owned
preparation with the previous admitted source stage and a universal compiler
phase producer. The caller predicate is the previous source's caller predicate.
The phase producer must supply the complete phase certificate for the exact
state returned by actual owned initialization.

[OwnedStageProgram.v](../src/framework/OwnedStageProgram.v) supplies an explicit
modeled-program sum. Its legacy variant delegates to the existing program.
Its owned variant retains the target, normalized source, selector, launch,
scratch preparation, binary digest and resource receipt. Execution uses the
existing invocation engine. Results retire the actual scratch instances and
project memory onto the original caller allocations.

[OwnedStageRepresentation.v](../src/framework/OwnedStageRepresentation.v) provides
the common checked stage. [OwnedStageApi.v](../src/core/OwnedStageApi.v) uses the
same caller checker and schema for both variants. Existing stage checking and
execution have proved equality with the previous API. An owned stage's
completion theorem depends on its universal compiler phase producer.

This common internal path is available. Handles, extracted public requests,
receipts, replay and the compiler registry still use the existing registered
stages. The parallel pass must connect its concrete phase and refinement
proofs before public registration. Native compiler/target refinement retains
its existing separate obligation.

## Prove barrier structure for every schedule

[SingleBarrierControl.v](../src/analyses/collective/SingleBarrierControl.v) checks one
unconditional top-level barrier with no nested barriers. Before publication,
each lane retains that pending barrier or waits at its exact occurrence.
[SingleBarrierCollective.v](../src/analyses/collective/SingleBarrierCollective.v) proves
this invariant for every reachable execution schedule. An actual complete
block release advances the participants from generation zero to generation
one and resumes the barrier-free suffix.

[BarrierViews.v](../src/analyses/collective/BarrierViews.v) and
[CollectiveBarrierViews.v](../src/analyses/collective/CollectiveBarrierViews.v) preserve
descriptor facts through ordinary steps, saved wait controls and release.
[SingleBarrierInitialization.v](../src/analyses/collective/SingleBarrierInitialization.v)
derives the initial facts from actual owned initialization and the existing
caller contract. Every reachable state therefore has uniform waits and
injective layouts. Positive structural rank also rules out infinite
successful action sequences.

These statements hold for arbitrary schedules and multiple blocks. A finite
execution can still stall if a pending load reads undefined scratch. Full
phase admission must also derive typed safety, progress, word initialization,
frontier independence and conflict ordering. A barrier inside a loop or
conditional is outside this initial template and is refused.

## Derive headroom and account for zero seeds

[FloatingReductionHeadroom.v](../src/analyses/numerics/FloatingReductionHeadroom.v)
derives each actual FP32 join's overflow headroom from an enclosing original
count and norm. The child terms and join count must fit that envelope. The
same construction derives headroom for final FP16 truncation. The pass uses
the existing product cap and count limit to establish the guards.

A local lane starts with FP32 positive zero. Its first product therefore
executes an add with zero. An empty lane publishes zero, which can also be
added by the leader. The seeded trace records these actual additions and
proves that they preserve integer product units. They add no rounding joins
to the error count. Signed-zero bit patterns can differ under the selected
numerical relation. Exact fallback preserves the original result.

A nonempty reduction with `K` products retains `K-1` rounding joins after
these zero additions. An entirely empty reduction uses the original zero
result. The stored-output theorem includes actual FP16 truncation and relates
the candidate to the original ordered FP32 fold under the existing FP16
budget.

## Partition original terms among lanes

[StridedReductionPartition.v](../src/analyses/base/StridedReductionPartition.v)
constructs stable lane buckets from the original indexed term list. For 32
lanes and 256 terms:

| Lane | Original term indices |
| --- | --- |
| 0 | 0, 32, 64, 96, 128, 160, 192, 224 |
| 1 | 1, 33, 65, 97, 129, 161, 193, 225 |
| 31 | 31, 63, 95, 127, 159, 191, 223, 255 |

The combined index lists contain every original index exactly once. Each
lane keeps source order. The corresponding term lists form a permutation of
the original terms and preserve their exact sum and norm. Each lane's count
and norm are bounded by the original count and norm. Duplicate product values
retain their separate indexed occurrences.

For 33 terms, lane zero has indices 0 and 32; all other lanes have one term.
For 17 terms, lanes 17 through 31 are empty. The same construction covers
these partial rounds. A positive lane count is required.

The actual local-loop trace must still be connected to these indexed buckets.
Static list coverage alone does not establish candidate execution or output
correctness. The complete phase, local arithmetic, original source focus and
paired stores provide the other pass obligations.

Run this integrated group with the pinned toolchain:

```sh
make universal-phase-tree-regression
```

The validation record
records the final compiler identity and checks. Public approximate pass
registration and new GPU timing remain pending.

## Connect actual local reductions to the source partition

A parallel reduction divides the original term list across lanes. The compiler
must connect the actual instructions in each lane to that original list. The
shared modules now provide the local execution and partition parts of this
connection. Complete phase admission and leader arithmetic remain assembly
work.

Consider a source dot with 67 terms and 32 lanes. Lane 1 executes indices
`[1, 33, 65]`. Lane 31 executes `[31, 63]`. An output with 17 terms gives lane
31 an empty list. The generated local body retains the original readonly
operand prefix and uses these actual instructions:

```text
partial = +0.0 : f32
valid = true : i1
for k = lane to K step 32 (partial, valid):
    lhs, rhs = original FP16 operand prefix at k
    left = extend lhs to f32
    right = extend rhs to f32
    product = multiply.rn left, right
    within_range = ordered(-128.0 <= product <= +128.0)
    next_valid = valid AND within_range
    next_partial = add.rn partial, product
    yield next_partial, next_valid
```

[FP32LocalSyntax.v](../src/analyses/halfdot/FP32LocalSyntax.v) constructs the actual
structured `For` and two-carry body.
[FP32LocalExecution.v](../src/domains/halfdot/FP32LocalExecution.v) and
[FP32LocalFor.v](../src/domains/halfdot/FP32LocalFor.v) extract its actual operands,
products, guard results, additions and returned values. The body preserves
memory. A failed product guard stays false. Loads retain raw FP16 bits,
including NaNs, infinities, signed zero and subnormal values.

The actual loop trace gives three index facts: the first index, the stride,
and the final stop. [StridedReductionIteration.v](../src/analyses/execution/StridedReductionIteration.v)
and [ActualLaneIndices.v](../src/analyses/halfdot/ActualLaneIndices.v) use all three facts
to identify the exact source bucket. For example, three completed iterations
from 1 with stride 32 and upper bound 67 give exactly `[1, 33, 65]`. Two
iterations cannot provide the final-stop fact for this example.

[ActualLoopSourceLookup.v](../src/domains/halfdot/ActualLoopSourceLookup.v) retains the
immutable original operand pair at every actual sample. The compiler supplies
this identity through the original-prefix transport proof. Then
[ImmutablePartitionCorrespondence.v](../src/analyses/halfdot/ImmutablePartitionCorrespondence.v)
and [ActualHalfProductPartition.v](../src/analyses/halfdot/ActualHalfProductPartition.v)
connect the actual lane lists to the original indexed list. Coverage,
uniqueness and stable lane order follow from the shared partition theorem.
The caller supplies ordinary values and allocation facts.

A true collective guard has a further result.
[ActualHalfProductPartitionNumerics.v](../src/analyses/numerics/ActualHalfProductPartitionNumerics.v)
derives finite original operand products and the product cap from the actual
lane guards. It preserves the original term count, sum and absolute sum.
Each lane's count and norm are bounded by the original list. These facts
supply the arithmetic headroom proof.

[FP32LocalArithmetic.v](../src/analyses/numerics/FP32LocalArithmetic.v) produces the
actual seeded FP32 reduction tree. Three products have two rounding joins;
the first addition from positive zero adds no rounding join to the bound.
An empty lane returns actual positive zero with a true flag. It has an empty
term list. The complete leader proof must preserve this empty-list meaning
when it adds published partials.

## Derive local progress up to scratch publication

A local runtime trace describes a successful execution. Complete admission
also requires progress for every caller accepted by the original contract.
[ReadonlySuffixSafety.v](../src/analyses/readonly/ReadonlySuffixSafety.v) provides a shared
residual safety proof for checked readonly value regions.

Its internal certificate retains the checked body, exact result types and
identifiers, saved environment and publication suffix. Every active local
step preserves memory and typed admission. Every emitted local access is a
read. A structural rank proves finite execution to the suffix with the
actual typed result bindings. The regression includes a nested FP32/i32
region and an empty partition.

The current suffix constructor uses `ResumeBranch`. A generated local `For`
uses `ResumeLoop`; its terminal-loop constructor is being assembled with the
complete publication phase. Own-slot stores, initialized scratch words at
release, leader reads, frontier independence and conflict order must also
be proved. The phase producer must cover the complete generated launch.

## Construct reached original-prefix facts

The original operand prefix can run after earlier approximate output stores.
[ProcessedOutputInitialization.v](../src/domains/halfdot/ProcessedOutputInitialization.v)
proves that both memories still extend the original initialized inputs.
Previously processed outputs can differ. Future output bytes can remain
undefined.

[HalfDotReferenceAdmission.v](../src/domains/halfdot/HalfDotReferenceAdmission.v) checks
the original prefix with a reached induction index and a positive-zero FP32
reference carry. It derives defined raw FP16 operands. If the prefix does
not read the carry, its actual source carry can be exceptional. The operands
retain their original bits.

[RuntimeResultReadFrames.v](../src/analyses/execution/RuntimeResultReadFrames.v) preserves
bindings outside actual result identifiers, including absent bindings.
[GuardedDotCouplingAdmission.v](../src/domains/halfdot/GuardedDotCouplingAdmission.v)
combines these facts with source parameter provenance, existing separation
and processed-slot framing. It constructs the complete internal reached
coupling record from static checks and source admission facts.

The concrete source constructor must still derive the reached parent model,
read/result environment agreement and actual outer callbacks. Parallel
execution also needs context transport for the original Global loads.
These are compiler proof obligations. They do not extend the caller schema.

## Bind numerical candidates to compiler-owned execution

[NumericalExecutionPass.v](../src/framework/NumericalExecutionPass.v) lets a numerical
candidate use the common checked execution representation. It derives the
caller domain from actual parameters. An owned candidate retains its actual
preparation, phase producer, scratch retirement and caller projection.
Existing numerical candidates embed with the same stage and budget.

[NumericalExecutionRecipe.v](../src/framework/NumericalExecutionRecipe.v) composes the
existing first-order recipes against the immutable original source context.
For two accepted steps, the complete candidate budget is the sum of the
step budgets. The selected policy still limits that sum.

[NumericalExecutionBinding.v](../src/core/NumericalExecutionBinding.v) binds the
candidate to its modeled program and checked resource receipt. Accepted
resources and stage admission give a complete modeled execution. A completed
bound outcome, or a successful common API execution, satisfies the proved
observation bound relative to the original admitted source.

The public numerical handle, catalog, extraction and replay still use the
legacy representation. Their next integration will use this common layer.
No new approximate pass or latency result follows from these shared modules
alone. The default remains `fp16-rounded-dot/v1`; MMA remains a separate
opt-in policy.

## Bind owned publication and leader arithmetic

A parallel dot product needs an execution proof and a numerical proof. The
execution proof establishes safe access and completion. The numerical proof
connects the actual products and additions to the original source output.
The shared interfaces keep these two obligations explicit.

For example, a candidate can assign one block to each output and distribute
K across 32 lanes:

```text
lane = gpu.thread_id x
partial, valid = for k = lane; k < K; k += 32:
    product = original FP16 operand computations, extended and multiplied in FP32
    valid = valid AND (-128 <= product AND product <= 128)
    partial = FP32_add(partial, product)
flags[lane] = extend_unsigned(valid)
partials[lane] = partial
gpu.barrier
if lane == 0 AND this output is active:
    sum, all_valid = fold the 32 published partials and flags
    if all_valid:
        result = truncate_to_FP16(sum)
    else:
        result = recompute the complete original ordered FP32 dot from +0
    store result
```

The scratch arrays start without initialized bytes. A lane publishes its own
FP32 partial and integer flag. [OwnedPublishedWordArray.v](../src/analyses/publication/OwnedPublishedWordArray.v)
derives the exact descriptors from owned storage. [LanePublicationControl.v](../src/analyses/vector/LanePublicationControl.v)
follows the actual local loop and two stores to the barrier. The completion
regression constructs a real accepted entry environment before it applies
the universal theorem. [BlockPhaseOrdering.v](../src/analyses/collective/BlockPhaseOrdering.v)
orders conflicting events across a complete block publication.

[LeaderFlags.v](../src/analyses/halfdot/LeaderFlags.v) connects the actual integer flag
operations to Boolean conjunction. [PublishedLeaderReads.v](../src/domains/halfdot/PublishedLeaderReads.v)
connects actual scratch reads to their stored raw values. [LeaderPartialArithmetic.v](../src/analyses/numerics/LeaderPartialArithmetic.v)
counts original product leaves and FP32 additions. Empty lanes contribute
zero units. [ActualLeaderCoupling.v](../src/analyses/numerics/ActualLeaderCoupling.v)
connects those local traces to the complete original term partition.
[ActualPublishedOutput.v](../src/numerics/output/ActualPublishedOutput.v) proves the
FP16 output bound. [LeaderExactFallback.v](../src/domains/halfdot/LeaderExactFallback.v)
keeps the full original ordered fallback, including exceptional operands.

[CapacityDotHeadroom.v](../src/analyses/halfdot/CapacityDotHeadroom.v) selects a product
cap from the static source capacity and derives FP32 accumulation and FP16
output headroom. At 256 terms it selects 128. At 4096 terms it selects eight.
The runtime product checks retain exact fallback. These bounds need no extra
caller premise. [CappedDotHeadroom.v](../src/analyses/halfdot/CappedDotHeadroom.v) retains
the earlier fixed-cap lemmas. See the [capacity guide](CAPACITY_DEPENDENT_DOT_GUARDS.md).

## Derive the generated entry from the source

A generated entry retains original parameters and adds GPU identity values
and owned scratch views. [OwnedOriginalEntryAgreement.v](../src/analyses/correspondence/OwnedOriginalEntryAgreement.v)
derives agreement from the actual owned initialization and checked identity
prefix. The check also preserves original result identifiers that are still
unbound. It rejects a generated identifier that collides with those results.

[NestedOriginalParentAdmission.v](../src/domains/halfdot/NestedOriginalParentAdmission.v)
derives the reached original parent from the admitted source.
[PairedPurePrefixAdmission.v](../src/analyses/admission/PairedPurePrefixAdmission.v) compares
actual root, row, and output setup across source and candidate environments.
[ReadonlyGlobalPrefixContext.v](../src/analyses/readonly/ReadonlyGlobalPrefixContext.v)
derives Global load provenance from direct original parameter views. This
permits source computations to run in a physical thread context.

The complete collective certificate must also preserve published words while
other lanes advance, establish readable scratch after release, admit the
actual leader/output branch, and separate other blocks' input reads and
output writes through the original caller contract. These obligations remain
open for the generated parallel-K pass.

## Use the common numerical handle and catalog

[NumericalExecutionHandle.v](../src/framework/NumericalExecutionHandle.v) retains the
immutable original source, context, selected policy, and accumulated recipe.
A transition must prove that its complete budget fits that selected policy
for every original allowed caller and observed output. Exact steps add zero.

[NumericalExecutionCatalog.v](../src/framework/NumericalExecutionCatalog.v) binds
compiled constructors to immutable pass descriptions. Apply and replay reject
unknown or stale requests. Legacy exact constructors operate only on the
stages covered by their existing proofs.

[NumericalExecutionApi.v](../src/core/NumericalExecutionApi.v) supplies the common
internal apply, replay, input-check, execution, resource-check, and receipt
operations. An owned receipt describes the actual owned launch shape. The
modeled outcome retires scratch and projects caller-visible memory before
numerical acceptance. Receipts contain finite data; they contain no trusted
proof callback.

The shared nested original-source context constructor derives complete output
coverage from admitted source execution. The concrete initializer now checks
and connects the actual original dot to this constructor. Extracted public
bindings and approximate pass registration remain open.
The validation record
records this shared checkpoint. It contains no new GPU latency measurement.

## Emit the parallel-dot program

[ParallelHalfDotRewrite.v](../src/analyses/halfdot/ParallelHalfDotRewrite.v) constructs a
candidate from a checked original nested half-input dot. For a 32-lane block,
its control flow is:

```text
original root setup
row = block_id.y; original row setup
column = block_id.x; original output setup
(partial, valid) = for k = thread_id.x .. K step block_dim.x:
    product = original half-input product(k)
    valid = valid and (-128 <= product <= 128)
    partial = partial + product
partials[thread_id.x] = partial
flags[thread_id.x] = unsigned_cast(valid)
barrier
if thread_id.x == 0 and row < vectors and column < columns:
    (sum, all_valid) = read and combine every published lane
    value = if all_valid:
        truncate_to_half(sum)
    else:
        complete_original_ordered_dot_from_positive_zero()
    original_output_store(value)
```

Every capacity participant publishes before the barrier. The source admission
must therefore establish that these speculative readonly loads are safe.
The output guard runs after release. Its false branch has no output store.
The fallback retains the source's exceptional-value behavior and full caller
domain, including empty reductions.

[NormalizedPrinter.v](../src/emit/NormalizedPrinter.v) emits checked Workgroup
memrefs, all GPU identity axes, barriers, and void `scf.if` branches with
stores. [LeaderDecodedFor.v](../src/domains/halfdot/LeaderDecodedFor.v) follows the
actual emitted leader loop. [LeaderGuardedDispatch.v](../src/domains/halfdot/LeaderGuardedDispatch.v)
follows the actual collective flag and selected branch.

[ReadonlyAllocationLocalTransport.v](../src/analyses/readonly/ReadonlyAllocationLocalTransport.v)
transports each original input load using agreement on its own allocation.
[OriginalInputOutputEvents.v](../src/analyses/correspondence/OriginalInputOutputEvents.v)
derives input/output event separation from the admitted original parameters.
Prior approximate output writes can then coexist with the unchanged source
input observations. Output allocations can start without initialized bytes.

The production emission passes the pinned parser. It matches the privately
lowered PTX candidate, which uses 46 registers and 256 Workgroup bytes with
zero stack or spills. Complete collective admission and the public numerical
transition remain necessary before an accepted GPU benchmark.
The validation record
contains these static and formal checks. It contains no GPU latency result.

## Initialize the original-source context

[NestedHalfDotSiteCertification.v](../src/domains/halfdot/NestedHalfDotSiteCertification.v)
checks the actual original dot path and output store. The accepted form starts
from positive zero, widens half operands, multiplies them in FP32, accumulates
in source order, and truncates the result to half before the original store.
The check rejects a changed seed, product, truncation, store, or site path.

[NestedHalfDotContextInitialization.v](../src/domains/halfdot/NestedHalfDotContextInitialization.v)
combines those checks with admitted nested controls and stores. For example,
our AWQ fixture has the original reduction at path `[13, 2, 8]`, 16 columns,
and output argument 4. For each original allowed caller and output slot, the
shared context derives the reduction count, exact product norm, and finite
operand guard. With K equal to zero, each active output has a zero count and
norm. With zero vectors, there are no output slots. Nonfinite operands select
the exact fallback recipe.

```text
admitted immutable source + selected policy
    -> check original dot path and output store
    -> derive nested controls and output-slot coverage
    -> initialize exact stage and RecipeZero
    -> apply compiled numerical catalog entries
    -> retain context, policy, recipe, generation, and source in receipt
```

[NestedExecutionGateway.v](../src/numerics/registry/NestedExecutionGateway.v) supplies
the compiled internal catalog for this handle. Its current entries lift
existing exact constructors. Replay reconstructs each step from the original
source. This initializer accepts the existing exact, FP16, and FP32 policies.
MMA needs its separate approved context and transition; the ordinary dot
initializer refuses it.

[OwnedPostDispatch.v](../src/analyses/correspondence/OwnedPostDispatch.v) checks the actual
post-barrier scalar guard and void branches. Given complete actual publication,
[PublishedAdmissionUpgrade.v](../src/analyses/publication/PublishedAdmissionUpgrade.v)
derives readable scratch facts.
[BooleanGuardProvenance.v](../src/analyses/boolean/BooleanGuardProvenance.v) derives
physical lane-zero ownership from the actual conjunction and equality steps.
Original output and scratch bytes can start uninitialized.

The validation record
contains the proof build and 86 new examples. The public API now retains this checked context for supported FP16 and FP32
nested-dot sessions. Complete collective execution and the proved approximate
transition remain necessary before native performance measurements.

## Inspect a checked numerical session

Select the numerical profile when you create the public session. For the
existing AWQ source, the compiler derives and retains the original dot context:

```python
from bench.problems.awq_gemv.suite import load
from kcert import Session

source, contract, witness = load()
s0 = Session(
    source,
    contract,
    witness=witness,
    target="a100@v0",
    device="docs-a100-test",
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
)
stage = s0.stages()[0].id
s1 = s0.lower(stage, "loop.map_output_folds", at=[13], groups=1, block=32)
emission = s1.emit_one(stage)
recipe = s1.recipe()
```

The dot path is derived from the immutable source. The handle retains its
source context when an exact pass changes the current program. An exact pass
adds a zero recipe; composition retains the addition in the receipt. The
selected limit remains the original profile's guarded dot bound. A fresh
session reconstructs these values during replay. A changed context, selected
limit, catalog, policy, generation, or source binding fails replay.

The common catalog currently contains exact constructors. The `execution`
receipt is present when the ordinary nested-dot context check succeeds for
FP16 or FP32. Other supported exact sessions retain their existing API path.
The approved MMA profile uses its existing exact path until its separate
source context and approximate transition are complete.

[ExecutionEvidenceApi.v](../src/core/ExecutionEvidenceApi.v) checks compact caller
initialization evidence for both existing and compiler-owned stages. The
soundness theorem derives the original caller conditions from that evidence.
Existing reference execution retains its fuel bound. An admitted owned stage
uses its proved collective scheduler and projects caller memory after scratch
retirement. The API supplies no external semantic proof callback.

## Derive initial owned memory facts

[OwnedArgumentAdmission.v](../src/analyses/admission/OwnedArgumentAdmission.v) transports
each original argument's admission facts through actual owned initialization.
The target memory can contain fresh scratch allocations. Agreement on the
argument's own allocation preserves its bounds, permissions, and required
initialized input bytes.

[OwnedAttributionAdmission.v](../src/analyses/admission/OwnedAttributionAdmission.v) derives
scratch facts from checked rank-one attribution layouts and the actual owned
allocation. For the canonical 32-lane candidate, the additions are:

```text
partial scratch: FP32[32], readable=false, writable=true
flag scratch:   Store32[32], readable=false, writable=true
```

The complete initial-member constructor combines the unchanged caller
contract, executable parameter and attribution fact derivation, successful
owned initialization, and actual pool membership. It derives the member's
full admission environment. The caller output and scratch bytes can remain
uninitialized. Publication supplies readable scratch facts after the barrier.

[PrimitivePrefixAdmissionControl.v](../src/analyses/admission/PrimitivePrefixAdmissionControl.v)
checks and follows actual setup instructions.
[PrimitivePrefixIdentityFrame.v](../src/analyses/prefix/PrimitivePrefixIdentityFrame.v)
tracks the actual physical thread-ID writer and rejects a substitute or
conflicting result.
[PurePrefixControlHistory.v](../src/analyses/prefix/PurePrefixControlHistory.v) retains
actual scalar guard history through each step.
[PostBranchControl.v](../src/analyses/execution/PostBranchControl.v) retains branch admission,
source membership, and ownership. Concrete AWQ bindings reside in regression files. The reusable post-control
factory now checks finite source/candidate data. The public parallel pass still
needs complete collective construction and numerical output coupling.

## Construct the post-barrier capability

[CanonicalPostFactory.v](../src/analyses/correspondence/CanonicalPostFactory.v) checks the actual
five-operation leader guard, its typed residual and dispatch, established
scratch facts, one-dimensional block shape, original input roles, output view,
and idle path. Its role record carries SSA identities and scratch extent.
The factory accepts the actual 32-lane candidate and an independent eight-lane
example with different identities. It refuses missing facts, a changed suffix,
wrong scratch extent or permission, an unsupported block axis, and an idle
path that stores output.

[CanonicalPostControl.v](../src/analyses/correspondence/CanonicalPostControl.v) derives the
released capability from actual publication and the retained pre-barrier
memory facts. Its step theorems derive progress, preserve the capability, and
establish physical lane-zero ownership of output events.
[CanonicalPostReadEvents.v](../src/analyses/correspondence/CanonicalPostReadEvents.v) classifies
actual loads as original input reads or scratch reads in that block.

[CanonicalParallelParentAgreement.v](../src/analyses/correspondence/CanonicalParallelParentAgreement.v)
checks generated row and column setup against the immutable source parent.
[SourceIndexWriterControl.v](../src/analyses/correspondence/SourceIndexWriterControl.v) retains a
finite checked output-index writer through actual loop/branch continuations.
Other primitive, loop, carry, and branch results cannot replace that index.
[CanonicalParallelStoreProvenance.v](../src/domains/halfdot/CanonicalParallelStoreProvenance.v)
then derives the actual Store16 address:

```text
source row_base = pitch * block_id.y
source column  = block_id.x
output_index   = row_base + column
byte_offset    = 2 * output_index
```

The original identity memref type establishes offset zero and stride one.
With grid.x equal to pitch and grid.z equal to one, the output index equals
the physical block ID. The actual slot-nine example emits a store at byte 18
and initializes only those two bytes in an uninitialized output allocation.

The validation record
contains 38 new examples and the full assumption audit. The remaining collective
factory must construct initial pool facts and apply these event laws under all
reachable schedules. Numerical coupling must also relate actual published
values to the original source and selected profile before registration.

## Compose collective and numerical evidence

[CheckedBooleanCollectiveAdmission.v](../src/analyses/boolean/CheckedBooleanCollectiveAdmission.v)
combines actual pre-barrier publication and post-barrier capabilities into a
pool invariant. Thread advances retain it. Complete arrivals permit release.
The released memory contains both published arrays, and the post factory can
read them. The pool proof establishes local safety for reachable execution.
Its internal phase assembler still requires initial-pool facts and complete
event-role evidence. The public finite constructor must derive both from the
actual owned entry and source/candidate syntax.

[OriginalOperandLocalFactory.v](../src/domains/halfdot/OriginalOperandLocalFactory.v)
checks the source reference, actual loop parent, and iteration bindings.
It derives raw operand and freshness facts for the actual local FP32 step.
[OriginalOperandForCoupling.v](../src/domains/halfdot/OriginalOperandForCoupling.v)
follows its complete loop trace. [OriginalOperandReconstruction.v](../src/analyses/halfdot/OriginalOperandReconstruction.v)
reconstructs the original ordered samples from the indexed collector.

[PublishedParallelPolicy.v](../src/numerics/output/PublishedParallelPolicy.v)
derives the FP16 policy bound from actual published values and successful
guards. The original source guard tests finiteness. The candidate guard also
requires each product to have magnitude at most 128. A finite source can fail
that stricter guard and take exact fallback. Reserving the conservative source
policy bound still permits the fallback's zero actual error.

[ParallelOutputRefinementAssembly.v](../src/core/ParallelOutputRefinementAssembly.v)
assembles a raw numerical step from complete reference/candidate outcomes,
header preservation, byte framing outside observed outputs, and per-slot
numerical relations. [GuardedFP16ExecutionAssembly.v](../src/framework/GuardedFP16ExecutionAssembly.v)
adds recipe meaning and policy containment for a proved step. Their semantic
premises are internal compiler obligations. A registered pass must derive them
through its finite checker.

A zero accumulated numerical recipe supplies a zero error bound. It does not
supply byte equality: numerical equivalence can permit signed-zero changes
and arithmetic NaNs with different bits. Applying the first approximate pass
after exact passes requires retained exact-stage refinement evidence. That
bridge must relate the current admitted stage to the immutable original source.

## Derive caller-bound output budgets

[OutputBudgetApi.v](../src/core/OutputBudgetApi.v) supplies a checked finite query:

```text
inputs:  retained source context, current handle, compact caller evidence
outputs: each observed slot, accumulated contribution, selected limit
check:   contribution <= selected limit
```

The query evaluates both recipes from the original caller and source-derived
count, norm, and guard. Its proofs establish successful evaluation, nonnegative
contribution, exact slot coverage, and containment for every accepted caller.
Missing initialized input bytes or an out-of-domain caller cause refusal.
Zero terms give a zero limit. An empty batch has no observed output slots.
The current exact catalog has a zero contribution under either ordinary dot
profile. Public wire export is available through `output_budgets`. Native
approximate comparison remains further integration work.

## Construct the finite owned entry

[OwnedBooleanEntryFactory.v](../src/analyses/boolean/OwnedBooleanEntryFactory.v) checks the
actual scratch declarations, parameter identities, block axes, dense layouts,
attribution-derived facts, and tracked identity freshness.
[OwnedBooleanCollectiveInitialization.v](../src/analyses/boolean/OwnedBooleanCollectiveInitialization.v)
uses actual argument attachment and owned initialization to derive the initial
mixed pool. The original argument contract supplies its memory requirements.
The scratch allocations start writable with uninitialized bytes. Their
allocation headers permit reads. Actual publication initializes the bytes used
by the post region. Output storage can remain uninitialized at entry.

[OutputWriterSetupBridge.v](../src/domains/halfdot/OutputWriterSetupBridge.v) retains the
source writer through the full generated setup. [CallerProjectionTraceFrames.v](../src/analyses/correspondence/CallerProjectionTraceFrames.v)
projects actual traces to caller headers and outside-output bytes.
[ActualOutputEventValues.v](../src/analyses/correspondence/ActualOutputEventValues.v) derives actual
stored half bits and retains them through later disjoint events.

## Query the checked output budget

```python
from bench.problems.awq_gemv.suite import load, make_caller
from kcert import Session

source, contract, witness = load()
s0 = Session(
    source,
    contract,
    witness=witness,
    target="a100@v0",
    device="docs-a100-test",
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
    request_timeout=180,
)
stage = s0.stages()[0].id
budgets = s0.output_budgets(stage, make_caller(0, 1))
assert len(budgets["slots"]) == 16
assert all(slot["contribution_units"] == "0" for slot in budgets["slots"])
assert all(slot["selected_limit_units"] == "0" for slot in budgets["slots"])
```

Each slot contains format, allocation identity, byte offset, unit exponent,
accumulated contribution, and selected limit. Offsets and budgets use decimal
strings to preserve arbitrary proof integers. A half unit is 2^-24. The schema
is `kcert.checked-output-budgets/v1`; source, candidate, and profile bindings are
part of the result. Replay reconstructs the same result for the same caller.

[CachedNestedOutputBudgetApi.v](../src/core/CachedNestedOutputBudgetApi.v) computes
the original operand observer once and reuses its observations for all slots.
Its correspondence theorem proves equality with the generic source-context
query for every input. Its implementation shares the same checked caller,
original source, selected profile, and current recipe.

The selected limit is the profile allowance. The contribution records what
accepted passes have used. The current exact catalog has contribution zero,
even when its selected limit is positive. Native validation must use the
contribution when an approximate pass is accepted. Selecting a profile alone
leaves existing exact native comparisons unchanged.

Reference evaluation runs with bounded interface fuel. The current serial helper
permits up to one million steps and retains a configurable request timeout.
These resource controls apply to the CPU reference tool. Formal stage completion
continues to cover every original-contract input. No GPU timing includes these
reference calculations.

## Construct complete collective admission

[OwnedBooleanPhaseFactory.v](../src/domains/halfdot/OwnedBooleanPhaseFactory.v) combines finite
entry checks, the two-word publication protocol, the checked post region,
the original source writer, and the output contract. It constructs a
`phase_source_certificate` for the actual initialized pool. The certificate
establishes progress, complete participation, independent memory accesses,
valid views, and ordered publication for every allowed caller.

For AWQ GEMV, every physical lane publishes its FP32 partial and boolean word.
Every lane then reaches the barrier. The active lane-zero participant runs the
leader region after release. Checked output roles identify its one output
address. [SelectedCanonicalControl.v](../src/analyses/execution/SelectedCanonicalControl.v)
retains the actual row and column bounds through the leader and fallback loops.
An empty batch has no output memory events.

The shared factory supplies the semantic launch proof. A pass constructor uses
finite checks to apply it to the generated program. The caller contract keeps
its original domain, including empty reductions and writable output storage
whose initial bytes are unspecified.

## Retain exact refinement through the numerical gateway

An exact transformation preserves the original source observations. The
numerical execution handle now retains this proof as an optional tag in
[TrackedExecutionHistory.v](../src/framework/TrackedExecutionHistory.v). Initialization
creates the tag. Each accepted exact step preserves it. A numerical step clears
it and retains the checked output budget recipe.

[ExactStageOutcomeTransport.v](../src/framework/ExactStageOutcomeTransport.v) uses this
exact history to move an original-source numerical theorem to the current
source stage. This permits an approximate pass to follow earlier exact mapping,
FMA, or loop changes. Its numerical relation still uses the original source
operands, count, guard, and observation slots.

The public interface uses
[DefaultTrackedNestedGateway.v](../src/numerics/registry/DefaultTrackedNestedGateway.v).
Its apply, replay, refusal, catalog, receipt, and budget-query projections are
proved equal to the existing interface for the current exact entries. The
`numerical_evidence.refinement` field is derived from the retained proof:

```python
compiler = Compiler(source, contract, witness, device="docs-a100-test",
                    numerical_policy="fp16-rounded-dot/v1")
assert compiler.description["numerical_evidence"]["refinement"] == "exact-source-stage"
compiler.apply(compiler.propose("loop.map_output_folds", [13], integers=[1, 32]))
assert compiler.description["numerical_evidence"]["refinement"] == "exact-source-stage"
```

Selecting a profile keeps this exact evidence. A future accepted numerical
entry will report `numerical-source-stage`. Its native comparison must use the
caller-bound accumulated contribution returned by `output_budgets`.

The current default catalog contains the existing exact entries. The internal
[TrackedOriginalCatalogAssembly.v](../src/core/TrackedOriginalCatalogAssembly.v)
connects a checked candidate and its original-source output law to the tracked
transition. Public registration still requires a concrete finite constructor
that derives the complete numerical output law. Internal theorem arguments
remain part of the prover implementation.

The first parallel-K constructor builds from the retained original source.
Its exact history proves that this candidate is also a valid step from the
current exact stage. The construction can replace earlier exact rewrites.
Later optimization applies to the resulting owned stage. Support for a
current-source construction requires a checked syntax and operand
correspondence with the retained original context.

## Connect source stores to final observations

[OriginalSerialFinalValues.v](../src/domains/halfdot/OriginalSerialFinalValues.v) proves
that the half value stored by a reached original dot remains in its output
slot after the remaining source iterations. The row-major output coordinates
make all later stores disjoint from that slot.
[OriginalSerialOutcomeBridge.v](../src/domains/halfdot/OriginalSerialOutcomeBridge.v)
connects this actual source evaluation to every complete serial source-stage
outcome. Headers and all bytes outside the output range are retained.

The shared candidate proof now has three parts:

1. [CheckedBooleanOrdinaryPublication.v](../src/analyses/boolean/CheckedBooleanOrdinaryPublication.v)
   constructs the actual local For and retains its raw FP32 and boolean results
   in the two exact scratch publications.
2. [CanonicalOutputBudgetFactory.v](../src/numerics/output/CanonicalOutputBudgetFactory.v)
   derives the leader or fallback output value and its FP16 budget relation. Its
   premises use actual local traces and the immutable original operand samples.
   Its result retains the output SSA binding and following-region execution.
3. [ObservedCanonicalSlotCoupling.v](../src/domains/halfdot/ObservedCanonicalSlotCoupling.v)
   connects an actual Store16 event to complete output observations. Source
   uniqueness shares one reference execution. Candidate confluence transfers
   each canonical slot result to any complete candidate schedule.

For example, lane 3 of a 32-lane reduction processes source indices 3, 35, 67,
and so on. Its actual For result becomes its published partial. The leader reads
that same raw word after release. If any flag is false, the selected branch
executes the complete original ordered dot from positive zero. The output half
SSA binding then supplies the value for the following Store16.

The actual flag contribution and the public recipe charge have separate uses.
A false flag derives a zero contribution because fallback returns the original
raw half. The conservative original recipe can reserve the selected FP16 limit
for a finite source. Native acceptance uses the accumulated checked recipe
contribution returned by `output_budgets`.

The concrete constructor must still assemble all capacity participants' actual
publication schedules and their original-source arithmetic identities. It must
then derive the actual output Store16 and complete canonical schedule before
public registration. The caller domain includes empty reductions, exceptional
values, and writable output with uninitialized bytes. New native benchmarks
follow accepted approximate compiler receipts.

## Build the original-based parallel candidate

[OriginalParallelCandidate.v](../src/domains/halfdot/OriginalParallelCandidate.v) checks the
candidate body against the retained original dot. Its checks include local
loop syntax, publication addresses, barrier placement, the leader and fallback
regions, and the output tail. It also checks the ABI and scratch declarations.
[OriginalParallelEntryFreshness.v](../src/domains/halfdot/OriginalParallelEntryFreshness.v)
checks that new scratch bindings do not reuse an original entry binding.

[OriginalParallelOwnedStage.v](../src/domains/halfdot/OriginalParallelOwnedStage.v) uses these
checks to construct the actual owned execution stage. The caller supplies the
same arguments and buffers accepted by the original source. The constructor
creates the phase certificate internally. It preserves the original caller
domain, including empty reductions and writable output with uninitialized
bytes.

For example, a 32-lane candidate assigns source indices 7, 39, 71, and so on to
lane 7. Each capacity lane executes its ordinary local loop. It stores the raw
FP32 partial and a boolean word in its own scratch slots, then arrives at the
barrier. [CanonicalBooleanCapacity.v](../src/analyses/boolean/CanonicalBooleanCapacity.v)
constructs that schedule. [CanonicalCapacityWords.v](../src/analyses/boolean/CanonicalCapacityWords.v)
connects the retained publication claims to dense arrays after release.
Scratch allocations have readable and writable headers. Their bytes start
uninitialized. Publication initializes the bytes used by the leader.

The output proof uses the actual machine execution.
[ActualOrdinaryHalfCompletion.v](../src/analyses/correspondence/ActualOrdinaryHalfCompletion.v)
connects an actual Store16 and terminal thread execution to the stored half in
all complete candidate schedules. [FinishedOwnerOutputFrames.v](../src/analyses/execution/FinishedOwnerOutputFrames.v)
proves that later events preserve the finished leader's slot. Each slot can use
a different canonical schedule. Confluence connects those results to the same
complete candidate outcome.

The final constructor must connect the ordered source samples to all published
partials and derive the selected leader's complete execution. Public
registration follows that complete numerical law.

## Compare native results with the checked contribution

[runtime/launch/numerical_observation.py](../runtime/launch/numerical_observation.py)
compares native outputs for a numerical stage. The launcher obtains the output
budgets after it binds the actual allocation addresses to the caller. It checks
the source identity, candidate identity, and numerical profile in the response.
It uses `contribution_units` for comparison. `selected_limit_units` is the
maximum permitted contribution for the selected profile.

For an FP16 cell, one unit is the smallest positive subnormal, or $2^{-24}$.
Suppose the source cell has raw bits `0x0001`, the contribution is 1, and the
selected limit is 10. The comparator accepts `0x0002`. It rejects `0x0003`
because that result exceeds the checked contribution. FP32 cells use $2^{-149}$
units. All finite comparisons use integers.

Arithmetic NaNs preserve their class. Infinities preserve their sign. Finite
outputs remain finite. A zero numerical contribution permits equal values with
different zero signs under the numerical relation. Exact stages retain their
existing byte and arithmetic-NaN comparison policy.

The modeled comparison preserves allocation and window metadata. It preserves
initializedness and byte values outside the numerical output cells. Native
comparison checks all initialized bytes outside those cells. An output window
must contain each complete floating cell that it intersects.

This comparator records finite device conformance evidence. The registered
pass still needs its complete source-to-candidate output theorem.

## Derive an actual complete numerical output

The shared parallel-dot output theorem now follows actual execution through
barrier release, leader dispatch, arithmetic, Store16, and thread completion.
It gives one raw half value for every complete candidate schedule. That value
satisfies the existing FP16 output budget relative to the ordered source fold.

Use these components to construct the evidence:

1. Use [the retained capacity constructor](../src/analyses/boolean/RetainedCanonicalCapacity.v)
   to execute all participants and release the selected owner. Each result keeps
   its actual setup environment, publication environment, FP32 partial,
   boolean word, and admission facts. Publication claims remain valid after
   release. The constructor uses the existing participant order.
2. Use [the source allocation adapter](../src/domains/halfdot/ActualOwnedSourcePublicationArithmetic.v)
   to derive immutable input agreement from the original caller and actual
   reachable execution. Earlier source output stores can change output bytes.
   Original inputs keep their values. The ordered capacity adapters connect
   each local fold to the actual leader scratch slots.
3. Use [the finite numerical entry checks](../src/domains/halfdot/OriginalParallelNumericalChecks.v)
   to check setup literals, source name separation, preserved absent names,
   the terminal output continuation, and the supported source count bound.
   A missing source name must remain absent when the original operand prefix
   needs it. Retained value bindings and admission facts establish this property.
4. Use [the actual active post constructor](../src/analyses/correspondence/ActualActiveCanonicalPost.v)
   to evaluate the guard and selected leader region. It keeps the actual guard
   prefix and its environment frame.
5. Use [the complete numerical output law](../src/numerics/output/CanonicalPostCompleteNumericalOutput.v)
   to derive the actual stored half and its output budget. Shared progress and
   confluence proofs transfer the value to every complete schedule.

The current generated reduction uses FP32 local partials and FP32 leader
accumulation. It then stores FP16. The selected numerical profile is
`fp16-rounded-dot/v1`. An invalid arithmetic flag selects the original ordered
FP32 fallback. The fallback reads the actual reached source operands and uses
admission facts from the original caller memory. This supports earlier source
stores and initialized output buffers.

The new formal tests cover K=0, K=64, K=256, exceptional values, actual publication
words, active and inactive guards, and the scalar writer boundary. The extracted
finite entry checker accepts the actual AWQ source at 32, 64, 128, and 256 lanes.
It rejects zero, negative, and oversized launches. On the test host, check CPU
time was 22 ms, 53 ms, 168 ms, and 622 ms for these accepted lane counts.
These values measure checker CPU time.

The complete numerical output law takes actual source and publication evidence.
The public pass constructor must derive all of this evidence from its finite
candidate package for every allowed caller. This final connection remains open.
Public approximate registration and accepted GPU benchmarks follow that work.

## Construct capacity evidence from an original caller

[OriginalParallelActualCall.v](../src/domains/halfdot/OriginalParallelActualCall.v) derives the
input contract, attached arguments, scratch realization, full-grid coverage,
phase certificate, and event roles from an actual prepared invocation. A
caller supplies the ordinary values and allocations under the source contract.

For example, suppose the reached source column is `(row=0, column=7)` and the
static column pitch is 16. The constructor selects block 7, lane zero. It
executes every capacity lane's checked local loop. Each lane publishes its
actual FP32 partial and boolean flag. After all lanes arrive, the constructor
releases the selected owner.

[OriginalParallelActiveCapacity.v](../src/domains/halfdot/OriginalParallelActiveCapacity.v)
constructs that execution. It keeps the actual participant results and the
ordered lane samples. [OriginalParallelResultArithmetic.v](../src/domains/halfdot/OriginalParallelResultArithmetic.v)
connects the samples to the same reached source frame. The resulting lanes form
a complete partition of its operand sequence. The pass request supplies the
lane count. It supplies no arithmetic samples or event-role proof.

The static launch can cover more rows than the caller uses.
[OriginalParallelCallerBounds.v](../src/domains/halfdot/OriginalParallelCallerBounds.v) proves
that the active caller rectangle fits the launch. It also derives the original
reduction count bound and the checked column pitch. Source pitch is a finite
pass eligibility check. It changes no caller contract.

[UnreleasedCallerFrames.v](../src/analyses/execution/UnreleasedCallerFrames.v) proves that a
run with an empty release ledger cannot write global caller memory. Input
reads and workgroup publications preserve all caller bytes before release.
This result supplies the memory frame for the first leader evaluation.

The public numerical pass still needs the whole output law. Its constructor
must bind the released leader environment, actual output store, and compiled
budget for each active slot. It must also derive the frame outside those
slots. This includes the zero-row caller. The shared complete-output theorem
then transports the result to every complete candidate schedule.

## Registered original-based parallel reduction

The public catalog now includes `parallel-half-dot-fp16`, version 1.
Select `fp16-rounded-dot/v1` when you create the compiler session. Supply the
original dot site and one integer lane count. For AWQ GEMV, the original site
is `[13, 2, 8]`.

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                               integers=[32]))
```

The compiler checks the finite candidate, entry freshness, and numerical
syntax. A proved constructor derives `numerical_execution_refines` for the
whole output memory. Its premises come from the actual source execution,
owned scratch initialization, thread publication, selected output guards,
and caller-memory retirement. Each global write is covered by an active
original output slot. This property also gives a full caller frame when the
original has no active outputs.

The receipt uses catalog `kcert.nested-numerical-execution/v3`. Its execution
recipe adds the selected original FP16 output budget. Query `output_budgets`
with a valid caller to get the checked contribution for each actual slot.
The original source determines the operand values, count, norm, finite guard,
and selected limit. A request cannot supply these values.

This pass supports retained exact history. It reconstructs its candidate from
the original source. Earlier exact changes can therefore be replaced by this
candidate. Replay records the full request schedule. The approximate step
removes the exact-history tag and prevents a second application of this pass.

The current candidate uses FP32 local partials and a FP32 leader sum. It rounds
the final result to FP16. Each capacity thread publishes a partial and a
validity word. Lane zero uses exact ordered fallback when the validity guard
fails. The selected output guard prevents stores outside the original active
rectangle. The finite source fragment has a fixed column pitch. Source completion uses
signed index headroom. The pass checks its own capacity-dependent product cap
before it constructs a candidate. The original caller restrictions are unchanged.

See the [experiment guide](../bench/problems/awq_gemv/optimizations/parallel_k/README.md)
for construction, native validation, timing intervals, and recorded artifacts.


## Exact coalescing after a numerical pass

`gpu.coalesce_workgroups` combines adjacent owned workgroups. Apply it after
`parallel-half-dot-fp16` with an empty site list and one integer group count.
Its exact execution step derives the full candidate phase certificate and
preserves caller bytes, including after scratch retirement. The catalog adds
`RecipeZero` to the current recipe. Output-budget values remain unchanged.

See [the coalescing guide](COALESCED_WORKGROUPS.md) for the request, coordinate
mapping, supported scratch fragment, proof path, and validation.

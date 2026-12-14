# AWQ GEMV numerical contract

The AWQ GEMV study uses **FP16 accumulation as its default accuracy profile**.
The user selected this profile. FP32 accumulation remains available for comparison.
The input MLIR remains the behavioral reference. Its FP16 dequantization rounding remains part of the computation.

The shared Rocq definitions and composition proofs are implemented. The benchmark adapter and numerical experiments use those formulas.
The public compiler binds a checked numerical profile to its source session, replay,
and native receipts. Exact passes retain zero added error. The registered
`parallel-half-dot-fp16` pass supplies a complete numerical execution refinement.
It uses FP32 partials and the selected FP16 output accuracy profile.
Tensor-core pass registration remains separate future work.

The parallel pass now uses [capacity-dependent guards](CAPACITY_DEPENDENT_DOT_GUARDS.md).
A 4,096-term capacity selects a product cap of eight. The caller contract and
FP16 output policy stay in place.

## What the contract permits

For each active FP16 output, the contract compares the candidate with the original source result.
Finite results can differ within a bound derived from the input values. The calculation uses integers throughout.

| Result or memory area | Requirement |
| --- | --- |
| Finite arithmetic output | Absolute value difference within the input-derived budget |
| Arithmetic NaN | Candidate must also be NaN; payload bits can differ |
| Infinity | Preserve the infinity and its sign |
| Finite versus nonfinite | Reject a change of class |
| Signed zero after arithmetic | Either sign satisfies the finite value relation |
| Empty reduction | Preserve the source storage bits |
| Inactive output, input, guard bytes | Preserve bytes exactly |
| Allocation metadata | Preserve metadata exactly |
| Completion and caller domain | Retain total stage admission and the original caller signature |

The caller contract still allows all initialized FP16 patterns. A pass must establish its finite-arithmetic premises.
When those premises fail, the implementation needs a proved exact fallback or another proved path that satisfies the policy.
Finite inputs can also require a fallback. For example, exact terms `65536` and `-65536` give a finite zero in the
ordered FP32 source. A schedule that overflows an FP16 accumulator can produce infinity or NaN. The policy rejects
those results even when its finite error budget is large.

The output allocation requires no initial values. The exact branch of the shared memory relation covers this case.

## How the bound is calculated

Let each term be the exact product of an FP16 activation and the FP16 weight produced by the original dequantization.
Let `T` be the sum of the absolute values of these products. This quantity accounts for cancellation.
It is used to calculate the budget; it does not replace the original source result.

Products use integer units of `2^-48`. A finite FP16 value uses integer units of `2^-24`.
For a reduction with `n` rows, start with error `E(0) = 0`. Calculate:

```text
E(k + 1) = E(k) + ceil((T + E(k)) / D) + H

FP32 profile: D = 2^24; H = 0
FP16 profile: D = 2^11; H = 2^23 product units = 2^-25
```

The FP16 profile requires each finite accumulation step to satisfy the nearest-even local error bound.
`H` accounts for gradual underflow. The FP32 source trace uses exact products of widened FP16 operands.
Its accumulation bound also requires a source-to-integer trace correspondence proof.
These conditions are explicit premises of the shared theorems.

Both results are stored as FP16. For each trace, include its final storage rounding:

```text
stored_error = E(n) + ceil((T + E(n)) / 2^11) + 2^23

output_budget = ceil((source_stored_error + candidate_stored_error) / 2^24)
```

The output budget is in FP16 subnormal units. The empty reduction has a zero budget and retains the exact observation.
The bound is conservative. It uses the same `T` for every prefix and for the final rounding step.
Later shared proofs can use tighter prefix or final-sum bounds.

In the saved cancellation example, the source returns `0.015625` and vLLM returns zero.
The FP16 profile accepts this difference. Its conservative bound for the full 256-row input is approximately `8793.014`.
This large value follows from a term norm of approximately `65536.016` and 256 possible rounding steps.
It describes a worst-case guarantee. A measured error of `0.015625` gives a much smaller concrete error.
Applications that require a tighter guarantee can select FP32 or retain exact arithmetic.

## Select a policy in the compiler

Use a registered profile name when you create the immutable source session:

```python
from bench.problems.awq_gemv.suite import load
from kcert import Session

source, contract, witness = load()
s0 = Session(
    source,
    contract,
    witness=witness,
    target="a100@v0",
    device="model-a100",
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
)
stage = s0.stages()[0].id
s1 = s0.lower(stage, "loop.map_output_folds", at=[13], groups=1, block=32)
emission = s1.emit_one(stage)
recipe = s1.recipe()

print(s1.stage_description(stage)["numerical_contract"]["output_scope"])
# {"format": "f16", "count_argument": 6,
#  "elements_per_count": 16, "output_arguments": [4]}

replayed = Session.replay(source, contract, recipe, witness=witness, device="model-a100")
assert replayed.emit_one(stage) == emission
```

The same selector is available as `--numerical-policy` in the compiler CLI.
The compiler default remains `exact`. The AWQ study selects FP16 explicitly.
`fp32-rounded-dot/v1` is available for comparison.
`a100-mma-fp16/v1` is an explicit opt-in profile for sequential A100 MMA tile envelopes.
The [MMA output policy](A100_MMA_NUMERICAL_ENVELOPE.md) gives its formula, limits, and a compiler example.

The [checked selector](../src/framework/SourceNumericalPolicy.v) recognizes a source-derived,
read-only FP32 fold with FP16 output stores. This check establishes output scope.
Each numerical pass must also establish its term graph, input-derived norm, and
rounding trace. The selected profile supplies a numerical limit for those proofs.
The compiler rejects unknown names and sources without the required output scope.

The session and candidate identities bind the canonical policy and output scope.
Replay checks the complete source problem and rebuilds every step. Native build
receipts bind both `numerical_contract` and `numerical_evidence`. Verification
compares these fields with the reconstructed compiler result before loading a
binary. Recomputing a receipt checksum does not permit a policy or budget change.

The [exact widened-half FMA pass](HALF_DOT_FMA_GUIDE.md) is available under every profile.
It preserves the source reduction order and original FP16 dequantization rounding.
For every current exact pass, the contribution remains zero. Native finite values
still require exact bits. A diagnostic numerical comparison of an external kernel
does not change this pass evidence.

Run the boundary tests through a built compiler:

```sh
python3 test/compiler/test_numerical_policy_source_api.py
# On an A100 test host, use the canonical UUID from runtime.launch.source.device_identity().
KCERT_TEST_DEVICE=cuda-uuid:... python3 test/build/test_numerical_policy_build.py
```

## What a pass must prove

The generic [accumulation theorem](../src/spec/ir/AccumulationBudget.v) proves the recurrence bound for every finite trace
that satisfies its local rounding condition. The [profile theorem](../src/spec/problem/NumericalProfiles.v) combines the
source and candidate bounds to obtain the output relation.

The shared [source-dot checker and execution proofs](HALF_DOT_SOURCE_COUPLING.md) now identify actual FP16 operand bindings and the ordered scalar trace for recognized source bodies.
The shared [scalar rounding checkpoint](SCALAR_ROUNDING_PROOFS.md) now proves storage-unit correspondence and local error laws for the existing engine.
It also constructs FP16 accumulation steps from modeled FMA results.
Shared [dot arithmetic laws](HALF_DOT_ARITHMETIC_PROOFS.md) now prove exact widened products, FP32 grid preservation, and output rounding.
Carry-independent prefix transport also preserves the source-computed operands.
The shared [numerical trace checkpoint](HALF_DOT_NUMERICAL_TRACES.md) now derives ordered source counts and finite error bounds from actual scalar interpreter steps.
Arbitrary-precision integer guards establish FP32 accumulation and FP16 output headroom.
The registered parallel reduction now supplies complete output coupling,
active-slot coverage, native guards, and exact fallback. The corresponding
whole-output theorem is in
[OriginalParallelNumericalRefinement.v](../src/numerics/output/OriginalParallelNumericalRefinement.v).
Tensor-core candidate assembly and registration remain separate work.

A reduction pass must also prove:

1. Its terms match the terms decoded from the source, including FP16 dequantization rounding.
2. Its schedule has the stated number of rounding steps and satisfies the trace premises.
3. Its exceptional-value path satisfies the NaN and infinity rules.
4. Its complete output memory has the required framing and metadata.
5. Its admitted candidate supports every caller allowed by the original contract.

These are shared transformation obligations. Kernel packages supply source, contracts, and test inputs.
The current AWQ adapter computes diagnostic budgets. It supplies no production correctness theorem.

## How transformations compose

[NumericalSourcePass.v](../src/framework/NumericalSourcePass.v) defines numerical steps and candidates over admitted source stages.
Each step carries a proved error contribution for the original caller and selected output slots.
The compiler can add these contributions and compare the total with the policy limit.

For example, if one complete transformation contributes `a` units and a second contributes `b` units,
the combined candidate has a bound of `a + b` units against the original source.
An exact transformation contributes zero. Local instruction errors must include their later effects before they become a complete-stage contribution.

A fixed tolerance is not transitive. The smallest-subnormal outputs `0`, `1`, and `2` give a small example:
`0` to `1` fits a budget of one unit; `1` to `2` also fits one unit; `0` to `2` needs two units.
The [floating checker proof](../src/spec/ir/FloatingNumericalBudget.v) establishes this additive composition rule.

The [memory relation](../src/spec/problem/NumericalObservation.v) permits error only in the selected output cells.
Its proof retains exact headers and bytes outside those cells. The candidate completion theorem uses existing admission evidence.

## Tensor-core boundary

The [reviewed A100 MMA envelope](A100_MMA_NUMERICAL_ENVELOPE.md) now has parameterized
Rocq definitions, closed guard and composition proofs, and a single-instruction
A100 diagnostic. It has a distinct versioned target name. The existing
`fp16-rounded-dot/v1` formulas remain unchanged. A future pass must bind the total
MMA budget to its source policy and supply the explicit native conformance premise.

The [complete-output policy proposal](A100_MMA_NUMERICAL_ENVELOPE.md) records checked counterexamples to containment in the current FP16 profile.
The compiler now binds the approved `a100-mma-fp16/v1` profile and sequential schedule to source sessions and receipts.
Its shared tile-composition and complete-output proofs are closed. Native MMA pass registration remains open.
The FP16 default is unchanged.

NVIDIA specifies a minimum accumulation precision for FP16 `mma`. It leaves accumulation order, rounding,
and subnormal handling unspecified. A nearest-even trace profile therefore needs an additional target correspondence
proof or a target contract with a suitable error envelope before a tensor-core pass can use it.
[NVIDIA PTX instruction specification](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma).

A tensor-core extension needs an instruction-level numerical contract. It must state
its operand layout, output format, finite-input guard, and error envelope. The target
conformance premise then states that permitted native MMA outcomes satisfy that
envelope for every input admitted by the guard. The transformation proof uses this
premise for each MMA instruction and adds its error to the candidate budget.

PTX precision statements alone do not establish the current nearest-even envelope.
Measured output differences can validate examples. They cannot establish the
universal target premise. The repository owner approved the documented A100
envelope for the first MMA pass. Its exceptional-value path must retain the original caller domain.
Existing exact passes can continue to use their current contracts.

The [repaired native route](FP16_FMA_GUIDE.md) uses one-round FP16 FMA and has strict public admission.
Approximate accumulation requires additional source-bound pass and fallback proofs.

## Tests and files

- [Shared scalar relation](../src/spec/ir/FloatingNumericalBudget.v): finite units, checked relation, exact lifting, symmetry, additive composition.
- [Shared error envelope](../src/spec/ir/AccumulationBudget.v): finite trace and final rounding bounds.
- [Storage-unit correspondence](../src/spec/numerics/FloatingUnits.v): finite values and checked product-grid decoding.
- [Scalar rounding consumers](../src/spec/numerics/FloatingRounding.v): local operation errors and accumulation-step construction.
- [Exact widened products](../src/spec/numerics/HalfProducts.v): finite FP16 widening and exact FP32 multiplication.
- [FP32 grid preservation](../src/spec/numerics/FloatingGrid.v): result decoding and actual addition bounds.
- [Output conversion](../src/spec/numerics/FloatingOutput.v): actual stores and stored-output error budgets.
- [Prefix transport](../src/analyses/halfdot/HalfDotPrefixTransport.v): equal operands after a carry change.
- [Shared profiles](../src/spec/problem/NumericalProfiles.v): FP16 and FP32 output budgets.
- [MMA output profile](../src/spec/problem/MmaNumericalProfiles.v): sequential tile error composition and complete FP16 output limits.
- [Stage interface](../src/framework/NumericalSourcePass.v): step composition, cumulative limits, and candidate completion.
- [AWQ policy](../bench/problems/awq_gemv/numerical_policy.json): default profile and reference file hashes.
- [AWQ adapter](../bench/problems/awq_gemv/numerical_contract.py): exact input norms and active-output diagnostics.
- [Formal regressions](../test/ir/NumericalBudgetRegression.v): special values, budget composition, and formula results.
- [Python regressions](../test/compiler/test_numerical_contract.py): all 65,536 FP16 encodings, sampled FP32 values, and independent rational rounding.
- [Native comparison record](../bench/problems/awq_gemv/numerical_policy_results/native-result.json): ten fresh vLLM comparisons and both profiles.

Run the proof and diagnostic regressions:

```sh
make numerical-contract-regression
```

Check the saved upstream outputs, or collect fresh GPU outputs:

```sh
python3 bench/problems/awq_gemv/numerical_policy_experiment.py
python3 bench/problems/awq_gemv/numerical_policy_experiment.py --native
```

The native experiment checks output values. It supplies no pass certificate or latency result.

## Apply the proved parallel reduction

The public constructor accepts one original dot path and one lane count:

```python
compiler = Compiler(source, contract, witness, device="model-a100",
                    numerical_policy="fp16-rounded-dot/v1")
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                               integers=[32]))
emission, receipt = compiler.artifact()
budgets = compiler.output_budgets(make_caller(1, 1))
```

Import `make_caller` from `bench.problems.awq_gemv.suite` for this example.
The compiler derives each contribution and selected limit from the original
caller. The execution receipt records the resulting numerical recipe.
The pass can follow an exact mapping history and replaces that mapping with a
candidate built from the original source. It then removes the exact-history
tag. The [experiment guide](../bench/problems/awq_gemv/optimizations/parallel_k/README.md)
describes the algorithm, finite checks, complete proof, and native procedure.

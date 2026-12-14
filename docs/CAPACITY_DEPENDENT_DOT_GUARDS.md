# Capacity-dependent guards for parallel dot products

The `parallel-half-dot-fp16/v1` pass selects a checked product cap from the
source's maximum reduction count. The source numerical context uses the
signed index range. Pass eligibility uses a separate numerical headroom check.

This extension applies to the supported nested half-input dot form. It needs
no kernel name or kernel-specific proof. The caller keeps the original input
contract. The selected output policy stays `fp16-rounded-dot/v1`.

## Why capacity affects the guard

A parallel reduction changes the addition order. Each worker computes FP32
partial sums. A leader combines those partials in FP32 and stores an FP16
result. A shared theorem bounds the difference from the original ordered fold.

The theorem also needs finite intermediate and stored results on the fast
path. If a reduction has at most `K` terms and each product has magnitude at
most `C`, its absolute-product norm is at most `K*C`. The compiler checks this
bound, together with the FP32 rounding allowance, against the FP16 finite
limit. It uses FP32 precision for this check because the generated sums use
FP32. The final output error still uses the selected FP16 policy.

The compiler tries these caps in order: 128, 64, 32, 16, 8, 4, 2, and 1.
It selects the first cap whose complete capacity check succeeds.

| Maximum terms | Selected product cap |
| ---: | ---: |
| 256 | 128 |
| 512 | 64 |
| 4,096 | 8 |
| 8,192 | 4 |
| 32,768 | 1 |

These are checked examples. The executable predicate decides other counts.
A cheap integer check first rejects capacities above 65,504. That ceiling
follows from the smallest cap in this table and the FP16 finite limit. It
avoids a large unary conversion for a request that cannot pass.
If no cap passes, the compiler refuses this transformation. Source admission
and other eligible passes remain available.

## What happens at execution

For `K=4096`, each worker tests every product against `[-8, 8]`. It retains a
flag that stays false after a failed comparison. Every capacity thread writes
its partial and flag and reaches the workgroup barrier.

The leader combines the flags. If all flags are true, it stores the parallel
result. If a flag is false, it executes the complete original ordered fold.
Ordered comparisons reject arithmetic NaNs and products outside the interval.
The original contract still permits exceptional operands and large products.
Empty reductions and inactive outputs keep their existing behavior.

The numerical cap is an internal optimization guard. A caller does not supply
an assertion that its products fit the cap.

## Apply the pass

The following request uses the dot path in the AWQ GEMV example. Other sources
must use their own checked dot path.

```python
from kcert import Session

s0 = Session(
    source,
    contract,
    witness=witness,
    target="a100@v0",
    device=device,
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
)
stage = s0.stages()[0].id
s1 = s0.lower(
    stage,
    "parallel-half-dot-fp16",
    at=[13, 2, 8],
    policy="fp16-rounded-dot/v1",
    integers=[64],
)
mlir = s1.emit_one(stage)
recipe = s1.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device=device)
assert replayed.emit_one(stage) == mlir
```

The lane count chooses parallel reduction workers per output. The compiler
derives the cap from the immutable source capacity. The receipt binds the
source, policy, pass request, and compiler identity. The same request on the
same compiler reconstructs the same guarded program.

## Shared proof components

| Component | Responsibility |
| --- | --- |
| [ParameterizedProductGuards.v](../src/spec/numerics/ParameterizedProductGuards.v) | Decode each dyadic constant and derive finite operand products and their integer magnitude bound from actual comparisons |
| [PreciseFP32Headroom.v](../src/analyses/numerics/PreciseFP32Headroom.v) | Establish FP32 tree joins and FP16 output headroom from FP32 rounding bounds |
| [CapacityDotHeadroom.v](../src/analyses/halfdot/CapacityDotHeadroom.v) | Select a cap, check its capacity, and transport headroom to smaller runtime counts and actual source terms |
| [NestedHalfDotSourceAdmission.v](../src/domains/halfdot/NestedHalfDotSourceAdmission.v) | Derive source execution and control facts within the signed index range |
| [OriginalParallelNumericalChecks.v](../src/domains/halfdot/OriginalParallelNumericalChecks.v) | Check that the generated candidate uses the selected cap and satisfies its capacity certificate |
| [PublishedParallelPolicy.v](../src/numerics/output/PublishedParallelPolicy.v) | Combine actual worker guards, complete source coverage, and the whole-output numerical law |
| [OriginalParallelRegisteredPass.v](../src/numerics/registry/OriginalParallelRegisteredPass.v) | Bind cap selection to the public pass constructor |

The earlier fixed guard remains available for the serial FP16 FMA path.
The MMA instruction envelope and the opt-in MMA output policy keep their
existing definitions.

## Further shared transformations

Capacity support enables longer parallel reductions. Further performance
work will add output tiles, a parallel reduction tree, and an MMA consumer.
Each transformation must supply its shared execution and output refinement
proof before registration. The current pass still assigns one workgroup per
output and combines worker partials in one leader.

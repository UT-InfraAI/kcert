# Floating-point proof foundations

Date: 2026-10-12.
The project uses a separate mathematical foundation policy for its floating-point reference.
The policy pins Flocq 4.2.2 and Rocq 9.1.1.
The existing integer and representation audit continues to require zero global axioms.

## Audit groups

| Group | Coverage | Required dependencies |
| --- | --- | --- |
| Existing strict audit | Every entry in `test/check_statement_assumptions.v` | No global axioms |
| Numerical audit | Every declared constant under the policy's numerical roots and eight selected Flocq results | Exact dependencies recorded for each constant |

The numerical roots are `spec/numerics/` (reference definitions and spec-level laws),
`analyses/numerics/` (generic floating-point proofs over analyses),
`numerics/output/` (half-dot output proofs over the compiler core) and `numerics/registry/` (numerical pass registries).
Only `spec/numerics/` is part of the trusted specification; the other roots are checked proofs.
[The policy](../ci/floating_foundation_policy.json) records 651 numerical audit entries.
167 entries have no global axioms.
484 entries use a subset of the four mathematical foundations below.
The policy records axiom names and complete types.
The checker compares each result with its exact recorded dependency set.
An approved axiom does not receive general permission in other proof groups.

The policy binds the existing strict audit by its SHA-256 digest.
`ci/check_assumptions.py` checks large audits in parallel shards under `outputs/assumption_shards/`.
Each shard repeats every earlier `Require` in file order, so each name resolves exactly as in the single file.
Set `KCERT_AUDIT_JOBS` to limit the number of parallel shards.
The numerical exception accepts only constants under the numerical roots and explicitly registered `Flocq.*` constants.
It cannot accept an integer result under a numerical exception.
Arithmetic-dependent integration uses a separately audited instantiation in `spec/numerics/`.
Each declaration must retain an exact dependency record before it enters that catalog.

## Mathematical foundations

| Axiom | Meaning |
| --- | --- |
| `Classical_Prop.classic` | Each proposition satisfies excluded middle |
| `ClassicalDedekindReals.sig_not_dec` | A decision selects double negation or negation of a proposition |
| `ClassicalDedekindReals.sig_forall_dec` | Decidable predicates on natural numbers have a counterexample or hold for every natural number |
| `FunctionalExtensionality.functional_extensionality_dep` | Pointwise equal dependent functions are equal |

These axioms support the installed real-number construction and the Flocq proofs.
They do not assert kernel correctness, compiler correctness, or GPU behavior.
The source code contains no new global assumption declaration.
External compiler and device contracts remain explicit theorem premises.

The initial library audit examined five results.
The accepted integration also audits the bit-range theorem and every constant in the fourteen numerical modules.
The [scalar rounding checkpoint](SCALAR_ROUNDING_PROOFS.md) adds finite-unit correspondence and operation-level rounding laws.
Its 32 declarations use the same reviewed foundations.
The subsequent [dot arithmetic checkpoint](HALF_DOT_ARITHMETIC_PROOFS.md) adds 22 mathematical declarations under the same policy.
Its nine prefix declarations enter the strict zero-axiom audit.
The [source numerical trace checkpoint](HALF_DOT_NUMERICAL_TRACES.md) adds 43 numerical declarations with exact reviewed dependency sets.
Its 25 structural analysis declarations enter the strict zero-axiom audit.
The numerical audit also loads these analysis dependencies through the explicit `Kcert.Analyses` load path.
The [exact dot FMA pass](HALF_DOT_FMA_GUIDE.md) adds 23 arithmetic declarations and eight concrete catalog declarations under this policy.
Its 33 structural pass declarations and 17 generic catalog declarations enter the strict audit.
The [MMA output profile](A100_MMA_NUMERICAL_ENVELOPE.md) adds 26 closed budget declarations and three closed source-selection declarations.
The concrete arithmetic catalog loads explicit `Kcert.Core`, `Kcert.Forms`, and `Kcert.Emit` dependencies.
The existing strict registry and source API have no changes.
The earlier strict audit remains an unchanged byte prefix of the extended audit.
This coverage does not certify all Flocq modules or operations.

The [strict sqrt extension](FP32_SQRT_GUIDE.md) adds seven numerical declarations
and Flocq `Bsqrt_correct` with exactly the same four foundations. Its 21 new
executable, admission, target and printer audit entries are closed under the
global context. The unchanged earlier strict entries retain zero-axiom coverage.

The candidate software exp checkpoint
adds 17 closed executable declarations and 52 numerical declarations with
recorded subsets of the existing foundations. It proves algorithm totality,
coefficient bounds and generic error components. Complete FP32 exp error
instantiation and public `math.exp` admission remain open.

The actual software exp coupling
adds 30 closed integer/guard declarations and 111 numerical declarations with
exact reviewed dependency sets. It proves the complete actual-input scalar
relation for explicitly named version two, including gradual underflow,
an explicit positive-infinity window, and special values. Public source
expansion, arithmetic-profile admission and whole-kernel error composition
remain separate obligations.

The [declared software source/native integration](FP32_SOFTWARE_EXP_GUIDE.md)
adds 26 declarations across five numerical modules. Six are closed, three
factor-only declarations use exactly `sig_forall_dec` and dependent functional
extensionality, and the remaining seventeen use exactly the four existing
foundations. The structural SSA, bitcast, native-choice realization, profile
codec, immutable source-site collector and printer proofs remain in the strict
zero-axiom audit. The native macro outcome is derived from ordinary primitive
contracts; the ordinary premise explicitly excludes software unaries.

## CI behavior

[The checker](../ci/floating_foundations.py) requires complete source and audit registries.
New declarations and new numerical files require audit entries.
The checker rejects unused global assumption declarations and unsupported nested modules.
The audit harness prints a separate assumptions block for each registered result.
A compiled assertion checks the installed Flocq version number.
The checker also checks the running Rocq version.

CI rejects these changes:

- An additional, missing, or renamed dependency.
- A changed axiom type.
- A missing, duplicate, or unknown result block.
- Incomplete or unexpected audit output.
- An omitted declaration or numerical module.
- A changed strict audit without a reviewed policy update.
- An absent compiler or an incorrect toolchain version.

The numerical checker writes `outputs/ci/floating_foundation_report.json`.
The report records actual dependencies, complete types, policy digests, and compiler version.
A failed check replaces previous success evidence with a failure report.
The developer CI also runs the existing strict audit.
Its zero-axiom rule remains unchanged.

## Changes to the policy

Before a new numerical result enters the policy, examine its complete `Print Assumptions` output.
Check the dependency names and their mathematical types.
Update the protected policy and the explicit audit source together.
Run the complete assumption audit and developer CI.
Do not approve a GPU or compiler correctness axiom as a mathematical foundation.

Run the combined audit from the repository root:

```sh
make proof
python3 ci/check_assumptions.py
```

The policy has no command that automatically approves observed dependencies.
[The arithmetic model](FLOATING_ARITHMETIC_MODEL.md) gives the accepted reference scope and remaining integration work.

The [approximate exponential and division](FP32_APPROX_GUIDE.md) add three
`spec/numerics` modules and two `analyses/numerics` modules. Every new
declaration has an exact recorded dependency set within the same four
foundations; their executable, expansion, printer and site declarations enter
the strict zero-axiom audit.

The [declared logarithms](FP32_LOG_GUIDE.md) add four `spec/numerics` modules
(including a certified integer polynomial interval checker) and one
`analyses/numerics` module. Every new declaration has an exact recorded
dependency set within the same four foundations; their executable, expansion,
printer and site declarations enter the strict zero-axiom audit.

The [declared hardware exponential and division](FP32_HW_APPROX_GUIDE.md) add
no axiom. Their meaning uses a hardware model `hw : fp32_hardware_functions`
(`spec/target/HardwareArithmetic.v`, profile `a100-fp32-approx-instructions/v1`)
that the memory configuration carries (`config_hardware`), so strict theorems
hold for every model and stay closed. The documented bounds of a model are the
hypothesis `fp32_hardware_documented hw`. The theorems that need them state it,
and `ci/hardware_axioms.py` checks that it occurs in exactly the statements
listed in `ci/hardware_hypothesis_policy.json`. The target library uses the
witness model `fp32_witness_hardware`, defined without real numbers, and
`spec/numerics/FloatingHardwareConsistency.v` proves
`fp32_hardware_documented fp32_witness_hardware` within the four foundations.
The four `spec/numerics` modules (`FloatingHardwareWords`,
`FloatingHardwareContract`, `FloatingHardwareBound`,
`FloatingHardwareConsistency`) and `analyses/numerics/HardwareNative.v` have
exact dependency sets. The device premise, that the A100 instructions compute
a documented model (`a100_fp32_approx_instructions_conformance`), is a
hypothesis of the native coupling.

The [declared error function](FP32_ERF_GUIDE.md) adds five `spec/numerics`
modules and one `analyses/numerics` module. They define the real error
function as a Stdlib Riemann integral and enclose `2/sqrt(PI)` with the
Stdlib Machin-type series `PI_2_3_7_ineq`. Every new declaration has an exact
recorded dependency set within the same four foundations. The executable,
expansion and printer declarations enter the strict zero-axiom audit.

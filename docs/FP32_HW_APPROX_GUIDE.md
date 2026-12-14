# Declared hardware FP32 exponential, division and logarithm

The explicit source spellings for hardware-approximated exponential, division, and [logarithm](#logarithm) are:

```mlir
%y = math.exp %x {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%q = arith.divf %a, %b {kcert.arithmetic = "fp32-div-hw/v1"} : f32
%l = math.log %x {kcert.arithmetic = "fp32-log-hw/v1"} : f32
```

These are the first operations whose results come from approximate hardware instructions.
Their meaning uses a hardware model `hw`, a pair of functions on FP32 words that the memory configuration carries.
The development has no axioms.
Theorems that need the documented bounds of the instructions of the profile `a100-fp32-approx-instructions/v1` state them as the hypothesis `fp32_hardware_documented hw`; [the audit](#audit) checks where it appears.

The profiles accept FP32 operands and an empty or absent fast-math attribute only.
The compiler refuses other versions, other profile names, extra attributes, nonempty fast-math flags, rounding overrides, FP16 operands and the profiles on other operations.
Unannotated `math.exp` stays refused.
Unannotated `arith.divf` keeps its strict IEEE meaning.
The `fp32-exp-software/v2`, `fp32-exp-approx/v1` and `fp32-div-approx/v1` profiles do not change.

## Emitted instructions

Each operation prints as one fixed sequence. Neither sequence uses `.ftz`.

| Profile | Printed MLIR | PTX |
| --- | --- | --- |
| `fp32-exp-hw/v1` | `arith.mulf %x, 0x3FB8AA3B`, then `llvm.inline_asm "ex2.approx.f32 $0, $1;"` | `mul.rn.f32`, `ex2.approx.f32` |
| `fp32-div-hw/v1` | `llvm.inline_asm "rcp.approx.f32 $0, $1;"` on the divisor, then `arith.mulf` by the numerator | `rcp.approx.f32`, `mul.rn.f32` |

The constant `0x3FB8AA3B` is log2(e) rounded to FP32 (1.44269502162933349609375).
The PTX checker of [runtime/backend/mlir_nvvm.py](../runtime/backend/mlir_nvvm.py) refuses every `.approx` and `.ftz` modifier.
It accepts `ex2.approx.f32` or `rcp.approx.f32` only when a source-bound arithmetic profile declares it.

The division does not use `div.approx.f32`.
The documentation states a maximum error of 2 ulp for that instruction.
GPU-1 sweeps measured 2.097 ulp (703 of 2.1e9 checked pairs above 2 ulp, final sweep) and 2.117 ulp (2,723 of 8.6e9 pairs, first sweep), so the documented statement does not hold on this A100.
div_approx_reproducer.cu shows six such pairs.
`rcp.approx.f32` meets its documented bound on every input (see [Validation](#validation)).

## Hardware model

The development has no axioms. [HardwareArithmetic.v](../src/spec/target/HardwareArithmetic.v) defines a hardware model as functions on FP32 words, together with its documented properties, including `hardware_lg2` ([Logarithm](#logarithm)); the exponential and division fields are:

```coq
Record fp32_hardware_functions := { hardware_ex2 : Z -> Z; hardware_rcp : Z -> Z }.
Record fp32_hardware_documented (hw:fp32_hardware_functions) : Prop := {
  hardware_ex2_documented : forall t,floating_raw_valid Binary32 t -> fp32_ex2_approx_permitted t (hardware_ex2 hw t);
  hardware_rcp_documented : forall b,floating_raw_valid Binary32 b -> fp32_rcp_approx_permitted b (hardware_rcp hw b) }.
```

- `hardware_ex2 hw t` is the word that one non-`.ftz` `ex2.approx.f32` returns for `t`.
- `hardware_rcp hw b` is the same for `rcp.approx.f32`.
- `fp32_hardware_documented hw` states the documented bounds and special values. It is a hypothesis, never an axiom.
- The permitted sets `fp32_ex2_approx_permitted` and `fp32_rcp_approx_permitted` are defined in exact integer arithmetic in [FloatingHardware.v](../src/spec/ir/FloatingHardware.v) (see [Declared reading](#declared-reading)).

The memory configuration carries the model: `byte_memory_config` has a field `config_hardware` ([ByteMemory.v](../src/spec/machine/ByteMemory.v)).
Every instruction and region evaluator already receives the configuration, so a theorem that is generic in the configuration holds for every model.
The target library sets the field to the witness model: `layout_memory_config` in [MemoryLayout.v](../src/spec/target/MemoryLayout.v) gives `config_hardware := fp32_witness_hardware`.
`config_with_hardware cfg hw` is the configuration `cfg` with the model `hw`.

### Witness model

The witness model `fp32_witness_hardware` has these functions:

- `fp32_ex2_nearest` is the nearest-even FP32 value of `2^t` on normal words, overflowing to `+inf`, and the table values elsewhere.
- `fp32_rcp_nearest` is the strict FP32 division `1/b`.

`fp32_ex2_nearest` is defined without real numbers, so strict theorems about the A100 target stay closed.
Its result is the first nonnegative word `w` whose upper midpoint `(units w + units (w+1)) / 2^150` is at least `2^t`.
The word `+inf` counts as `2^128`.
The search is a bisection with the exact integer comparison `hw_pow2_at_most`.
The only tie is `t = -150`, which goes to the even word `+0`.

Both functions are sealed behind an opaque equation (`fp32_witness_sealed`, `fp32_ex2_nearest_eq`, `fp32_rcp_nearest_eq`).
Reduction tactics therefore never unfold them.
This matters because strongly normalizing the bisection under its binder takes exponential time and memory.
The prover never computes them, just as it never computes the instruction itself.

### Consistency

[FloatingHardwareConsistency.v](../src/spec/numerics/FloatingHardwareConsistency.v) proves that the hypothesis is satisfiable, by the model that the target library and the CPU model use:

```coq
Theorem fp32_witness_hardware_documented : fp32_hardware_documented fp32_witness_hardware.
```

The proof brackets `2^t` between the midpoints below and above the bisection result.
Half a step is at most `2^-24` relative for normal results, or `2^-150` absolute below the normal range.
Like every numerical module, the proof uses the four approved real-number foundations through Flocq.

## Source meaning

The decoded operations are `FloatHardwareUnary` and `FloatHardwareBinary` in [FloatingOps.v](../src/spec/ir/FloatingOps.v).
`eval_floating` keeps its signature. It has no model and refuses these two operations.
`eval_floating_in hw` computes them with the model `hw` and strict IEEE multiplications, and is `eval_floating` for every other operation:

```coq
Definition fp32_exp_hw_compute hw x :=
  match floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e with
  | Some t=>Some (fp32_hw_register (hardware_ex2 hw t)) | None=>None end.
Definition fp32_div_hw_compute hw a b :=
  if floating_raw_validb Binary32 b
  then floating_compute_binary Binary32 NearestEven ComputeMultiply a (fp32_hw_register (hardware_rcp hw b)) else None.
```

There are two semantic call sites, and both use `eval_floating_in (config_hardware cfg)`:

- `eval_instruction_in_context` in [StructuredIR.v](../src/spec/ir/StructuredIR.v);
- `numerical_action` in [FloatingExecution.v](../src/spec/machine/FloatingExecution.v), together with `floating_operation_outcome_in`.

`fp32_hw_register w = w mod 2^32` reads the 32-bit result register.
Under `fp32_hardware_documented hw` the register value is `hardware_ex2 hw t` itself (`hardware_ex2_register`).
Reading the register keeps the totality and validity proofs free of the hypothesis.

The source meaning is one fixed bit function for each model, as for every other operation.
`floating_operation_outcome_in` admits the evaluator result up to NaN class.
For a documented model, `fp32_exp_hw_compute_permitted` and `fp32_div_hw_compute_permitted` prove that the computed result lies in the permitted set.
So the bounds below hold for the source meaning: `declared_hardware_scalar_contract_computed` and `declared_hardware_binary_contract_computed` in [HardwareArithmeticBound.v](../src/spec/target/HardwareArithmeticBound.v), which take `fp32_hardware_documented hw`.

Some secondary evaluators and fact systems have no configuration, and so no model:

- the pure prefix evaluator;
- floating definition facts and readonly floating facts;
- the floating SSA, mixed scalar/floating and read/compute sequences.

They treat declared hardware arithmetic as opaque: it is not a pure prefix instruction and gives no fact.
The selected Swish, Sigmoid, Tanh and NewGELU emissions are byte-identical, so no registered schedule depends on such a fact.

### Registered passes apply

The registered passes prove refinement of the deterministic execution for every operation of the evaluator, and they are generic in the configuration.
They therefore hold for every hardware model; there is no hardware-specific pass refusal.
`loop.parallelize` and `loop.vectorize` are exercised on hardware sources by the source API test, the native conformance run and the Swish checks.

`FloatGuardedSoftwareUnary` does not accept the hardware exponential.
A readonly `scf.if` around a hardware exponential stays ordinary control.

## Native coupling

[HardwareArithmetic.v](../src/spec/target/HardwareArithmetic.v) also defines the device premise.

- The relation `ex2 t y` holds when one non-`.ftz` `ex2.approx.f32` on the device can return `y` for `t`.
- `rcp b r` is the same for `rcp.approx.f32`.
- `fp32_hardware_device_contract hw ex2 rcp` states that the device computes the model `hw`, up to the NaN class of the result.
- `a100_fp32_approx_instructions_conformance` names the premise of the profile: the device computes `hw`, and `hw` is documented.

```coq
Record fp32_hardware_device_contract (hw:fp32_hardware_functions) (ex2 rcp:Z->Z->Prop) : Prop := {
  device_ex2_is_hw_ex2 : forall t y,floating_raw_valid Binary32 t -> ex2 t y -> floating_result_equiv Binary32 (hardware_ex2 hw t) y;
  device_rcp_is_hw_rcp : forall b r,floating_raw_valid Binary32 b -> rcp b r -> floating_result_equiv Binary32 (hardware_rcp hw b) r }.
Definition a100_fp32_approx_instructions_conformance hw (ex2 rcp:Z->Z->Prop) : Prop :=
  fp32_hardware_documented hw /\ fp32_hardware_device_contract hw ex2 rcp.
```

`hardware_native_instruction_refinement` in [HardwareNative.v](../src/analyses/numerics/HardwareNative.v) states the coupling in the style of the TF32 theorem, with the premise as a hypothesis.
The source side is the semantics with the model `hw` that the device computes (`floating_instruction_refinement_in hw`):

```coq
Theorem hardware_native_instruction_refinement : forall capabilities native hw ex2 rcp,
 a100_fp32_approx_instructions_conformance hw ex2 rcp ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 floating_instruction_refinement_in hw capabilities (hardware_floating_native ex2 rcp native).
```

The ordinary premise gives the two `mul.rn.f32` instructions; the device premise gives the approximate instructions.
The device premise is a hypothesis. It says that the device is deterministic per input word; the [determinism runs](#validation) check that on 2^29 words.

### Documented statements

The pinned CUDA 12.3.2 documentation is PTX ISA version 8.3
([section 9.7.3.21](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#floating-point-instructions-ex2)
and [section 9.7.3.13](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#floating-point-instructions-rcp)).
It states:

- `ex2.approx.f32`: "ex2.approx.f32 implements a fast approximation to 2^a." "The maximum absolute error is 2^-22.5 for fraction in the primary range."
  The table gives `-Inf -> +0.0`, `-subnormal, -0.0, +0.0, +subnormal -> +1.0`, `+Inf -> +Inf`, `NaN -> NaN`.
  "By default, subnormal numbers are supported."
- `rcp.approx.f32`: "rcp.approx.f32 implements a fast approximation to reciprocal. The maximum absolute error is 2^-23.0 over the range 1.0-2.0."
  The table gives `-Inf -> -0.0`, `-subnormal, -0.0 -> -Inf`, `+0.0, +subnormal -> +Inf`, `+Inf -> +0.0`, `NaN -> NaN`.
  "By default, subnormal numbers are supported."

### Declared reading

`ptx_ex2_approx_documented` and `ptx_rcp_approx_documented` in [FloatingHardwareContract.v](../src/spec/numerics/FloatingHardwareContract.v) state this reading with real numbers.

- `ex2.approx.f32`, normal `t`: the sign bit is clear and either `y` is finite with `|y - 2^t| <= 2^-22.5 2^t + 2^-147`, or `y = +inf` with `2^t (1 + 2^-22.5) >= 2^128`.
  The absolute error of the fraction `2^f`, `1 <= 2^f < 2`, scaled by `2^n`, is a relative error of at most 2^-22.5.
  The allowance `2^-147` for results below the normal range is a declared extension. The documentation is silent there.
- `rcp.approx.f32`, finite nonzero `b` with `2^e <= |b| < 2^(e+1)`: the sign is the sign of `b` and either `r` is finite with `|r - 1/b| <= 2^(-23-e) + 2^-149`, or `r` is the infinity of that sign for a subnormal `b`.
  A subnormal divisor may give the table infinity or a finite result. Both readings of the documentation are admitted.
  The allowance `2^-149` for results below the normal range is a declared extension.
- Special values follow the tables. A NaN result may be any NaN.

The integer sets round the constant `2^-22.5` up to `11863284/2^46`.
`ptx_ex2_documented_permitted` and `ptx_rcp_documented_permitted` prove that the integer sets contain every result of the real reading.
The hypothesis `fp32_hardware_documented` is therefore no stronger than the stated reading.

## Proved bounds

[FloatingHardwareBound.v](../src/spec/numerics/FloatingHardwareBound.v) proves bounds for every permitted result, with no hardware hypothesis:

- `fp32_exp_hw_permitted_declared`: for every finite nonzero `x`, with `rho(x) = 2^-20 + 2^-23 |x|`, either `y` is finite with a clear sign bit and `|y - exp x| <= rho(x) exp x + 2^-125`, or `y = +inf` and `exp x (1 + rho(x)) >= 2^128`.
  NaN inputs give a NaN, `-inf` gives `+0`, `+inf` gives `+inf` and both zeros give `1`.
  The proof includes the rounding of the pre-multiplication: `|t ln 2 - x| <= 7.5e-8 |x| + 2^-150` with `ln 2` bounded by Taylor series.
- `fp32_div_hw_permitted_core`: for a finite numerator and `2^-126 <= |b| < 2^126`, either `|y - a/b| <= 2^-21 |a/b| + 2^-149`, or `y` is an infinity and `|a/b| >= 2^128 (1 - 2^-21)`.
  The reciprocal residual is `|b r - 1| <= 3 * 2^-23` (`hw_reciprocal_residual`).
- `declared_hardware_scalar_contract_sound` and `declared_hardware_binary_contract_sound` prove the `arithmetic_profiles` data for every permitted result.

## Audit

`python3 ci/check_assumptions.py` enforces:

- **Strict audit** ([check_statement_assumptions.v](../test/check_statement_assumptions.v)): every entry is closed under the global context (0 axioms).
  The evaluator takes the hardware model from the configuration, and the witness model of the target library uses no real numbers.
- **Numerical audit** ([the policy](../ci/floating_foundation_policy.json)): exact dependency sets within the four real-number foundations.
- **Hardware audit** ([ci/hardware_axioms.py](../ci/hardware_axioms.py), [the hardware policy](../ci/hardware_hypothesis_policy.json)):
  - no library file declares an `Axiom`, `Parameter` or `Conjecture`;
  - every declaration of `HardwareArithmetic.v` and `HardwareArithmeticBound.v` has its exact reviewed dependency set ([check_hardware_assumptions.v](../test/check_hardware_assumptions.v)), which is empty or within the real-number foundations;
  - the hypotheses `fp32_hardware_documented`, `fp32_hardware_device_contract` and `a100_fp32_approx_instructions_conformance` occur in the statements of exactly the theorems the policy lists;
  - no other compiled declaration reaches a hypothesis through a definition, record or inductive type, except those the policy lists ([ci/statement_graph.ml](../ci/statement_graph.ml) reads the kernel's types and transparent bodies).
  - The candidate theorems are those in library files that mention a hypothesis, directly or through a definition that mentions one. The proof compiler prints each candidate statement (`Check`), and the audit searches it.
  - Its report, `outputs/ci/hardware_hypothesis_report.json`, lists the hypotheses in each statement.

## CPU model

The target library computes with the witness model.
[Extraction.v](../src/extract/Extraction.v) realizes its two functions directly; the realizations are allow-listed in [check_extraction.py](../ci/check_extraction.py) and unchanged from the earlier axiom version:

- `fp32_ex2_nearest` gives the table values for non-normal words. For normal words it gives `(float)exp2((double)t)`, except for the twelve words of ex2_exception_table.txt. Their double value lies within 2^-50 of an FP32 rounding boundary, and their results were computed with 300-bit arithmetic.
- `fp32_rcp_nearest` gives `(float)(1.0/(double)b)`, which is the correctly rounded FP32 reciprocal (53 >= 2 * 24 + 2).

NaN results are the canonical NaN.

- host_witness_check.c checks on all 2^32 words that the realization equals the nearest FP32 `2^t` and the CPU's IEEE single division.
  - The `2^t` check is against `exp2l`. Every word off the table is farther than 2^-58 from a rounding boundary.
- realization_digest.py checks that the extracted OCaml text computes the same words as that program on all 2^32 inputs.

The model therefore computes the witness model, one documented model. Bit-level evidence about the device itself comes only from the GPU sweeps.

## Native observation

The native observation of a source with a hardware site is `hardware-arithmetic-outputs/v1`, with `model = "consistency-witnesses/v1"` and `value_check = "declared-bound-oracle-required"`.
The model and the device agree bitwise up to the first hardware site; at and after it they may differ.
`runtime.launch.arithmetic_observation.matches` therefore compares:

- bitwise: every byte outside the active output cells (inputs, inactive outputs, allocation tails and guards);
- within the declared bound: every active output word, which is computed at or after a hardware site. Each such word goes to `hardware_oracle(identity, offset, model_word, observed_word)`, which must return True; without an oracle the comparison is refused.

The oracle states the declared hardware bound propagated through the rest of the expression: the per-site permitted sets for single operations (test/compiler/fp32_hw_approx_fixtures.py) and the derived whole-expression policies of Swish and Tanh (`hardware_policy_holds`, [Swish](../bench/problems/kernelbench_swish/README.md#hardware-profiles-370), [Tanh](../bench/problems/kernelbench_tanh/README.md#hardware-profiles-370)).
`runtime.launch.source.execute(..., hardware_oracle=...)` returns `comparison` with `bitwise_bytes`, `within_declared_bound_words` and `bound_words_bitwise_equal_to_model`.
Modeled pass candidates are compared with the source model bitwise, since both compute the same witness functions.

## Logarithm

```mlir
%y = math.log %x {kcert.arithmetic = "fp32-log-hw/v1"} : f32
```

The profile prints as `llvm.inline_asm "lg2.approx.f32 $0, $1;"` (no `.ftz`) and then `arith.mulf` by `0x3F317218`. The PTX is `lg2.approx.f32` then `mul.rn.f32`.

- `0x3F317218` is ln 2 rounded to FP32 (0.693147182464599609375).
- The PTX checker accepts `lg2.approx.f32` only when this profile is declared.
- There is no hardware `log1p`.
- The same refusals as for the other profiles apply: other versions, cross-profiles, extra attributes, nonempty fast-math, FP16 operands, and `math.log1p`, `math.log2` and `math.log10`.
- Unannotated `math.log` stays refused, and `fp32-log-approx/v1` does not change.

### Documented statement and the bound relied on

PTX ISA 8.3 (CUDA 12.3.2), [section 9.7.3.20](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#floating-point-instructions-lg2), states:

- "lg2.approx.f32 implements a fast approximation to log2(a)."
- "The maximum absolute error is 2^-22.6 for mantissa."
- The special-value table gives `-Inf -> NaN`, `-subnormal, -0.0, +0.0, +subnormal -> -Inf`, `+Inf -> +Inf`, `NaN -> NaN`.
- "By default, subnormal numbers are supported."

**The documented constant does not hold as written on this A100.** On `1 <= a < 2` (the mantissa range), the exhaustive sweep measured a maximum `|y - log2 a|` of **1.016 x 2^-22.6**, that is 2^-22.577 at `a = 0x3f855fff`.

The reading relied on treats the stated exponent -22.6 as rounded to one decimal, so the error on `[1, 2)` is below `2^-22.55`. The integer sets round that up to `A = 11459177 / 2^46`.

The documentation is silent outside `[1, 2)`. For the binade `2^E <= a < 2^(E+1)` the reading adds a declared extension of `2^-22 |E|`:

```
|y - log2 a| <= A + 2^-22 |E|        (positive finite a; A = 11459177 / 2^46 >= 2^-22.55)
```

The measured margins are:

- **0.9815** of the bound on `[1, 2)`. This is the documented range and the tightest case.
- 0.9815 over all positive normal words.
- 0.498 over positive subnormal words.

A subnormal input is "supported", so the reading admits either the table value `-inf` or a finite result within the bound. The A100 gives finite results for positive subnormals and a NaN for negative ones. A NaN result may be any NaN.

The permitted set `fp32_lg2_approx_permitted` ([FloatingHardware.v](../src/spec/ir/FloatingHardware.v)) states this without real numbers, as `2^(y - D) <= a <= 2^(y + D)`.

The real reading `ptx_lg2_approx_documented` ([FloatingHardwareContract.v](../src/spec/numerics/FloatingHardwareContract.v)) uses the constant `2^(-451/20)`:

- `hw_lg2_documented_absolute_bound` proves `2^-22.55 <= A`, by comparing 20th powers.
- `ptx_lg2_documented_permitted` proves that the integer set contains every result of the reading.
- `fp32_lg2_within_real` proves that the integer condition is exactly the real allowance.

### Model, hypothesis and premise

The hardware model gains a third function, and the hypothesis and the device premise gain one field each:

```coq
Record fp32_hardware_functions := { hardware_ex2 : Z -> Z; hardware_rcp : Z -> Z; hardware_lg2 : Z -> Z }.
(* fp32_hardware_documented hw *)
  hardware_lg2_documented : forall a,floating_raw_valid Binary32 a -> fp32_lg2_approx_permitted a (hardware_lg2 hw a)
(* fp32_hardware_device_contract hw ex2 rcp lg2 *)
  device_lg2_is_hw_lg2 : forall a y,floating_raw_valid Binary32 a -> lg2 a y -> floating_result_equiv Binary32 (hardware_lg2 hw a) y
Definition a100_fp32_approx_instructions_conformance hw (ex2 rcp lg2:Z->Z->Prop) : Prop :=
  fp32_hardware_documented hw /\ fp32_hardware_device_contract hw ex2 rcp lg2.
```

The source meaning is `fp32_log_hw_compute hw x`:

- A NaN input gives the canonical NaN without consulting the model. This keeps the operation congruent in NaN classes for every model.
- Otherwise the result is `mul.rn(fp32_hw_register (hardware_lg2 hw x), 0x3F317218)`.
- For a documented model, `fp32_log_hw_compute_permitted` proves that the result lies in the permitted set `fp32_log_hw_permitted`.

`hardware_native_instruction_refinement` now takes `lg2` together with `ex2` and `rcp`. For the logarithm, the device premise gives `lg2.approx.f32`, and the ordinary premise gives the product.

### Witness

`fp32_lg2_nearest` ([HardwareArithmetic.v](../src/spec/target/HardwareArithmetic.v)) is the correctly rounded FP32 `log2 a` on positive finite words. It is defined with exact integer comparisons and sealed like the other two witness functions.

- The result is the first nonnegative word `w` with `|log2 a| <= mid w`, the midpoint of `w` and its successor, carrying the sign of `log2 a`.
- The test is `a <= 2^(mid w)` for `a >= 1`, and `2^(-mid w) <= a` for `a < 1`.
- The bisection runs up to the word of 128 or of 150.
- `log2 a` is rational only at powers of two, where it is an integer, so there are no ties.
- NaN and negative inputs give the canonical NaN, both zeros give `-inf`, and `+inf` gives `+inf`.

`fp32_lg2_nearest_documented` ([FloatingHardwareConsistency.v](../src/spec/numerics/FloatingHardwareConsistency.v)) brackets `|log2 a|` between the midpoints below and above the result. Half a step is at most `2^-24 |log2 a| (1 + 2^-23) + 2^-150`, which is below `2^-23 + 2^-22 |E|`. `fp32_witness_hardware_documented` covers all three functions.

The CPU model realizes the witness as `(float)log2((double)a)`, except for the 138 words of lg2_exception_table.txt. The double value of each of those words lies within 2^-50 of an FP32 rounding boundary, so their results were computed with 300-bit arithmetic.

- `host_witness_check check-lg2` checks the realization against `(float)log2l(a)` on all 2^32 words.
- Every word off the table is farther than 2^-58 from a boundary.
- `realization_digest.py` checks the extracted OCaml text against the host on all 2^32 words.

### Proved bound

`fp32_log_hw_permitted_declared` ([FloatingHardwareBound.v](../src/spec/numerics/FloatingHardwareBound.v)) covers every permitted result `y` and needs no hardware hypothesis:

- A positive finite `x` in binade `E` gives a finite `y` with `|y - ln x| <= 2^-23 + 3 * 2^-24 |E| + 2^-23 |ln x| + 2^-150`. A positive subnormal `x` may also give `-inf`.
- NaN gives a NaN, `+inf` gives `+inf`, both zeros give `-inf`, and `-inf` and every negative normal input give a NaN. A negative subnormal gives `-inf` or a NaN.
- The proof uses `ln 2 <= 0x3F317218 <= ln 2 + 1.97e-9` and one rounding of the product.

`declared_hardware_log_contract_sound` proves the record `declared_hardware_log_contract`, which the public API reports as `finite_input_outcomes`. `declared_hardware_log_contract_computed` gives the same result for the source meaning under `fp32_hardware_documented hw`.

On `1, 2)` the bound is `2^-23 + 2^-23 ln x`. Near `x = 1` it is therefore absolute, not relative. A consumer such as `log1p(e)` for small `e` must handle that regime itself.

### Validation

| Check | Inputs | Result |
| --- | ---: | --- |
| `lg2.approx.f32` against the declared set | all 2^32 words | 0 violations. Maximum 0.9815 of the bound on `[1, 2)` and for normal words, 0.498 for subnormal words. The documented 2^-22.6 is exceeded on `[1, 2)` (1.016 x 2^-22.6). Every special value matches the table; negative subnormals give a NaN. |
| `mul.rn.f32(lg2.approx.f32(x), 0x3F317218)` against the declared log bound | all 2^32 words | 0 violations. Maximum 0.901 of the bound. |
| results within 2^-20 of a limit, re-checked with 80-digit logarithms | | none occurred |
| determinism ([runs): 4 runs per chunk, rotated tile-to-block mappings, 108 SMs | 4 chunks of 2^28 words | bitwise identical; 64,318 to 64,987 of 65,536 tiles ran on different SMs per pair of runs |
| CPU realization against `log2l`, and OCaml against the host | all 2^32 words | 0 mismatches; all digests equal |
| native conformance: serial, `loop.parallelize`, and `loop.parallelize` + `loop.vectorize 4` | 3 x 71 cases, 66,588 words each | every native and model word within the bound; the model equals the witness reference; framing and 4096-byte guards bitwise; the PTX has only `lg2.approx.f32` and `mul.rn.f32` |
| `compute-sanitizer --tool memcheck` on the same three schedules | 27 cases | 0 errors |

```sh
python3 test/compiler/test_fp32_hw_log_source_api.py
CUDA_VISIBLE_DEVICES=0 python3 test/differential/fp32_hw_log_source_conformance.py --output <dir>
```

## Validation

```sh
python3 test/compiler/test_fp32_hw_approx_source_api.py
python3 test/local/test_swish_hw_policy.py
python3 test/local/test_tanh_hw_policy.py
CUDA_VISIBLE_DEVICES=0 python3 test/differential/fp32_hw_approx_source_conformance.py --output <dir>
```

Hardware premise validation records live under [docs/validation/](validation/).
[Swish](../bench/kernelbench/l1/activation/swish/README.md) and [Tanh](../bench/kernelbench/l1/activation/tanh/README.md) record their registered schedules and measurements.

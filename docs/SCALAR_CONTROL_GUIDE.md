# Scalar loop carries and readonly conditionals

Use an ordered carry list when a loop must retain more than one scalar value.
Use a readonly `scf.if` when only one of two complete computations must run.
These source features use shared admission, execution, emission, and replay,
providing prerequisites for guarded FP16 accumulation.

## Retain two values through a loop

The supported carry types are `index`, `i1`, `i8`, `i16`, `i32`, `i64`,
`f16`, and `f32`. The initial value, block argument, yield, and result have
the same type at each position. The order stays fixed.

This fragment retains a half accumulator and a Boolean value:

```mlir
%sum, %valid = scf.for %j = %zero to %count step %one
    iter_args(%acc = %half_zero, %ok = %true) -> (f16, i1) {
  %left = memref.load %a[%j] : memref<16xf16>
  %right = memref.load %b[%j] : memref<16xf16>
  %next = math.fma %left, %right, %acc : f16
  scf.yield %next, %ok : f16, i1
}
```

The example shows the binding order. It carries `%ok` unchanged.
A transformation that updates this flag must prove what that update means.
An empty loop returns both initial values.
The [complete test fixture](../test/compiler/fixtures/multi_scalar_carry.mlir)
contains the source envelope, constants, loads, and final store.

The pinned MLIR parser can print a result group as `%r:2`, with uses
`%r#0` and `%r#1`. The converter retains the same ordered results and accepts
`%r` as the first-result alias. The emitter uses explicit result names.
Memref, vector, and tensor carries require additional shared support.
Primitive operations still have zero or one result.

## Select one readonly computation

```mlir
%selected = scf.if %condition -> (i32) {
  %loaded = memref.load %left[%zero] : memref<1xi32>
  scf.yield %loaded : i32
} else {
  %loaded = memref.load %right[%zero] : memref<1xi32>
  scf.yield %loaded : i32
}
memref.store %selected, %output[%zero] : memref<1xi32>
```

Admission checks a defined `i1` condition, one fresh scalar result, and a
complete typed yield in each branch. Both branches start with the parent
facts. Each branch must be readonly. Loads, scalar arithmetic, nested bounded
readonly loops, and nested supported conditionals are permitted.
Stores, barriers, packet nodes, and vector nodes in a branch are refused.

The certificate gives a sufficient execution budget for either branch.
Execution runs only the selected branch and restores the parent environment
with its result. The branch memory stays equal to the incoming memory.
Sibling branches can use the same local spelling, such as `%loaded`.
Each receives a distinct normalized identifier. A local value is available
only inside its own region.

Use the complete [integer selection example](../examples/readonly-if/choose_readonly.mlir)
or the [half-fold example](../examples/readonly-if/half_readonly_fold.mlir).
The latter also uses the checked direct FP16 FMA intrinsic.

## Run a declared software unary only when necessary

A select evaluates both of its operands.
If one operand uses the declared software exponential, each element runs all 55 expansion operations.
Put the exponential in this exact readonly conditional to skip it for the other elements:

```mlir
%e = scf.if %c -> (f32) {
  %t = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
  scf.yield %t : f32
} else {
  scf.yield %x : f32
}
```

The decoder reads this conditional as one floating instruction, `FloatGuardedSoftwareUnary`, with operands `[c; x]`.
When `c` is true, the result is the declared exponential of `x`.
When `c` is false, the result is the binding of `x`, unchanged.
A poison condition is undefined, as for every `scf.if`.
The then-branch must contain only the declared unary of the value that the else-branch yields.
Any other branch shape stays an ordinary readonly conditional.
The rule accepts any declared software unary in the then-branch: currently `fp32-exp-software/v2` and `fp32-exp-approx/v1`.
The decoding, the equivalence theorems and the exact native outcome are generic in the algorithm.

[GuardedSoftwareSemantics.v](../src/spec/ir/GuardedSoftwareSemantics.v) proves that this decoding keeps the meaning of the conditional.
Assume three facts: the condition is a typed `i1` binding, `x` is a typed FP32 binding, and the then-branch result identifier is unbound.
The facts hold for every index width, configuration, context, environment, memory and fuel.
Under them, `guarded_software_conditional_semantics` shows one of two outcomes for the conditional.
It runs out of fuel, or it returns exactly the outcome of the guarded instruction.
That outcome includes the environment, the memory, `Undefined` for a poison condition, and the failure outcomes.
`guarded_software_conditional_fueled` removes the fuel case when the branch fuel is at least two.
`guarded_software_decoded_semantics` states both results for every conditional that `guarded_software_decoded` replaces.

Because the decoded body has no nested control, `loop.parallelize` and `loop.vectorize` accept it.
The vector pass prints four renamed lane conditionals, each with the lane's own condition.
The printer emits the conditional as written, with the private exponential scope inside the then-branch.
The native relation either returns the operand or runs the same expansion as the unconditional exponential.
Both cases are exact.
The instruction is therefore not an arithmetic operation in `floating_operation_arithmetic`, and its native outcome equals its reference result bit for bit.
A false condition keeps the payload and sign of a NaN operand.

The guarded result can be the loaded `x`, so it is not an arithmetic origin for the native observation.
A store of the guarded result itself therefore keeps exact byte comparison: an output view with that store is an exact view.
Arithmetic on the result is an origin.
The flat observer also accepts scalar flags, for example `arith.ori` of two comparisons.
The numerical contract reports each guarded site with its `x` operand and the declared profile.
The ELU and SELU sources in [`bench/problems/kernelbench_elu_selu`](../bench/problems/kernelbench_elu_selu/README.md) use this form.
The [public regression](../test/compiler/test_guarded_software_source_api.py) also maps a second body, in which the condition comes from another view.
It also checks the refused shapes.
In a two-output source, it checks that a NaN payload passed by the else branch must keep its exact bits, and that a canonical NaN in its place is refused.

## Map output folds with a conditional

The mapped admission and continuation certificates support readonly
conditionals. The current output-fold ownership query accepts the final
conditional inside a constant one-iteration readonly loop:

```mlir
%selected = scf.for %once = %zero to %one step %one
    iter_args(%initial = %fast) -> (f16) {
  %choice = scf.if %valid -> (f16) {
    scf.yield %initial : f16
  } else {
    // Run the complete original fold here, from its original zero seed.
    scf.yield %fallback : f16
  }
  scf.yield %choice : f16
}
// The enclosing output iteration stores %selected once.
```

This is a schematic fallback body. The generated program must contain and
prove the complete original computation in that branch.
The wrapper retains the existing output ownership and readonly frame proofs.
Its iteration count is one. Direct outer conditionals remain unsupported by
the output-fold ownership query.
The [mapped public regression](../test/compiler/test_mapped_readonly_if_source_api.py)
contains a complete integer example, applies `loop.map_output_folds`, executes
both branches and the nested fallback, and replays each receipt.

## Floating observation and native validation

Floating arithmetic detection now traverses both branches and the following
sequence. A source whose floating output scope cannot be derived reports
`unsupported-arithmetic-observation/v1`. Such a source needs shared observation
support before the native floating comparison workflow can validate it.
The half conditional example currently has this boundary.
Integer conditional examples retain exact byte observations.

The source features preserve completion and the modeled instruction behavior.
The FP16 example is an ordinary source program. Changing an existing FP32
source to FP16 accumulation requires the separate transformation and numerical
proof described in the [budget recipe guide](NUMERICAL_BUDGET_RECIPES.md).
Native compilation retains the existing external backend and target premises.

Run the shared checks with the pinned toolchain:

```sh
make guarded-source-support-regression
make half-dot-runtime-guard-regression
```

The first target checks carry order, branch scope, completion, refusal cases,
actual mapping, complete modeled observations, and fresh replay. The second
checks the arithmetic guard boundaries and actual half FMA results.

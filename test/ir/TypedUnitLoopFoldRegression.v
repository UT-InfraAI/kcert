From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeTypes FloatingValue FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.tiling Require Import PartialWindowOrder TypedUnitLoopFold.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition unit_test_memory:byte_memory:=fun _=>None.
Definition unit_test_check(values:list Z):=Nat.eqb(List.length values)1.
Definition unit_test_body:typed_loop_body Z:=fun index values memory=>
  match values with[value]=>Returned([10*value+index],memory)|_=>Unsupported "bad arity"end.

Example real_unit_loop_order_sensitive_result :
  run_typed_for 3 Index64 unit_test_check unit_test_body 0 3 1[0]unit_test_memory=
    Returned([12],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example grouped_partial_windows_have_the_same_actual_typed_result :
  fold_left(fun state group=>fold_left(typed_unit_iteration unit_test_check unit_test_body)
    (partial_window_indices 2 3 group)state)(seq 0(partial_window_count 2 3))
    (Returned([0],unit_test_memory))=Returned([12],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example insufficient_source_fuel_is_still_exhausted :
  run_typed_for 2 Index64 unit_test_check unit_test_body 0 3 1[0]unit_test_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example zero_iterations_never_call_an_undefined_body :
  run_typed_for 0 Index64 unit_test_check(fun _ _ _=>Undefined "unused")0 0 1[0]unit_test_memory=
    Returned([0],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example every_callback_result_is_still_type_checked :
  run_typed_for 1 Index64 unit_test_check(fun _ _ memory=>Returned([],memory))0 1 1[0]unit_test_memory=
    Unsupported "region result types or values".
Proof. vm_compute;reflexivity. Qed.

Theorem all_nonreturned_outcomes_are_retained : forall(reason:string),
  run_typed_for 3 Index64 unit_test_check(fun _ _ _=>Unsupported reason)0 3 1[0]unit_test_memory=Unsupported reason /\
  run_typed_for 3 Index64 unit_test_check(fun _ _ _=>Exhausted)0 3 1[0]unit_test_memory=Exhausted /\
  run_typed_for 3 Index64 unit_test_check(fun _ _ _=>Undefined reason)0 3 1[0]unit_test_memory=Undefined reason /\
  run_typed_for 3 Index64 unit_test_check(fun _ _ _=>Blocked reason)0 3 1[0]unit_test_memory=Blocked reason.
Proof. intros;vm_compute;repeat split;reflexivity. Qed.

Definition unit_test_fp32_check:=runtime_arguments_check Index64[FloatingType Binary32].
Definition unit_test_zero_fma:typed_loop_body runtime_binding:=fun _ values memory=>
  match values with[carry]=>
    bind_execution(eval_floating Index64(FloatFMA Binary32 NearestEven)
      [FloatingBinding(FloatBits Binary32 0);FloatingBinding(FloatBits Binary32 0);carry])
      (fun value=>Returned([value],memory))
  |_=>Unsupported "bad FMA carry"end.
Definition unit_test_zero_muladd:typed_loop_body runtime_binding:=fun _ values memory=>
  match values with[carry]=>
    bind_execution(eval_floating Index64(FloatBinary Binary32 NearestEven ComputeMultiply)
      [FloatingBinding(FloatBits Binary32 0);FloatingBinding(FloatBits Binary32 0)])
      (fun product=>bind_execution(eval_floating Index64(FloatBinary Binary32 NearestEven ComputeAdd)[carry;product])
        (fun value=>Returned([value],memory)))
  |_=>Unsupported "bad mul/add carry"end.

Example actual_fp32_FMA_padded_update_would_lose_negative_zero :
  run_typed_for 1 Index64 unit_test_fp32_check unit_test_zero_fma 0 1 1
    [FloatingBinding(FloatBits Binary32 2147483648)]unit_test_memory=
    Returned([FloatingBinding(FloatBits Binary32 0)],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_fp32_muladd_padded_update_would_lose_negative_zero :
  run_typed_for 1 Index64 unit_test_fp32_check unit_test_zero_muladd 0 1 1
    [FloatingBinding(FloatBits Binary32 2147483648)]unit_test_memory=
    Returned([FloatingBinding(FloatBits Binary32 0)],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_fp32_guarded_full_window_skips_every_padded_FMA :
  run_typed_for 32 Index64 unit_test_fp32_check
    (guarded_typed_loop_body(fun index=>index<?0)unit_test_zero_fma)0 32 1
    [FloatingBinding(FloatBits Binary32 2147483648)]unit_test_memory=
    Returned([FloatingBinding(FloatBits Binary32 2147483648)],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_fp32_guarded_full_window_skips_every_padded_muladd :
  run_typed_for 32 Index64 unit_test_fp32_check
    (guarded_typed_loop_body(fun index=>index<?0)unit_test_zero_muladd)0 32 1
    [FloatingBinding(FloatBits Binary32 2147483648)]unit_test_memory=
    Returned([FloatingBinding(FloatBits Binary32 2147483648)],unit_test_memory).
Proof. vm_compute;reflexivity. Qed.

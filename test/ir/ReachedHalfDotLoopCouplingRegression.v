From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Domains.halfdot Require Import ReachedHalfDotLoopCoupling.
Import ListNotations.
Open Scope Z_scope.
Definition reached_test_memory:byte_memory:=fun _=>None.
Definition reached_test_body:runtime_loop_body:=fun index carried memory=>
 if(0<=?index)&&(index<?2)then Returned(carried,memory)else Exhausted.
Example reached_index_zero_is_checked:reached_half_dot_indexb 2 0=true.
Proof. reflexivity. Qed.
Example reached_upper_boundary_is_excluded:reached_half_dot_indexb 2 2=false.
Proof. reflexivity. Qed.
Example negative_index_is_excluded:reached_half_dot_indexb 2(-1)=false.
Proof. reflexivity. Qed.
Example zero_trip_has_no_admission_callback:
 run_runtime_for 0 Index64[](restrict_half_dot_callback 0 reached_test_body)0 0 1[]reached_test_memory=
 Returned([],reached_test_memory).
Proof. reflexivity. Qed.
Example reversed_empty_loop_has_no_admission_callback:
 run_runtime_for 0 Index64[](restrict_half_dot_callback 0 reached_test_body)3 0 1[]reached_test_memory=
 Returned([],reached_test_memory).
Proof. reflexivity. Qed.
Example original_two_iterations_complete_with_no_all_integer_body_model:
 run_runtime_for 5 Index64[]reached_test_body 0 2 1[]reached_test_memory=Returned([],reached_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example proof_wrapper_preserves_actual_original_execution:
 run_runtime_for 5 Index64[](restrict_half_dot_callback 2 reached_test_body)0 2 1[]reached_test_memory=
 Returned([],reached_test_memory).
Proof. rewrite runtime_half_dot_reached_only by lia;exact original_two_iterations_complete_with_no_all_integer_body_model. Qed.
Example body_has_no_execution_at_the_unreached_upper_boundary:
 reached_test_body 2[]reached_test_memory=Exhausted.
Proof. reflexivity. Qed.
Example insufficient_loop_fuel_still_exhausts:
 run_runtime_for 1 Index64[](restrict_half_dot_callback 2 reached_test_body)0 2 1[]reached_test_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.

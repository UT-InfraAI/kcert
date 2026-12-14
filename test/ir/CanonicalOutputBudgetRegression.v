(** Complete K256 fallback, exceptional outputs and exact contribution checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR FloatingOps FloatingCompute FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Numerics.output Require Import PublishedParallelPolicy.
From Kcert.Test.ir Require Import AWQPostEntry OriginalOperandCouplingRegression.
From Kcert.Test.ir Require Import CanonicalOutputRegression.
From Kcert.Numerics.output Require Import ActualCanonicalOutputBudget.
From Kcert.Numerics.output Require Import CanonicalOutputBudgetFactory.
Import ListNotations.
Open Scope Z_scope.
Definition budget_actual_result fuel count x initialized partial flag:=
 match eval_region_in_context fuel Index64 a100_byte_memory_config operand_context YieldExit[]awq_leader_branch(output_candidate_parent count)
 (output_candidate_memory count x initialized partial flag)with
 |Returned([],memory)=>floating_slot_value LittleEndian memory output_observed_slot|_=>None end.
Definition budget_constant_one(_ : Z):=15360.
Example actual_full_k256_fallback_stores_all_256_original_terms:
 budget_actual_result 512 256 budget_constant_one false 2143289344 false=Some 23552.
Proof. vm_compute;reflexivity. Qed.
Definition budget_last_nan index:=if Z.eqb index 255 then 32256 else 15360.
Example actual_full_k256_fallback_keeps_last_exceptional_operand:
 budget_actual_result 512 256 budget_last_nan true 2143289344 false=Some 32256.
Proof. vm_compute;reflexivity. Qed.
Example actual_zero_count_remains_exact_positive_zero:
 budget_actual_result 128 0 budget_constant_one true 0 true=Some 0.
Proof. vm_compute;reflexivity. Qed.
Definition budget_nan_samples:=[(0,(FloatingBinding(FloatBits Binary16 15360),FloatingBinding(FloatBits Binary16 32256)))].
Example exceptional_original_recipe_has_zero_selected_budget:
 source_half_dot_finiteb budget_nan_samples=false /\original_guarded_fp16_budget budget_nan_samples=0.
Proof. vm_compute;split;reflexivity. Qed.
Example exceptional_false_flag_has_zero_contribution:
 actual_flag_error_contribution false budget_nan_samples=0 /\floating_budget_equivb Binary16 0 32256 32256=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition budget_large_samples:=[(0,(FloatingBinding(FloatBits Binary16 15360),FloatingBinding(FloatBits Binary16 22536)))].
Example finite_cap_failure_has_finite_source_and_zero_actual_contribution:
 source_half_dot_finiteb budget_large_samples=true /\actual_flag_error_contribution false budget_large_samples=0 /\(original_guarded_fp16_budget budget_large_samples>0).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example zero_numerical_budget_alone_permits_zero_sign_change:
 floating_budget_equivb Binary16 0 0 32768=true.
Proof. vm_compute;reflexivity. Qed.

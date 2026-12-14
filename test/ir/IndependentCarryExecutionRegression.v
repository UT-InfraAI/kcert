(** Completed nested prefixes, exact tail slices, and refused stale results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext SerialInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValuePrefix.
From Kcert.Analyses.prefix Require Import StructuredPrefixSuccessfulFacts.
From Kcert.Forms.distribute_carries Require Import CarryProjectionSlices IndependentCarryProjection.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
Import ListNotations.
Open Scope nat_scope.
Definition execution_prefix:=
 [capture_index_constant 0 0;capture_index_constant 1 4;capture_index_constant 2 1;
  FloatingInstruction 3(FloatConstant Binary32 2147483648%Z)[];
  ForInstruction 0 1 2 4[5][3][6][FloatingType Binary32](RegionEnd YieldExit[5])].
Definition execution_empty_environment:runtime_environment:=fun _=>None.
Definition execution_empty_memory:byte_memory:=fun _=>None.
Definition execution_context:=PhysicalContext a100_launch_limits serial_launch_context.
Example active_tail_slice_keeps_negative_zero_bits:
 singleton_carry_projection 1(firstn 2[FloatingBinding(FloatBits Binary32 0);
   FloatingBinding(FloatBits Binary32 2147483648)])=[FloatingBinding(FloatBits Binary32 2147483648)].
Proof. reflexivity. Qed.
Example all_32_typed_carries_can_be_sliced_at_the_tail:
 runtime_arguments_check Index64(repeat(FloatingType Binary32)4)
   (firstn 4(repeat(FloatingBinding(FloatBits Binary32 2147483648))32))=true.
Proof. apply(uniform_runtime_firstn_typed 4 32 Index64(FloatingType Binary32)
 (repeat(FloatingBinding(FloatBits Binary32 2147483648))32));[lia|vm_compute;reflexivity]. Qed.
Example a_tail_slice_beyond_the_full_vector_is_not_claimed_typed:
 runtime_arguments_check Index64(repeat(FloatingType Binary32)33)
   (firstn 33(repeat(FloatingBinding(FloatBits Binary32 0))32))=false.
Proof. reflexivity. Qed.
Example original_nested_prefix_is_admitted:
 match certify_contextual_value_prefix Index64 serial_launch_shape[]execution_prefix with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example completed_nested_prefixes_with_different_fuel_have_the_same_result:forall first_fuel second_fuel
 first_remaining first_after first_final second_remaining second_after second_final,
 eval_instruction_prefix first_fuel Index64 a100_byte_memory_config execution_context execution_prefix execution_empty_environment execution_empty_memory=
   Returned(first_remaining,(first_after,first_final))->
 eval_instruction_prefix second_fuel Index64 a100_byte_memory_config execution_context execution_prefix execution_empty_environment execution_empty_memory=
   Returned(second_remaining,(second_after,second_final))->
 first_after=second_after/\first_final=second_final.
Proof. intros;eapply completed_structured_prefix_same_result;[|exact H|exact H0];vm_compute;reflexivity. Qed.
Example stale_result_identity_is_refused:
 match certify_contextual_value_prefix Index64 serial_launch_shape[]
   (execution_prefix++[capture_index_constant 6 42])with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

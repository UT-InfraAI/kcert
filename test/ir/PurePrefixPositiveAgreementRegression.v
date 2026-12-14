(** Cloned source controls across added scratch bindings and distinct contexts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefixPositiveAgreement.
Import ListNotations.
Open Scope Z_scope.
Definition control_source:runtime_environment:=fun id=>if Nat.eqb id 0 then Some(ScalarBinding(Bits Index 8))else None.
Definition control_candidate:runtime_environment:=fun id=>if Nat.eqb id 90 then Some(FloatingBinding(FloatBits Binary32 0))else control_source id.
Definition control_prefix:=[ScalarInstruction 1
 {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[OverflowFlags false false]|}[0%nat;0%nat];
 FloatingInstruction 2(FloatConstant Binary32 0)[]].
Definition control_source_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Definition control_candidate_context:=LogicalContext{|context_block:=9;context_thread:=7|}.
Definition control_result context env:=match eval_pure_prefix Index64 context control_prefix env with Returned local=>local|_=>fun _=>None end.
Example extra_scratch_binding_retains_all_original_values:existing_bindings_preserved control_source control_candidate.
Proof.
 intros id value Known;unfold control_source in Known;destruct(Nat.eqb id 0)eqn:Zero;[|discriminate].
 apply Nat.eqb_eq in Zero;subst id;exact Known.
Qed.
Example cloned_prefix_retains_all_computed_source_values:
 existing_bindings_preserved(control_result control_source_context control_source)(control_result control_candidate_context control_candidate).
Proof.
 eapply actual_paired_pure_prefix_preserves_values with(prefix:=control_prefix)(iw:=Index64)
 (source_context:=control_source_context)(candidate_context:=control_candidate_context)(first:=control_source)(second:=control_candidate).
 - reflexivity.
 - reflexivity.
 - exact extra_scratch_binding_retains_all_original_values.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example original_dynamic_control_is_preserved:control_result control_candidate_context control_candidate 0%nat=Some(ScalarBinding(Bits Index 8)).
Proof. vm_compute;reflexivity. Qed.
Example computed_scalar_control_is_preserved:control_result control_candidate_context control_candidate 1%nat=Some(ScalarBinding(Bits Index 16)).
Proof. vm_compute;reflexivity. Qed.
Example computed_floating_control_is_preserved:control_result control_candidate_context control_candidate 2%nat=Some(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example unrelated_scratch_binding_is_retained:control_result control_candidate_context control_candidate 90%nat=Some(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Definition control_collision:runtime_environment:=fun id=>if Nat.eqb id 1 then Some(ScalarBinding(Bits Index 99))else control_source id.
Example duplicate_source_result_is_refused:match eval_pure_prefix Index64 control_candidate_context control_prefix control_collision with Unsupported _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition changed_control:runtime_environment:=fun id=>if Nat.eqb id 0 then Some(ScalarBinding(Bits Index 9))else None.
Example changed_original_input_changes_the_result:control_result control_candidate_context changed_control 1%nat=Some(ScalarBinding(Bits Index 18)).
Proof. vm_compute;reflexivity. Qed.
Example changed_input_fails_the_required_frame:~existing_bindings_preserved control_source changed_control.
Proof. intros Frame;pose proof(Frame 0%nat(ScalarBinding(Bits Index 8))eq_refl)as Same;discriminate Same. Qed.

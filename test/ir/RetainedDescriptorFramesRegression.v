(** The descriptor invariant crosses actual nested prefixes and block releases. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref RankedLayout ThreadStep Interleaving Barrier FixedViews Progress PhaseAdmission.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredPrefixCursorRegression ScopedReadonlyLoopFusionRegression
 BarrierCutAdmissionRegression PendingReleaseFrameRegression.
From Kcert.Analyses Require Import boolean.RetainedDescriptorFrames collective.CollectiveRetainedDescriptorFrames.
From Kcert.Test.ir Require Import FusedExecutionRelationRegression FusedLaunchParticipantsRegression.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module C:=InferredPrefixCursorRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Module A:=BarrierCutAdmissionRegression.
Module R:=PendingReleaseFrameRegression.
Module E:=FusedExecutionRelationRegression.
Module T:=FusedLaunchParticipantsRegression.
Lemma test_view_injective:forall id space,descriptor_injective(F.fusion_view id space).
Proof. intros;apply identity_descriptor_injective;split;reflexivity. Qed.
Lemma test_environment_injective:environment_views descriptor_injective C.cursor_origin.
Proof.
 intros id binding Known;unfold C.cursor_origin in Known;destruct(Nat.eqb id 6).
 - injection Known as <-;apply test_view_injective.
 - unfold S.scoped_parent in Known;destruct(Nat.eqb id 100);[injection Known as <-;exact I|].
   unfold S.scoped_root in Known;destruct(Nat.eqb id 70);[injection Known as <-;exact I|].
   destruct(Nat.eqb id 71);[injection Known as <-;exact I|].
   destruct id as[|[|[|[|[|[|id]]]]]];cbn[F.fusion_environment]in Known;try discriminate;
    injection Known as <-;try exact I;apply test_view_injective.
Qed.
Lemma workgroup_environment_injective:forall block,environment_views descriptor_injective(A.cut_environment block).
Proof.
 intros block id binding Known;unfold A.cut_environment in Known;destruct(block&&Nat.eqb id 1);
 [injection Known as <-;apply test_view_injective|eapply test_environment_injective;exact Known].
Qed.
Lemma actual_nested_initial_descriptor_frame:retained_collective_descriptor_frame descriptor_injective A.cut_initial.
Proof.
 constructor;[|constructor;[|constructor]];split;[|exact I| |exact I];split;
 [reflexivity|split;[apply workgroup_environment_injective|exact I]|reflexivity|split;[apply workgroup_environment_injective|exact I]].
Qed.
Example the_checked_fragment_accepts_a_retained_barrier:
 retained_fixed_views_region A.cut_program=true.
Proof. reflexivity. Qed.
Example a_new_view_needs_its_own_layout_rule:forall result source constraints,
 retained_fixed_views_region(RegionDo(CastInstruction result source constraints)(RegionEnd ReturnExit[]))=false.
Proof. intros;reflexivity. Qed.
Example a_new_subview_needs_its_own_layout_rule:forall result source offsets sizes strides constraints,
 retained_fixed_views_region(RegionDo(SubViewInstruction result source offsets sizes strides constraints)(RegionEnd ReturnExit[]))=false.
Proof. intros;reflexivity. Qed.
Example every_actual_nested_launch_state_has_valid_layouts:forall state,
 reachable_collective A.cut_initial state->state_layouts_valid state.
Proof. intros;eapply retained_collective_reachable_layouts;[exact actual_nested_initial_descriptor_frame|eassumption]. Qed.
Lemma actual_mixed_initial_descriptor_frame:retained_collective_descriptor_frame descriptor_injective T.candidate_state.
Proof.
 constructor.
 - split;split;[reflexivity|split;[exact test_environment_injective|exact I]|reflexivity|split;[exact test_environment_injective|exact I]].
 - constructor;[split;[split;[reflexivity|split;[exact test_environment_injective|exact I]]|exact I]|constructor].
Qed.
Example a_foreign_block_release_keeps_all_descriptor_layouts:state_layouts_valid T.candidate_released.
Proof.
 eapply retained_collective_frame_layouts;eapply retained_collective_action_descriptor_frame;
 [exact actual_mixed_initial_descriptor_frame|exact T.actual_other_block_release].
Qed.
Example the_initial_constructor_uses_only_a_finite_body_check:
 retained_control_views descriptor_injective(initial_thread_control A.cut_program(A.cut_environment false)).
Proof. apply retained_initial_control_descriptor_frame;[reflexivity|apply workgroup_environment_injective]. Qed.

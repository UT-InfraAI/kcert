(** Setup and selected-release evidence compose with the existing mixed pool. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame collective.SingleBarrierCollective collective.SingleBarrierWaitingControl collective.CollectiveInitializationFrame.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanPublicationPool boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import publication.CheckedSelectedCanonicalRelease.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory execution.SelectedCanonicalControl.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame DeferredEnvironmentPool.
From Kcert.Analyses Require Import boolean.CheckedBooleanCollectiveAdmission collective.CheckedSelectedCanonicalPool.
Import ListNotations.
Section PostPoolTransfer.
Variable settings:interleaving_settings.
Local Notation iw:=(launch_index_width(settings_limits settings)).
Local Notation cfg:=(settings_memory settings).
Local Notation limits:=(settings_limits settings).
Local Notation shape:=(settings_shape settings).
Variable base:byte_memory.
Variable initial_facts:admission_facts.
Variable source:structured_region.
Variable operand_prefix:list structured_instruction.
Variable syntax:boolean_block_protocol_syntax.
Variable checked:checked_boolean_block_protocol iw(launch_context_scope shape)initial_facts source operand_prefix syntax.
Variable partial_view flag_view:N->memref_descriptor.
Variable P:launch_context->runtime_environment->Prop.
Variable origin:launch_context->runtime_environment.
Variable extent:Z.
Variable roles:canonical_post_roles.
Variable parameters:list(nat*runtime_type).
Variable original_prefix:list structured_instruction.
Variable post_checked:checked_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)roles parameters original_prefix(protocol_post syntax).
Variable batch column:launch_context->Z.
Variable batch_upper column_upper:Z.
Local Notation Coordinates:=(fun physical=>selected_coordinate_bindings roles(batch physical)batch_upper(column physical)column_upper).
Local Notation Deferred:=(deferred_environment_pool settings(protocol_setup syntax)(boolean_protocol_following syntax)origin Coordinates).
Local Notation Boundaries:=(fun physical=>check_bound_launch_context limits shape physical=Returned tt /\
 deferred_environment_boundary_for settings(protocol_setup syntax)origin Coordinates physical).
Local Notation Selected:=(checked_selected_post_pool settings initial_facts source operand_prefix syntax checked P roles parameters original_prefix post_checked batch column batch_upper column_upper).
Local Notation Mixed:=(checked_boolean_collective_invariant settings base initial_facts source operand_prefix syntax checked partial_view flag_view P origin extent roles parameters original_prefix post_checked).
Hypothesis PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax.
Hypothesis FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax.
Hypothesis TidIdentity:canonical_tid_id roles=protocol_tid_id syntax.
Hypothesis Extent:extent=canonical_extent roles.
Hypothesis CompleteExtent:extent=dimensions_volume(launch_block shape).
Theorem selected_coordinate_environment_stable:forall physical,environment_frame_property(Coordinates physical).
Proof.
 intros physical before after Frame[A[B[C D]]];repeat split;eapply Frame;eassumption.
Qed.
Definition selected_collective_frames state:=Deferred state /\Selected state /\
 Forall(fun thread=>Boundaries(thread_context(collective_thread thread)))(collective_threads state).
Theorem checked_selected_collective_frames_step:forall state action next events,
 Mixed state->selected_collective_frames state->traced_action action state=Returned(next,events)->selected_collective_frames next.
Proof.
 intros state action next events[Settings[Initialized[Statics[Uniform[Waiting[Pre Post]]]]]][Environment[SelectedPool Contexts]]Step.
 split.
 - destruct action as[index|index].
   + eapply deferred_environment_pool_advance;[apply selected_coordinate_environment_stable|exact Settings|exact Contexts|exact Environment|exact Step].
   + eapply deferred_environment_pool_release;[intros operation operands rest;discriminate|exact Waiting|exact Environment|exact Step].
 - split.
   + destruct action as[index|index].
     * eapply checked_selected_post_pool_advance;[exact Settings|exact Statics|exact SelectedPool|exact Step].
     * eapply checked_selected_post_pool_release;[exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact Extent|exact CompleteExtent|
       exact Settings|exact Initialized|exact Statics|exact Uniform|exact Waiting|exact Pre|exact SelectedPool| |exact Step].
       intros thread env Member Control.
       pose proof(proj1(Forall_forall _ _)Environment thread Member)as Frame.
       unfold deferred_environment_for in Frame;rewrite Control in Frame.
       eapply deferred_environment_frame_at_barrier with(following:=boolean_protocol_following syntax);[intros operation operands rest;discriminate|exact Frame].
   + exact(actual_collective_context_property_preserved Boundaries action state next events Contexts Step).
Qed.
Theorem checked_selected_collective_frames_reachable:forall initial state,
 collective_publications initial=[]->Deferred initial->
 Forall(fun thread=>Boundaries(thread_context(collective_thread thread)))(collective_threads initial)->
 (forall current,reachable_collective initial current->Mixed current)->
 reachable_collective initial state->selected_collective_frames state.
Proof.
 intros initial state Empty Environment Contexts Ordinary Reach;induction Reach.
 - split;[exact Environment|];split;[|exact Contexts].
   intros thread Member Released;rewrite Empty in Released;discriminate.
 - eapply checked_selected_collective_frames_step;[apply Ordinary;exact Reach|exact IHReach|exact H].
Qed.
End PostPoolTransfer.

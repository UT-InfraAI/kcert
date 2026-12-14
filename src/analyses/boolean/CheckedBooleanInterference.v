(** * Other actual participant actions preserve a checked pre capability.
    Only the selected participant executes. Its memory event is classified
    by the finite protocol and its physical owner is derived from the machine. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace OperationalCommutation OwnershipFrontier.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.SingleBarrierCollective.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma owned_block_protocol_write_role :forall inputs output slot state event,
 owned_block_pool_event inputs output slot state event ->event_mode event=WriteAccess ->
 dense_lane_publication_event event \/event_domain event=GlobalDomain.
Proof.
 intros inputs output slot state event Role Write;unfold owned_block_pool_event,owned_block_publication_event in Role.
 destruct(single_barrier_released _ _).
 - destruct Role as[_[Input|[Scratch|Output]]].
   + destruct Input as[[Domain Mode]Input];congruence.
   + destruct Scratch as[Domain Mode];congruence.
   + right;exact(proj1 Output).
 - destruct Role as[Input|Dense];[destruct Input as[[Domain Mode]Input];congruence|left;exact Dense].
Qed.

Theorem other_actual_participant_preserves_checked_boolean_pre :forall state index next events selected scope physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits(collective_settings state)))scope initial_facts source operand_prefix syntax)
 partial_view flag_view P origin control extent inputs output slot,
 nth_error(collective_threads state)index=Some selected ->
 physical_access_context(thread_context(collective_thread selected))<>physical_access_context physical ->
 checked_boolean_pre_control(launch_index_width(settings_limits(collective_settings state)))scope(settings_memory(collective_settings state))
 (settings_limits(collective_settings state))physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin
 (collective_memory state)control ->
 dense_owned_word_access(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
 (physical_access_context physical)(collective_memory state)partial_view extent ->
 dense_owned_word_access(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
 (physical_access_context physical)(collective_memory state)flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->
 traced_action(AdvanceThread index)state=Returned(next,events) ->
 (forall event,In(MemoryEvent event)events ->owned_block_pool_event inputs output slot state event) ->
 checked_boolean_pre_control(launch_index_width(settings_limits(collective_settings state)))scope(settings_memory(collective_settings state))
 (settings_limits(collective_settings state))physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin
 (collective_memory next)control.
Proof.
 intros state index next events selected scope physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin control extent inputs output slot
 Selected Different Cap PartialAccess FlagAccess PartialSpace FlagSpace Step Roles.
 destruct(traced_advance_origin _ _ _ _ Step)as[actual[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 rewrite Selected in At;inversion At;subst actual;subst next.
 cbn[with_collective collective_memory].
 destruct observation as[event|].
 - destruct(collective_access_effect _ _ _ _ _ _ _ Local Access)as[[Same Read]|Effect];[subst memory;exact Cap|].
   assert(Member:In(MemoryEvent event)events)by(rewrite Events;left;reflexivity).
   assert(Valid:event_valid(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))(collective_memory state)event).
   { exact(proj1(thread_access_valid _ _ _ _ _ _ Access)). }
   destruct(owned_block_protocol_write_role _ _ _ _ _ (Roles event Member)(proj1 Effect))as[Dense|Global].
   + eapply other_owner_write_preserves_checked_boolean_pre;[exact Cap|exact PartialAccess|exact FlagAccess|exact PartialSpace|exact FlagSpace|exact Effect|exact Valid|].
     left;split;[exact Dense|rewrite(proj2(thread_access_valid _ _ _ _ _ _ Access));exact Different].
   + eapply other_owner_write_preserves_checked_boolean_pre;[exact Cap|exact PartialAccess|exact FlagAccess|exact PartialSpace|exact FlagSpace|exact Effect|exact Valid|right;exact Global].
 - pose proof(collective_silent_memory _ _ _ _ _ _ Local Access)as Same;subst memory;exact Cap.
Qed.

Theorem other_actual_participant_fixed_settings_preserves_checked_boolean_pre :forall settings state index next events selected scope physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits(settings)))scope initial_facts source operand_prefix syntax)
 partial_view flag_view P origin control extent inputs output slot,
 collective_settings state=settings ->
 nth_error(collective_threads state)index=Some selected ->
 physical_access_context(thread_context(collective_thread selected))<>physical_access_context physical ->
 checked_boolean_pre_control(launch_index_width(settings_limits(settings)))scope(settings_memory(settings))
 (settings_limits(settings))physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin
 (collective_memory state)control ->
 dense_owned_word_access(launch_index_width(settings_limits(settings)))(settings_memory(settings))
 (physical_access_context physical)(collective_memory state)partial_view extent ->
 dense_owned_word_access(launch_index_width(settings_limits(settings)))(settings_memory(settings))
 (physical_access_context physical)(collective_memory state)flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->
 traced_action(AdvanceThread index)state=Returned(next,events) ->
 (forall event,In(MemoryEvent event)events ->owned_block_pool_event inputs output slot state event) ->
 checked_boolean_pre_control(launch_index_width(settings_limits(settings)))scope(settings_memory(settings))
 (settings_limits(settings))physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin
 (collective_memory next)control.
Proof.
 intros settings state index next events selected scope physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin control extent inputs output slot Settings.
 subst settings;eapply other_actual_participant_preserves_checked_boolean_pre;eassumption.
Qed.

End OutputProfile.

(** * Checked local control supplies the actual complete block publication.
    The whole-pool pre invariant carries a capability for each unreleased
    participant. No array-initialization premise is supplied by the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission collective.SingleBarrierCollective collective.SingleBarrierWaitingControl publication.BlockPublicationLedger admission.ValueSuffixControlAdmission.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.BooleanPublicationPool.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Section CheckedPool.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable limits:launch_limits.
Variable shape:launch_shape.
Variable base:byte_memory.
Variable initial_facts:admission_facts.
Variable source:structured_region.
Variable operand_prefix:list structured_instruction.
Variable syntax:boolean_block_protocol_syntax.
Variable checked:checked_boolean_block_protocol iw(launch_context_scope shape)initial_facts source operand_prefix syntax.
Variable partial_view flag_view:N->memref_descriptor.
Variable P:launch_context->runtime_environment->Prop.
Variable origin:launch_context->runtime_environment.
Definition checked_boolean_pre_pool state:=forall thread,
 In thread(collective_threads state)->single_barrier_released(block_of_thread thread)(collective_publications state)=false ->
 checked_boolean_pre_control iw(launch_context_scope shape)cfg limits(thread_context(collective_thread thread))base
 initial_facts source operand_prefix syntax checked(partial_view(block_of_thread thread))(flag_view(block_of_thread thread))
 (P(thread_context(collective_thread thread)))(origin(thread_context(collective_thread thread)))
 (collective_memory state)(thread_state(collective_thread thread)).

Theorem checked_boolean_waiters_derive_runtime_publication :forall state,
 single_barrier_pool(protocol_barrier syntax)(protocol_post syntax)state ->
 single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)state ->
 checked_boolean_pre_pool state ->
 waiting_boolean_pool iw cfg limits shape base(protocol_partial_view_id syntax)(protocol_partial_result syntax)
 (protocol_flag_view_id syntax)(protocol_flag_word_result syntax)(protocol_validity_result syntax)(protocol_tid_id syntax)
 partial_view flag_view(protocol_barrier syntax)(protocol_post syntax)state.
Proof.
 intros state Uniform Exact Pre thread wait Member Waiting.
 assert(Unreleased:single_barrier_released(block_of_thread thread)(collective_publications state)=false).
 { assert(One:if single_barrier_released(block_of_thread thread)(collective_publications state)
     then single_barrier_post_thread thread else single_barrier_pre_thread(protocol_barrier syntax)(protocol_post syntax)thread).
   { apply(proj1(Forall_forall _ _)Uniform);exact Member. }
   destruct(single_barrier_released(block_of_thread thread)(collective_publications state))eqn:Released;[|reflexivity].
   destruct One as[_[None _]];congruence. }
 destruct(proj1(Forall_forall _ _)Exact thread Member wait Waiting)as[env[Control Resume]].
 pose proof(Pre thread Member Unreleased)as Cap;rewrite Control in Cap.
 destruct(checked_boolean_pre_barrier_base_certificate _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ Cap)as[sink[Suffix Publication]].
 exists sink,source,env;split;[exact Suffix|];split;[exact Control|rewrite Control;exact Publication].
Qed.

Theorem checked_boolean_actual_release_derives_complete_arrays :forall index state next selected wait,
 single_barrier_pool(protocol_barrier syntax)(protocol_post syntax)state ->
 single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)state ->checked_boolean_pre_pool state ->
 release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
 forall lane,(0<=lane<dimensions_volume(launch_block(settings_shape(collective_settings state))))%Z ->
 published_lane_word iw cfg(collective_memory next)(view_allocation(partial_view(block_of_thread selected)))lane /\
 published_lane_word iw cfg(collective_memory next)(view_allocation(flag_view(block_of_thread selected)))lane.
Proof.
 intros index state next selected wait Uniform Exact Pre Release Selected Wait lane Range.
 eapply actual_boolean_release_publishes_complete_arrays;[exact Release|exact Selected|exact Wait|eapply checked_boolean_waiters_derive_runtime_publication;eassumption|exact Range].
Qed.

Theorem checked_boolean_actual_release_derives_dense_arrays :forall index state next selected wait extent,
 single_barrier_pool(protocol_barrier syntax)(protocol_post syntax)state ->
 single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)state ->checked_boolean_pre_pool state ->
 release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
 extent=dimensions_volume(launch_block(settings_shape(collective_settings state))) ->
 published_dense_word_array iw cfg(collective_memory next)(partial_view(block_of_thread selected))extent /\
 published_dense_word_array iw cfg(collective_memory next)(flag_view(block_of_thread selected))extent.
Proof.
 intros index state next selected wait extent Uniform Exact Pre Release Selected Wait Extent;split;intros lane Range.
 - exact(proj1(checked_boolean_actual_release_derives_complete_arrays _ _ _ _ _ Uniform Exact Pre Release Selected Wait lane ltac:(rewrite <-Extent;exact Range))).
 - exact(proj2(checked_boolean_actual_release_derives_complete_arrays _ _ _ _ _ Uniform Exact Pre Release Selected Wait lane ltac:(rewrite <-Extent;exact Range))).
Qed.
End CheckedPool.

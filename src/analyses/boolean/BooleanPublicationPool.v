(** * Actual Boolean local publication covers every participant at release.
    The waiting capability is an internal residual invariant, constructed from
    the checked local loop and its actual two typed word stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding SequenceAdmission StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier MemoryTotality BlockCommutation Memref.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.ValueSuffixControlAdmission publication.BlockPublicationLedger.
From Kcert.Analyses Require Import boolean.BooleanLanePublicationControl vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Definition waiting_boolean_publication iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following memory thread :=
 exists(sink:checked_value_suffix iw cfg(PhysicalContext limits(thread_context(collective_thread thread)))base)root env,
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following /\
 thread_state(collective_thread thread)=publication_barrier_control barrier following env /\
 boolean_lane_publication_control iw(launch_context_scope shape)cfg(PhysicalContext limits(thread_context(collective_thread thread)))base
 sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view
 (Z.of_N(context_thread(physical_access_context(thread_context(collective_thread thread)))))barrier following memory
 (thread_state(collective_thread thread)).
Definition waiting_boolean_pool iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 (partial_view flag_view:N->memref_descriptor)barrier following state :=
 forall thread wait,In thread(collective_threads state) ->collective_wait thread=Some wait ->
 waiting_boolean_publication iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 (partial_view(block_of_thread thread))(flag_view(block_of_thread thread))barrier following(collective_memory state)thread.
Theorem actual_boolean_waiters_have_both_word_ledgers :forall iw cfg limits shape base
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view barrier following state block,
 waiting_boolean_pool iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following state ->
 waiting_lane_publication iw cfg(view_allocation(partial_view block))block state /\
 waiting_lane_publication iw cfg(view_allocation(flag_view block))block state.
Proof.
 intros iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following state block Pool;split;intros thread wait Member Block Wait;
 destruct(Pool thread wait Member Wait)as[sink[root[env[Suffix[Control Cap]]]]];rewrite Block in Cap;
 rewrite Control in Cap;destruct(boolean_barrier_control_has_both_publications _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix Cap)as[Partial Flag];assumption.
Qed.
Theorem actual_boolean_release_publishes_complete_arrays :forall index state next selected wait iw cfg limits shape base
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view barrier following,
 release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
 waiting_boolean_pool iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following state ->
 forall lane,(0<=lane<dimensions_volume(launch_block(settings_shape(collective_settings state))))%Z ->
 published_lane_word iw cfg(collective_memory next)(view_allocation(partial_view(block_of_thread selected)))lane /\
 published_lane_word iw cfg(collective_memory next)(view_allocation(flag_view(block_of_thread selected)))lane.
Proof.
 intros index state next selected wait iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following Release Selected Wait Pool lane Range.
 destruct(actual_boolean_waiters_have_both_word_ledgers iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
   partial_view flag_view barrier following state(block_of_thread selected)Pool)as[Partial Flag];split;
 eapply actual_complete_release_has_published_lane;[exact Release|exact Selected|exact Wait|exact Partial|exact Range|exact Release|exact Selected|exact Wait|exact Flag|exact Range].
Qed.
Theorem actual_boolean_release_has_readable_owned_views :forall index state next selected wait iw cfg limits shape base
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view barrier following context extent,
 release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
 waiting_boolean_pool iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following state ->
 extent=dimensions_volume(launch_block(settings_shape(collective_settings state))) ->
 dense_owned_word_access iw cfg context(collective_memory next)(partial_view(block_of_thread selected))extent ->
 dense_owned_word_access iw cfg context(collective_memory next)(flag_view(block_of_thread selected))extent ->
 admission_binding_models iw cfg context(collective_memory next)(AdmissionFloatingView Binary32 extent true false)
 (FloatingMemrefBinding Binary32(partial_view(block_of_thread selected))) /\
 admission_binding_models iw cfg context(collective_memory next)(AdmissionView Store32 extent true false)
 (MemrefBinding(flag_view(block_of_thread selected))).
Proof.
 intros index state next selected wait iw cfg limits shape base partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view barrier following context extent Release Selected Wait Pool Extent PartialAccess FlagAccess.
 assert(Words:forall lane,(0<=lane<extent)%Z ->published_lane_word iw cfg(collective_memory next)
   (view_allocation(partial_view(block_of_thread selected)))lane /\published_lane_word iw cfg(collective_memory next)
   (view_allocation(flag_view(block_of_thread selected)))lane).
 { intros lane Range;eapply actual_boolean_release_publishes_complete_arrays;try eassumption;rewrite <-Extent;exact Range. }
 split.
 - eapply dense_owned_published_floating_view_models;[exact PartialAccess|intros lane Range;exact(proj1(Words lane Range))].
 - eapply dense_owned_published_integer_view_models;[exact FlagAccess|intros lane Range;exact(proj2(Words lane Range))].
Qed.

(** The actual thread pool retains selected output coordinates after release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame collective.SingleBarrierCollective collective.SingleBarrierWaitingControl collective.CollectiveInitializationFrame.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanPublicationPool boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import publication.CheckedSelectedCanonicalRelease.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory execution.SelectedCanonicalControl.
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
Local Notation Post:=(checked_selected_released_control iw shape initial_facts source operand_prefix syntax checked roles parameters original_prefix post_checked cfg limits).
Local Notation Static:=(checked_boolean_static_context settings base syntax partial_view flag_view P extent).
Definition checked_selected_post_pool state:=forall thread,
 In thread(collective_threads state)->single_barrier_released(block_of_thread thread)(collective_publications state)=true ->
 Post(thread_context(collective_thread thread))P(batch(thread_context(collective_thread thread)))batch_upper(column(thread_context(collective_thread thread)))column_upper(collective_memory state)(thread_state(collective_thread thread)).

Theorem checked_selected_post_pool_advance :forall state index next events,
 collective_settings state=settings ->
 Forall(fun thread=>Static(thread_context(collective_thread thread)))(collective_threads state) ->
 checked_selected_post_pool state ->traced_action(AdvanceThread index)state=Returned(next,events) ->checked_selected_post_pool next.
Proof.
 intros state index next events Settings StaticPool Pool Step peer Member Released.
 pose proof(actual_traced_action_initialized_extension _ _ _ _ Step)as Extension.
 destruct(traced_advance_origin _ _ _ _ Step)as[selected[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 subst next;cbn[with_collective collective_threads collective_publications collective_memory]in Member,Released,Extension|-*.
 apply In_nth_error in Member as[position PeerAt];destruct(Nat.eq_dec position index)as[Same|Different].
 - subst position;rewrite(replace_collective_selected _ _ _ _ At)in PeerAt;inversion PeerAt;subst peer.
   assert(Physical:thread_context(collective_thread after)=thread_context(collective_thread selected))by(eapply step_collective_context;exact Local).
   unfold block_of_thread in Released;rewrite Physical in Released.
   pose proof(Pool selected(nth_error_In _ _ At)Released)as Cap.
   pose proof(proj1(Forall_forall _ _)StaticPool selected(nth_error_In _ _ At))as Facts.
   destruct Facts as[Bound[Scope[Y[Z[Stable Rest]]]]].
   rewrite Physical;rewrite Settings in Local.
   eapply checked_selected_released_collective_step_preserves;[reflexivity|reflexivity|exact Scope|exact(Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound)|exact Stable|exact Cap|exact Local].
 - rewrite replace_collective_frame in PeerAt by exact Different.
   eapply checked_selected_release_memory_frame;[apply Pool;[eapply nth_error_In;exact PeerAt|exact Released]|exact Extension].
Qed.

Hypothesis PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax.
Hypothesis FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax.
Hypothesis TidIdentity:canonical_tid_id roles=protocol_tid_id syntax.
Hypothesis Extent:extent=canonical_extent roles.
Hypothesis CompleteExtent:extent=dimensions_volume(launch_block shape).
Local Notation Pre:=(checked_boolean_pre_pool iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin).

Theorem checked_selected_post_pool_release :forall state index next events,
 collective_settings state=settings ->memory_initialized_extension base(collective_memory state) ->
 Forall(fun thread=>Static(thread_context(collective_thread thread)))(collective_threads state) ->
 single_barrier_pool(protocol_barrier syntax)(protocol_post syntax)state ->single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)state ->
 Pre state ->checked_selected_post_pool state ->
 (forall thread env,In thread(collective_threads state)->
 thread_state(collective_thread thread)=publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env->
 selected_coordinate_bindings roles(batch(thread_context(collective_thread thread)))batch_upper(column(thread_context(collective_thread thread)))column_upper env)->
 traced_action(ReleaseBlock index)state=Returned(next,events) ->checked_selected_post_pool next.
Proof.
 intros state index next events Settings Initialized StaticPool Uniform Exact PrePool PostPool Coordinates Step peer Member Released.
 destruct(traced_release_origin _ _ _ _ Step)as[selected[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
 assert(Release:release_block index state=Returned next).
 { pose proof(traced_action_erasure(ReleaseBlock index)state)as Erased;rewrite Step in Erased;cbn[erase_trace bind_execution collective_action]in Erased;exact(eq_sym Erased). }
 assert(Arrays:published_dense_word_array iw cfg(collective_memory next)(partial_view(block_of_thread selected))extent /\
   published_dense_word_array iw cfg(collective_memory next)(flag_view(block_of_thread selected))extent).
 { eapply checked_boolean_actual_release_derives_dense_arrays;[exact Uniform|exact Exact|exact PrePool|exact Release|exact At|exact Wait|rewrite Settings;exact CompleteExtent]. }
 subst next;cbn[released_state with_collective collective_threads collective_memory collective_publications]in Member,Released,Arrays|-*.
 apply in_map_iff in Member as[original[Same Member]];subst peer.
 rewrite release_thread_block,single_barrier_released_cons in Released;cbn[release_publication publication_block]in Released.
 destruct(N.eqb(block_of_thread selected)(block_of_thread original))eqn:SameBlock.
 - apply N.eqb_eq in SameBlock.
   assert(Waiting:exists waiting,collective_wait original=Some waiting).
   { apply forallb_forall with(x:=original)in AllWait.
     - destruct(waiting_matches_sound _ _ AllWait)as[waiting[Some Rest]];eauto.
     - apply filter_In;split;[exact Member|rewrite <-SameBlock;apply N.eqb_refl]. }
   destruct Waiting as[waiting Waiting].
   assert(Unreleased:single_barrier_released(block_of_thread original)(collective_publications state)=false).
   { assert(One:if single_barrier_released(block_of_thread original)(collective_publications state)then single_barrier_post_thread original
     else single_barrier_pre_thread(protocol_barrier syntax)(protocol_post syntax)original).
     { apply(proj1(Forall_forall _ _)Uniform);exact Member. }
     destruct(single_barrier_released(block_of_thread original)(collective_publications state));[destruct One as[_[None _]];congruence|reflexivity]. }
   destruct(proj1(Forall_forall _ _)Exact original Member waiting Waiting)as[env[Control Resume]].
   pose proof(PrePool original Member Unreleased)as PreCap;rewrite Control in PreCap.
   pose proof(proj1(Forall_forall _ _)StaticPool original Member)as Facts.
   destruct Facts as[Bound[Scope[Y[Z[Stable[Views[PartialBase[FlagBase Rest]]]]]]]].
   unfold release_thread;rewrite SameBlock,N.eqb_refl,Waiting;cbn[collective_thread thread_context thread_state];rewrite Resume.
   eapply actual_published_pre_initializes_selected_suffix with(base:=base)(origin:=origin(thread_context(collective_thread original)))
     (partial_view:=partial_view(block_of_thread original))(flag_view:=flag_view(block_of_thread original));
     [exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact(Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound)|exact Y|exact Z|exact Initialized|exact PreCap| | | | |].
   + rewrite <-Extent;eapply dense_owned_word_access_initialized_extension;[exact PartialBase|exact Initialized].
   + rewrite <-Extent,<-SameBlock;exact(proj1 Arrays).
   + rewrite <-Extent;eapply dense_owned_word_access_initialized_extension;[exact FlagBase|exact Initialized].
   + rewrite <-Extent,<-SameBlock;exact(proj2 Arrays).
   + apply(Coordinates original env Member);exact Control.
 - apply N.eqb_neq in SameBlock;cbn[orb]in Released.
   rewrite release_thread_other_block by congruence;apply PostPool;assumption.
Qed.
End PostPoolTransfer.

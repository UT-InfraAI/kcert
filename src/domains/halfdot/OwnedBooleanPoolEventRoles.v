(** Actual reachable event roles follow from the shared mixed pool and the
    finite source writer. No all-reachable event-role oracle is required. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome SequenceAdmission.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents
 OperationalCommutation BlockCommutation Progress PhaseAdmission ReferenceVisibility CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame execution.IterationControl execution.StructuredFootprints collective.SingleBarrierCollective collective.SingleBarrierWaitingControl admission.MappedCollectiveAdmission collective.BlockPoolConflicts collective.CollectiveBarrierViews correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import DeferredIndexWriterControl DeferredIndexWriterPool.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanPublicationPool boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.CheckedBooleanCanonicalRelease collective.CheckedCanonicalPoolTransfer boolean.CheckedBooleanCollectiveAdmission.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedPublicationEventScope.
From Kcert.Domains.halfdot Require Import OwnedCanonicalPostEventRoles.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostReadEvents.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section Roles.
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
Variable post_checked:checked_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)roles parameters operand_prefix(protocol_post syntax).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list Kcert.Spec.machine.FiniteMemory.allocation_entry.
Variable index left right:nat.
Variable pitch:Z.
Variable writer_root:structured_region.
Variable output:memref_descriptor.
Hypothesis Contract:input_contract_valid iw cfg(map snd parameters)schema values entries.
Hypothesis PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax.
Hypothesis FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax.
Hypothesis TidIdentity:canonical_tid_id roles=protocol_tid_id syntax.
Hypothesis Extent:extent=canonical_extent roles.
Hypothesis CompleteExtent:extent=dimensions_volume(launch_block shape).
Hypothesis WriterDistinct:left<>right.
Hypothesis WriterChecked:index_writer_regionb index(checked_index_add_writer index left right)writer_root=true.
Hypothesis OutputIndices:forallb(output_store_indexb(canonical_output_view roles)index)(structured_instructions writer_root)=true.
Hypothesis OutputElement:view_element output=owned_output_storage.
Hypothesis OutputOffset:view_offset output=0.
Hypothesis OutputStride:view_strides output=[1].
Hypothesis OutputGlobal:view_space output=GlobalSpace.
Definition boolean_source_event_context physical:=
 deferred_writer_boundary_for settings(protocol_setup syntax)(boolean_protocol_following syntax)origin index left right pitch writer_root physical /\
 (forall env,P physical env->parameter_environment parameters values env /\env(canonical_output_view roles)=Some(FloatingMemrefBinding owned_output_format output)) /\
 dim_x(launch_grid(context_launch physical))=pitch /\dim_z(launch_grid(context_launch physical))=1 /\
 0<=parallel_source_block_slot physical<scalar_modulus iw Index.
Local Notation Mixed:=(checked_boolean_collective_invariant settings base initial_facts source operand_prefix syntax checked partial_view flag_view P origin extent roles parameters operand_prefix post_checked).
Local Notation Writers:=(deferred_writer_pool settings(protocol_setup syntax)(boolean_protocol_following syntax)origin index left right pitch writer_root).
Definition boolean_source_event_invariant state:=Mixed state /\Writers state /\Forall(fun thread=>boolean_source_event_context(thread_context(collective_thread thread)))(collective_threads state).
Theorem actual_boolean_pool_memory_event_roles:forall state selected next events event,
 boolean_source_event_invariant state->traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters values operand_prefix)(view_allocation output)(fun block=>Z.of_N block)state event.
Proof.
 intros state selected next events event[[Settings[Initialized[Statics[Uniform[Waits[Pre Post]]]]]] [WritersPool Sources]]Step Member.
 destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 destruct observation as[actual|];rewrite Events in Member;cbn in Member;[destruct Member as[Same|Empty];[inversion Same;subst actual|contradiction]|contradiction].
 rewrite Settings in Access;unfold collective_access in Access.
 pose proof(proj2(thread_access_valid _ _ _ _ _ _ Access))as Owner.
 pose proof(proj1(Forall_forall _ _)Statics thread(nth_error_In _ _ At))as[Bound[Scope[Y[Z[Stable[Views[PartialBase[FlagBase[Separate[PartialSpace[FlagSpace Lane]]]]]]]]]]].
 pose proof(proj1(Forall_forall _ _)Sources thread(nth_error_In _ _ At))as[Boundary[Parameters[Pitch[Flat Range]]]].
 assert(Partial:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread thread)))(collective_memory state)(partial_view(block_of_thread thread))extent)
 by(eapply dense_owned_word_access_initialized_extension;eassumption).
 assert(Flag:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread thread)))(collective_memory state)(flag_view(block_of_thread thread))extent)
 by(eapply dense_owned_word_access_initialized_extension;eassumption).
 unfold owned_block_pool_event,owned_block_publication_event;rewrite Owner.
 change(if single_barrier_released(block_of_thread thread)(collective_publications state)then
 owned_block_post_event(original_input_allocation_ids parameters values operand_prefix)(view_allocation output)(fun block=>Z.of_N block)event
 else owned_block_pre_event(original_input_allocation_ids parameters values operand_prefix)event).
 destruct(single_barrier_released(block_of_thread thread)(collective_publications state))eqn:Released.
 - destruct(Post thread(nth_error_In _ _ At)Released)as[release[initial[Extension Cap]]].
   assert(Writer:index_writer_control_frame iw index left right(pitch*gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisY)
   (gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisX)writer_root(thread_state(collective_thread thread))).
   { eapply deferred_index_writer_memory_event with(following:=boolean_protocol_following syntax);[intros env;reflexivity|exact(proj1(Forall_forall _ _)WritersPool thread(nth_error_In _ _ At))|exact Access]. }
   eapply canonical_post_actual_output_event;
   [reflexivity|exact(bound_context_execution _ _ _ Bound)|exact Pitch|exact Flat|exact Range|exact Contract|exact Extension| | |
    exact OutputElement|exact OutputOffset|exact OutputStride|exact OutputGlobal|exact OutputIndices|exact Cap|exact Writer|exact Access].
   + split;[eapply dense_workgroup_access_allocation;[exact Partial|exact PartialSpace]|eapply dense_workgroup_access_allocation;[exact Flag|exact FlagSpace]].
   + intros env Property;split;[|exact(proj2(Parameters env Property))].
     split;[exact(proj1(Parameters env Property))|].
     destruct(Views env Property)as[PartialBinding FlagBinding];split;[rewrite PartialIdentity;exact PartialBinding|rewrite FlagIdentity;exact FlagBinding].
 - eapply checked_boolean_pre_actual_event_role;
   [exact(bound_context_execution _ _ _ Bound)|exact Contract|exact(canonical_source_direct _ _ _ _ _ _ _ post_checked)|
    intros env Property;exact(proj1(Parameters env Property))|exact Partial|exact Flag|exact PartialSpace|exact FlagSpace|exact Lane|
    exact(Pre thread(nth_error_In _ _ At)Released)|exact Access].
Qed.
Theorem boolean_source_event_invariant_step:forall state action next events,
 collective_valid state->boolean_source_event_invariant state->traced_action action state=Returned(next,events)->boolean_source_event_invariant next.
Proof.
 intros state action next events Valid Invariant Step.
 pose proof Invariant as[MixedPool[WriterPool SourcePool]].
 destruct MixedPool as[Settings[Initialized[Statics[Uniform[Waits[Pre Post]]]]]].
 split.
 - eapply checked_boolean_collective_step with(inputs:=original_input_allocation_ids parameters values operand_prefix)(output:=view_allocation output)(slot:=fun block=>Z.of_N block);
   [exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact Extent|exact CompleteExtent|exact Valid|exact(proj1 Invariant)|exact Step|].
   intros selected Same event Member;subst action;eapply actual_boolean_pool_memory_event_roles;eassumption.
 - split.
   + destruct action as[selected|selected].
     * eapply deferred_writer_pool_advance;[exact WriterDistinct|exact WriterChecked|exact Settings| |exact WriterPool|exact Step].
       apply Forall_forall;intros thread Member;split.
       -- exact(proj1(proj1(Forall_forall _ _)Statics thread Member)).
       -- exact(proj1(proj1(Forall_forall _ _)SourcePool thread Member)).
     * eapply deferred_writer_pool_release;[intros operation operands rest;discriminate|exact Waits|exact WriterPool|exact Step].
   + eapply actual_collective_context_property_preserved;[exact SourcePool|exact Step].
Qed.
Theorem boolean_source_event_invariant_reachable:forall initial state,
 collective_valid initial->boolean_source_event_invariant initial->reachable_collective initial state->boolean_source_event_invariant state.
Proof.
 intros initial state Valid Invariant Reach;induction Reach;[exact Invariant|].
 eapply boolean_source_event_invariant_step;[eapply reachable_collective_valid;[exact Valid|exact Reach]|exact IHReach|exact H].
Qed.
Theorem actual_boolean_pool_all_reachable_event_roles:forall initial state,
 collective_valid initial->boolean_source_event_invariant initial->reachable_collective initial state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters values operand_prefix)(view_allocation output)(fun block=>Z.of_N block)state event.
Proof.
 intros initial state Valid Invariant Reach selected next events event Step Member;eapply actual_boolean_pool_memory_event_roles;
 [eapply boolean_source_event_invariant_reachable;eassumption|exact Step|exact Member].
Qed.
Theorem actual_boolean_pool_phase_source:forall initial,
 collective_positive initial->collective_valid initial->boolean_source_event_invariant initial->
 collective_barrier_views descriptor_injective initial->allocations_disjoint(collective_memory initial)->
 ~In(view_allocation output)(original_input_allocation_ids parameters values operand_prefix)->phase_source_certificate initial.
Proof.
 intros initial Positive Valid Invariant Layouts Disjoint Separate.
 eapply checked_boolean_phase_source_from_internal_roles with(inputs:=original_input_allocation_ids parameters values operand_prefix)(output:=view_allocation output)(slot:=fun block=>Z.of_N block);
 [exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact Extent|exact CompleteExtent|exact Positive|exact Valid|exact(proj1 Invariant)|exact Layouts|exact Disjoint|exact Separate| |].
 - intros a b Same;apply N2Z.inj;exact Same.
 - intros state Reach selected next events event Step Member;eapply actual_boolean_pool_all_reachable_event_roles;eassumption.
Qed.
End Roles.

End OutputProfile.

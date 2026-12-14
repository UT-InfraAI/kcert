(** * Every actual memory step transports the unreleased participant pool.
    Context facts come from the owned initializer. Classified memory effects
    preserve the other participants' publication capabilities. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Progress OperationalCommutation OwnershipFrontier BlockCommutation.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame collective.BlockPoolConflicts collective.SingleBarrierCollective collective.CollectiveInitializationFrame.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanCollectiveControl boolean.CheckedBooleanPublicationPool boolean.CheckedBooleanInterference.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma replace_collective_selected :forall threads index selected next,
 nth_error threads index=Some selected ->nth_error(replace_collective index next threads)index=Some next.
Proof. induction threads;intros[|index]selected next At;cbn in At|-*;try discriminate;[reflexivity|eapply IHthreads;exact At]. Qed.

Section PoolTransfer.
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
Definition checked_boolean_static_context physical:=
 check_bound_launch_context limits shape physical=Returned tt /\
 launch_context_scope shape(PhysicalContext limits physical) /\
 dim_y(launch_block(context_launch physical))=1 /\dim_z(launch_block(context_launch physical))=1 /\
 environment_frame_property(P physical) /\
 (forall env,P physical env ->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32(partial_view(context_block(physical_access_context physical)))) /\
 env(protocol_flag_view_id syntax)=Some(MemrefBinding(flag_view(context_block(physical_access_context physical))))) /\
 dense_owned_word_access iw cfg(physical_access_context physical)base(partial_view(context_block(physical_access_context physical)))extent /\
 dense_owned_word_access iw cfg(physical_access_context physical)base(flag_view(context_block(physical_access_context physical)))extent /\
 view_allocation(partial_view(context_block(physical_access_context physical)))<>view_allocation(flag_view(context_block(physical_access_context physical))) /\
 view_space(partial_view(context_block(physical_access_context physical)))=WorkgroupSpace /\
 view_space(flag_view(context_block(physical_access_context physical)))=WorkgroupSpace /\
 (0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z.
Local Notation PrePool:=(checked_boolean_pre_pool iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin).

Theorem checked_boolean_pre_pool_advance :forall state index next events inputs output slot,
 collective_settings state=settings ->collective_valid state ->memory_initialized_extension base(collective_memory state) ->
 Forall(fun thread=>checked_boolean_static_context(thread_context(collective_thread thread)))(collective_threads state) ->
 PrePool state ->traced_action(AdvanceThread index)state=Returned(next,events) ->
 (forall event,In(MemoryEvent event)events ->owned_block_pool_event inputs output slot state event) ->PrePool next.
Proof.
 intros state index next events inputs output slot Settings Valid Initialized Static Pool Step Roles peer Member Unreleased.
 destruct(traced_advance_origin _ _ _ _ Step)as[selected[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 subst next;cbn[with_collective collective_threads collective_publications collective_memory]in Member,Unreleased|-*.
 apply In_nth_error in Member as[position PeerAt].
 destruct(Nat.eq_dec position index)as[Same|Different].
 - subst position;rewrite(replace_collective_selected _ _ _ _ At)in PeerAt;inversion PeerAt;subst peer.
   assert(Physical:thread_context(collective_thread after)=thread_context(collective_thread selected))by(eapply step_collective_context;exact Local).
   unfold block_of_thread in Unreleased;rewrite Physical in Unreleased.
   pose proof(Pool selected(nth_error_In _ _ At)Unreleased)as Cap.
   pose proof(proj1(Forall_forall _ _)Static selected(nth_error_In _ _ At))as Facts.
   destruct Facts as[Bound[Scope[Y[Z[Stable[Views[PartialBase[FlagBase[Separate[PartialSpace[FlagSpace Range]]]]]]]]]]].
   assert(Partial:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread selected)))(collective_memory state)(partial_view(block_of_thread selected))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Flag:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread selected)))(collective_memory state)(flag_view(block_of_thread selected))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Block:block_of_thread after=block_of_thread selected)by(unfold block_of_thread;rewrite Physical;reflexivity).
   rewrite Block,Physical;rewrite Settings in Local.
   exact(proj2(checked_boolean_pre_collective_step_preserves settings(collective_capabilities state)(launch_context_scope shape)
     (thread_context(collective_thread selected))base initial_facts source operand_prefix syntax checked
     (partial_view(block_of_thread selected))(flag_view(block_of_thread selected))(P(thread_context(collective_thread selected)))
     (origin(thread_context(collective_thread selected)))(collective_memory state)selected after memory extent eq_refl Scope
     (Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound)Y Z Stable Views Initialized Partial Flag Separate Range Cap Local)).
 - rewrite replace_collective_frame in PeerAt by exact Different.
   pose proof(Pool peer(nth_error_In _ _ PeerAt)Unreleased)as Cap.
   pose proof(proj1(Forall_forall _ _)Static peer(nth_error_In _ _ PeerAt))as Facts.
   destruct Facts as[Bound[Scope[Y[Z[Stable[Views[PartialBase[FlagBase[Separate[PartialSpace[FlagSpace Range]]]]]]]]]]].
   assert(Partial:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread peer)))(collective_memory state)(partial_view(block_of_thread peer))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Flag:dense_owned_word_access iw cfg(physical_access_context(thread_context(collective_thread peer)))(collective_memory state)(flag_view(block_of_thread peer))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Owners:physical_access_context(thread_context(collective_thread selected))<>physical_access_context(thread_context(collective_thread peer))).
   { eapply collective_index_owners_distinct;[exact Valid|exact At|exact PeerAt|congruence]. }
   assert(Transport:checked_boolean_pre_control iw(launch_context_scope shape)cfg limits(thread_context(collective_thread peer))base
     initial_facts source operand_prefix syntax checked(partial_view(block_of_thread peer))(flag_view(block_of_thread peer))
     (P(thread_context(collective_thread peer)))(origin(thread_context(collective_thread peer)))memory(thread_state(collective_thread peer))).
   { eapply other_actual_participant_fixed_settings_preserves_checked_boolean_pre with(state:=state)(index:=index)(selected:=selected)(inputs:=inputs)(output:=output)(slot:=slot)(events:=events)
     (next:=with_collective state(replace_collective index after(collective_threads state))memory(collective_publications state));try eassumption. }
   exact Transport.
Qed.

Theorem checked_boolean_pre_pool_release :forall state index next events,
 PrePool state ->traced_action(ReleaseBlock index)state=Returned(next,events) ->PrePool next.
Proof.
 intros state index next events Pool Step peer Member Unreleased.
 destruct(traced_release_origin _ _ _ _ Step)as[selected[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
 subst next;cbn[released_state with_collective collective_threads collective_memory collective_publications]in Member,Unreleased|-*.
 apply in_map_iff in Member as[original[Same Member]];subst peer.
 rewrite release_thread_block,single_barrier_released_cons in Unreleased;cbn[release_publication publication_block]in Unreleased.
 apply Bool.orb_false_iff in Unreleased as[Other Absent];apply N.eqb_neq in Other.
 rewrite release_thread_other_block by congruence;apply Pool;assumption.
Qed.
End PoolTransfer.

End OutputProfile.

(** * Shared internal assembly for the checked complete block protocol.
    This module transports the actual mixed setup, publication, waiting, and
    released pool. The final trace-role premise must be discharged by the
    compiler's checked input/output writer package before a pass is registered. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier FixedViews Trace Progress CollectiveRank
 OperationalCommutation BlockCommutation OperationalConfluence PhaseAdmission ReferenceVisibility.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame prefix.PurePrefix collective.CollectiveBarrierViews collective.SingleBarrierControl collective.SingleBarrierCollective collective.SingleBarrierWaitingControl collective.CollectiveInitializationFrame collective.BlockPoolConflicts collective.BlockPoolOrdering.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanCollectiveControl boolean.CheckedBooleanPublicationPool boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.CheckedBooleanCanonicalRelease collective.CheckedCanonicalPoolTransfer.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.BooleanLanePublicationControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma actual_collective_context_property_preserved :forall(P:launch_context->Prop)action state next events,
 Forall(fun thread=>P(thread_context(collective_thread thread)))(collective_threads state) ->
 traced_action action state=Returned(next,events) ->Forall(fun thread=>P(thread_context(collective_thread thread)))(collective_threads next).
Proof.
 intros P action state next events Properties Step.
 assert(Actual:collective_action action state=Returned next).
 { pose proof(traced_action_erasure action state)as Erased;rewrite Step in Erased;exact(eq_sym Erased). }
 assert(Contexts:map(fun thread=>thread_context(collective_thread thread))(collective_threads next)=
   map(fun thread=>thread_context(collective_thread thread))(collective_threads state)).
 { destruct action;cbn[collective_action]in Actual;
   [exact(proj1(proj2(proj2(advance_collective_local _ _ _ Actual))))|exact(proj1(proj2(proj2(release_block_contexts_memory _ _ _ Actual))))]. }
 apply Forall_map in Properties;apply Forall_map;rewrite Contexts;exact Properties.
Qed.

Lemma pure_setup_has_fixed_views :forall instruction,
 pure_prefix_instruction instruction=true ->fixed_views_instruction instruction=true.
Proof. intros instruction Pure;destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity. Qed.

Theorem checked_boolean_protocol_single_barrier_prefix :forall iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax),
 single_barrier_prefix(protocol_barrier syntax)(protocol_post syntax)source.
Proof.
 intros iw scope initial_facts source operand_prefix syntax checked;rewrite(protocol_source_identity _ _ _ _ _ _ checked).
 unfold boolean_protocol_source;pose proof(protocol_setup_pure_checked _ _ _ _ _ _ checked)as Pure.
 induction(protocol_setup syntax)as[|instruction instructions IH];cbn[fold_right].
 - apply SingleBarrierBefore;[exact(protocol_local_fixed_views_checked _ _ _ _ _ _ checked)|].
   unfold boolean_protocol_suffix,boolean_publication_region,Kcert.Analyses.vector.LanePublicationControl.two_word_publication_region,
     Kcert.Analyses.vector.LanePublicationControl.flag_publication_region.
   apply SingleBarrierBefore;[reflexivity|];apply SingleBarrierBefore;[reflexivity|];apply SingleBarrierBefore;[reflexivity|constructor].
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Rest];apply SingleBarrierBefore;[apply pure_setup_has_fixed_views;exact Head|apply IH;exact Rest].
Qed.

Section CollectiveAdmission.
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
Hypothesis PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax.
Hypothesis FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax.
Hypothesis TidIdentity:canonical_tid_id roles=protocol_tid_id syntax.
Hypothesis Extent:extent=canonical_extent roles.
Hypothesis CompleteExtent:extent=dimensions_volume(launch_block shape).
Local Notation Static:=(checked_boolean_static_context settings base syntax partial_view flag_view P extent).
Local Notation Pre:=(checked_boolean_pre_pool iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin).
Local Notation Post:=(checked_canonical_post_pool settings initial_facts source operand_prefix syntax checked P roles parameters original_prefix post_checked).
Definition checked_boolean_collective_invariant state:=
 collective_settings state=settings /\memory_initialized_extension base(collective_memory state) /\
 Forall(fun thread=>Static(thread_context(collective_thread thread)))(collective_threads state) /\
 single_barrier_pool(protocol_barrier syntax)(protocol_post syntax)state /\
 single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)state /\Pre state /\Post state.

Theorem checked_boolean_collective_step :forall state action next events inputs output slot,
 collective_valid state ->checked_boolean_collective_invariant state ->traced_action action state=Returned(next,events) ->
 (forall index,action=AdvanceThread index ->forall event,In(MemoryEvent event)events ->owned_block_pool_event inputs output slot state event) ->
 checked_boolean_collective_invariant next.
Proof.
 intros state action next events inputs output slot Valid[Settings[Initialized[StaticPool[Uniform[Waiting[PrePool PostPool]]]]]]Step Roles.
 split;[rewrite(traced_action_settings _ _ _ _ Step);exact Settings|].
 split;[eapply memory_initialized_extension_trans;[exact Initialized|eapply actual_traced_action_initialized_extension;exact Step]|].
 split;[eapply actual_collective_context_property_preserved;eassumption|].
 split;[eapply single_barrier_pool_step;[exact(protocol_post_fixed_views_checked _ _ _ _ _ _ checked)|exact Uniform|exact Step]|].
 split;[eapply single_barrier_wait_pool_step;eassumption|].
 destruct action as[index|index];split.
 - eapply checked_boolean_pre_pool_advance;[exact Settings|exact Valid|exact Initialized|exact StaticPool|exact PrePool|exact Step|exact(Roles index eq_refl)].
 - eapply checked_canonical_post_pool_advance;eassumption.
 - eapply checked_boolean_pre_pool_release;eassumption.
 - eapply checked_canonical_post_pool_release;[exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact Extent|exact CompleteExtent|exact Settings|exact Initialized|exact StaticPool|exact Uniform|exact Waiting|exact PrePool|exact PostPool|exact Step].
Qed.

Theorem checked_boolean_collective_reachable :forall initial state inputs output slot,
 collective_valid initial ->checked_boolean_collective_invariant initial ->
 (forall current,reachable_collective initial current ->forall index next events event,
   traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events ->owned_block_pool_event inputs output slot current event) ->
 reachable_collective initial state ->checked_boolean_collective_invariant state.
Proof.
 intros initial state inputs output slot Valid Initial Roles Reach;induction Reach;[exact Initial|].
 eapply checked_boolean_collective_step with(inputs:=inputs)(output:=output)(slot:=slot);[eapply reachable_collective_valid;[exact Valid|exact Reach]|exact IHReach|exact H|].
 intros index Same event Member;subst action;exact(Roles _ Reach index next events event H Member).
Qed.

Theorem checked_boolean_collective_local_safety :forall state,
 collective_valid state ->checked_boolean_collective_invariant state ->collective_local_safety state.
Proof.
 intros state Valid[Settings[Initialized[StaticPool[Uniform[Waiting[PrePool PostPool]]]]]]index thread At None Unfinished.
 pose proof(proj1(Forall_forall _ _)StaticPool thread(nth_error_In _ _ At))as Facts.
 destruct Facts as[Bound[Scope[Y[Z[Stable[Views[PartialBase[FlagBase[Separate[PartialSpace[FlagSpace Range]]]]]]]]]]].
 destruct thread as[[physical control]generation wait];cbn[collective_wait]in None;subst wait.
 cbn[collective_thread thread_context thread_state]in Bound,Scope,Y,Z,Stable,Views,PartialBase,FlagBase,Separate,PartialSpace,FlagSpace,Range,Unfinished|-*.
 destruct(single_barrier_released(block_of_thread {|collective_thread:={|thread_context:=physical;thread_state:=control|};collective_generation:=generation;collective_wait:=None|})(collective_publications state))eqn:Released.
 - pose proof(PostPool _ (nth_error_In _ _ At)Released)as Cap;cbn[collective_thread thread_context thread_state]in Cap.
   destruct(checked_canonical_released_collective_progress _ _ _ _ _ _ _ _ _ _ _ settings(collective_capabilities state)physical P(collective_memory state)control generation
     eq_refl Bound Scope Stable Cap Unfinished)as[next[final[Step Next]]].
   exists next,final;rewrite Settings;exact Step.
 - pose proof(PrePool _ (nth_error_In _ _ At)Released)as Cap;cbn[collective_thread thread_context thread_state]in Cap.
   assert(Partial:dense_owned_word_access iw cfg(physical_access_context physical)(collective_memory state)(partial_view(context_block(physical_access_context physical)))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Flag:dense_owned_word_access iw cfg(physical_access_context physical)(collective_memory state)(flag_view(context_block(physical_access_context physical)))extent).
   { eapply dense_owned_word_access_initialized_extension;eassumption. }
   assert(Capabilities:barrier_capabilities_check(collective_capabilities state)=true)by(exact(proj2(proj2 Valid))).
   destruct(checked_boolean_pre_collective_progress settings(collective_capabilities state)(launch_context_scope shape)physical base initial_facts source operand_prefix syntax checked
     (partial_view(context_block(physical_access_context physical)))(flag_view(context_block(physical_access_context physical)))
     (P physical)(origin physical)(collective_memory state)control extent generation Bound Capabilities
     (protocol_barrier_declaration_checked _ _ _ _ _ _ checked)Scope Y Z Stable Views Initialized Partial Flag Separate Range Cap)
     as[next[final[Step[Extension Next]]]].
   exists next,final;rewrite Settings;exact Step.
Qed.

Theorem checked_boolean_phase_source_from_internal_roles :forall initial inputs output slot,
 collective_positive initial ->collective_valid initial ->checked_boolean_collective_invariant initial ->
 collective_barrier_views descriptor_injective initial ->allocations_disjoint(collective_memory initial) ->
 ~In output inputs ->(forall a b,slot a=slot b ->a=b) ->
 (forall state,reachable_collective initial state ->forall index next events event,
   traced_action(AdvanceThread index)state=Returned(next,events)->In(MemoryEvent event)events ->owned_block_pool_event inputs output slot state event) ->
 phase_source_certificate initial.
Proof.
 intros initial inputs output slot Positive Valid Initial Layouts Disjoint Separate Injective Roles.
 assert(Invariant:forall state,reachable_collective initial state ->checked_boolean_collective_invariant state).
 { intros state Reach;eapply checked_boolean_collective_reachable with(inputs:=inputs)(output:=output)(slot:=slot);eassumption. }
 refine{|phase_operational:={|source_positive:=Positive;source_valid:=Valid;source_local_safety:=_;source_uniform:=_;source_independent_frontier:=_|};phase_source_layouts:=_;phase_source_order:=_|}.
 - intros state Reach;eapply checked_boolean_collective_local_safety;[eapply reachable_collective_valid;eassumption|apply Invariant;exact Reach].
 - intros state Reach;destruct(Invariant state Reach)as[_[_[_[Uniform _]]]];eapply single_barrier_pool_uniform;exact Uniform.
 - intros state Reach;eapply actual_owned_block_pool_frontier_independent;[eapply reachable_collective_valid;eassumption| |exact Separate|exact Injective|exact(Roles state Reach)].
   destruct(reachable_collective_has_trace _ _ Reach)as[schedule[events Run]];eapply reference_trace_preserves_disjoint;[eapply run_trace_reference_memory;exact Run|exact Disjoint].
 - intros state Reach;eapply reachable_collective_barrier_layouts;eassumption.
 - intros schedule final events Run;eapply every_actual_owned_block_run_is_ordered;[exact Disjoint|exact Separate|exact Injective|exact Roles|exact Run].
Qed.
End CollectiveAdmission.

End OutputProfile.

(** * Finite entry and protocol certificates construct the actual initial pool.
    This closes the shared initializer obligation of the phase assembly. The
    event-role proof remains a separate source/output writer obligation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref RankedLayout MemoryTotality LaunchContext LaunchCoverage KernelArguments StaticScratch StaticAttributions AttributedInvocation
 CompactParticipants Invocation Interleaving Barrier ThreadStep FixedViews CollectiveRank PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission correspondence.OwnedScratchConstruction admission.OwnedAttributionAdmission collective.SingleBarrierCollective collective.SingleBarrierWaitingControl collective.CollectiveBarrierViews.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanCollectiveAdmission collective.CheckedCanonicalPoolTransfer boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanDenseViews boolean.OwnedBooleanInitialContext.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
Import ListNotations.
Theorem derived_owned_attributions_have_identity_layouts :forall cfg declarations first final,
 derive_owned_attribution_facts cfg declarations first=Some final ->single_barrier_attributions_identity declarations.
Proof.
 intros cfg declarations;induction declarations as[|declaration rest IH];intros first final Derived;[constructor|].
 cbn[derive_owned_attribution_facts]in Derived;destruct(derive_attribution_admission_fact cfg declaration)as[fact|]eqn:Fact;[|discriminate].
 destruct(admission_bind _ _ _)as[next|];[|discriminate];constructor;[|eapply IH;exact Derived].
 destruct(derived_attribution_fact_layout _ _ _ Fact)as[extent[Offset[Extents[Strides Rest]]]].
 unfold row_major_layout;rewrite Offset,Extents,Strides;split;reflexivity.
Qed.

Theorem initialized_owned_boolean_collective_invariants :forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities source parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial operand_prefix
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax)
 roles original_prefix
 (post_checked:checked_canonical_post(launch_index_width(settings_limits settings))(settings_shape settings)(boolean_protocol_final_facts _ _ _ _ _ _ checked)
 roles parameters original_prefix(protocol_post syntax)),
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller ->
 attach_arguments parameters values=Returned arguments ->initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial ->
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)in
 collective_positive initial /\collective_valid initial /\allocations_disjoint(collective_memory initial) /\
 collective_barrier_views descriptor_injective initial /\
 checked_boolean_collective_invariant settings(collective_memory initial)initial_facts source operand_prefix syntax checked partial flag
 (owned_boolean_environment_frame origin)origin extent roles parameters original_prefix post_checked initial.
Proof.
 intros settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked roles original_prefix post_checked
 Contract Attached Initialized origin partial flag.
 pose proof(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Initialized)as[Complete[Settings[Memory[Cover Disjoint]]]].
 destruct(owned_single_barrier_initial_invariants settings declarations caller realization capabilities source parameters values schema initial
 (protocol_barrier syntax)(protocol_post syntax)Contract(owned_boolean_parameters_identity _ _ _ _ _ _ _ entry)
 (derived_owned_attributions_have_identity_layouts _ _ _ _(owned_boolean_attributions_derived _ _ _ _ _ _ _ entry))
 (checked_boolean_protocol_single_barrier_prefix _ _ _ _ _ _ checked)(protocol_source_views_checked _ _ _ _ _ _ checked)Initialized)as[Uniform Layouts].
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[_[actual[participants[Attach[Arguments[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers FullFacts].
 assert(Valid:collective_valid initial)by(eapply initialize_barriers_valid;exact Barriers).
 assert(Waiting:single_barrier_wait_pool(protocol_barrier syntax)(protocol_post syntax)initial)by(eapply initialize_barriers_exact_wait_pool;exact Barriers).
 assert(Empty:collective_publications initial=[])by(eapply initialize_barriers_empty_publications;exact Barriers).
 split;[eapply owned_collective_initial_positive;exact Initialized|];split;[exact Valid|];split;[exact Disjoint|];split;[exact Layouts|].
 split;[exact Settings|];split;[apply memory_initialized_extension_refl|].
 split;[exact(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)|].
 split;[exact Uniform|];split;[exact Waiting|];split.
 - eapply(initialized_owned_boolean_pre_pool settings declarations plan) with(schema:=schema)(facts:=owned_boolean_parameter_facts _ _ _ _ _ _ _ entry);
   [exact Contract|exact Attached|exact(owned_boolean_parameters_derived _ _ _ _ _ _ _ entry)|exact(owned_boolean_attributions_derived _ _ _ _ _ _ _ entry)| | |exact Initialized].
   + exact(proj1(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry))).
   + exact(proj2(boolean_owned_tid_freshb_sound _ _ _(owned_boolean_tid_fresh _ _ _ _ _ _ _ entry))).
 - intros thread Member Released;rewrite Empty in Released;discriminate.
Qed.

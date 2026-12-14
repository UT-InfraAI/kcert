(** * Actual full owned initialization supplies every static context fact.
    Physical contexts and descriptor bindings come from the checked invocation.
    The caller supplies ordinary buffers and values under the original contract. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory MemoryTotality LaunchContext LaunchCoverage KernelArguments StaticScratch StaticAttributions AttributedInvocation
 CompactParticipants Invocation Interleaving Barrier ThreadStep.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame correspondence.OwnedScratchConstruction correspondence.OwnedOriginalEntryAgreement admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanDenseViews.
Import ListNotations.

Theorem actual_owned_member_context_and_binding :forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)
 capabilities body parameters values arguments initial thread,
 attach_arguments parameters values=Returned arguments ->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
 In thread(collective_threads initial) ->exists participant,
 thread=start_collective(start_thread{|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|}) /\
 In(physical_access_context(participant_context participant))(owned_workgroup_owners(settings_shape settings)) /\
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(participant_context participant)=Returned tt /\
 bind_attributions(argument_environment arguments)declarations(realized_owned_instances _ _ _ realization)(physical_access_context(participant_context participant))=
 Returned(participant_environment participant).
Proof.
 intros settings declarations caller realization capabilities body parameters values arguments initial thread Attached Initialized Member.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[_[actual[participants[AttachedActual[Checked[Participants Full]]]]]]]]].
 rewrite Attached in AttachedActual;inversion AttachedActual;subst actual.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers)in Member;apply in_map_iff in Member as[participant[Thread Member]].
 exists participant;split;[symmetry;exact Thread|].
 pose proof(attributed_participants_contexts _ _ _ _ _ Participants)as Contexts.
 split.
 - unfold owned_workgroup_owners;rewrite <-Contexts,map_map;apply in_map_iff;exists participant;split;[reflexivity|exact Member].
 - split.
   + unfold initialize_barriers in Barriers;destruct(_&&_&&_);[|discriminate].
     destruct(initialize_interleaving _ _ _)as[state|reason| |reason|reason]eqn:Initialize;cbn[bind_execution]in Barriers;try discriminate.
     unfold initialize_interleaving in Initialize;destruct(check_launch _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Initialize;try discriminate.
     destruct(check_pool settings _)as[[]|reason| |reason|reason]eqn:Pool;cbn[bind_execution]in Initialize;try discriminate.
     apply(check_pool_member_context settings _
       (start_thread{|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|})Pool).
     apply in_map_iff;exists {|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|};split;[reflexivity|].
     apply in_map_iff;exists participant;split;[reflexivity|exact Member].
   + apply(proj1(Forall_forall _ _)(attributed_participants_bindings _ _ _ _ _ Participants));exact Member.
Qed.

Theorem actual_owned_boolean_static_contexts :forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schema arguments initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)initial,
 attach_arguments parameters values=Returned arguments ->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
 let origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)in
 Forall(fun thread=>checked_boolean_static_context settings(collective_memory initial)syntax partial flag(owned_boolean_environment_frame origin)extent
 (thread_context(collective_thread thread)))(collective_threads initial).
Proof.
 intros settings declarations plan caller realization capabilities body parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized origin partial flag.
 pose proof(realized_owned_coverage _ _ _ realization)as Coverage;apply check_attribution_coverage_spec in Coverage.
 destruct Coverage as[[Unique Rest]Complete].
 apply Forall_forall;intros thread Member.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[Bound Bind]]]];subst thread.
 cbn[start_collective start_thread collective_thread thread_context seed_context].
 assert(Shape:context_launch(participant_context participant)=settings_shape settings)by(exact(proj1(check_bound_launch_context_sound _ _ _ Bound))).
 assert(InitializedMemory:memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))(collective_memory initial)).
 { rewrite(proj2(initialize_owned_invocation_memory _ _ _ realization _ _ _ _ _ Initialized));apply memory_initialized_extension_refl. }
 destruct(actual_boolean_dense_owned_pair _ _ _ _ _ _ _ entry _ plan realization _ _ Owner InitializedMemory)as[Partial[Flag[PartialSpace[FlagSpace Different]]]].
 assert(PartialBinding:origin(participant_context participant)(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32(partial(context_block(physical_access_context(participant_context participant)))))).
 { unfold origin;rewrite(actual_owned_boolean_origin _ _ _ _ _ Bind).
   destruct(boolean_owned_layoutb_sound _ _ _(owned_boolean_partial_layout _ _ _ _ _ _ _ entry))as[Kind[Format LayoutTail]].
   rewrite <-(owned_boolean_partial_identity _ _ _ _ _ _ _ entry).
   pose proof(actual_owned_declaration_binding _ _ _ _ _ _(Unique)(owned_boolean_partial_member _ _ _ _ _ _ _ entry)Kind Bind)as Present.
   rewrite Format in Present;exact Present. }
 assert(FlagBinding:origin(participant_context participant)(protocol_flag_view_id syntax)=Some(MemrefBinding(flag(context_block(physical_access_context(participant_context participant)))))).
 { unfold origin;rewrite(actual_owned_boolean_origin _ _ _ _ _ Bind).
   destruct(boolean_owned_layoutb_sound _ _ _(owned_boolean_flag_layout _ _ _ _ _ _ _ entry))as[Kind[Format LayoutTail]].
   rewrite <-(owned_boolean_flag_identity _ _ _ _ _ _ _ entry).
   pose proof(actual_owned_declaration_binding _ _ _ _ _ _(Unique)(owned_boolean_flag_member _ _ _ _ _ _ _ entry)Kind Bind)as Present.
   rewrite Format in Present;exact Present. }
 unfold checked_boolean_static_context;split;[exact Bound|].
 split;[exists(settings_limits settings),(participant_context participant);split;[reflexivity|exact Shape]|].
 split;[rewrite Shape;exact(owned_boolean_block_y _ _ _ _ _ _ _ entry)|].
 split;[rewrite Shape;exact(owned_boolean_block_z _ _ _ _ _ _ _ entry)|].
 split;[apply owned_boolean_frame_stable|].
 split.
 - intros env Frame;split;[apply Frame;exact PartialBinding|apply Frame;exact FlagBinding].
 - split;[exact Partial|];split;[exact Flag|];split;[exact Different|];split;[exact PartialSpace|];split;[exact FlagSpace|].
   pose proof(proj2(physical_owner_bounds _ _(proj2(check_bound_launch_context_sound _ _ _ Bound))))as Range.
   rewrite Shape in Range;unfold dimensions_volume in Range;rewrite(owned_boolean_block_y _ _ _ _ _ _ _ entry),(owned_boolean_block_z _ _ _ _ _ _ _ entry)in Range.
   rewrite(owned_boolean_block_extent _ _ _ _ _ _ _ entry);cbn in Range;repeat rewrite Z.mul_1_r in Range;exact Range.
Qed.

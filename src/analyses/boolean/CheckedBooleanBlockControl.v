(** * Actual small-step control for a checked owned publication protocol.
    Setup, the readonly local loop, and typed publication remain distinguished
    so that input reads cannot be confused with the later scratch reads. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.Arith ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence ThreadRank AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame execution.StructuredControlFrame execution.StructuredBindingFrame readonly.ReadonlyTerminalLoopSafety readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety publication.PublicationBindingFrame base.SuffixSourceScope publication.ValidityPublicationValue admission.ValueSuffixControlAdmission readonly.ReadonlyRegion execution.StructuredInputReadEvents collective.BlockPhaseConflicts publication.BlockPublicationLedger correspondence.OriginalInputOutputEvents readonly.ReadonlyGlobalPrefixContext readonly.ReadonlyPrefixReadSetTransport collective.BlockPoolConflicts execution.IterationControl prefix.PurePrefix prefix.PrefixExecution.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.TypedBooleanPublication boolean.BooleanLanePublicationControl boolean.BooleanLanePublication vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Lemma actual_primitive_control_follows :forall iw cfg context expected types instruction following env rest memory active final,
 primitive_instruction instruction=true ->check_execution_context iw context=Returned tt ->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo instruction following)env rest)memory=Returned(active,final) ->
 exists local,active=ThreadRunning expected types following local rest.
Proof.
 intros iw cfg context expected types instruction following env rest memory active final Primitive Context Step.
 rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction following env rest memory 0 no_nested_runner Primitive Context)in Step.
 destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
 as[[local written]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate;inversion Step;exists local;reflexivity.
Qed.
Inductive boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following:thread_control->Prop:=
| BooleanTailCast:forall env,boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following
 (ThreadRunning ReturnExit[](boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following)env FinishThread)
| BooleanTailPartial:forall env,boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following
 (ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread)
| BooleanTailFlag:forall env,boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following
 (flag_publication_control flag_source flag_result index_id barrier following env)
| BooleanTailBarrier:forall env,boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following
 (publication_barrier_control barrier following env).
Lemma actual_boolean_tail_step:forall iw cfg context partial_source partial_result flag_source flag_result validity_result index_id barrier following control memory active final,
 check_execution_context iw context=Returned tt ->
 boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following control ->
 (forall env,control<>publication_barrier_control barrier following env) ->
 step_thread iw cfg context control memory=Returned(active,final) ->
 boolean_publication_tail partial_source partial_result flag_source flag_result validity_result index_id barrier following active.
Proof.
 intros iw cfg context partial_source partial_result flag_source flag_result validity_result index_id barrier following control memory active final Context Tail NotBarrier Step.
 destruct Tail as[env|env|env|env].
 - unfold boolean_publication_region in Step;destruct(actual_primitive_control_follows iw cfg context ReturnExit [] (validity_word_instruction flag_result validity_result) (two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following) env FinishThread memory active final eq_refl Context Step)as[local Same];subst active;constructor.
 - unfold two_word_publication_region in Step;pose proof(actual_store_step_keeps_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Step)as Same;subst active;constructor.
 - unfold flag_publication_control,flag_publication_region in Step;pose proof(actual_store_step_keeps_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Step)as Same;subst active;constructor.
 - exfalso;apply(NotBarrier env);reflexivity.
Qed.
Definition boolean_publication_source_scope syntax rootenv control :=
 source_suffix_control(protocol_local_body syntax)[protocol_partial_result syntax;protocol_validity_result syntax](boolean_protocol_suffix syntax)rootenv control \/
 boolean_publication_tail(protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
 (protocol_validity_result syntax)(protocol_tid_id syntax)(protocol_barrier syntax)(protocol_post syntax)control.
Lemma actual_boolean_publication_source_scope_step:forall syntax rootenv iw cfg context control memory active final,
 check_execution_context iw context=Returned tt ->boolean_publication_source_scope syntax rootenv control ->
 (forall env,control<>publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 step_thread iw cfg context control memory=Returned(active,final) ->boolean_publication_source_scope syntax rootenv active.
Proof.
 intros syntax rootenv iw cfg context control memory active final Context Scope NotBarrier Step.
 destruct Scope as[Scope|Tail].
 - destruct Scope as[env|expected types region env rest Region Rest].
   + right;eapply actual_boolean_tail_step;[exact Context|constructor|exact NotBarrier|exact Step].
   + left;eapply actual_source_suffix_scope_step;[exact Context|eapply SourceSuffixRunning;[exact Region|exact Rest]| |exact Step].
     intros local Same;inversion Same;subst rest;inversion Rest.
 - right;eapply actual_boolean_tail_step;eassumption.
Qed.
Definition boolean_protocol_following syntax:=RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax).
Definition boolean_protocol_setup_facts iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax):=
 readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked).
Inductive checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view (P:runtime_environment->Prop)(origin:runtime_environment):byte_memory->thread_control->Prop:=
| CheckedBooleanPreSetup:forall memory facts done instructions env,
 protocol_setup syntax=done++instructions ->eval_pure_prefix iw(PhysicalContext limits physical)done origin=Returned env ->
 contextual_readonly_primitive_prefix iw scope facts instructions(boolean_protocol_setup_facts _ _ _ _ _ _ checked) ->
 physical_tid_prefixb(protocol_tid_id syntax)instructions=true ->
 original_input_scopeb(fold_right RegionDo(RegionEnd ReturnExit[])instructions)operand_prefix=true ->
 admission_environment_models iw cfg(physical_access_context physical)base facts env ->P env ->physical_tid_pending(protocol_tid_id syntax)physical env ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory
 (ThreadRunning ReturnExit[](fold_right RegionDo(boolean_protocol_following syntax)instructions)env FinishThread)
| CheckedBooleanPrePublication:forall memory control env
 (Models:admission_environment_models iw cfg(physical_access_context physical)base(boolean_protocol_setup_facts _ _ _ _ _ _ checked)env),
 eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned env ->
 typed_boolean_publication_control iw scope cfg(PhysicalContext limits physical)base
 (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base env Models)source
 (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
 (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
 (protocol_barrier syntax)(protocol_post syntax)(boolean_protocol_final_facts _ _ _ _ _ _ checked)memory control ->
 boolean_publication_source_scope syntax env control ->structured_control_frame source P control ->
 structured_control_frame source(publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)
 partial_view flag_view(Z.of_N(context_thread(physical_access_context physical))))control ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control.
Theorem checked_boolean_pre_initial:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P env memory,
 admission_environment_models iw cfg(physical_access_context physical)base initial_facts env ->P env ->
 physical_tid_pending(protocol_tid_id syntax)physical env ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P env memory
 (ThreadRunning ReturnExit[]source env FinishThread).
Proof.
 intros.
 assert(Same:ThreadRunning ReturnExit[]source env FinishThread=ThreadRunning ReturnExit[](boolean_protocol_source syntax)env FinishThread)by(rewrite(protocol_source_identity _ _ _ _ _ _ checked);reflexivity).
 rewrite Same;unfold boolean_protocol_source;eapply CheckedBooleanPreSetup with(done:=[]).
 - reflexivity.
 - reflexivity.
 - exact(readonly_primitive_prefix_tree _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked)).
 - exact(protocol_lane_writer_checked _ _ _ _ _ _ checked).
 - exact(protocol_setup_operand_scope_checked _ _ _ _ _ _ checked).
 - exact H.
 - exact H0.
 - exact H1.
Qed.
Theorem checked_boolean_pre_progress:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control extent,
 scope(PhysicalContext limits physical) ->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->environment_frame_property P ->
 (forall env,P env ->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view) /\env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view)) ->
 memory_initialized_extension base memory ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent ->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 (forall env,control<>publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 exists active final,step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\memory_initialized_extension memory final /\
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin final active.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent Scope Context Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap NotBarrier.
 destruct Cap as[memory facts done instructions env Syntax History Tree Writers InputScope Models Property Pending|memory control env Models FullHistory Typed Source Frame BindingFrame].
 - destruct instructions as[|instruction instructions].
   + inversion Tree;subst facts;subst facts0.
     assert(Tid:env(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical)))))).
     { destruct Pending as[Absent|Present];[|exact Present].
       pose proof(Models(protocol_tid_id syntax))as Bound;unfold boolean_protocol_setup_facts in Bound;rewrite(protocol_lane_fact_present _ _ _ _ _ _ checked)in Bound.
       destruct Bound as[binding[Present Modeled]];congruence. }
     destruct(Views env Property)as[Partial Flag].
     destruct(checked_boolean_protocol_local_enters_publication _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base env memory Models
       partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))P Context Stable Property ltac:(repeat split;assumption))
       as[active[Step[Next[Source Frame]]]].
     exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
     econstructor;[rewrite Syntax,app_nil_r;exact History|exact Next|left;exact Source|exact Frame|].
     eapply actual_publication_binding_frame_step;[exact Context| |exact Step].
     split;[rewrite(protocol_source_identity _ _ _ _ _ _ checked);apply boolean_protocol_prefix_part|];split;[repeat split;assumption|exact I].
   + inversion Tree as[|a b c d Instruction Primitive Readonly Rest];subst.
     assert(PureHead:pure_prefix_instruction instruction=true).
     { pose proof(protocol_setup_pure_checked _ _ _ _ _ _ checked)as Pure;rewrite Syntax in Pure;rewrite forallb_app in Pure;apply andb_true_iff in Pure as[Done Remaining];cbn[forallb]in Remaining;exact(proj1(proj1(andb_true_iff _ _)Remaining)). }
     cbn[physical_tid_prefixb forallb]in Writers;apply Bool.andb_true_iff in Writers as[Writer Writers].
     unfold original_input_scopeb in InputScope;cbn[fold_right structured_input_views]in InputScope.
     rewrite forallb_app in InputScope;apply Bool.andb_true_iff in InputScope as[InputHead InputRest].
     destruct(contextual_instruction_total _ _ _ _ Instruction cfg(PhysicalContext limits physical)base env memory
       (N.to_nat(contextual_instruction_budget _ _ _ _ Instruction))Scope Context Models Initialized(Nat.le_refl _))
       as[local[written[Execute[NextModels Memory]]]].
     assert(Equal:written=memory)by(eapply readonly_primitive_memory;[exact Readonly|exact Execute]);subst written.
     assert(PureExecute:eval_pure_instruction iw(PhysicalContext limits physical)instruction env=Returned local).
     { rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ PureHead)in Execute.
       destruct(eval_pure_instruction iw(PhysicalContext limits physical)instruction env)as[actual|reason| |reason|reason]eqn:PureExecution;cbn[bind_execution]in Execute;try discriminate;inversion Execute;reflexivity. }
     exists(ThreadRunning ReturnExit[](fold_right RegionDo(boolean_protocol_following syntax)instructions)local FinishThread),memory;
     split.
     { cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg(PhysicalContext limits physical)ReturnExit[]instruction
       (fold_right RegionDo(boolean_protocol_following syntax)instructions)env FinishThread memory
       (N.to_nat(contextual_instruction_budget _ _ _ _ Instruction))
       (eval_region_in_context(N.to_nat(contextual_instruction_budget _ _ _ _ Instruction))iw cfg(PhysicalContext limits physical))Primitive Context),Execute;reflexivity. }
     split;[apply memory_initialized_extension_refl|];eapply CheckedBooleanPreSetup with(done:=done++[instruction]);[rewrite Syntax,<-app_assoc;reflexivity| |exact Rest|exact Writers|exact InputRest|exact NextModels| |].
     * rewrite pure_prefix_append,History;cbn[bind_execution eval_pure_prefix];rewrite PureExecute;reflexivity.
     * eapply Stable;[eapply StructuredBindingFrame.structured_instruction_preserves_existing;exact Execute|exact Property].
     * eapply actual_setup_instruction_preserves_physical_tid;eassumption.
 - destruct(typed_boolean_publication_progress iw scope cfg(PhysicalContext limits physical)base
      (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base env Models)source
      (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
      (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
      (protocol_barrier syntax)(protocol_post syntax)memory control extent
      (protocol_flag_checked _ _ _ _ _ _ checked)Scope Context Initialized eq_refl eq_refl eq_refl
      (protocol_flag_fresh _ _ _ _ _ _ checked)PartialAccess FlagAccess Different Range Typed NotBarrier)
      as[active[final[Step[Extension Next]]]].
   exists active,final;split;[exact Step|];split;[exact Extension|].
   econstructor;[exact FullHistory|exact Next|eapply actual_boolean_publication_source_scope_step;eassumption|eapply structured_control_step_frame;eassumption|].
   eapply actual_publication_binding_frame_step;eassumption.
Qed.
Theorem checked_boolean_pre_step_preserves:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control extent active final,
 scope(PhysicalContext limits physical) ->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->environment_frame_property P ->
 (forall env,P env ->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view) /\env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view)) ->
 memory_initialized_extension base memory ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent ->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 (forall env,control<>publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) ->memory_initialized_extension memory final /\
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin final active.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent active final
 Scope Context Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap NotBarrier Step.
 destruct(checked_boolean_pre_progress iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent Scope Context Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap NotBarrier)
 as[next[written[Actual[Extension Next]]]];rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem checked_boolean_pre_control_positive:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->control_positive control.
Proof.
 intros;destruct H;[exact I|eapply boolean_publication_control_positive;eapply typed_boolean_publication_base;exact H0].
Qed.
Theorem other_owner_write_preserves_checked_boolean_pre:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control final event extent,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent ->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->write_event_effect cfg memory final event ->event_valid iw cfg memory event ->
 (dense_lane_publication_event event /\event_owner event<>physical_access_context physical) \/event_domain event=GlobalDomain ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin final control.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control final event extent
 Cap PartialAccess FlagAccess PartialSpace FlagSpace Effect Valid Event;destruct Cap.
 - econstructor;eassumption.
 - econstructor;[exact H| |exact H1|exact H2|exact H3].
   eapply other_owner_write_preserves_typed_boolean_publication;[exact H0|exact PartialAccess|exact FlagAccess|exact PartialSpace|exact FlagSpace|reflexivity|exact Effect|exact Valid|exact Event].
Qed.
Theorem checked_boolean_pre_barrier_environment:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory env,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 admission_environment_models iw cfg(physical_access_context physical)base(boolean_protocol_final_facts _ _ _ _ _ _ checked)env /\P env /\
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))env /\
 published_lane_word iw cfg memory(view_allocation partial_view)(Z.of_N(context_thread(physical_access_context physical))) /\
 published_lane_word iw cfg memory(view_allocation flag_view)(Z.of_N(context_thread(physical_access_context physical))).
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory env Cap.
 remember(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env)as control eqn:Equal in Cap.
 destruct Cap as[memory0 facts done instructions setupenv Syntax History Tree Writers InputScope Models Property Pending|memory0 control rootenv Models FullHistory Typed Source Frame BindingFrame].
 - destruct instructions as[|instruction instructions];cbn[fold_right]in Equal.
   + unfold boolean_protocol_following,publication_barrier_control in Equal;discriminate.
   + inversion Equal;subst instruction;inversion Tree;subst;match goal with H:primitive_instruction _=true |- _=>cbn[primitive_instruction]in H;discriminate end.
 - subst control;split.
   + exact(typed_boolean_barrier_environment iw scope cfg(PhysicalContext limits physical)base
       (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base rootenv Models)source
       (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
       (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
       (protocol_barrier syntax)(protocol_post syntax)(boolean_protocol_final_facts _ _ _ _ _ _ checked)memory0 env eq_refl Typed).
   + split;[exact(proj1(proj2 Frame))|];split;[exact(proj1(proj2 BindingFrame))|].
     eapply(boolean_barrier_control_has_both_publications iw scope cfg(PhysicalContext limits physical)base
       (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base rootenv Models)source
       (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
       (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
       (protocol_barrier syntax)(protocol_post syntax)memory0 env);[reflexivity|eapply typed_boolean_publication_base;exact Typed].
Qed.
Lemma actual_store_access_has_write_mode:forall iw cfg context expected types view value indices following env rest memory event,
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)following)env rest)memory=Returned(Some event) ->event_mode event=WriteAccess.
Proof.
 intros iw cfg context expected types view value indices following env rest memory event Access;cbn[thread_access]in Access.
 destruct(lookup_runtime_view _ _)as[source|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
 destruct(lookup_binding _ _)as[stored|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
 destruct(lookup_scalars _ _)as[arguments|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
 destruct(traced_runtime_memref_store _ _ _ _ _ _ _)as[[written actual]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Access;try discriminate.
 inversion Access;subst actual;exact(proj1(proj1(proj2(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Execute)))).
Qed.
Theorem checked_boolean_pre_actual_event_role:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control extent
 signature schema values entries parameters event,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 input_contract_valid iw cfg signature schema values entries ->direct_parameter_loadsb parameters operand_prefix=true ->
 (forall env,P env ->parameter_environment parameters values env) ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent ->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z ->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event) ->
 input_read_event(original_input_allocation_ids parameters values operand_prefix)event \/dense_lane_publication_event event.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent signature schema values entries parameters event
 Context Contract Direct Parameters PartialAccess FlagAccess PartialSpace FlagSpace Range Cap Access.
 destruct Cap as[memory facts done instructions env Syntax History Tree Writers InputScope Models Property Pending|memory control rootenv Models FullHistory Typed Source Frame BindingFrame].
 - pose proof Access as OriginalAccess;destruct instructions as[|instruction instructions];cbn[fold_right boolean_protocol_following boolean_protocol_local thread_access]in Access;[discriminate|].
   cbn[fold_right]in OriginalAccess.
   inversion Tree as[|a b c d Instruction Primitive Readonly Rest];subst.
   destruct instruction;cbn[thread_access]in Access;try discriminate.
   + left;eapply actual_known_original_load_input_event;[exact Contract|exact Direct| |apply Parameters;exact Property|exact OriginalAccess].
     eapply original_input_scopeb_sound;[exact InputScope|cbn[fold_right structured_input_views];left;reflexivity].
 - destruct(event_mode event)eqn:Mode.
   + destruct control as[expected types region env rest|];[|discriminate];destruct region as[kind ids|instruction following];[discriminate|].
     destruct instruction;try(cbn[thread_access]in Access;discriminate).
     * left;destruct Source as[Source|Tail].
       -- eapply actual_scoped_suffix_load_input_event;[exact Contract|exact Direct|exact(protocol_operand_scope_checked _ _ _ _ _ _ checked)|apply Parameters;exact(proj1(proj2 Frame))|exact Source| |exact Access].
          intros local Equal;unfold boolean_protocol_suffix,boolean_publication_region in Equal;discriminate.
       -- inversion Tail;subst;discriminate.
     * pose proof(actual_store_access_has_write_mode _ _ _ _ _ _ _ _ _ _ _ _ _ Access)as Write;congruence.
   + right;eapply(boolean_publication_actual_write_is_dense iw scope cfg(PhysicalContext limits physical)base
       (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base rootenv Models)source
       (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
       (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
       (protocol_barrier syntax)(protocol_post syntax)memory control event extent).
     * exact Context.
     * reflexivity.
     * exact PartialAccess.
     * exact FlagAccess.
     * exact PartialSpace.
     * exact FlagSpace.
     * exact Range.
     * reflexivity.
     * eapply typed_boolean_publication_base;exact Typed.
     * exact Access.
     * exact Mode.
Qed.
Theorem checked_boolean_pre_barrier_setup_history:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory env,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 exists setupenv,eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setupenv /\
 admission_environment_models iw cfg(physical_access_context physical)base(boolean_protocol_setup_facts _ _ _ _ _ _ checked)setupenv.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory env Cap.
 remember(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env)as control eqn:Equal in Cap.
 destruct Cap as[memory0 facts done instructions setupenv Syntax History Tree Writers InputScope Models Property Pending|memory0 control rootenv Models FullHistory Typed Source Frame BindingFrame].
 - destruct instructions as[|instruction instructions];cbn[fold_right]in Equal.
   + unfold boolean_protocol_following,publication_barrier_control in Equal;discriminate.
   + inversion Equal;subst instruction;inversion Tree;subst;match goal with H:primitive_instruction _=true |- _=>cbn[primitive_instruction]in H;discriminate end.
 - exists rootenv;auto.
Qed.
Theorem checked_boolean_pre_boundary_case:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 (exists env,control=publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) \/
 (forall env,control<>publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env).
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control Cap.
 destruct Cap as[memory facts done instructions setupenv Syntax History Tree Writers InputScope Models Property Pending|memory control rootenv Models FullHistory Typed Source Frame BindingFrame].
 - right;intros env Equal;destruct instructions as[|instruction instructions];cbn[fold_right]in Equal.
   + unfold boolean_protocol_following,publication_barrier_control in Equal;discriminate.
   + inversion Equal;subst instruction;inversion Tree;subst;match goal with H:primitive_instruction _=true |- _=>cbn[primitive_instruction]in H;discriminate end.
 - eapply(boolean_publication_boundary_case iw scope cfg(PhysicalContext limits physical)base
       (boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base rootenv Models)source
       (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
       (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
       (protocol_barrier syntax)(protocol_post syntax)memory control);[reflexivity|eapply typed_boolean_publication_base;exact Typed].
Qed.
Theorem checked_boolean_pre_barrier_base_certificate:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory env,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 exists sink,
 suffix_region _ _ _ _ sink=boolean_protocol_suffix syntax /\
 boolean_lane_publication_control iw scope cfg(PhysicalContext limits physical)base sink source
 (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
 (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))
 (protocol_barrier syntax)(protocol_post syntax)memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env).
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory env Cap.
 remember(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env)as control eqn:Equal in Cap.
 destruct Cap as[memory0 facts done instructions setupenv Syntax History Tree Writers InputScope Models Property Pending|memory0 control rootenv Models FullHistory Typed Source Frame BindingFrame].
 - destruct instructions as[|instruction instructions];cbn[fold_right]in Equal.
   + unfold boolean_protocol_following,publication_barrier_control in Equal;discriminate.
   + inversion Equal;subst instruction;inversion Tree;subst;match goal with H:primitive_instruction _=true |- _=>cbn[primitive_instruction]in H;discriminate end.
 - subst control;exists(boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg(PhysicalContext limits physical)base rootenv Models);split;[reflexivity|eapply typed_boolean_publication_base;exact Typed].
Qed.
Theorem admission_zero_index_binding:forall iw cfg context memory facts env id,
 admission_environment_models iw cfg context memory facts env ->admission_lookup facts id=Some(AdmissionIndex 0 1) ->
 env id=Some(ScalarBinding(Bits Index 0)).
Proof.
 intros iw cfg context memory facts env id Models Known;pose proof(Models id)as Bound;rewrite Known in Bound.
 destruct Bound as[binding[Present[bits[Value[Valid Range]]]]];assert(bits=0)%Z by lia;subst binding bits;exact Present.
Qed.

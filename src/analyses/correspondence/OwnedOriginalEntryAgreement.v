(** Exact entry agreement follows from the actual argument/attribution initialization
    and fresh compiler-generated results. Absence is preserved as well as values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding RuntimeMemory RuntimeStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier
 LaunchCoverage KernelArguments StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation AccessEvents FiniteMemory Invocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution prefix.PurePrefix mapping.RectangularPrefixBindings admission.MappedCollectiveAdmission execution.IterationControl.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import admission.PairedPurePrefixAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition owned_original_entry_checkb observations declarations generated :=
 result_ids_disjointb observations (map attribution_identity declarations ++ runtime_prefix_result_ids generated).

Lemma actual_attributed_entry_agreement:forall contexts arguments declarations instances participants participant observations,
 attributed_participants contexts arguments declarations instances=Returned participants ->
 In participant participants ->result_ids_disjointb observations(map attribution_identity declarations)=true ->
 environments_agree_on observations(argument_environment arguments)(participant_environment participant).
Proof.
 intros contexts arguments declarations instances participants participant observations Participants Member Checked.
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 rewrite Forall_forall in Bindings;specialize(Bindings participant Member).
 intros id Present;symmetry;eapply bind_attributions_frame;[exact Bindings|].
 exact(result_ids_disjointb_sound _ _ Checked id Present).
Qed.

Lemma check_pool_member_context:forall settings pool thread,
 check_pool settings pool=Returned tt ->In thread pool ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context thread)=Returned tt.
Proof.
 intros settings pool;induction pool as[|head rest IH];intros thread Checked Member;[contradiction|].
 cbn[check_pool]in Checked.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Checked;try discriminate.
 destruct Member as[<-|Member];[exact Head|apply IH;assumption].
Qed.

Lemma actual_full_launch_participant_context:forall settings capabilities body participants memory initial participant,
 initialize_full_launch settings capabilities body participants memory=Returned initial ->
 In participant participants ->
 check_execution_context(launch_index_width(settings_limits settings))
 (PhysicalContext(settings_limits settings)(participant_context participant))=Returned tt.
Proof.
 intros settings capabilities body participants memory initial participant Initialized Member.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Initialized)as[Barriers Rest].
 unfold initialize_barriers in Barriers.
 destruct(barrier_capabilities_check _ &&region_barriers_check _ &&unique_barrier_sitesb _)eqn:Static;[|discriminate].
 destruct(initialize_interleaving _ _ _)as[state|reason| |reason|reason]eqn:Interleaving;
 cbn[bind_execution]in Barriers;try discriminate.
 unfold initialize_interleaving in Interleaving.
 destruct(check_launch _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Interleaving;try discriminate.
 destruct(check_pool settings _)as[[]|reason| |reason|reason]eqn:Pool;
 cbn[bind_execution]in Interleaving;try discriminate.
 apply bound_context_execution with(shape:=settings_shape settings).
 apply(check_pool_member_context settings _
 (start_thread{|seed_context:=participant_context participant;seed_body:=body;
 seed_environment:=participant_environment participant|})Pool).
 apply in_map_iff;exists {|seed_context:=participant_context participant;seed_body:=body;
 seed_environment:=participant_environment participant|};split;[reflexivity|].
 apply in_map_iff;exists participant;split;[reflexivity|exact Member].
Qed.

Theorem initialized_attributed_original_entry:forall settings capabilities body contexts parameters values caller declarations instances initial
 arguments thread observations,
 attach_arguments parameters values=Returned arguments ->
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial ->
 In thread(collective_threads initial) ->
 result_ids_disjointb observations(map attribution_identity declarations)=true ->
 exists participant,
 thread=start_collective(start_thread{|seed_context:=participant_context participant;seed_body:=body;
 seed_environment:=participant_environment participant|}) /\
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context(participant_context participant))=
 Returned(participant_environment participant) /\
 check_execution_context(launch_index_width(settings_limits settings))
 (PhysicalContext(settings_limits settings)(participant_context participant))=Returned tt /\
 environments_agree_on observations(argument_environment arguments)(participant_environment participant).
Proof.
 intros settings capabilities body contexts parameters values caller declarations instances initial arguments thread observations
 Attached Initialized Member Checked.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[_[actual[participants[AttachActual[_[Participants Launch]]]]]]]]].
 rewrite Attached in AttachActual;inversion AttachActual;subst actual.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 pose proof(initialize_barriers_pool _ _ _ _ _ _ Barriers)as Pool.
 rewrite Pool in Member;apply in_map_iff in Member as[participant[Thread Member]].
 exists participant;split;[symmetry;exact Thread|].
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 rewrite Forall_forall in Bindings;split;[apply Bindings;exact Member|];split.
 - exact(actual_full_launch_participant_context _ _ _ _ _ _ _ Launch Member).
 - exact(actual_attributed_entry_agreement _ _ _ _ _ _ _ Participants Member Checked).
Qed.

Theorem initialized_owned_original_entry:forall settings source selector(plan:owned_candidate_plan settings source selector)
 caller(Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
 capabilities parameters values arguments initial thread observations,
 decoded_function_parameters(owned_candidate_kernel _ _ _ plan)=parameters ->
 attach_arguments parameters values=Returned arguments ->
 initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial ->
 In thread(collective_threads initial) ->
 result_ids_disjointb observations(map attribution_identity(decoded_function_attributions(owned_candidate_kernel _ _ _ plan)))=true ->
 exists participant,
 thread=start_collective(start_thread{|seed_context:=participant_context participant;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan));
 seed_environment:=participant_environment participant|}) /\
 check_execution_context(launch_index_width(settings_limits settings))
 (PhysicalContext(settings_limits settings)(participant_context participant))=Returned tt /\
 environments_agree_on observations(argument_environment arguments)(participant_environment participant).
Proof.
 intros settings source selector plan caller Finite Global capabilities parameters values arguments initial thread observations
 Signature Attached Initialized Member Checked.
 unfold initialize_owned_candidate,initialize_owned_invocation in Initialized;rewrite Signature in Initialized.
 destruct(initialized_attributed_original_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Attached Initialized Member Checked)
 as[participant[Thread[Bindings[Context Agree]]]].
 exists participant;auto.
Qed.

Theorem actual_owned_generated_entry_agreement:forall iw cfg context arguments declarations instances parent observations generated fuel memory remaining local final,
 bind_attributions(argument_environment arguments)declarations instances(execution_access_context context)=Returned parent ->
 owned_original_entry_checkb observations declarations generated=true ->
 eval_instruction_prefix fuel iw cfg context generated parent memory=Returned(remaining,(local,final)) ->
 environments_agree_on observations(argument_environment arguments)local.
Proof.
 intros iw cfg context arguments declarations instances parent observations generated fuel memory remaining local final
 Bound Checked Execute id Member.
 pose proof(result_ids_disjointb_sound _ _ Checked id Member)as Excluded.
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Execute id
 ltac:(intro Found;apply Excluded;apply in_or_app;right;exact Found)).
 symmetry;eapply bind_attributions_frame;[exact Bound|].
 intro Found;apply Excluded;apply in_or_app;left;exact Found.
Qed.

Theorem actual_owned_nested_starting_agreement:forall iw cfg context arguments declarations instances parent
 root row setup column dot_prefix observations generated fuel memory remaining local final,
 bind_attributions(argument_environment arguments)declarations instances(execution_access_context context)=Returned parent ->
 owned_original_entry_checkb(paired_nested_entry_ids root row setup column dot_prefix observations)declarations generated=true ->
 eval_instruction_prefix fuel iw cfg context generated parent memory=Returned(remaining,(local,final)) ->
 environments_agree_on(paired_nested_entry_ids root row setup column dot_prefix observations)(argument_environment arguments)local.
Proof. intros;eapply actual_owned_generated_entry_agreement;eassumption. Qed.

Lemma result_ids_disjointb_complete:forall observed modified,
 (forall id,In id observed ->~In id modified)->result_ids_disjointb observed modified=true.
Proof.
 intros observed modified Disjoint;unfold result_ids_disjointb;apply forallb_forall;intros id Member.
 apply Bool.negb_true_iff;destruct(existsb(Nat.eqb id)modified)eqn:Found;[|reflexivity].
 apply existsb_exists in Found as[other[Inside Equal]];apply Nat.eqb_eq in Equal;subst other.
 exfalso;exact(Disjoint id Member Inside).
Qed.

Theorem initialized_owned_original_entry_bindings:forall settings source selector(plan:owned_candidate_plan settings source selector)
 caller(Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
 capabilities parameters values arguments initial physical parent observations,
 decoded_function_parameters(owned_candidate_kernel _ _ _ plan)=parameters ->
 attach_arguments parameters values=Returned arguments ->
 initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial ->
 In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan));seed_environment:=parent|}))
 (collective_threads initial) ->
 result_ids_disjointb observations(map attribution_identity(decoded_function_attributions(owned_candidate_kernel _ _ _ plan)))=true ->
 check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt /\
 bind_attributions(argument_environment arguments)(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))
 (realized_owned_instances _ _ _(realize_owned_candidate _ _ _ plan caller Finite Global))(physical_access_context physical)=Returned parent /\
 environments_agree_on observations(argument_environment arguments)parent.
Proof.
 intros settings source selector plan caller Finite Global capabilities parameters values arguments initial physical parent observations
 Signature Attached Initialized Member Checked.
 unfold initialize_owned_candidate,initialize_owned_invocation in Initialized;rewrite Signature in Initialized.
 destruct(initialized_attributed_original_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Attached Initialized Member Checked)
 as[participant[Thread[Bindings[Context Agree]]]].
 inversion Thread;subst;auto.
Qed.

Theorem initialized_owned_generated_starting_agreement:forall settings source selector(plan:owned_candidate_plan settings source selector)
 caller(Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
 capabilities parameters values arguments initial physical parent observations generated fuel memory remaining local final,
 decoded_function_parameters(owned_candidate_kernel _ _ _ plan)=parameters ->
 attach_arguments parameters values=Returned arguments ->
 initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial ->
 In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan));seed_environment:=parent|}))
 (collective_threads initial) ->
 owned_original_entry_checkb observations(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))generated=true ->
 eval_instruction_prefix fuel(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)physical)generated parent memory=Returned(remaining,(local,final)) ->
 check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt /\
 environments_agree_on observations(argument_environment arguments)local.
Proof.
 intros settings source selector plan caller Finite Global capabilities parameters values arguments initial physical parent observations
 generated fuel memory remaining local final Signature Attached Initialized Member Checked Execute.
 assert(AttributionCheck:result_ids_disjointb observations(map attribution_identity
 (decoded_function_attributions(owned_candidate_kernel _ _ _ plan)))=true).
 { apply result_ids_disjointb_complete;intros id Present Inside.
   apply(result_ids_disjointb_sound _ _ Checked id Present);apply in_or_app;left;exact Inside. }
 destruct(initialized_owned_original_entry_bindings _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 Signature Attached Initialized Member AttributionCheck)as[Context[Bound Agree]].
 split;[exact Context|].
 eapply actual_owned_generated_entry_agreement with
 (iw:=launch_index_width(settings_limits settings))(cfg:=settings_memory settings)
 (context:=PhysicalContext(settings_limits settings)physical);[exact Bound|exact Checked|exact Execute].
Qed.

Theorem actual_generated_prefix_preserves_owned_binding:forall generated fuel iw cfg context parent memory remaining local final id binding,
 eval_instruction_prefix fuel iw cfg context generated parent memory=Returned(remaining,(local,final)) ->
 parent id=Some binding ->~In id(runtime_prefix_result_ids generated) ->local id=Some binding.
Proof.
 intros generated fuel iw cfg context parent memory remaining local final id binding Execute Known Fresh.
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Execute id Fresh);exact Known.
Qed.

Lemma actual_pure_prefix_erasure:forall prefix fuel iw cfg context parent memory remaining local final,
 forallb pure_prefix_instruction prefix=true ->
 eval_instruction_prefix fuel iw cfg context prefix parent memory=Returned(remaining,(local,final)) ->
 eval_pure_prefix iw context prefix parent=Returned local /\final=memory.
Proof.
 induction prefix as[|instruction following IH];intros fuel iw cfg context parent memory remaining local final Pure Execute.
 - cbn[eval_instruction_prefix]in Execute;inversion Execute;subst;auto.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Following].
   cbn[eval_instruction_prefix]in Execute.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head)in Execute.
   destruct(eval_pure_instruction iw context instruction parent)as[next|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Execute;try discriminate.
   destruct(IH _ _ _ _ _ _ _ _ _ Following Execute)as[Tail Frame].
   split;[cbn[eval_pure_prefix];rewrite Step;exact Tail|exact Frame].
Qed.

Theorem actual_generated_identity_binding:forall iw cfg limits physical kind id env memory fuel run local final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 eval_instruction_in_context iw cfg(PhysicalContext limits physical)fuel run
 (generated_identity_instruction kind id)env memory=Returned(local,final) ->
 local id=Some(ScalarBinding(Bits Index(gpu_identity_value physical kind AxisX))) /\final=memory.
Proof.
 intros iw cfg limits physical kind id env memory fuel run local final Context Execute.
 rewrite(pure_instruction_memory_independent iw cfg(PhysicalContext limits physical)fuel run
 (generated_identity_instruction kind id)env memory eq_refl)in Execute.
 rewrite(generated_identity_pure_exact _ _ _ _ _ _ Context)in Execute.
 destruct(bind_fresh env id(ScalarBinding(Bits Index(gpu_identity_value physical kind AxisX))))
 as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;split;[eapply bind_fresh_lookup;exact Bind|reflexivity].
Qed.

Lemma one_dimensional_thread_identity:forall limits physical,
 launch_context_valid limits physical ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 gpu_identity_value physical GpuThreadId AxisX=Z.of_N(context_thread(physical_access_context physical)).
Proof.
 intros limits physical Valid Y Z;destruct Valid as[_[_[_ Bounds]]].
 unfold coordinates_in_bounds in Bounds;cbn in Bounds.
 rewrite Y,Z in Bounds.
 assert(ZeroY:dim_y(context_thread_coordinates physical)=0)by lia.
 assert(ZeroZ:dim_z(context_thread_coordinates physical)=0)by lia.
 unfold gpu_identity_value,physical_access_context,linearize_coordinates;cbn.
 rewrite ZeroY,ZeroZ;cbn;rewrite Z2N.id by lia;lia.
Qed.

Theorem actual_generated_thread_identity_binding:forall iw cfg limits physical id env memory fuel run local final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 eval_instruction_in_context iw cfg(PhysicalContext limits physical)fuel run
 (generated_identity_instruction GpuThreadId id)env memory=Returned(local,final) ->
 local id=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))) /\final=memory.
Proof.
 intros iw cfg limits physical id env memory fuel run local final Context Y Z Execute.
 destruct(actual_generated_identity_binding _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)as[Known Frame].
 destruct(check_physical_execution_context_sound _ _ _ Context)as[_ Valid].
 rewrite(one_dimensional_thread_identity _ _ Valid Y Z)in Known;auto.
Qed.

Lemma global_view_successful_load_event:forall iw cfg context memory view args value event,
 view_space view=GlobalSpace ->traced_memref_load iw cfg context memory view args=Returned(value,event) ->
 event_domain event=GlobalDomain.
Proof.
 intros iw cfg context memory view args value event Global Trace.
 pose proof(f_equal (@erase_access scalar_value)Trace)as Eval.
 rewrite traced_memref_load_erasure in Eval;cbn[erase_access bind_execution]in Eval.
 unfold eval_memref_load in Eval.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Descriptor;
 cbn[bind_execution]in Eval;try discriminate.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[allocation[Known[_[Space Rest]]]]].
 assert(Domain:allocation_domain allocation=GlobalDomain).
 { rewrite Global in Space;destruct(allocation_domain allocation);cbn in Space;congruence. }
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Trace)as[Valid[_[_[Identity RestEvent]]]].
 destruct Valid as[actual[Actual[EventDomain RestValid]]].
 rewrite Identity,Known in Actual;inversion Actual;subst actual;now rewrite EventDomain.
Qed.

Theorem checked_original_parameter_read_global_event:forall iw cfg schema values entries parameters env prefix id binding args value event memory context,
 input_contract_valid iw cfg(map snd parameters)schema values entries ->parameter_environment parameters values env ->
 direct_parameter_loadsb parameters prefix=true ->
 In id(readonly_prefix_views prefix) ->env id=Some binding ->
 traced_runtime_memref_load iw cfg context memory binding args=Returned(value,event) ->
 event_domain event=GlobalDomain.
Proof.
 intros iw cfg schema values entries parameters env prefix id binding args value event memory context Contract Parameters Checked Member Known Load.
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[view[container[Layout[Recorded Converted]]]].
 apply(global_view_successful_load_event _ _ _ _ _ _ _ _
 (checked_direct_parameter_global_views _ _ _ _ _ _ _ _ _ Contract Parameters Checked id binding view Member Known Layout)Recorded).
Qed.

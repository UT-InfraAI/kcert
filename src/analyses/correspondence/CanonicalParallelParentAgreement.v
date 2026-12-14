(** Closed finite certification and actual execution of cloned parallel entry
    prefixes. The original read set comes from the immutable source. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext StaticAttributions NormalizedInvocation KernelArguments FiniteMemory Invocation Interleaving ThreadStep Barrier.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport admission.PairedPurePrefixAdmission correspondence.OwnedOriginalEntryAgreement readonly.ReadonlyPrefixAdmissionFacts admission.AdmissionCertificate execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
Import ListNotations.
Open Scope Z_scope.

Record checked_parallel_parent_chain iw initial root row setup column dot row_upper column_upper:={
 parallel_root_checked:checked_paired_pure_prefix iw initial root;
 parallel_row_facts:admission_facts;
 parallel_row_bind:admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ parallel_root_checked))row(AdmissionIndex 0 row_upper)=Some parallel_row_facts;
 parallel_setup_checked:checked_paired_pure_prefix iw parallel_row_facts setup;
 parallel_column_facts:admission_facts;
 parallel_column_bind:admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ parallel_setup_checked))column(AdmissionIndex 0 column_upper)=Some parallel_column_facts;
 parallel_dot_checked:checked_paired_pure_prefix iw parallel_column_facts dot
}.
Definition certify_parallel_parent_chain(rules:list admission_rule) iw initial root row setup column dot row_upper column_upper:
 option(checked_parallel_parent_chain iw initial root row setup column dot row_upper column_upper).
Proof.
 destruct(certify_paired_pure_prefix rules iw initial root)as[r|];[|exact None].
 destruct(admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ r))row(AdmissionIndex 0 row_upper))as[rf|]eqn:RB;[|exact None].
 destruct(certify_paired_pure_prefix rules iw rf setup)as[s|];[|exact None].
 destruct(admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ s))column(AdmissionIndex 0 column_upper))as[cf|]eqn:CB;[|exact None].
 destruct(certify_paired_pure_prefix rules iw cf dot)as[d|];[|exact None].
 exact(Some{|parallel_root_checked:=r;parallel_row_facts:=rf;parallel_row_bind:=RB;parallel_setup_checked:=s;
 parallel_column_facts:=cf;parallel_column_bind:=CB;parallel_dot_checked:=d|}).
Defined.
Definition canonical_parallel_parent_prefix root row setup column dot:=root++[parallel_axis_query GpuBlockId AxisY row]++setup++[parallel_axis_query GpuBlockId AxisX column]++dot.

Theorem actual_canonical_parallel_parent_prefix:forall root row setup column dot fuel iw cfg limits physical first memory remaining parent final,
 forallb pure_prefix_instruction root=true->forallb pure_prefix_instruction setup=true->
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)(canonical_parallel_parent_prefix root row setup column dot)first memory=Returned(remaining,(parent,final))->
 exists root_fuel root_env row_fuel row_env setup_fuel setup_env column_fuel column_env,
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)root first memory=Returned(root_fuel,(root_env,memory))/\
 bind_runtime_values root_env[row][ScalarBinding(make_bits iw Index(gpu_identity_value physical GpuBlockId AxisY))]=Returned row_env/\
 eval_instruction_prefix row_fuel iw cfg(PhysicalContext limits physical)setup row_env memory=Returned(setup_fuel,(setup_env,memory))/\
 bind_runtime_values setup_env[column][ScalarBinding(make_bits iw Index(gpu_identity_value physical GpuBlockId AxisX))]=Returned column_env/\
 eval_instruction_prefix column_fuel iw cfg(PhysicalContext limits physical)dot column_env memory=Returned(remaining,(parent,final))/\
 root_fuel=S row_fuel/\setup_fuel=S column_fuel.
Proof.
 intros root row setup column dot fuel iw cfg limits physical first memory remaining parent final PureRoot PureSetup Context Run.
 unfold canonical_parallel_parent_prefix in Run.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)as[root_fuel[root_env[root_memory[Root Rest]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest)as[row_fuel[row_env[row_memory[Row RestRow]]]].
 destruct(actual_parallel_axis_query _ _ _ _ _ _ _ _ _ _ _ _ _ Context Row)as[RootFuel[RowMemory RowBind]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ RestRow)as[setup_fuel[setup_env[setup_memory[Setup RestSetup]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ RestSetup)as[column_fuel[column_env[column_memory[Column Dot]]]].
 destruct(actual_parallel_axis_query _ _ _ _ _ _ _ _ _ _ _ _ _ Context Column)as[SetupFuel[ColumnMemory ColumnBind]].
 pose proof(proj1(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ memory PureRoot Root))as RootMemory.
 subst root_memory;subst row_memory.
 pose proof(proj1(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ memory PureSetup Setup))as SetupMemory.
 subst setup_memory;subst column_memory.
 exists root_fuel,root_env,row_fuel,row_env,setup_fuel,setup_env,column_fuel,column_env;repeat split;assumption.
Qed.

Definition parallel_chain_next_facts iw initial root row setup column dot row_upper column_upper
 (checked:checked_parallel_parent_chain iw initial root row setup column dot row_upper column_upper):=
 readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _(parallel_dot_checked _ _ _ _ _ _ _ _ _ checked)).

Theorem initialized_owned_parallel_parent_agreement:forall settings source selector(plan:owned_candidate_plan settings source selector)
 source_context base initial_facts root row setup column dot row_upper column_upper
 (checked:checked_parallel_parent_chain(launch_index_width(settings_limits settings))initial_facts root row setup column dot row_upper column_upper)
 caller(Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
 capabilities values arguments initial physical candidate_initial observations
 source_memory candidate_memory source_root source_row source_setup source_column source_parent
 source_root_fuel source_setup_fuel source_dot_fuel source_root_remaining source_setup_remaining source_dot_remaining
 candidate_fuel candidate_remaining candidate_parent candidate_final,
 attach_arguments(decoded_function_parameters(owned_candidate_kernel _ _ _ plan))values=Returned arguments ->
 initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial ->
 In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan));seed_environment:=candidate_initial|}))
 (collective_threads initial) ->
 result_ids_disjointb(paired_nested_entry_ids root row setup column dot observations)
 (map attribution_identity(decoded_function_attributions(owned_candidate_kernel _ _ _ plan)))=true ->
 check_execution_context(launch_index_width(settings_limits settings))source_context=Returned tt ->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(execution_access_context source_context)
 base initial_facts(argument_environment arguments) ->
 (0<=gpu_identity_value physical GpuBlockId AxisY<row_upper)%Z ->
 (0<=gpu_identity_value physical GpuBlockId AxisX<column_upper)%Z ->
 eval_instruction_prefix source_root_fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context root
 (argument_environment arguments)source_memory=Returned(source_root_remaining,(source_root,source_memory)) ->
 bind_runtime_values source_root[row][ScalarBinding(make_bits(launch_index_width(settings_limits settings))Index(gpu_identity_value physical GpuBlockId AxisY))]=Returned source_row ->
 eval_instruction_prefix source_setup_fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context setup
 source_row source_memory=Returned(source_setup_remaining,(source_setup,source_memory)) ->
 bind_runtime_values source_setup[column][ScalarBinding(make_bits(launch_index_width(settings_limits settings))Index(gpu_identity_value physical GpuBlockId AxisX))]=Returned source_column ->
 eval_instruction_prefix source_dot_fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context dot
 source_column source_memory=Returned(source_dot_remaining,(source_parent,source_memory)) ->
 eval_instruction_prefix candidate_fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (canonical_parallel_parent_prefix root row setup column dot)candidate_initial candidate_memory=Returned(candidate_remaining,(candidate_parent,candidate_final)) ->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(execution_access_context source_context)
 base(parallel_chain_next_facts _ _ _ _ _ _ _ _ _ checked)source_parent /\
 environments_agree_on observations source_parent candidate_parent /\candidate_final=candidate_memory /\
 check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt.
Proof.
 intros settings source selector plan source_context base initial_facts root row setup column dot row_upper column_upper checked
 caller Finite Global capabilities values arguments initial physical candidate_initial observations
 source_memory candidate_memory source_root source_row source_setup source_column source_parent
 source_root_fuel source_setup_fuel source_dot_fuel source_root_remaining source_setup_remaining source_dot_remaining
 candidate_fuel candidate_remaining candidate_parent candidate_final Attached Initialized Member Attribution
 SourceContext InitialModel RowRange ColumnRange SourceRoot SourceRow SourceSetup SourceColumn SourceDot Candidate.
 destruct(initialized_owned_original_entry_bindings _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Attached Initialized Member Attribution)
 as[CandidateContext[Bound Starting]].
 destruct(actual_canonical_parallel_parent_prefix root row setup column dot candidate_fuel
 (launch_index_width(settings_limits settings))(settings_memory settings)
 (settings_limits settings)physical candidate_initial candidate_memory candidate_remaining candidate_parent candidate_final
 (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ checked))
 (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ checked))CandidateContext Candidate)
 as[root_fuel[root_env[row_fuel[row_env[setup_fuel[setup_env[column_fuel[column_env
 [CandidateRoot[CandidateRow[CandidateSetup[CandidateColumn[CandidateDot[RootFuel SetupFuel]]]]]]]]]]]]]].
 assert(Frame:candidate_final=candidate_memory).
 { exact(proj1(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ candidate_memory
 (paired_prefix_pure _ _ _(parallel_dot_checked _ _ _ _ _ _ _ _ _ checked))CandidateDot)). }
 subst candidate_final.
 pose proof(parallel_axis_value_range _ _ _ GpuBlockId AxisY CandidateContext)as RowHead.
 pose proof(parallel_axis_value_range _ _ _ GpuBlockId AxisX CandidateContext)as ColumnHead.
 destruct(compiled_paired_nested_prefixes
 (launch_index_width(settings_limits settings))(settings_memory settings)source_context(PhysicalContext(settings_limits settings)physical)
 base initial_facts root row setup column dot
 (parallel_root_checked _ _ _ _ _ _ _ _ _ checked)(parallel_row_facts _ _ _ _ _ _ _ _ _ checked)
 (parallel_setup_checked _ _ _ _ _ _ _ _ _ checked)(parallel_column_facts _ _ _ _ _ _ _ _ _ checked)
 (parallel_dot_checked _ _ _ _ _ _ _ _ _ checked)
 row_upper column_upper(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
 (argument_environment arguments)candidate_initial source_root root_env source_row row_env source_setup setup_env source_column column_env source_parent candidate_parent
 source_memory candidate_memory source_root_fuel candidate_fuel source_setup_fuel row_fuel source_dot_fuel column_fuel
 source_root_remaining root_fuel source_setup_remaining setup_fuel source_dot_remaining candidate_remaining observations
 (parallel_row_bind _ _ _ _ _ _ _ _ _ checked)(parallel_column_bind _ _ _ _ _ _ _ _ _ checked)
 RowRange RowHead ColumnRange ColumnHead SourceContext CandidateContext InitialModel Starting
 SourceRoot CandidateRoot SourceRow CandidateRow SourceSetup CandidateSetup SourceColumn CandidateColumn SourceDot CandidateDot)
 as[Model Agree].
 repeat split;assumption || reflexivity.
Qed.

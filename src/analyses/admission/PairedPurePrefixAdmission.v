(** Actual cloned setup prefixes preserve the compiled original read set.
    Source and candidate fuels, contexts, and output memories can differ. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext AddressBinding.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport admission.AdmissionCertificate.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.

Import ListNotations.

Lemma checked_pure_prefix_no_loads:forall instructions,
 readonly_prefix_checkb instructions=true ->forallb pure_prefix_instruction instructions=true ->readonly_prefix_views instructions=[].
Proof.
 intros instructions Checked Pure;destruct(readonly_prefix_checkb_sound _ Checked)as[Supported Rest].
 clear Checked Rest;induction instructions as[|instruction following IH];[reflexivity|].
 cbn[forallb]in Supported,Pure;apply Bool.andb_true_iff in Supported as[Primitive Supported].
 apply Bool.andb_true_iff in Pure as[Head Pure].
 change(readonly_prefix_load_views instruction++readonly_prefix_views following=[]);rewrite(IH Pure Supported).
 destruct instruction;cbn[readonly_prefix_primitiveb pure_prefix_instruction readonly_prefix_load_views]in *;
 reflexivity || discriminate.
Qed.

Theorem actual_readonly_cross_context_agreement:forall prefix source_fuel candidate_fuel iw cfg source_context candidate_context
 first second source target observations source_remaining source_local source_final candidate_remaining candidate_local candidate_final,
 readonly_prefix_checkb prefix=true ->
 check_execution_context iw source_context=Returned tt ->check_execution_context iw candidate_context=Returned tt ->
 readonly_prefix_global_views prefix first ->
 environments_agree_on(readonly_prefix_required_ids prefix observations)first second ->
 prefix_results_fresh prefix second ->memory_headers_equal source target ->
 prefix_load_memory_agreement iw cfg(execution_access_context candidate_context)prefix first source target ->
 eval_instruction_prefix source_fuel iw cfg source_context prefix first source=Returned(source_remaining,(source_local,source_final))->
 eval_instruction_prefix candidate_fuel iw cfg candidate_context prefix second target=Returned(candidate_remaining,(candidate_local,candidate_final))->
 source_final=source /\candidate_final=target /\environments_agree_on observations source_local candidate_local.
Proof.
 intros prefix source_fuel candidate_fuel iw cfg source_context candidate_context first second source target observations
 source_remaining source_local source_final candidate_remaining candidate_local candidate_final Checked SourceContext CandidateContext
 Global Agree Fresh Headers Reads Source Candidate.
 destruct(checked_readonly_prefix_cross_context_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked SourceContext CandidateContext
 Global Agree Fresh Headers Reads Source)as[SourceFrame[after[Replayed After]]].
 destruct(readonly_prefix_checkb_sound _ Checked)as[Supported Rest].
 destruct(readonly_prefix_success_distinct_fuel prefix source_fuel candidate_fuel iw cfg candidate_context second target
 source_remaining after target candidate_remaining candidate_local candidate_final Supported Replayed Candidate)as[Same Frame].
 subst candidate_local candidate_final;auto.
Qed.

Definition paired_prefix_entry_ids prefix observations:=readonly_prefix_required_ids prefix observations++readonly_prefix_results prefix.

Record checked_paired_pure_prefix iw facts prefix:={
 paired_prefix_admission:checked_readonly_prefix_facts iw facts prefix;
 paired_prefix_supported:readonly_prefix_checkb prefix=true;
 paired_prefix_pure:forallb pure_prefix_instruction prefix=true;
 paired_prefix_absent:readonly_prefix_results_absentb facts prefix=true
}.
Definition certify_paired_pure_prefix(rules:list admission_rule)iw facts prefix:option(checked_paired_pure_prefix iw facts prefix).
Proof.
 destruct(certify_readonly_prefix_facts rules iw facts prefix)as[admission|];[|exact None].
 destruct(readonly_prefix_checkb prefix)eqn:Supported;[|exact None].
 destruct(forallb pure_prefix_instruction prefix)eqn:Pure;[|exact None].
 destruct(readonly_prefix_results_absentb facts prefix)eqn:Absent;[|exact None].
 exact(Some{|paired_prefix_admission:=admission;paired_prefix_supported:=Supported;paired_prefix_pure:=Pure;paired_prefix_absent:=Absent|}).
Defined.

Theorem compiled_paired_pure_prefix:forall iw facts prefix(checked:checked_paired_pure_prefix iw facts prefix)
 cfg source_context candidate_context base source_fuel candidate_fuel first second source target observations
 source_remaining source_local source_final candidate_remaining candidate_local candidate_final,
 check_execution_context iw source_context=Returned tt ->check_execution_context iw candidate_context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context source_context)base facts first ->
 environments_agree_on(paired_prefix_entry_ids prefix observations)first second ->
 eval_instruction_prefix source_fuel iw cfg source_context prefix first source=Returned(source_remaining,(source_local,source_final))->
 eval_instruction_prefix candidate_fuel iw cfg candidate_context prefix second target=Returned(candidate_remaining,(candidate_local,candidate_final))->
 admission_environment_models iw cfg(execution_access_context source_context)base
   (readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ checked))source_local /\
 environments_agree_on observations source_local candidate_local /\source_final=source /\candidate_final=target.
Proof.
 intros iw facts prefix checked cfg source_context candidate_context base source_fuel candidate_fuel first second source target observations
 source_remaining source_local source_final candidate_remaining candidate_local candidate_final ContextSource ContextCandidate Model Agree Source Candidate.
 assert(Fresh:prefix_results_fresh prefix second).
 { intros id Member;rewrite <-(Agree id ltac:(unfold paired_prefix_entry_ids;apply in_or_app;right;exact Member)).
   exact(admitted_readonly_prefix_results_fresh _ _ _ _ _ _ _ Model(paired_prefix_absent _ _ _ checked)id Member). }
 assert(NoLoads:readonly_prefix_views prefix=[]).
 { exact(checked_pure_prefix_no_loads _ (paired_prefix_supported _ _ _ checked)(paired_prefix_pure _ _ _ checked)). }
 assert(Global:readonly_prefix_global_views prefix first).
 { intros id binding view Member;rewrite NoLoads in Member;contradiction. }
 assert(Reads:prefix_load_memory_agreement iw cfg(execution_access_context candidate_context)prefix first source target).
 { intros id binding args value event Member;rewrite NoLoads in Member;contradiction. }
 (* Pure instructions do not consult allocation headers. Replay through the
    source memory first, then compare the actual pure target execution. *)
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _ source
 (paired_prefix_pure _ _ _ checked)Candidate)as[TargetFrame CandidateOnSource].
 assert(Headers:memory_headers_equal source source)by(intros id;destruct(source id);reflexivity).
 assert(SourceReads:prefix_load_memory_agreement iw cfg(execution_access_context candidate_context)prefix first source source).
 { intros id binding args value event Member;rewrite NoLoads in Member;contradiction. }
 destruct(actual_readonly_cross_context_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (paired_prefix_supported _ _ _ checked)ContextSource ContextCandidate Global
 ltac:(intros id Member;apply Agree;unfold paired_prefix_entry_ids;apply in_or_app;left;exact Member)
 Fresh Headers SourceReads Source CandidateOnSource)as[SourceFrame[OtherFrame After]].
 split.
 - exact(admitted_pure_prefix_after_success _ _ _(paired_prefix_admission _ _ _ checked)_ _ _ _ _ _ _ _ _
 (paired_prefix_pure _ _ _ checked)ContextSource Model Source).
 - auto.
Qed.

Theorem paired_single_index_readset:forall observations first second induction value source_local candidate_local,
 environments_agree_on(remove_read_id induction observations)first second ->
 bind_runtime_values first[induction][value]=Returned source_local ->
 bind_runtime_values second[induction][value]=Returned candidate_local ->
 environments_agree_on observations source_local candidate_local.
Proof.
 intros observations first second induction value source_local candidate_local Agree Source Candidate.
 cbn[bind_runtime_values]in Source,Candidate.
 destruct(bind_fresh first induction value)as[after|reason| |reason|reason]eqn:First;cbn[bind_execution]in Source;try discriminate.
 destruct(bind_fresh second induction value)as[mapped|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Candidate;try discriminate.
 inversion Source;inversion Candidate;subst source_local candidate_local.
 intros id Member;destruct(Nat.eq_dec id induction)as[->|Different].
 - rewrite(bind_fresh_lookup _ _ _ _ First),(bind_fresh_lookup _ _ _ _ Second);reflexivity.
 - rewrite(bind_fresh_outside_ids _ _ _ _ id First Different),(bind_fresh_outside_ids _ _ _ _ id Second Different).
   apply Agree,remove_read_id_spec;auto.
Qed.

Definition paired_dot_entry_ids dot_prefix observations:=paired_prefix_entry_ids dot_prefix observations.
Definition paired_setup_observations column dot_prefix observations:=remove_read_id column(paired_dot_entry_ids dot_prefix observations).
Definition paired_setup_entry_ids setup column dot_prefix observations:=paired_prefix_entry_ids setup(paired_setup_observations column dot_prefix observations).
Definition paired_root_observations row setup column dot_prefix observations:=remove_read_id row(paired_setup_entry_ids setup column dot_prefix observations).
Definition paired_nested_entry_ids root row setup column dot_prefix observations:=paired_prefix_entry_ids root(paired_root_observations row setup column dot_prefix observations).

Theorem compiled_paired_nested_prefixes:forall iw cfg source_context candidate_context base initial_facts root row setup column dot_prefix
 (root_checked:checked_paired_pure_prefix iw initial_facts root)row_facts
 (setup_checked:checked_paired_pure_prefix iw row_facts setup)column_facts
 (dot_checked:checked_paired_pure_prefix iw column_facts dot_prefix)
 row_upper column_upper row_index column_index source_initial candidate_initial source_root candidate_root source_row candidate_row
 source_setup candidate_setup source_column candidate_column source_parent candidate_parent
 source_memory candidate_memory root_source_fuel root_candidate_fuel setup_source_fuel setup_candidate_fuel dot_source_fuel dot_candidate_fuel
 root_source_remaining root_candidate_remaining setup_source_remaining setup_candidate_remaining dot_source_remaining dot_candidate_remaining observations,
 admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ root_checked))row(AdmissionIndex 0 row_upper)=Some row_facts ->
 admission_bind(readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ setup_checked))column(AdmissionIndex 0 column_upper)=Some column_facts ->
 (0<=row_index<row_upper)%Z ->(0<=row_index<scalar_half iw Index)%Z ->
 (0<=column_index<column_upper)%Z ->(0<=column_index<scalar_half iw Index)%Z ->
 check_execution_context iw source_context=Returned tt ->check_execution_context iw candidate_context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context source_context)base initial_facts source_initial ->
 environments_agree_on(paired_nested_entry_ids root row setup column dot_prefix observations)source_initial candidate_initial ->
 eval_instruction_prefix root_source_fuel iw cfg source_context root source_initial source_memory=Returned(root_source_remaining,(source_root,source_memory))->
 eval_instruction_prefix root_candidate_fuel iw cfg candidate_context root candidate_initial candidate_memory=Returned(root_candidate_remaining,(candidate_root,candidate_memory))->
 bind_runtime_values source_root[row][ScalarBinding(make_bits iw Index row_index)]=Returned source_row ->
 bind_runtime_values candidate_root[row][ScalarBinding(make_bits iw Index row_index)]=Returned candidate_row ->
 eval_instruction_prefix setup_source_fuel iw cfg source_context setup source_row source_memory=Returned(setup_source_remaining,(source_setup,source_memory))->
 eval_instruction_prefix setup_candidate_fuel iw cfg candidate_context setup candidate_row candidate_memory=Returned(setup_candidate_remaining,(candidate_setup,candidate_memory))->
 bind_runtime_values source_setup[column][ScalarBinding(make_bits iw Index column_index)]=Returned source_column ->
 bind_runtime_values candidate_setup[column][ScalarBinding(make_bits iw Index column_index)]=Returned candidate_column ->
 eval_instruction_prefix dot_source_fuel iw cfg source_context dot_prefix source_column source_memory=Returned(dot_source_remaining,(source_parent,source_memory))->
 eval_instruction_prefix dot_candidate_fuel iw cfg candidate_context dot_prefix candidate_column candidate_memory=Returned(dot_candidate_remaining,(candidate_parent,candidate_memory))->
 admission_environment_models iw cfg(execution_access_context source_context)base
 (readonly_prefix_next_facts _ _ _(paired_prefix_admission _ _ _ dot_checked))source_parent /\
 environments_agree_on observations source_parent candidate_parent.
Proof.
 intros iw cfg source_context candidate_context base initial_facts root row setup column dot_prefix root_checked row_facts setup_checked column_facts
 dot_checked row_upper column_upper row_index column_index source_initial candidate_initial source_root candidate_root source_row candidate_row
 source_setup candidate_setup source_column candidate_column source_parent candidate_parent source_memory candidate_memory
 root_source_fuel root_candidate_fuel setup_source_fuel setup_candidate_fuel dot_source_fuel dot_candidate_fuel
 root_source_remaining root_candidate_remaining setup_source_remaining setup_candidate_remaining dot_source_remaining dot_candidate_remaining observations
 RowFact ColumnFact RowRange RowHead ColumnRange ColumnHead SourceContext CandidateContext Initial Agree SourceRoot CandidateRoot
 SourceRow CandidateRow SourceSetup CandidateSetup SourceColumn CandidateColumn SourceDot CandidateDot.
 destruct(compiled_paired_pure_prefix _ _ _ root_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 SourceContext CandidateContext Initial Agree SourceRoot CandidateRoot)as[RootModel[RootAgree RestRoot]].
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ _ _ RowFact RootModel RowRange RowHead SourceRow)as RowModel.
 pose proof(paired_single_index_readset _ _ _ _ _ _ _ RootAgree SourceRow CandidateRow)as RowAgree.
 destruct(compiled_paired_pure_prefix _ _ _ setup_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 SourceContext CandidateContext RowModel RowAgree SourceSetup CandidateSetup)as[SetupModel[SetupAgree RestSetup]].
 pose proof(admitted_reached_index_bind _ _ _ _ _ _ _ _ _ _ _ ColumnFact SetupModel ColumnRange ColumnHead SourceColumn)as ColumnModel.
 pose proof(paired_single_index_readset _ _ _ _ _ _ _ SetupAgree SourceColumn CandidateColumn)as ColumnAgree.
 destruct(compiled_paired_pure_prefix _ _ _ dot_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 SourceContext CandidateContext ColumnModel ColumnAgree SourceDot CandidateDot)as[DotModel[DotAgree RestDot]].
 auto.
Qed.

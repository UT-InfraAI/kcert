(** Actual matched coordinates and actual attributed setup derive original
    operand-entry agreement. The only freshness premise is a finite ID check. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext NormalizedInvocation KernelArguments StaticAttributions.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.AdmissionCertificate readonly.ReadonlyPrefixAdmissionFacts prefix.PurePrefix prefix.PurePrefixHistory prefix.PrefixExecution mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus halfdot.HalfDotSourceContextTrace readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames admission.PairedPurePrefixAdmission.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement execution.ParallelCoordinateExecution.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import correspondence.OwnedOriginalEntryAgreement.
From Kcert.Framework Require Import SourceInputContract SourceFamily.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission.
From Kcert.Domains.halfdot Require Import ActualOriginalParentCount.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_original_frame_and_attributed_setup_derive_entry_agreement:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))row_upper column_upper
 (chain:checked_parallel_parent_chain(source_contract_index target)(admitted_nested_initial_facts _ _ _ _ checked)
 (rectangular_prefix(admitted_nested_description site))(rectangular_row_induction(admitted_nested_description site))
 (rectangular_setup(rectangular_row(admitted_nested_description site)))(rectangular_column_induction(rectangular_row(admitted_nested_description site)))
 (nested_dot_prefix _ _ _ _ site)row_upper column_upper)
 limits physical declarations instances origin extra env(candidate_memory:byte_memory),
 serial_source_contract _ _ _ _ checked input->In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column=gpu_identity_value physical GpuBlockId AxisX->
 0<=gpu_identity_value physical GpuBlockId AxisY<row_upper->0<=gpu_identity_value physical GpuBlockId AxisX<column_upper->
 check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(ordinary_source_arguments focus))declarations instances(physical_access_context physical)=Returned origin->
 result_ids_disjointb(paired_nested_entry_ids(rectangular_prefix(admitted_nested_description site))
 (rectangular_row_induction(admitted_nested_description site))(rectangular_setup(rectangular_row(admitted_nested_description site)))
 (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(nested_dot_prefix _ _ _ _ site)
 (original_operand_entry_ids(nested_dot_form _ _ _ _ site)++[nested_dot_upper _ _ _ _ site]))(map attribution_identity declarations)=true->
 result_ids_disjointb(original_operand_entry_ids(nested_dot_form _ _ _ _ site)++[nested_dot_upper _ _ _ _ site])
 (runtime_prefix_result_ids extra)=true->
 forallb pure_prefix_instruction(canonical_parallel_parent_prefix(rectangular_prefix(admitted_nested_description site))
 (rectangular_row_induction(admitted_nested_description site))(rectangular_setup(rectangular_row(admitted_nested_description site)))
 (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(nested_dot_prefix _ _ _ _ site)++extra)=true->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)
 (canonical_parallel_parent_prefix(rectangular_prefix(admitted_nested_description site))
 (rectangular_row_induction(admitted_nested_description site))(rectangular_setup(rectangular_row(admitted_nested_description site)))
 (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(nested_dot_prefix _ _ _ _ site)++extra)origin=Returned env->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _ chain)(focused_dot_parent frame)/\
 environments_agree_on(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(focused_dot_parent frame)env/\
 env(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(Z.of_nat(Z.to_nat(ordinary_source_count focus))))).
Proof.
 intros target source selector schema bound checked site controls input focus row column local frame row_upper column_upper chain
 limits physical declarations instances origin extra env candidate_memory
 Caller Row Column Bound RowCoordinate ColumnCoordinate RowRange ColumnRange Context Origin Attribution ExtraFresh Pure History.
 set(root:=rectangular_prefix(admitted_nested_description site)).
 set(row_id:=rectangular_row_induction(admitted_nested_description site)).
 set(setup:=rectangular_setup(rectangular_row(admitted_nested_description site))).
 set(column_id:=rectangular_column_induction(rectangular_row(admitted_nested_description site))).
 set(dot:=nested_dot_prefix _ _ _ _ site).
 set(observations:=original_operand_entry_ids(nested_dot_form _ _ _ _ site)++[nested_dot_upper _ _ _ _ site]).
 set(parent:=canonical_parallel_parent_prefix root row_id setup column_id dot).
 fold root row_id setup column_id dot observations in Attribution,ExtraFresh.
 fold parent in Pure,History.
 rewrite forallb_app in Pure;apply andb_true_iff in Pure as[ParentPure ExtraPure].
 rewrite pure_prefix_append in History.
 change(bind_execution(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)parent origin)
 (fun after=>eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)extra after)=Returned env)in History.
 destruct(eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)parent origin)
 as[candidate_parent|reason| |reason|reason]eqn:ParentHistory;cbn[bind_execution]in History;try discriminate.
 assert(ParentRun:eval_instruction_prefix(length parent+0)(source_contract_index target)(source_contract_memory target)
 (PhysicalContext limits physical)parent origin candidate_memory=Returned(0%nat,(candidate_parent,candidate_memory))).
 { eapply pure_prefix_history_actual_prefix;[exact ParentPure|exact Context|exact ParentHistory]. }
 assert(ExtraRun:eval_instruction_prefix(length extra+0)(source_contract_index target)(source_contract_memory target)
 (PhysicalContext limits physical)extra candidate_parent candidate_memory=Returned(0%nat,(env,candidate_memory))).
 { eapply pure_prefix_history_actual_prefix;[exact ExtraPure|exact Context|exact History]. }
 assert(SourceContext:check_execution_context(source_contract_index target)(admitted_nested_source_context target)=Returned tt).
 { exact(actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(ordinary_source_complete focus)). }
 pose proof(admitted_focus_initial_model _ _ _ _ _ _ _ _ _ focus Caller)as Initial.
 assert(Starting:environments_agree_on(paired_nested_entry_ids root row_id setup column_id dot observations)
 (argument_environment(ordinary_source_arguments focus))origin).
 { intros id Member;symmetry;eapply bind_attributions_frame;[exact Origin|].
   exact(result_ids_disjointb_sound _ _ Attribution id Member). }
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 pose proof Valid as ValidForCount;destruct Valid as[RowBound[SourceSetup Rest]].
 fold row_id in RowBound;rewrite RowCoordinate in RowBound.
 fold column_id in Bound;rewrite ColumnCoordinate in Bound.
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _(source_entry_before column)
 (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))(ordinary_source_prefix focus))as[_ SourceRoot].
 destruct(actual_pure_prefix_memory_replay _ _ _ _ _ _ _ _ _ _(source_entry_before column)
 (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))SourceSetup)as[_ SourceSetupReplay].
 fold root in SourceRoot;fold setup in SourceSetupReplay.
 destruct(actual_canonical_parallel_parent_prefix root row_id setup column_id dot(length parent+0)
 (source_contract_index target)(source_contract_memory target)limits physical origin candidate_memory 0 candidate_parent candidate_memory
 (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _ chain))
 (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _ chain))Context ParentRun)
 as(root_fuel&root_env&row_fuel&row_env&setup_fuel&setup_env&column_fuel&column_env&
 CandidateRoot&CandidateRow&CandidateSetup&CandidateColumn&CandidateDot&RestCandidate).
 destruct(compiled_paired_nested_prefixes(source_contract_index target)(source_contract_memory target)
 (admitted_nested_source_context target)(PhysicalContext limits physical)(listed_memory(input_caller input))
 (admitted_nested_initial_facts _ _ _ _ checked)root row_id setup column_id dot
 (parallel_root_checked _ _ _ _ _ _ _ _ _ chain)(parallel_row_facts _ _ _ _ _ _ _ _ _ chain)
 (parallel_setup_checked _ _ _ _ _ _ _ _ _ chain)(parallel_column_facts _ _ _ _ _ _ _ _ _ chain)
 (parallel_dot_checked _ _ _ _ _ _ _ _ _ chain)row_upper column_upper
 (gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
 (argument_environment(ordinary_source_arguments focus))origin(ordinary_source_root focus)root_env
 (focused_source_row_environment row)row_env(focused_source_setup_environment row)setup_env local column_env
 (focused_dot_parent frame)candidate_parent(source_entry_before column)candidate_memory
 (admitted_nested_source_fuel _ _ _ _ checked)(length parent+0)(ordinary_source_row_fuel focus)row_fuel
 (focused_source_column_fuel row)column_fuel(S(ordinary_source_row_fuel focus))root_fuel
 (S(focused_source_column_fuel row))setup_fuel(S(focused_dot_fuel frame))0 observations
 (parallel_row_bind _ _ _ _ _ _ _ _ _ chain)(parallel_column_bind _ _ _ _ _ _ _ _ _ chain)
 RowRange(parallel_axis_value_range _ _ _ GpuBlockId AxisY Context)
 ColumnRange(parallel_axis_value_range _ _ _ GpuBlockId AxisX Context)
 SourceContext Context Initial Starting SourceRoot CandidateRoot RowBound CandidateRow SourceSetupReplay CandidateSetup
 Bound CandidateColumn(focused_dot_prefix_reached frame)CandidateDot)as[Model Agree].
 assert(After:environments_agree_on observations(focused_dot_parent frame)env).
 { intros id Member;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ ExtraRun id
   (result_ids_disjointb_sound _ _ ExtraFresh id Member));exact(Agree id Member). }
 split;[exact Model|]. split.
 - intros id Member;apply After;unfold observations;apply in_or_app;left;exact Member.
 - pose proof(actual_same_reached_source_parent_has_original_count _ _ _ _ _ _ _ _ _ focus row column local frame Row Column
   ltac:(rewrite <-ColumnCoordinate in Bound;exact Bound))as OriginalCount.
   pose proof(After(nested_dot_upper _ _ _ _ site)ltac:(unfold observations;apply in_or_app;right;left;reflexivity))as Count.
   rewrite OriginalCount in Count;rewrite Z2Nat.id by(pose proof(ordinary_source_count_eligible focus);lia).
   symmetry;exact Count.
Qed.

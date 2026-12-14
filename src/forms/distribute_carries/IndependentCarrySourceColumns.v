(** Connect each actually reached serial output to its full carry run, its
    static tail prefix, and its original reduction. Controls and the initial
    value are recovered from executed source literals, not from a caller's
    numerical answer or a claimed loop equivalence. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext KernelArguments NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission NestedHalfDotSiteCertification.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution StructuredBindingFrame.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceParents CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma independent_repeat_zero_typed:forall iw count,
 runtime_arguments_check iw(repeat(FloatingType Binary32)count)(repeat source_half_dot_zero count)=true.
Proof. intros iw count;induction count as[|count IH];[reflexivity|cbn[repeat runtime_arguments_check];rewrite IH;destruct iw;reflexivity]. Qed.
Section ActualSourceColumns.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let description:=serial_output_fold_data _ _ rectangular.
Let row:=rectangular_row description.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let full:=carry_site_full_tiles _ _ _ _ _ site.
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Definition independent_source_seedb:=root_half_dot_zerob(rectangular_prefix description)(carry_column_seed column).

Theorem actual_independent_source_column_run:forall input
 (focus:independent_source_focus target session bound rows columns site input)row_focus column_entry,
 independent_source_seedb=true->
 In row_focus(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row_focus)->
 exists local prefix_fuel parent loop_fuel after_loop full_values reduction_fuel reduction_environment,
 bind_runtime_values(focused_source_setup_environment row_focus)[rectangular_column_induction row]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local/\
 eval_instruction_prefix(focused_source_column_fuel row_focus)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(carry_column_prefix column)local(source_entry_before column_entry)=Returned(prefix_fuel,(parent,source_entry_before column_entry))/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site))parent/\
 run_runtime_for loop_fuel(source_contract_index target)(repeat(FloatingType Binary32)lanes)
   (ordinary_terminal_loop_body loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
     parent(carry_column_induction column)(carry_column_arguments column)(repeat(FloatingType Binary32)lanes)(carry_column_loop_body column))
   0 full 1(repeat source_half_dot_zero lanes)(source_entry_before column_entry)=Returned(full_values,source_entry_before column_entry)/\
 runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)lanes)full_values=true/\
 bind_runtime_values parent(carry_column_results column)full_values=Returned after_loop/\
 eval_instruction_prefix loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_tail column)after_loop(source_entry_before column_entry)=Returned(reduction_fuel,(reduction_environment,source_entry_before column_entry))/\
 (0<reduction_fuel)%nat/\
 eval_region_in_context reduction_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit[]
   (carry_column_reduction column)reduction_environment(source_entry_before column_entry)=Returned([],source_entry_after column_entry)/\
 eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(carry_serial_context target)loop_fuel
   (eval_region_in_context loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target))
   (carry_column_instruction column)parent(source_entry_before column_entry)=Returned(after_loop,source_entry_before column_entry).
Proof.
 intros input focus row_focus column_entry Seed Row Column.
 destruct(independent_source_reached_column _ _ _ _ _ _ _ focus row_focus column_entry Row Column)as[local[Bound Body]].
 pose proof(actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(independent_source_complete _ _ _ _ _ _ _ focus))as Context.
 pose proof(paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))as Pure.
 assert(Literal:forall id value,
   original_index_originb(source_contract_index target)(carry_current_initial_facts target session)(rectangular_prefix description)id(OriginalLiteralIndex value)=true->
   local id=Some(ScalarBinding(Bits Index value))/\0<=value<scalar_half(source_contract_index target)Index).
 { intros id value Checked.
   destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _(independent_source_initial_models _ _ _ _ _ _ _ focus)
     Pure Checked(independent_source_prefix _ _ _ _ _ _ _ focus))as[actual[Known[Headroom Range]]].
   cbn[original_index_lower original_index_upper]in Range;assert(actual=value)by lia;subst actual.
   split;[eapply independent_source_root_binding_at_column;[exact Row|exact Column|exact Bound|exact Known]|exact Headroom]. }
 destruct(Literal _ _(carry_site_zero _ _ _ _ _ site))as[Lower LowerRange].
 destruct(Literal _ _(carry_site_step _ _ _ _ _ site))as[Stride StrideRange].
 destruct(Literal _ _(carry_site_full _ _ _ _ _ site))as[Upper FullRange].
 assert(Zero:local(carry_column_seed column)=Some source_half_dot_zero).
 { eapply independent_source_root_binding_at_column;[exact Row|exact Column|exact Bound|].
   eapply source_half_dot_zero_prefix_provenance;[apply root_half_dot_zero_sound;exact Seed|exact(independent_source_prefix _ _ _ _ _ _ _ focus)]. }
 destruct(actual_carry_column_execution _ _ _ _(decoded_carry_column_checked _ _ _ decoded)
   (focused_source_column_fuel row_focus)(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   local(source_entry_before column_entry)[](source_entry_after column_entry)full source_half_dot_zero
   Context Lower Upper Stride Zero FullRange Body)
   as[prefix_fuel[parent[loop_fuel[after_loop[full_values[reduction_fuel[reduction_environment[Prefix[Full[Bind[Tail[Reduction Loop]]]]]]]]]]]].
 assert(Models:admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site))parent).
 { eapply independent_source_reached_parent_model;[exact Row|exact Column|exact Bound|exact Prefix]. }
 assert(Initial:runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)lanes)(repeat source_half_dot_zero lanes)=true)
   by apply independent_repeat_zero_typed.
 pose proof(run_typed_for_result_typed runtime_binding _ _ _ _ _ _ _ _ _ _ _ Initial Full)as Types.
 assert(Positive:(0<reduction_fuel)%nat).
 { destruct reduction_fuel;[|lia];cbn[eval_region_in_context]in Reduction;rewrite Context in Reduction;discriminate. }
 exists local,prefix_fuel,parent,loop_fuel,after_loop,full_values,reduction_fuel,reduction_environment;
 repeat split;assumption.
Qed.
End ActualSourceColumns.

End OutputProfile.

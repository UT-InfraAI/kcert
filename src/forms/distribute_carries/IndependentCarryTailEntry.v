(** Assemble the active static-tail entry from the proved full-lane parent,
    actual full-result binding, and admitted full instruction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyFixedViews.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry CarryEntryBindings.
From Kcert.Analyses.correspondence Require Import ObservedParentFrames.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualSuccessfulFacts.
From Kcert.Forms.distribute_carries Require Import CarryProjectionSlices.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Forms.distribute_carries Require Import PrefixedCarryComponent.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceCaptures IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryComponents IndependentCarryEntryFamilies IndependentCarryParentNames IndependentCarryFullPrefix IndependentCarryTailStep IndependentCarryStep.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceMemory.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualTailEntry.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let views:=independent_candidate_input_views target session.
Let root:=independent_candidate_root target session bound rows columns site.
Let facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Let worker_facts:=independent_front_facts _ _ _ _ _ _ _ front.
Let tail_facts:=independent_candidate_tail_facts _ _ _ _ _ _ _ candidate.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let tail_body:=fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column).
Let full:=carry_site_full_tiles _ _ _ _ _ site.
Let lanes:=carry_site_lanes _ _ _ _ _ site.

Theorem actual_independent_static_tail_entry:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry local source_fuel source_remaining parent source_final
 worker_context worker_base worker_parent worker_memory lane full_argument full_proposal
 (full_entry:checked_carry_entry(independent_component_support full_proposal)(independent_component_rename full_proposal)
   facts worker_facts(carry_column_induction column::carry_column_arguments column)
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix full_proposal)(carry_step_worker_address(independent_component_program full_proposal))
   (independent_step_computed(carry_column_induction column)full_argument roles full_proposal))
 (full_parents:independent_lane_parent_facts views lane(carry_column_induction column)full_argument roles full_proposal
   facts worker_facts(carry_column_arguments column)full_entry lanes(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)worker_context(listed_memory(input_caller input))worker_base(source_entry_before column_entry)worker_memory parent worker_parent(Z.of_nat lanes))
 loop_fuel after_full full_values argument proposed
 (checked:checked_independent_parent_entry bound views root tail_body lane(carry_column_upper column)argument(protocol_local_body syntax)roles
   tail_facts worker_facts[](independent_parent_observations target session bound rows columns site)proposed),
 (lane<tail_count)%nat->nth_error(firstn tail_count(carry_column_results column))lane=Some argument->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(source_remaining,(parent,source_final))->
 environments_agree_on(independent_parent_observations target session bound rows columns site)parent worker_parent->
 runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)lanes)full_values=true->
 bind_runtime_values parent(carry_column_results column)full_values=Returned after_full->
 eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(carry_serial_context target)loop_fuel
   (eval_region_in_context loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target))
   (carry_column_instruction column)parent(source_entry_before column_entry)=Returned(after_full,source_entry_before column_entry)->
 fixed_views_memory_agree views after_full(source_entry_before column_entry)worker_memory->
 independent_static_tail_parent_facts views lane(carry_column_upper column)argument roles proposed tail_facts worker_facts
   (carry_column_results column)(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _
     (independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked))
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)worker_context
   (listed_memory(input_caller input))worker_base(source_entry_before column_entry)worker_memory after_full worker_parent full_values full tail_count lanes.
Proof.
 intros input focus row column_entry local source_fuel source_remaining parent source_final worker_context worker_base worker_parent worker_memory
 lane full_argument full_proposal full_entry full_parents loop_fuel after_full full_values argument proposed checked Active Argument
 Row Column Bound Prefix ParentAgreement FullTypes Bind Loop Allocations.
 pose proof(carry_site_lanes_range _ _ _ _ _ site)as Lanes.
 pose proof(actual_independent_source_before_initialized target session bound rows columns site source candidate names input focus row column_entry Row Column)as Initialized.
 pose(Component:=independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked).
 destruct full_parents as[Lane FullArgument Lane32 SourceContext WorkerContext Global Width SourceModels WorkerModels
   FullShared FullViewFrame FullAllocations FullSourceWidth FullSourceOffset FullSourceGroup FullSourceShift WorkerWidth WorkerElements WorkerGroup WorkerShift].
 assert(Scope:launch_context_scope serial_launch_shape(carry_serial_context target)).
 { unfold launch_context_scope,carry_serial_context;do 2 eexists;split;reflexivity. }
 destruct(contextual_instruction_facts_after_success _ _ _ _(independent_names_full_instruction _ _ _ _ _ _ _ _ names)
   _ _ _ _ _ _ _ _ Scope SourceContext SourceModels Initialized Loop)as[AfterFull Extended].
 rewrite(independent_names_full_facts _ _ _ _ _ _ _ _ names)in AfterFull.
 destruct(actual_independent_source_parent_captures target session bound rows columns site input focus row column_entry local
   source_fuel parent source_final source_remaining lane proposed roles ltac:(exact(proj2 Lanes))ltac:(exact Lane)(independent_entry_literals _ _ _ _ _ _ _ _ _ _ _ _ _ Component)
   Row Column Bound Prefix)as[SourceWidth[SourceOffset[SourceGroup SourceShift]]].
 destruct(actual_independent_source_parent_literal target session bound rows columns site input focus row column_entry local
   source_fuel parent source_final source_remaining(carry_column_upper column)full(carry_site_full _ _ _ _ _ site)
   Row Column Bound Prefix)as[SourceIndex FullRange].
 assert(ParentExtension:existing_bindings_preserved parent after_full)by(eapply bind_runtime_values_preserves_existing;exact Bind).
 assert(AfterAgreement:environments_agree_on(independent_parent_observations target session bound rows columns site)after_full worker_parent).
 { eapply actual_admitted_parent_extensions_agree;[exact SourceModels|exact ParentAgreement|exact ParentExtension|intros id value Known;exact Known]. }
 assert(Shared:environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _ Component))after_full worker_parent).
 { eapply environments_agree_on_mono;[exact(checked_independent_parent_entry_shared_subset _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|exact AfterAgreement]. }
 constructor;try assumption.
 - exact(decoded_carry_tail_short _ _ _ decoded).
 - rewrite carry_nth_error_firstn_below in Argument by exact Active;exact Argument.
 - eapply successful_runtime_results_readback;exact Bind.
 - apply ParentExtension;exact SourceIndex.
 - lia.
 - exact(proj2(carry_site_groups_representable _ _ _ _ _ site)).
 - exact(independent_entry_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Component).
 - apply ParentExtension;exact SourceWidth.
 - apply ParentExtension;exact SourceOffset.
 - apply ParentExtension;exact SourceGroup.
 - apply ParentExtension;exact SourceShift.
Qed.
End ActualTailEntry.

End OutputProfile.

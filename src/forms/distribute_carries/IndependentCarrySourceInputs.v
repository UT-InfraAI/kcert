(** The checked caller separation clauses and actual source output stores
    keep every input allocation identical through both enclosing loops. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation Memref MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.memory Require Import DirectParameterReadFraming.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.execution Require Import RuntimeStoreAllocationFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport ReadonlyFixedViews.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement OriginalPrefixCallerProjection.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryOutputParameter IndependentCarrySourceStores IndependentCarrySourceMemory.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase OwnedBooleanEventSourceFactory.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceInputs.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let parameters:=decoded_function_parameters(carry_current_kernel target session).
Let instructions:=independent_candidate_inputs target session.
Definition independent_source_input_allocations input:=original_input_allocation_ids parameters(input_values input)instructions.

Theorem independent_source_inputs_separated:
 direct_parameter_reads_separatedb parameters(session_schema _ session)(readonly_output_position coordinates)instructions=true.
Proof.
 pose proof(event_source_separated _ _ _ _ _ _ _ _ _ _ _ _(readonly_phase_events _ _ _ _ phase))as Separate.
 rewrite(readonly_phase_signature _ _ _ _ phase)in Separate.
 change(direct_parameter_reads_separatedb parameters(session_schema _ session)(readonly_output_position coordinates)
   (readonly_output_input_scope coordinates)=true)in Separate.
 pose proof(independent_candidate_input_scope target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as Origin.
 change(readonly_output_input_scope coordinates=instructions)in Origin;rewrite Origin in Separate;exact Separate.
Qed.

Theorem actual_independent_source_column_inputs:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 forall id,In id(independent_source_input_allocations input)->source_entry_after column_entry id=source_entry_before column_entry id.
Proof.
 intros input focus row column_entry Caller Row Column id Member.
 destruct(actual_independent_source_column_store target session bound rows columns site source candidate names input focus row column_entry Caller Row Column)
   as[view[arguments[raw[offset[Output[Valid[Resolve Store]]]]]]].
 destruct Caller as[values[entries[Same[Contract Globals]]]];subst input.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)(session_schema _ session)values entries)in Contract.
 eapply separated_original_inputs_kept_by_store with(binding:=FloatingMemrefBinding owned_output_format view);
   [exact Contract|exact Output|exact independent_source_inputs_separated|reflexivity|exact Store|exact Member].
Qed.

Theorem actual_independent_source_row_inputs:forall input
 (focus:independent_source_focus target session bound rows columns site input)row,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->
 forall id,In id(independent_source_input_allocations input)->
 source_entry_after(focused_source_row_entry row)id=source_entry_before(focused_source_row_entry row)id.
Proof.
 intros input focus row Caller Row id Member.
 destruct(actual_independent_source_row_chain target session bound rows columns site input focus row Row)as[Setup Trace].
 rewrite <-Setup;eapply actual_empty_source_loop_allocation;[exact Trace|].
 apply Forall_forall;intros column_entry Column;eapply actual_independent_source_column_inputs;[exact Caller|exact Row|exact Column|exact Member].
Qed.

Theorem actual_independent_source_before_inputs:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 forall id,In id(independent_source_input_allocations input)->source_entry_before column_entry id=listed_memory(input_caller input)id.
Proof.
 intros input focus row column_entry Caller Row Column id Member.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same Valid]]].
 assert(RootMemory:source_boundary_memory(independent_source_boundary _ _ _ _ _ _ _ focus)=listed_memory(input_caller input)).
 { exact(proj2(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _
   (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))
   (independent_source_prefix _ _ _ _ _ _ _ focus))). }
 assert(BeforeRow:source_entry_before(focused_source_row_entry row)id=listed_memory(input_caller input)id).
 { rewrite Same,<-RootMemory;eapply actual_empty_source_loop_before_allocation.
   - exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(independent_source_collection _ _ _ _ _ _ _ focus)))).
   - apply Forall_forall;intros reached Reached.
     destruct(forall2_source_entry_member _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Reached)
       as[witness[Witness[Equal Relation]]].
     rewrite <-Equal;eapply actual_independent_source_row_inputs;[exact Caller|exact Witness|exact Member].
   - exact Entry. }
 destruct(actual_independent_source_row_chain target session bound rows columns site input focus row Row)as[Setup Trace].
 rewrite <-BeforeRow,<-Setup;eapply actual_empty_source_loop_before_allocation;[exact Trace| |exact Column].
 apply Forall_forall;intros reached Reached;eapply actual_independent_source_column_inputs;[exact Caller|exact Row|exact Reached|exact Member].
Qed.

Theorem actual_independent_source_input_views:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry environment,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 parameter_environment parameters(input_values input)environment->
 fixed_views_memory_agree(independent_candidate_input_views target session)environment
   (listed_memory(input_caller input))(source_entry_before column_entry).
Proof.
 intros input focus row column_entry environment Caller Row Column Parameters id binding view Inside Known Layout.
 unfold independent_candidate_input_views in Inside;apply nodup_In in Inside.
 pose proof(separated_direct_loads_are_direct _ _ _ _ independent_source_inputs_separated)as Direct.
 pose proof(direct_parameter_view_original_input_member _ _ _ _ _ _ _ Parameters Direct Inside Known Layout)as Member.
 unfold one_allocation_agreement.
 rewrite(actual_independent_source_before_inputs input focus row column_entry Caller Row Column _ Member).
 destruct(listed_memory(input_caller input)(view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.
End SourceInputs.

End OutputProfile.

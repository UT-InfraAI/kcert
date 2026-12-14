(** Derive initialized source memories and their Global allocation domains at
    every reached column. The actual column has readonly carry work followed
    by the one checked terminal store; both enclosing loop chains are used. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments NormalizedInvocation Invocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses.correspondence Require Import SourceEntryInitialization.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Forms.distribute_carries Require Import ReadonlyStoreMemory.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.collective Require Import IterationCollective.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceColumns IndependentCarryCandidate IndependentCarryReduction IndependentCarryRuntimeNames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceMemory.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let reduction:=independent_front_reduction _ _ _ _ _ _ _ front.
Let description:=serial_output_fold_data _ _(carry_site_rectangular _ _ _ _ _ site).
Let row_description:=rectangular_row description.

Theorem actual_independent_source_column_initialized:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 memory_initialized_extension(source_entry_before column_entry)(source_entry_after column_entry).
Proof.
 intros input focus row column_entry Row Column.
 destruct(actual_independent_source_column_run target session bound rows columns site input focus row column_entry
   (independent_names_seed _ _ _ _ _ _ _ _ names)Row Column)
   as(local&prefix_fuel&parent&loop_fuel&after_full&full_values&reduction_fuel&after_tail&Bound&Prefix&Models&Full&FullTypes&Bind&Tail&Positive&Reduction&Loop).
 pose proof(independent_front_reduction_checked _ _ _ _ _ _ _ front)as Checked.
 rewrite(independent_reduction_syntax _ _ _ Checked)in Reduction.
 eapply actual_pure_prefix_terminal_store_initialized;[exact(independent_reduction_pure _ _ _ Checked)| |exact Reduction].
 eapply actual_region_context_checked;exact(independent_source_complete _ _ _ _ _ _ _ focus).
Qed.

Theorem actual_independent_source_row_chain:forall input
 (focus:independent_source_focus target session bound rows columns site input)row,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->
 focused_source_setup_memory row=source_entry_before(focused_source_row_entry row)/\
 empty_source_loop_trace(source_contract_index target)
 (empty_source_region_body(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (focused_source_setup_environment row)(rectangular_column_induction row_description)(rectangular_body row_description))
 0 columns(focused_source_setup_memory row)(focused_source_column_entries row)(source_entry_after(focused_source_row_entry row)).
Proof.
 intros input focus row Row.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same[Binding[Setup[Bounds Collected]]]]]].
 split.
 - eapply(proj2(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _
     (paired_prefix_pure _ _ _(parallel_setup_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))Setup)).
 - exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected))).
Qed.

Theorem actual_independent_source_row_initialized:forall input
 (focus:independent_source_focus target session bound rows columns site input)row,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->
 memory_initialized_extension(source_entry_before(focused_source_row_entry row))(source_entry_after(focused_source_row_entry row)).
Proof.
 intros input focus row Row.
 destruct(actual_independent_source_row_chain input focus row Row)as[Setup Trace];rewrite <-Setup.
 eapply actual_empty_source_loop_initialized;[exact Trace|].
 apply Forall_forall;intros column_entry Column;eapply actual_independent_source_column_initialized;[exact Row|exact Column].
Qed.

Theorem actual_independent_source_before_initialized:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 memory_initialized_extension(listed_memory(input_caller input))(source_entry_before column_entry).
Proof.
 intros input focus row column_entry Row Column.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)
   as[entry[Entry[Same Valid]]].
 assert(RootMemory:source_boundary_memory(independent_source_boundary _ _ _ _ _ _ _ focus)=listed_memory(input_caller input)).
 { exact(proj2(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _
   (paired_prefix_pure _ _ _(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site)))
   (independent_source_prefix _ _ _ _ _ _ _ focus))). }
 assert(BeforeRow:memory_initialized_extension(listed_memory(input_caller input))(source_entry_before(focused_source_row_entry row))).
 { rewrite Same,<-RootMemory;eapply actual_empty_source_loop_before_initialized.
   - exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(independent_source_collection _ _ _ _ _ _ _ focus)))).
   - apply Forall_forall;intros reached Member.
     destruct(forall2_source_entry_member _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Member)
       as[witness[Witness[Equal Relation]]].
     rewrite <-Equal;eapply actual_independent_source_row_initialized;exact Witness.
   - exact Entry. }
 destruct(actual_independent_source_row_chain input focus row Row)as[Setup Trace].
 eapply memory_initialized_extension_trans;[exact BeforeRow|].
 rewrite <-Setup;eapply actual_empty_source_loop_before_initialized;[exact Trace| |exact Column].
 apply Forall_forall;intros reached Member;eapply actual_independent_source_column_initialized;[exact Row|exact Member].
Qed.

Theorem actual_independent_source_before_global:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 caller_globalsb(input_caller input)=true->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 memory_global_domains(source_entry_before column_entry).
Proof.
 intros input focus row column_entry Global Row Column.
 eapply headers_preserve_global_domains.
 - apply initialized_extension_headers_equal;eapply actual_independent_source_before_initialized;[exact Row|exact Column].
 - apply caller_memory_global_domains;exact Global.
Qed.
End SourceMemory.

End OutputProfile.

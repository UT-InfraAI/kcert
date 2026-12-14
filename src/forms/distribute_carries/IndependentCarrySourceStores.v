(** Every actual source column ends with a real FP16 store to the original
    caller output parameter. Its address and raw value come from execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments NormalizedInvocation LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceFamily.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceParents IndependentCarrySourceColumns IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryReduction IndependentCarryOutputParameter.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceStores.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let position:=readonly_output_position(independent_front_coordinates _ _ _ _ _ _ _ front).
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).

Theorem actual_independent_source_column_store:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists view arguments raw offset,
 argument_view(input_values input)position=Some view/\floating_raw_valid owned_output_format raw/\
 resolve_memref_access(source_contract_index target)view arguments=Returned offset/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format view)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry).
Proof.
 intros input focus row column_entry Caller Row Column.
 destruct(independent_source_output_argument target session bound rows columns site source front input focus Caller)
   as[view[Argument[InitialView Layout]]].
 destruct(actual_independent_source_column_run target session bound rows columns site input focus row column_entry
   (independent_names_seed _ _ _ _ _ _ _ _ names)Row Column)
   as(local&prefix_fuel&parent&loop_fuel&after_full&full_values&reduction_fuel&after_tail&Bound&Prefix&Models&Full&FullTypes&Bind&Tail&Positive&Reduction&Loop).
 assert(ParentView:parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply independent_source_root_binding_at_parent;[exact Row|exact Column|exact Bound|exact Prefix|].
   eapply instruction_prefix_preserves_existing;[exact(independent_source_prefix _ _ _ _ _ _ _ focus)|exact InitialView]. }
 assert(FullView:after_full(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply bind_runtime_values_preserves_existing;[exact Bind|exact ParentView]. }
 assert(TailView:after_tail(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply instruction_prefix_preserves_existing;[exact Tail|exact FullView]. }
 pose proof(independent_front_reduction_checked _ _ _ _ _ _ _ front)as Checked.
 rewrite(independent_reduction_syntax _ _ _ Checked)in Reduction.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Reduction)
   as[remaining[store_parent[store_memory[ReductionPrefix StoreRun]]]].
 destruct(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _(independent_reduction_pure _ _ _ Checked)ReductionPrefix)
   as[Pure Memory];subst store_memory.
 assert(StoreView:store_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply instruction_prefix_preserves_existing;[exact ReductionPrefix|exact TailView]. }
 destruct(successful_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)
   as[store_fuel[after_store[written[Fuel[Store End]]]]].
 assert(Context:check_execution_context(source_contract_index target)(carry_serial_context target)=Returned tt).
 { eapply actual_region_context_checked;exact(independent_source_complete _ _ _ _ _ _ _ focus). }
 assert(Written:written=source_entry_after column_entry).
 { destruct store_fuel;cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution]in End;try discriminate.
   inversion End;reflexivity. }
 subst written.
 destruct(actual_source_floating_store_address _ _ _ _ _ _ _ _ _ _ _ _ _ _ StoreView Store)
   as[arguments[raw[offset[Arguments[Value[Valid[Resolved Stored]]]]]]].
 exists view,arguments,raw,offset;split;[exact Argument|].
 split;[exact Valid|];split;[exact Resolved|exact Stored].
Qed.
End SourceStores.

End OutputProfile.

(** Actual source and worker store operands agree, including the caller view,
    integer address arguments, and every FP16 bit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref NormalizedInvocation KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.correspondence Require Import ObservedParentBindings.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceParents IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryReduction IndependentCarryReductionEntry IndependentCarryOutputParameter IndependentCarryPublishedReads.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus SerialOutputFoldSourceFocus ReadonlyOutputPhase.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section StoreOperands.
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
Let observations:=independent_parent_observations target session bound rows columns site.
Let reads:=independent_leader_partial_reads target session bound rows columns site source candidate.
Theorem actual_independent_store_operands:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 context first memory read_fuel read_remaining loaded worker_remaining worker_parent source_remaining source_parent,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 environments_agree_on observations(independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)first->
 eval_instruction_prefix read_fuel(source_contract_index target)(source_contract_memory target)context reads first memory=
   Returned(read_remaining,(loaded,memory))->
 eval_instruction_prefix read_remaining(source_contract_index target)(source_contract_memory target)context(independent_reduction_prefix data)
   loaded memory=Returned(worker_remaining,(worker_parent,memory))->
 eval_instruction_prefix(independent_observation_reduction_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ observation)
   (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(independent_reduction_prefix data)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(source_entry_before column_entry)=
   Returned(source_remaining,(source_parent,source_entry_before column_entry))->
 eval_region_in_context source_remaining(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit[]
   (RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))(RegionEnd YieldExit[]))
   source_parent(source_entry_before column_entry)=Returned([],source_entry_after column_entry)->
 source_parent(independent_reduction_value data)=worker_parent(independent_reduction_value data)->
 lookup_scalars source_parent(independent_reduction_indices data)=lookup_scalars worker_parent(independent_reduction_indices data)->
 exists view arguments raw offset,
 argument_view(input_values input)(readonly_output_position(independent_front_coordinates _ _ _ _ _ _ _ front))=Some view/\
 view_element view=owned_output_storage/\
 source_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)/\
 worker_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)/\
 source_parent(independent_reduction_value data)=Some(FloatingBinding(FloatBits owned_output_format raw))/\
 worker_parent(independent_reduction_value data)=Some(FloatingBinding(FloatBits owned_output_format raw))/\
 lookup_scalars source_parent(independent_reduction_indices data)=Returned arguments/\
 lookup_scalars worker_parent(independent_reduction_indices data)=Returned arguments/\
 floating_raw_valid owned_output_format raw/\
 resolve_memref_access(source_contract_index target)view arguments=Returned offset/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format view)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry).
Proof.
 intros input focus row column_entry observation context first memory read_fuel read_remaining loaded worker_remaining worker_parent source_remaining source_parent
   Caller Row Column Shared Reads WorkerPrefix SourcePrefix SourceStore ValueEqual IndexEqual.
 destruct(independent_source_output_argument target session bound rows columns site source front input focus Caller)
   as[view[Argument[InitialView[Element Layout]]]].
 assert(ParentView:independent_observation_parent _ _ _ _ _ _ _ _ _ _ _ _ _ observation(independent_reduction_view data)=
   Some(FloatingMemrefBinding owned_output_format view)).
 { eapply independent_source_root_binding_at_parent;[exact Row|exact Column|
     exact(independent_observation_bound _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|
     exact(independent_observation_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|].
   eapply instruction_prefix_preserves_existing;[exact(independent_source_prefix _ _ _ _ _ _ _ focus)|exact InitialView]. }
 assert(Member:In(independent_reduction_view data)observations).
 { pose proof(independent_observation_parent_models _ _ _ _ _ _ _ _ _ _ _ _ _ observation)as Models.
   specialize(Models(independent_reduction_view data));unfold observations,independent_parent_observations.
   destruct(admission_lookup _ _)as[fact|]eqn:Lookup;[eapply admission_lookup_name_member;exact Lookup|congruence]. }
 assert(TailView:independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation(independent_reduction_view data)=
   Some(FloatingMemrefBinding owned_output_format view)).
 { eapply instruction_prefix_preserves_existing;[exact(independent_observation_tail_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|].
   eapply bind_runtime_values_preserves_existing;[exact(independent_observation_bind _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact ParentView]. }
 assert(SourceView:source_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply instruction_prefix_preserves_existing;[exact SourcePrefix|exact TailView]. }
 assert(WorkerView:worker_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)).
 { eapply instruction_prefix_preserves_existing;[exact WorkerPrefix|].
   eapply instruction_prefix_preserves_existing;[exact Reads|].
   rewrite <-(Shared _ Member);exact TailView. }
 destruct(successful_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ SourceStore)
   as[store_fuel[after_store[written[Fuel[Store End]]]]].
 assert(Written:written=source_entry_after column_entry).
 { destruct store_fuel;cbn[eval_region_in_context]in End;
   destruct(check_execution_context _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in End;try discriminate;
   inversion End;reflexivity. }
 subst written.
 destruct(actual_source_floating_store_address _ _ _ _ _ _ _ _ _ _ _ _ _ _ SourceView Store)
   as[arguments[raw[offset[Arguments[Value[Valid[Resolved Stored]]]]]]].
 exists view,arguments,raw,offset;split;[exact Argument|];split;[exact Element|];split;[exact SourceView|];split;[exact WorkerView|].
 split;[exact Value|];split;[rewrite <-ValueEqual;exact Value|];split;[exact Arguments|];split;[rewrite <-IndexEqual;exact Arguments|].
 split;[exact Valid|];split;[exact Resolved|exact Stored].
Qed.
End StoreOperands.

End OutputProfile.

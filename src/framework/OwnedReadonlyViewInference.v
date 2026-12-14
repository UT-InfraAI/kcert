(** Existing owned initialization and the original caller contract derive the
    read-allocation frame used by a readonly fusion pass. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory Interleaving Barrier Trace Progress NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource InputContract.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch OwnedSourcePreparation OwnedSourceStage.
From Kcert.Analyses Require Import readonly.ReadonlyFixedViews readonly.ReadonlyViewInference execution.IterationControl.
Import ListNotations.

Theorem owned_preparation_has_caller_allocations:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 caller_allocations_present(input_caller input)(collective_memory(prepared_initial invocation)).
Proof.
 intros target source selector shape preparation input invocation Prepared id allocation Known.
 pose proof(owned_source_prepared_caller_projection _ _ _ _ _ _ _ id Prepared)as Projection.
 assert(Member:existsb(fun entry=>Nat.eqb id(entry_identity entry))(input_caller input)=true).
 { destruct(lookup_allocation_entry _ _ _ Known)as[entry[Inside[Identity Object]]].
   apply existsb_exists;exists entry;split;[exact Inside|apply Nat.eqb_eq;congruence]. }
 unfold caller_result in Projection;rewrite Member,Known in Projection;exact Projection.
Qed.

Section Owned.
Context target original original_selector schema(previous:checked_source_stage target original original_selector schema)
 source selector shape(before:admitted_owned_source_stage target original original_selector schema previous source selector shape).
Let preparation:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Let parameters:=decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation).

Theorem owned_stage_inferred_workgroup_store_frames_reads:forall body
 (checked:checked_readonly_view_plan parameters body)input invocation current environment owner stored args value final,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 reachable_collective(prepared_initial invocation)current->
 parameter_environment parameters(input_values input)environment->
 (forall destination,runtime_view_layout stored=Some destination->view_space destination=WorkgroupSpace)->
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)owner
 (collective_memory current)stored args value=Returned final->
 fixed_views_memory_agree(region_read_view_ids body)environment final(collective_memory current).
Proof.
 intros body checked input invocation current environment owner stored args value final Caller Prepared Reach Parameters Workgroup Store.
 assert(Domain:owned_source_callers target source selector shape schema preparation input).
 { apply(proj1(owned_source_domain_transport _ _ _ _ previous source selector shape preparation
   (owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before)input));exact Caller. }
 destruct Domain as[values[entries[Input[Contract Globals]]]];subst input.
 eapply inferred_caller_workgroup_store_frames_reads with(parameters:=parameters)(schema:=schema)(initial:=prepared_initial invocation);[exact checked|exact Contract|exact Parameters| |exact Reach|exact Workgroup|exact Store].
 eapply owned_preparation_has_caller_allocations;exact Prepared.
Qed.
End Owned.

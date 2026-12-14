From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext FiniteMemory MemoryEquivalence OperationalMemory AddressBinding.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm execution.IterationControl readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
From Kcert.Analyses Require Import readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses Require Import correspondence.OriginalPrefixCallerProjection.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Test.ir Require Import ReadonlyGlobalPrefixContextRegression.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression PairedOutputFramingRegression.
Import ListNotations.
Open Scope Z_scope.

Definition owned_read_native memory:=replace_allocation memory 99 transport_scratch.
Definition owned_read_env:runtime_environment:=fun id=>if Nat.eqb id 77 then Some(FloatingBinding(FloatBits Binary16 15360))else paired_env id.
Definition owned_read_source_local memory:=match eval_instruction_prefix 2 Index64 paired_cfg context_thread paired_prefix paired_env memory with
 |Returned(_, (env,_))=>env|_=>paired_env end.

Example original_input_allocation_is_derived_from_the_contract:
 existsb(fun entry=>Nat.eqb 1(entry_identity entry))paired_entries=true.
Proof.
 exact(checked_direct_parameter_caller_allocation Index64 paired_cfg(map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters
 paired_env paired_prefix 10(FloatingMemrefBinding Binary16(paired_view 1))(paired_view 1)
 checked_contract_with_undefined_outputs paired_parameter_environment eq_refl ltac:(cbn;auto)eq_refl eq_refl).
Qed.
Example original_checked_view_needs_no_scratch_binding:
 readonly_prefix_required_ids paired_prefix[12%nat]=[10%nat;13%nat].
Proof. reflexivity. Qed.
Example original_empty_prefix_has_no_allocation_requirement:
 prefix_load_allocations_agree[]paired_env paired_memory(owned_read_native paired_memory).
Proof. intros id binding view[]. Qed.
Example unrelated_scratch_breaks_whole_memory_header_equality:
 ~memory_headers_equal paired_memory(owned_read_native paired_memory).
Proof. intro Headers;specialize(Headers 99%nat);vm_compute in Headers;discriminate. Qed.
Lemma owned_read_initial_projection_pointwise:forall id,
 owned_caller_projection paired_entries(owned_read_native paired_memory)id=paired_memory id.
Proof.
 intros[|[|id]];cbn[owned_caller_projection owned_read_native paired_entries paired_memory listed_memory lookup_allocation replace_allocation];reflexivity.
Qed.
Example owned_read_initial_projection_is_exact:
 byte_memory_equiv paired_memory(owned_caller_projection paired_entries(owned_read_native paired_memory)).
Proof. intros id;rewrite owned_read_initial_projection_pointwise;destruct(paired_memory id);[apply allocation_equiv_refl|exact I]. Qed.
Example initial_output_has_no_initialization_requirement:
 floating_slot_value LittleEndian(owned_read_native paired_memory)(ordered_output_slot Binary16 0 0 0)=None.
Proof. vm_compute;reflexivity. Qed.
Lemma owned_read_agreement:
 environments_agree_on(readonly_prefix_required_ids paired_prefix[12%nat])paired_env owned_read_env.
Proof. intros id Member;cbn in Member;destruct Member as[<-|[<-|[]]];reflexivity. Qed.
Lemma owned_read_results_fresh:prefix_results_fresh paired_prefix owned_read_env.
Proof. intros id Member;cbn in Member;destruct Member as[<-|[]];reflexivity. Qed.
Example actual_initial_original_load:eval_instruction_prefix 2 Index64 paired_cfg context_thread paired_prefix paired_env paired_memory=
 Returned(1%nat,(owned_read_source_local paired_memory,paired_memory)).
Proof. vm_compute;reflexivity. Qed.
Example actual_original_input_prefix_lifts_to_native_scratch:
 paired_memory=paired_memory /\exists after,
 eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix owned_read_env(owned_read_native paired_memory)=
 Returned(1%nat,(after,owned_read_native paired_memory)) /\
 environments_agree_on[12%nat](owned_read_source_local paired_memory)after.
Proof.
 eapply checked_original_prefix_owned_budget_transport with(order:=LittleEndian)(budget:=fun _=>0)
 (source_context:=context_thread)(signature:=map snd paired_parameters)(schema:=paired_schema)(values:=paired_values)
 (entries:=paired_entries)(parameters:=paired_parameters)(output:=1%nat)(output_view:=paired_view 0)(slots:=[]).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - reflexivity.
 - exact physical_target_context_is_checked.
 - exact owned_read_agreement.
 - exact owned_read_results_fresh.
 - reflexivity.
 - exact checked_direct_read_separation.
 - intros slot[].
 - split;[intros slot[]|left;exact owned_read_initial_projection_is_exact].
 - exact actual_initial_original_load.
Qed.
Example speculative_half_carry_is_retained:
 forall after,eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix owned_read_env(owned_read_native paired_memory)=
 Returned(1%nat,(after,owned_read_native paired_memory))->after 77%nat=Some(FloatingBinding(FloatBits Binary16 15360)).
Proof.
 intros after Execute;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Execute 77%nat);[reflexivity|cbn;intuition discriminate].
Qed.

Lemma owned_read_prior_projection_pointwise:forall raw id,
 owned_caller_projection paired_entries(owned_read_native(paired_after raw))id=paired_after raw id.
Proof.
 intros raw[|[|id]];cbn[owned_caller_projection owned_read_native paired_entries paired_after floating_write_memory paired_memory listed_memory lookup_allocation replace_allocation];reflexivity.
Qed.
Lemma owned_read_prior_budget:
 budgeted_memory_observation LittleEndian[ordered_output_slot Binary16 0 0 0](fun _=>1)
 (paired_after 0)(owned_caller_projection paired_entries(owned_read_native(paired_after 1))).
Proof.
 destruct(proj1 paired_first_processed)as[Nonnegative[Exact|[Headers[Frame Slots]]]].
 - split;[exact Nonnegative|left];intros id;rewrite owned_read_prior_projection_pointwise;apply Exact.
 - split;[exact Nonnegative|right];split.
   + intros id;rewrite owned_read_prior_projection_pointwise;apply Headers.
   + split.
     * intros id address Outside;rewrite owned_read_prior_projection_pointwise;apply Frame;exact Outside.
     * intros slot Member;destruct(Slots slot Member)as[x[y[Source[Candidate Error]]]];exists x,y;split;[exact Source|];split;[|exact Error].
       unfold floating_slot_value;rewrite owned_read_prior_projection_pointwise;exact Candidate.
Qed.
Example actual_prior_original_load:
 eval_instruction_prefix 2 Index64 paired_cfg context_thread paired_prefix paired_env(paired_after 0)=
 Returned(1%nat,(owned_read_source_local(paired_after 0),paired_after 0)).
Proof. vm_compute;reflexivity. Qed.
Example previous_approximate_output_does_not_block_original_input_replay:
 paired_after 0=paired_after 0 /\exists after,
 eval_instruction_prefix 2 Index64 paired_cfg transport_context paired_prefix owned_read_env(owned_read_native(paired_after 1))=
 Returned(1%nat,(after,owned_read_native(paired_after 1))) /\
 environments_agree_on[12%nat](owned_read_source_local(paired_after 0))after.
Proof.
 eapply checked_original_prefix_owned_budget_transport with(order:=LittleEndian)(budget:=fun _=>1)
 (source_context:=context_thread)(signature:=map snd paired_parameters)(schema:=paired_schema)(values:=paired_values)
 (entries:=paired_entries)(parameters:=paired_parameters)(output:=1%nat)(output_view:=paired_view 0)
 (slots:=[ordered_output_slot Binary16 0 0 0]).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - reflexivity.
 - exact physical_target_context_is_checked.
 - exact owned_read_agreement.
 - exact owned_read_results_fresh.
 - reflexivity.
 - exact checked_direct_read_separation.
 - intros slot[<-|[]];reflexivity.
 - exact owned_read_prior_budget.
 - exact actual_prior_original_load.
Qed.
Example future_output_still_uninitialized_after_approximate_prior_store:
 floating_slot_value LittleEndian(owned_read_native(paired_after 1))(ordered_output_slot Binary16 0 0 1)=None.
Proof. vm_compute;reflexivity. Qed.
Example approximate_prior_byte_really_differs:
 option_map(fun allocation=>allocation_cells allocation 0)((paired_after 0)0%nat)<>
 option_map(fun allocation=>allocation_cells allocation 0)(owned_read_native(paired_after 1)0%nat).
Proof. vm_compute;discriminate. Qed.
Example scratch_allocation_really_exists:owned_read_native paired_memory 99%nat=Some transport_scratch.
Proof. reflexivity. Qed.
Definition owned_nan_env:runtime_environment:=fun id=>if Nat.eqb id 12 then Some(ScalarBinding(Bits Index 0))else context_parent id.
Definition owned_nan_prefix:=[LoadInstruction 13 20[12%nat]].
Definition owned_nan_local:=match eval_instruction_prefix 1 Index64 context_cfg transport_context owned_nan_prefix owned_nan_env nan_input with
 |Returned(_, (env,_))=>env|_=>owned_nan_env end.
Example actual_original_raw_nan_load:
 eval_instruction_prefix 1 Index64 context_cfg transport_context owned_nan_prefix owned_nan_env nan_input=
 Returned(0%nat,(owned_nan_local,nan_input)).
Proof. vm_compute;reflexivity. Qed.
Example actual_original_raw_nan_load_lifts_allocation_locally:
 eval_instruction_prefix 1 Index64 context_cfg transport_context owned_nan_prefix owned_nan_env(owned_read_native nan_input)=
 Returned(0%nat,(owned_nan_local,owned_read_native nan_input)).
Proof.
 destruct(checked_readonly_prefix_allocation_transport owned_nan_prefix 1 Index64 context_cfg transport_context owned_nan_env nan_input
 (owned_read_native nan_input)0 owned_nan_local nan_input eq_refl
 ltac:(intros id binding view Member Known Layout;cbn in Member;destruct Member as[<-|[]];
 change(Some(FloatingMemrefBinding Binary16 context_view)=Some binding)in Known;inversion Known;subst binding;
 inversion Layout;subst view;change(allocation_equiv(context_allocation[1;124;0;192;1;0])(context_allocation[1;124;0;192;1;0]));apply allocation_equiv_refl)
 actual_original_raw_nan_load)as[Frame Replayed];exact Replayed.
Qed.
Example original_nan_payload_is_exact:owned_nan_local 13%nat=Some(FloatingBinding(FloatBits Binary16 31745)).
Proof. vm_compute;reflexivity. Qed.
Example original_infinity_load_with_unrelated_scratch:
 eval_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)(owned_read_native exceptional_input)
 (FloatingMemrefBinding Binary16 context_view)[Bits Index 0]=Returned(FloatingBinding(FloatBits Binary16 31744)).
Proof. vm_compute;reflexivity. Qed.
Example changing_an_original_input_byte_breaks_allocation_agreement:
 ~prefix_load_allocations_agree owned_nan_prefix owned_nan_env nan_input(owned_read_native finite_input).
Proof.
 intro Agree;pose proof(Agree 20%nat(FloatingMemrefBinding Binary16 context_view)context_view ltac:(cbn;auto)eq_refl eq_refl)as Object.
 change(allocation_equiv(context_allocation[1;124;0;192;1;0])(context_allocation[0;60;0;192;1;0]))in Object.
 destruct Object as[Header Cells];specialize(Cells 0);vm_compute in Cells;discriminate.
Qed.
Example original_output_load_remains_ineligible_for_separated_input_replay:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1[LoadInstruction 12 11[13%nat]]=false.
Proof. reflexivity. Qed.
Example unrelated_scratch_load_has_no_original_parameter_provenance:
 direct_parameter_loadsb paired_parameters[LoadInstruction 12 99[13%nat]]=false.
Proof. reflexivity. Qed.
Example missing_original_separation_is_rejected:
 direct_parameter_reads_separatedb paired_parameters {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}1 paired_prefix=false.
Proof. reflexivity. Qed.
Definition owned_unreadable_input:byte_allocation:=
 {|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=32;allocation_live:=true;
 allocation_readable:=false;allocation_writable:=false;allocation_cells:=fun _=>Some 0|}.
Definition owned_bad_header_memory:=replace_allocation(owned_read_native paired_memory)1 owned_unreadable_input.
Example changing_a_loaded_allocation_header_breaks_allocation_agreement:
 ~prefix_load_allocations_agree paired_prefix paired_env paired_memory owned_bad_header_memory.
Proof.
 intro Agree;pose proof(Agree 10%nat(FloatingMemrefBinding Binary16(paired_view 1))(paired_view 1)ltac:(cbn;auto)eq_refl eq_refl)as Object.
 change(allocation_equiv paired_input_allocation owned_unreadable_input)in Object.
 destruct Object as[Header Cells];vm_compute in Header;discriminate.
Qed.
Example changing_loaded_read_permission_prevents_actual_read_replay:
 eval_runtime_memref_load Index64 paired_cfg(execution_access_context transport_context)owned_bad_header_memory
 (FloatingMemrefBinding Binary16(paired_view 1))[Bits Index 0]<>Returned(FloatingBinding(FloatBits Binary16 0)).
Proof. vm_compute;discriminate. Qed.

(** A successful output store leaves the caller's separated read allocations
    identical. The stored value and address can be arbitrary actual results. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.memory Require Import DirectParameterReadFraming.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
Import ListNotations.

Theorem actual_runtime_store_other_allocation:forall iw cfg owner memory binding arguments value final view other,
 runtime_view_layout binding=Some view->
 eval_runtime_memref_store iw cfg owner memory binding arguments value=Returned final->
 other<>view_allocation view->final other=memory other.
Proof.
 intros iw cfg owner memory binding arguments value final view other Layout Store Different.
 rewrite runtime_store_erasure_equation in Store.
 destruct(runtime_view_check binding);[|discriminate].
 rewrite Layout in Store.
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 eapply eval_memref_store_frame_other;[exact Store|exact Different].
Qed.

Theorem separated_original_inputs_kept_by_store:forall iw cfg signature schema values entries parameters instructions
 output output_view owner memory binding arguments value final,
 input_contract_valid iw cfg signature schema values entries->argument_view values output=Some output_view->
 direct_parameter_reads_separatedb parameters schema output instructions=true->runtime_view_layout binding=Some output_view->
 eval_runtime_memref_store iw cfg owner memory binding arguments value=Returned final->
 forall id,In id(original_input_allocation_ids parameters values instructions)->final id=memory id.
Proof.
 intros iw cfg signature schema values entries parameters instructions output output_view owner memory binding arguments value final
 Contract Output Separate Layout Store id Member.
 eapply actual_runtime_store_other_allocation;[exact Layout|exact Store|].
 intro Equal;apply(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Contract Output Separate).
 rewrite <-Equal;exact Member.
Qed.

Theorem actual_empty_source_loop_allocation:forall iw body lower upper first entries final id,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(fun entry=>source_entry_after entry id=source_entry_before entry id)entries->final id=first id.
Proof.
 intros iw body lower upper first entries final id Trace;induction Trace;intros Frames;[reflexivity|].
 inversion Frames as[|entry rest Current Rest];subst.
 rewrite(IHTrace Rest);exact Current.
Qed.

Theorem actual_empty_source_loop_before_allocation:forall iw body lower upper first entries final id selected,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(fun entry=>source_entry_after entry id=source_entry_before entry id)entries->
 In selected entries->source_entry_before selected id=first id.
Proof.
 intros iw body lower upper first entries final id selected Trace;induction Trace;intros Frames Member;[contradiction|].
 inversion Frames as[|entry rest Current Rest];subst.
 destruct Member as[Same|Later];[subst selected;reflexivity|].
 rewrite(IHTrace Rest Later);exact Current.
Qed.

(** Exact read allocations suffice for readonly prefix replay. Allocation
    headers and bytes outside those reads can belong to other GPU phases. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext MemoryEquivalence.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyGlobalPrefixContext readonly.ReadonlyAllocationLocalTransport prefix.PrefixExecution correspondence.OriginalInputOutputEvents execution.IterationControl.
Import ListNotations.

Definition input_allocations_agree inputs(first second:byte_memory):=
 forall id,In id inputs->one_allocation_agreement first second id.

Theorem input_allocation_frame_derives_prefix_load_frame:forall parameters values environment instructions first second,
 parameter_environment parameters values environment->direct_parameter_loadsb parameters instructions=true->
 input_allocations_agree(original_input_allocation_ids parameters values instructions)first second->
 prefix_load_allocations_agree instructions environment first second.
Proof.
 intros parameters values environment instructions first second Parameters Direct Frame id binding view Member Known Layout.
 apply Frame;eapply direct_parameter_view_original_input_member;eassumption.
Qed.

Theorem checked_readonly_allocations_cross_context_transport:forall instructions fuel iw cfg first_context second_context
 first second source target observations remaining local final,
 readonly_prefix_checkb instructions=true->check_execution_context iw first_context=Returned tt->
 check_execution_context iw second_context=Returned tt->readonly_prefix_global_views instructions first->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second->prefix_results_fresh instructions second->
 prefix_load_allocations_agree instructions first source target->
 eval_instruction_prefix fuel iw cfg first_context instructions first source=Returned(remaining,(local,final))->
 final=source/\exists after,
 eval_instruction_prefix fuel iw cfg second_context instructions second target=Returned(remaining,(after,target))/\
 environments_agree_on observations local after.
Proof.
 intros instructions fuel iw cfg first_context second_context first second source target observations remaining local final
 Checked First Second Global Agree Fresh Allocations Execute.
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _ Checked Allocations Execute)as[SourceFrame Replay].
 destruct(checked_readonly_prefix_cross_context_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked First Second Global Agree Fresh
 ltac:(intros id;reflexivity)(prefix_load_memory_agreement_refl _ _ _ _ _ _)Replay)as[_[after[Run After]]].
 split;[exact SourceFrame|]. exists after;auto.
Qed.

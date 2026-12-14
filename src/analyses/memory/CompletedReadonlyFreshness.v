(** Actual completed source execution supplies local SSA absence facts. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.StructuredInstructionChain execution.StructuredBindingFrame execution.IterationFootprints execution.RuntimeResultReadFrames execution.StructuredBodyCorrespondence.
Import ListNotations.
Lemma successful_fresh_binding_was_absent:forall environment id value after,
 bind_fresh environment id value=Returned after->environment id=None.
Proof. intros environment id value after Bind;unfold bind_fresh in Bind;destruct(environment id);discriminate||reflexivity. Qed.
Theorem completed_primitive_results_were_absent:forall iw cfg context fuel run instruction environment memory local final,
 primitive_instruction instruction=true->
 eval_instruction_in_context iw cfg context fuel run instruction environment memory=Returned(local,final)->
 forall id,In id(instruction_result_ids instruction)->environment id=None.
Proof.
 intros iw cfg context fuel run instruction environment memory local final Primitive Execute id Member.
 destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
 cbn[instruction_result_ids]in Member;try contradiction.
 all:destruct Member as[Equal|Impossible];[subst id|contradiction].
 all:unfold eval_instruction_in_context in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 all:try(destruct context;[discriminate|]).
 all:unfold bind_binding_result in Execute.
 all:repeat match type of Execute with
 |context[bind_execution ?outcome _]=>let payload:=fresh"payload"in let reason:=fresh"reason"in let Part:=fresh"Part"in
 destruct outcome as[payload|reason| |reason|reason]eqn:Part;cbn[bind_execution]in Execute;try discriminate end.
 all:eapply successful_fresh_binding_was_absent;eassumption.
Qed.
Theorem completed_primitive_chain_initial_results_absent:
 forall fuel iw cfg context instructions parent memory local final,
 Forall(fun instruction=>primitive_instruction instruction=true)instructions->
 completed_instruction_chain fuel iw cfg context instructions parent memory local final->
 forall id,In id(runtime_prefix_result_ids instructions)->parent id=None.
Proof.
 intros fuel iw cfg context instructions parent memory local final Primitive Chain.
 revert Primitive;induction Chain as[environment state|head tail environment state middle written after last Step Rest IH];intros Primitive id Member.
 - contradiction.
 - inversion Primitive as[|source following Head Tail];subst.
   cbn[runtime_prefix_result_ids flat_map]in Member;apply in_app_iff in Member as[First|Following].
   + eapply completed_primitive_results_were_absent;eassumption.
   + pose proof(IH Tail id Following)as Absent.
     destruct(environment id)as[value|]eqn:Initial;[|reflexivity].
     pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step id value Initial)as Known.
     rewrite Absent in Known;discriminate.
Qed.
Theorem successful_runtime_value_bindings_were_absent:forall ids values parent local,
 bind_runtime_values parent ids values=Returned local->forall id,In id ids->parent id=None.
Proof.
 induction ids as[|head tail IH];intros[|value values]parent local Bind id Member;
 cbn[bind_runtime_values]in Bind;try discriminate;[contradiction|].
 destruct(bind_fresh parent head value)as[middle|reason| |reason|reason]eqn:First;
 cbn[bind_execution]in Bind;try discriminate.
 destruct Member as[<-|Following].
 - eapply successful_fresh_binding_was_absent;exact First.
 - pose proof(IH values middle local Bind id Following)as Absent.
   destruct(parent id)as[held|]eqn:Initial;[|reflexivity].
   pose proof(bind_fresh_preserves_existing _ _ _ _ First id held Initial)as Known.
   rewrite Absent in Known;discriminate.
Qed.
Theorem completed_captured_chain_initial_locals_absent:
 forall fuel iw cfg context arguments values parent local instructions memory after final,
 bind_runtime_values parent arguments values=Returned local->
 Forall(fun instruction=>primitive_instruction instruction=true)instructions->
 completed_instruction_chain fuel iw cfg context instructions local memory after final->
 forall id,In id(arguments++runtime_prefix_result_ids instructions)->parent id=None.
Proof.
 intros fuel iw cfg context arguments values parent local instructions memory after final Bind Primitive Chain id Member.
 apply in_app_iff in Member as[Argument|Result].
 - eapply successful_runtime_value_bindings_were_absent;eassumption.
 - pose proof(completed_primitive_chain_initial_results_absent _ _ _ _ _ _ _ _ _ Primitive Chain id Result)as Absent.
   destruct(parent id)as[value|]eqn:Initial;[|reflexivity].
   pose proof(bind_runtime_values_preserves_existing _ _ _ _ Bind id value Initial)as Known.
   rewrite Absent in Known;discriminate.
Qed.

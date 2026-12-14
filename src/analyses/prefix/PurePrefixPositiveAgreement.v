(** Cloned scalar and floating prefixes preserve values through extra bindings.
    Both successful executions supply SSA freshness. Context checks can differ. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PrefixExecution prefix.PurePrefix memory.StoreScheduling readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Lemma actual_paired_fresh_bind_preserves_values:forall first second id value after_first after_second,
 existing_bindings_preserved first second->bind_fresh first id value=Returned after_first->
 bind_fresh second id value=Returned after_second->existing_bindings_preserved after_first after_second.
Proof.
 intros first second id value after_first after_second Frame First Second.
 unfold bind_fresh in First,Second;destruct(first id);[discriminate|];destruct(second id);[discriminate|].
 inversion First;inversion Second;subst;intros other binding Known;cbn in Known|-*.
 destruct(Nat.eqb other id);[exact Known|apply Frame;exact Known].
Qed.
Lemma existing_runtime_bindings_lookup:forall ids first second values,
 existing_bindings_preserved first second->lookup_bindings first ids=Returned values->lookup_bindings second ids=Returned values.
Proof.
 induction ids as[|id ids IH];intros first second values Frame Run;cbn[lookup_bindings]in Run|-*;[exact Run|].
 destruct(first id)as[value|]eqn:Known;[|discriminate].
 destruct(lookup_bindings first ids)as[tail|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
 rewrite(Frame _ _ Known),(IH _ _ _ Frame Tail);exact Run.
Qed.
Theorem actual_paired_pure_instruction_preserves_values:forall instruction iw source_context candidate_context first second source candidate,
 readonly_prefix_primitiveb instruction=true->pure_prefix_instruction instruction=true->
 existing_bindings_preserved first second->
 eval_pure_instruction iw source_context instruction first=Returned source->
 eval_pure_instruction iw candidate_context instruction second=Returned candidate->existing_bindings_preserved source candidate.
Proof.
 intros instruction iw source_context candidate_context first second source candidate Supported Pure Frame Source Candidate.
 destruct instruction;cbn[readonly_prefix_primitiveb pure_prefix_instruction]in Supported,Pure;try discriminate;
 unfold eval_pure_instruction in Source,Candidate;
 destruct(check_execution_context iw source_context)as[[]|reason| |reason|reason];cbn[bind_execution]in Source;try discriminate;
 destruct(check_execution_context iw candidate_context)as[[]|reason| |reason|reason];cbn[bind_execution]in Candidate;try discriminate.
 - destruct(lookup_scalars first operands)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Source;try discriminate.
   rewrite(existing_scalars_lookup _ _ _ _ Frame Args)in Candidate;cbn[bind_execution]in Candidate.
   destruct(eval_scalar iw operation args)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Source,Candidate;try discriminate.
   eapply actual_paired_fresh_bind_preserves_values;eassumption.
 - destruct(lookup_bindings first operands)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Source;try discriminate.
   rewrite(existing_runtime_bindings_lookup _ _ _ _ Frame Args)in Candidate;cbn[bind_execution]in Candidate.
   destruct(eval_floating iw operation args)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Source,Candidate;try discriminate.
   eapply actual_paired_fresh_bind_preserves_values;eassumption.
Qed.
Theorem actual_paired_pure_prefix_preserves_values:forall prefix iw source_context candidate_context first second source candidate,
 forallb readonly_prefix_primitiveb prefix=true->forallb pure_prefix_instruction prefix=true->
 existing_bindings_preserved first second->
 eval_pure_prefix iw source_context prefix first=Returned source->
 eval_pure_prefix iw candidate_context prefix second=Returned candidate->existing_bindings_preserved source candidate.
Proof.
 induction prefix as[|instruction prefix IH];intros iw source_context candidate_context first second source candidate Supported Pure Frame Source Candidate.
 - cbn[eval_pure_prefix]in Source,Candidate;inversion Source;inversion Candidate;subst;exact Frame.
 - cbn[forallb]in Supported,Pure;apply andb_true_iff in Supported as[HeadSupported TailSupported];apply andb_true_iff in Pure as[HeadPure TailPure].
   cbn[eval_pure_prefix]in Source,Candidate.
   destruct(eval_pure_instruction iw source_context instruction first)as[source_local|reason| |reason|reason]eqn:First;cbn[bind_execution]in Source;try discriminate.
   destruct(eval_pure_instruction iw candidate_context instruction second)as[candidate_local|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Candidate;try discriminate.
   eapply IH;[exact TailSupported|exact TailPure| |exact Source|exact Candidate].
   eapply actual_paired_pure_instruction_preserves_values;eassumption.
Qed.
Theorem actual_pure_prefix_execution_has_history:forall prefix fuel iw cfg context first memory remaining local final,
 forallb pure_prefix_instruction prefix=true->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->
 eval_pure_prefix iw context prefix first=Returned local.
Proof.
 induction prefix as[|instruction prefix IH];intros fuel iw cfg context first memory remaining local final Pure Run.
 - cbn[eval_instruction_prefix]in Run;inversion Run;reflexivity.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   cbn[eval_instruction_prefix]in Run;destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head)in Run.
   destruct(eval_pure_instruction iw context instruction first)as[middle|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   cbn[eval_pure_prefix];rewrite Step;cbn[bind_execution];eapply IH;[exact Tail|exact Run].
Qed.

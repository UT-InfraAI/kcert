(** Compose completed pure setup and a completed original continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix.
Import ListNotations.
Theorem pure_prefix_region_complete:forall prefix fuel iw cfg context expected types following first local memory values final,
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction prefix=true->
 eval_pure_prefix iw context prefix first=Returned local->
 eval_region_in_context fuel iw cfg context expected types following local memory=Returned(values,final)->
 eval_region_in_context(length prefix+fuel)iw cfg context expected types(fold_right RegionDo following prefix)first memory=Returned(values,final).
Proof.
 induction prefix as[|instruction rest IH];intros fuel iw cfg context expected types following first local memory values final Context Pure Prefix Run.
 - cbn[eval_pure_prefix]in Prefix;injection Prefix as <-;exact Run.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_pure_prefix]in Prefix;
   destruct(eval_pure_instruction iw context instruction first)as[middle|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Prefix;try discriminate.
   change(bind_execution(check_execution_context iw context)(fun _=>
    bind_execution(eval_instruction_in_context iw cfg context(length rest+fuel)(eval_region_in_context(length rest+fuel)iw cfg context)instruction first memory)
    (fun '(after,state)=>eval_region_in_context(length rest+fuel)iw cfg context expected types(fold_right RegionDo following rest)after state))=Returned(values,final)).
   rewrite Context;cbn[bind_execution].
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),Step;cbn[bind_execution].
   eapply IH;[exact Context|exact Tail|exact Prefix|exact Run].
Qed.

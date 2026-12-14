(** Assembly: exact fuel accounting for the retained pure source
    setup before a real following region, without rerunning any memory read. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix.
Import ListNotations.
Theorem actual_pure_prefix_region_equation : forall prefix fuel iw cfg context expected types following environment memory,
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction prefix=true->
 eval_region_in_context(length prefix+fuel)iw cfg context expected types(fold_right RegionDo following prefix)environment memory=
 bind_execution(eval_pure_prefix iw context prefix environment)
 (fun local=>eval_region_in_context fuel iw cfg context expected types following local memory).
Proof.
 induction prefix as[|instruction prefix IH];intros fuel iw cfg context expected types following environment memory Context Pure;[reflexivity|].
 cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
 cbn[length fold_right eval_pure_prefix];rewrite bind_execution_associative.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context(length prefix+fuel)(eval_region_in_context(length prefix+fuel)iw cfg context)
   instruction environment memory)(fun '(local,written)=>eval_region_in_context(length prefix+fuel)iw cfg context expected types
    (fold_right RegionDo following prefix)local written))=
 bind_execution(eval_pure_instruction iw context instruction environment)(fun local=>
  bind_execution(eval_pure_prefix iw context prefix local)(fun final=>eval_region_in_context fuel iw cfg context expected types following final memory))).
 rewrite Context;cbn[bind_execution];rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),bind_execution_associative.
 destruct(eval_pure_instruction iw context instruction environment)as[local|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply IH;assumption.
Qed.

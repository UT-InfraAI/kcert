(** * Fresh pure definitions before an unchanged structured continuation.
    Prefix completion and purity are explicit premises. Source admission and
    candidate correspondence remain obligations of the pass consumer. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment execution.BoundedStructured execution.BoundedExecution.
Import ListNotations.

Theorem pure_prefix_region_complete : forall prefix fuel iw cfg context expected types body env after memory values final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  eval_pure_prefix iw context prefix env=Returned after ->
  eval_region_in_context fuel iw cfg context expected types body after memory=Returned (values,final) ->
  eval_region_in_context (List.length prefix+fuel) iw cfg context expected types
    (fold_right RegionDo body prefix) env memory=Returned (values,final).
Proof.
  induction prefix as [|instruction rest IH];intros fuel iw cfg context expected types body env after memory values final Hcontext Hpure Eprefix Ebody.
  - cbn [eval_pure_prefix] in Eprefix;inversion Eprefix;subst;exact Ebody.
  - cbn [forallb] in Hpure;apply Bool.andb_true_iff in Hpure as [Hhead Htail].
    cbn [eval_pure_prefix] in Eprefix.
    destruct (eval_pure_instruction iw context instruction env) as [middle|reason| |reason|reason] eqn:Ehead;
      cbn [bind_execution] in Eprefix;try discriminate.
    cbn [List.length Nat.add fold_right eval_region_in_context];rewrite Hcontext;cbn [bind_execution].
    rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hhead),Ehead;cbn [bind_execution].
    eapply IH;eassumption.
Qed.
Theorem fresh_pure_prefix_continuation_complete : forall prefix fuel bound iw cfg context expected types body env after memory values final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  forallb (fresh_pure_instructionb bound) prefix=true -> bounded_structured_region bound body ->
  eval_pure_prefix iw context prefix env=Returned after ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  eval_region_in_context (List.length prefix+fuel) iw cfg context expected types
    (fold_right RegionDo body prefix) env memory=Returned (values,final).
Proof.
  intros prefix fuel bound iw cfg context expected types body env after memory values final Hcontext Hpure Hfresh Hbound Eprefix Ebody.
  eapply pure_prefix_region_complete;[exact Hcontext|exact Hpure|exact Eprefix|].
  eapply bounded_region_complete;[exact Hbound| |exact Ebody].
  eapply pure_prefix_preserves_below;[exact Hfresh|exact Eprefix].
Qed.

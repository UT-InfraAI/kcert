(** * Actual merged execution reconstructs the original scalar lane.
    The inverse correspondence retains raw runtime values and exact memory.
    Both sides use the existing primitive interpreter in one context. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence vector.VectorScalarRenaming.
Import ListNotations.

Theorem vector_inverse_bind_fresh : forall bound rename first second id value after,
  vector_renaming_injective bound rename -> vector_renamed_environment bound rename first second ->
  (id<bound)%nat -> bind_fresh second (rename id) value=Returned after ->
  exists local,bind_fresh first id value=Returned local /\ vector_renamed_environment bound rename local after.
Proof.
  intros bound rename first second id value after Hinjective Hagree Hid E.
  assert (Hnone:first id=None).
  { unfold bind_fresh in E;destruct (second (rename id)) as [binding|] eqn:Esecond;[discriminate|].
    rewrite (Hagree _ Hid);exact Esecond. }
  assert (Efirst:bind_fresh first id value=Returned
      (fun other=>if Nat.eqb other id then Some value else first other)).
  { unfold bind_fresh;rewrite Hnone;reflexivity. }
  destruct (vector_renamed_bind_fresh bound rename first second id value _ Hinjective Hagree Hid Efirst)
    as [actual [Eactual Hactual]].
  rewrite E in Eactual;inversion Eactual;subst actual;eexists;split;[exact Efirst|exact Hactual].
Qed.

Theorem vector_renamed_instruction_inverse : forall bound rename iw cfg context fuel run instruction renamed
    first second memory after final,
  check_execution_context iw context=Returned tt -> vector_renaming_injective bound rename ->
  vector_renamed_environment bound rename first second -> bounded_elementwise_instruction bound instruction ->
  vector_rename_instruction rename instruction=Some renamed ->
  eval_instruction_in_context iw cfg context fuel run renamed second memory=Returned (after,final) ->
  exists local,eval_instruction_in_context iw cfg context fuel run instruction first memory=Returned (local,final) /\
    vector_renamed_environment bound rename local after.
Proof.
  intros bound rename iw cfg context fuel run instruction renamed first second memory after final
    Hcontext Hinjective Hagree [ids [Eids Hids]] Erename E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-;
    cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed.
  all:inversion Hids as [|head tail Hhead Htail];subst.
  all:unfold eval_instruction_in_context in E|-*;rewrite Hcontext in E;rewrite Hcontext;
    cbn [bind_execution] in E|-*.
  - rewrite vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Hagree Htail) in E.
    destruct (lookup_scalars first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh second (rename result) (ScalarBinding value)) as [next|r| |r|r] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate;inversion E;subst after final.
    destruct (vector_inverse_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [local [Elocal Hlocal]].
    exists local;rewrite Elocal;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hview Hindices];subst.
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view) in E.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),vector_lookup_scalars_renamed,
      <-(bounded_lookup_scalars _ _ _ _ Hagree Hindices) in E.
    destruct (lookup_runtime_view first view) as [source|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory source args) as [value|r| |r|r];
      cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh second (rename result) value) as [next|r| |r|r] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate;inversion E;subst after final.
    destruct (vector_inverse_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [local [Elocal Hlocal]].
    exists local;rewrite Elocal;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hvalue Hindices];subst.
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view) in E.
    change (lookup_binding second (rename value)) with (lookup_binding (fun id=>second (rename id)) value) in E.
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hhead),<-(bounded_lookup_binding _ _ _ _ Hagree Hvalue),
      vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Hagree Hindices) in E.
    destruct (lookup_runtime_view first view) as [source|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_binding first value) as [binding|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory source args binding) as [next|r| |r|r];
      cbn [bind_execution] in E|-*;try discriminate;inversion E;subst after final.
    exists first;auto.
  - rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ Hagree Htail) in E.
    destruct (lookup_bindings first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh second (rename result) value) as [next|r| |r|r] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate;inversion E;subst after final.
    destruct (vector_inverse_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [local [Elocal Hlocal]].
    exists local;rewrite Elocal;cbn [bind_execution];auto.
Qed.

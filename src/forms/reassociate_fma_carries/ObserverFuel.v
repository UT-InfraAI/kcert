(** * A completed block observation is unchanged with more fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer ScopedPrefix.
Import ListNotations.

Lemma collect_more_fuel : forall {A} (first second:Z->execution_outcome (list A)) fuel more lower upper step result,
  (fuel<=more)%nat -> (forall index pieces,first index=Returned pieces -> second index=Returned pieces) ->
  fma_collect fuel first lower upper step=Returned result -> fma_collect more second lower upper step=Returned result.
Proof.
  intros A first second fuel;induction fuel as [|fuel IH];intros more lower upper step result Fuel Body Run.
  - cbn [fma_collect] in Run;destruct (Z.ltb lower upper) eqn:Less;[discriminate|].
    destruct more;cbn [fma_collect];rewrite Less;exact Run.
  - destruct more as [|more];[lia|].
    cbn [fma_collect] in Run|-*;destruct (Z.ltb lower upper);[|exact Run].
    destruct (first lower) as [head| | | |] eqn:Head;cbn [bind_execution] in Run;try discriminate.
    rewrite (Body _ _ Head);cbn [bind_execution].
    destruct (fma_collect fuel first (lower+step)%Z upper step) as [tail| | | |] eqn:Tail;cbn [bind_execution] in Run;try discriminate.
    rewrite (IH more _ _ _ tail ltac:(lia) Body Tail);exact Run.
Qed.

Theorem observe_block_more_fuel : forall iw cfg context fuel more shape env memory b terms,
  (fuel<=more)%nat ->
  fma_observe_block iw cfg context fuel shape env memory b=Returned terms ->
  fma_observe_block iw cfg context more shape env memory b=Returned terms.
Proof.
  intros iw cfg context fuel more shape env memory b terms Fuel Run;unfold fma_observe_block in Run|-*.
  destruct (bind_runtime_values _ _ _) as [local| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  destruct (eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) local memory) as [[rest [after state]]| | | |] eqn:Prefix;
    cbn [bind_execution] in Run;try discriminate.
  rewrite (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ Fuel Prefix);cbn [bind_execution].
  destruct (fma_loop_bounds iw after (shape_sub shape)) as [[[lower upper] step]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  eapply collect_more_fuel;[exact Fuel| |exact Run].
  intros index pieces Sub;unfold fma_observe_sub in Sub|-*.
  destruct (bind_runtime_values _ _ _) as [start| | | |];cbn [bind_execution] in Sub|-*;try discriminate.
  destruct (eval_instruction_prefix fuel iw cfg context (shape_term_prefix shape) start memory) as [[rest' [after' state']]| | | |] eqn:Term;
    cbn [bind_execution] in Sub;try discriminate.
  rewrite (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ Fuel Term);cbn [bind_execution];exact Sub.
Qed.

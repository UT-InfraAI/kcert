(** * Scoped SSA renaming of instruction lists, and more fuel for lists.
    A renamed list run in an agreeing environment and the same memory reaches
    the same memory and an agreeing environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax.
Import ListNotations.

(** Renaming facts for a list: those of the list closed by an empty yield. *)
Definition scoped_prefix scope rename instructions renamed :=
  scoped_structured_region scope rename (fma_region_of instructions YieldExit []) (fma_region_of renamed YieldExit []).
Theorem scoped_prefix_execution : forall instructions renamed fuel scope rename iw cfg context first second memory remaining local final,
  check_execution_context iw context=Returned tt -> scoped_renaming_injective scope rename ->
  scoped_renamed_environment scope rename first second -> scoped_prefix scope rename instructions renamed ->
  eval_instruction_prefix fuel iw cfg context instructions first memory=Returned (remaining,(local,final)) ->
  exists after,eval_instruction_prefix fuel iw cfg context renamed second memory=Returned (remaining,(after,final)) /\
    scoped_renamed_environment scope rename local after.
Proof.
  induction instructions as [|instruction following IH];intros renamed fuel scope rename iw cfg context first second memory remaining local final
    Context Injective Agree Related Run.
  - destruct renamed as [|other rest];cbn in Related;[|contradiction].
    cbn in Run|-*;inversion Run;subst;exists second;split;[reflexivity|exact Agree].
  - destruct renamed as [|other rest];cbn in Related;[contradiction|].
    destruct (scoped_structured_region_head _ _ _ _ _ _ Related) as [Head Tail].
    cbn [eval_instruction_prefix] in Run|-*;rewrite Context in Run|-*;cbn [bind_execution] in Run|-*.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
      as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    destruct (scoped_structured_instruction_execution scope rename iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      instruction other first second memory next state Context Injective Agree Head
      ltac:(intros e ts b r f s m vs n Rel Agr Ex;eapply scoped_structured_region_execution;eassumption) Step)
      as [after [Mapped Updated]].
    rewrite Mapped;cbn [bind_execution].
    eapply IH;eassumption.
Qed.
Theorem prefix_complete_more_fuel : forall instructions first_fuel second_fuel iw cfg context env memory remaining local final,
  (first_fuel<=second_fuel)%nat ->
  eval_instruction_prefix first_fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  eval_instruction_prefix second_fuel iw cfg context instructions env memory=Returned (remaining+(second_fuel-first_fuel),(local,final))%nat.
Proof.
  induction instructions as [|instruction following IH];intros first_fuel second_fuel iw cfg context env memory remaining local final Fuel Run;
    cbn [eval_instruction_prefix] in Run|-*.
  - inversion Run;subst;f_equal;f_equal;lia.
  - destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
    destruct first_fuel as [|first_fuel];[discriminate|].
    destruct second_fuel as [|second_fuel];[lia|].
    destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context) instruction env memory)
      as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    assert (Runner:completed_region_runner_refinement (eval_region_in_context first_fuel iw cfg context)
      (eval_region_in_context second_fuel iw cfg context)).
    { intros ? ? ? ? ? ? ? E;eapply region_complete_more_fuel;[|exact E];lia. }
    rewrite (instruction_complete_more_fuel iw cfg context first_fuel second_fuel _ _ instruction env memory next state
      ltac:(lia) Runner Step).
    cbn [bind_execution].
    replace (S second_fuel-S first_fuel)%nat with (second_fuel-first_fuel)%nat by lia.
    eapply IH;[lia|exact Run].
Qed.

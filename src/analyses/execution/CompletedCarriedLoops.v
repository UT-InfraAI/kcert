(** Complete executions with the same ordered controls are coupled by their
    actual component steps. Budgets may differ; no arithmetic law is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import readonly.ReadonlyPairedCarriedLoops.
Open Scope Z_scope.

Theorem completed_carried_loops_same_result{A}:forall source_fuel target_fuel iw check(first second:typed_loop_body A),
 (forall index values memory left first_final right second_final,
  first index values memory=Returned(left,first_final)->
  second index values memory=Returned(right,second_final)->left=right/\first_final=second_final)->
 forall index upper stride values memory left first_final right second_final,
 run_typed_for source_fuel iw check first index upper stride values memory=Returned(left,first_final)->
 run_typed_for target_fuel iw check second index upper stride values memory=Returned(right,second_final)->
 left=right/\first_final=second_final.
Proof.
 intros source_fuel;induction source_fuel as[|source_fuel IH];intros target_fuel iw check first second Same
  index upper stride values memory left first_final right second_final First Second;
 destruct target_fuel as[|target_fuel];cbn[run_typed_for]in First,Second.
 all:destruct(index<?upper)eqn:Active;try discriminate.
 all:try(injection First as <- <-;injection Second as <- <-;split;reflexivity).
 destruct(signed_index_rangeb iw(index+stride));[|discriminate].
 destruct(check_typed_region_result check(first index values memory))as[[first_values first_memory]|reason| |reason|reason]eqn:FirstStep;
 cbn[bind_execution]in First;try discriminate.
 destruct(check_typed_region_result check(second index values memory))as[[second_values second_memory]|reason| |reason|reason]eqn:SecondStep;
 cbn[bind_execution]in Second;try discriminate.
 destruct(checked_carried_result _ _ _ _ FirstStep)as[FirstActual FirstTypes].
 destruct(checked_carried_result _ _ _ _ SecondStep)as[SecondActual SecondTypes].
 destruct(Same _ _ _ _ _ _ _ FirstActual SecondActual)as[Values Memory];subst second_values second_memory.
 eapply IH;[exact Same|exact First|exact Second].
Qed.

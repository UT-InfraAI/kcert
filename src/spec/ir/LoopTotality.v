(** * Generic finite-loop admission rule.
    The body must preserve its checked invariant at every iteration.
    The rule makes no independence claim and permits dependent iterations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.

Definition loop_budget (iv upper:Z) : nat := Z.to_nat (Z.max 0 (upper-iv)).

Theorem run_typed_for_extensional : forall A fuel iw check
  (first second:typed_loop_body A) iv upper step values memory,
  (forall current carried state,first current carried state=second current carried state) ->
  run_typed_for fuel iw check first iv upper step values memory=
    run_typed_for fuel iw check second iv upper step values memory.
Proof.
  intros A fuel;induction fuel as [|fuel IH];intros;cbn [run_typed_for].
  - reflexivity.
  - destruct (iv <? upper);[|reflexivity].
    destruct (signed_index_rangeb iw (iv+step));[|reflexivity].
    rewrite H;unfold check_typed_region_result.
    destruct (second iv values memory) as [[next state]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
    destruct (check next);cbn [bind_execution];[apply IH;exact H|reflexivity].
Qed.

Theorem run_typed_for_total : forall A fuel iw check (body:typed_loop_body A)
  (invariant:list A->byte_memory->Prop) lower upper step iv values memory,
  0<step -> -scalar_half iw Index<=lower -> upper+step<=scalar_half iw Index ->
  lower<=iv -> (loop_budget iv upper<=fuel)%nat ->
  check values=true -> invariant values memory ->
  (forall current carried state,lower<=current<upper -> check carried=true -> invariant carried state ->
    exists next final,body current carried state=Returned (next,final) /\ check next=true /\ invariant next final) ->
  exists out final,run_typed_for fuel iw check body iv upper step values memory=Returned (out,final) /\
    check out=true /\ invariant out final.
Proof.
  intros A fuel;induction fuel as [|fuel IH];intros iw check body invariant lower upper step iv values memory
    Hstep Hlower Hupper Hiv Hfuel Htypes Hinv Hbody.
  all:destruct (Z.ltb iv upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive;unfold loop_budget in Hfuel;lia.
  - exists values,memory;cbn [run_typed_for];rewrite Eactive;auto.
  - apply Z.ltb_lt in Eactive.
    assert (Hrange:signed_index_rangeb iw (iv+step)=true).
    { apply signed_index_rangeb_spec;unfold signed_index_range;lia. }
    destruct (Hbody iv values memory ltac:(lia) Htypes Hinv) as [next [state [Ebody [Hnext Hstate]]]].
    assert (Hremaining:(loop_budget (iv+step) upper<=fuel)%nat).
    { unfold loop_budget in *;lia. }
    destruct (IH iw check body invariant lower upper step (iv+step) next state Hstep Hlower Hupper
      ltac:(lia) Hremaining Hnext Hstate Hbody) as [out [final [Eout [Hout Hfinal]]]].
    exists out,final;split;[|auto].
    cbn [run_typed_for];rewrite (proj2 (Z.ltb_lt _ _) Eactive),Hrange.
    unfold check_typed_region_result;rewrite Ebody;cbn [bind_execution];rewrite Hnext;exact Eout.
  - exists values,memory;cbn [run_typed_for];rewrite Eactive;auto.
Qed.

Theorem loop_budget_zero : forall iv upper,upper<=iv -> loop_budget iv upper=0%nat.
Proof. intros;unfold loop_budget;lia. Qed.
Theorem loop_budget_positive : forall iv upper,iv<upper -> (0<loop_budget iv upper)%nat.
Proof. intros;unfold loop_budget;lia. Qed.

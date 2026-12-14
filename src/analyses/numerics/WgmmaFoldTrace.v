(** A store-hook trace for one reduction owner. An event is the producer's
    output address and pre-epilogue word. Chunk boundaries may cut a fold
    anywhere. A recorded carry belongs to the end of that chunk. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
Import ListNotations.

Definition wfold_event := (nat * Z)%type.

Definition wfold_event_eq_dec (x y : wfold_event) : {x=y}+{x<>y}.
Proof. decide equality; [apply Z.eq_dec | apply Nat.eq_dec]. Defined.

Definition wfold_stream (order : list nat) (y : nat -> Z) :=
  map (fun i => (i, y i)) order.

Fixpoint wfold_trace {A} (step : A -> wfold_event -> A) (seed : A) (chunks : list (list wfold_event)) : list A :=
  match chunks with
  | [] => []
  | chunk :: rest =>
      let next := fold_left step chunk seed in
      next :: wfold_trace step next rest
  end.

Lemma wfold_trace_final : forall A (step : A -> wfold_event -> A) chunks seed,
  fold_left (fun _ next => next) (wfold_trace step seed chunks) seed =
  fold_left step (concat chunks) seed.
Proof.
  intros A step chunks. induction chunks as [|chunk rest IH]; intros seed; [reflexivity|].
  cbn [concat wfold_trace fold_left]. rewrite fold_left_app. apply IH.
Qed.

Definition wfold_check {A} (eqA : forall x y:A, {x=y}+{x<>y}) (step : A -> wfold_event -> A)
    seed order y chunks carries out : bool :=
  if list_eq_dec wfold_event_eq_dec (concat chunks) (wfold_stream order y) then
    if list_eq_dec eqA carries (wfold_trace step seed chunks) then
      if eqA out (fold_left (fun _ next => next) carries seed) then true else false
    else false
  else false.

Theorem wfold_check_spec : forall {A} eqA (step : A -> wfold_event -> A) seed order y chunks carries out,
  wfold_check eqA step seed order y chunks carries out = true <->
  concat chunks = wfold_stream order y /\
  carries = wfold_trace step seed chunks /\
  out = fold_left step (wfold_stream order y) seed.
Proof.
  intros. unfold wfold_check.
  destruct (list_eq_dec _ _ _) as [Events|]; [|intuition congruence].
  destruct (list_eq_dec _ _ _) as [->|]; [|intuition congruence].
  rewrite wfold_trace_final, Events. destruct (eqA _ _); intuition congruence.
Qed.

Theorem wfold_check_sound : forall {A} eqA (step : A -> wfold_event -> A) seed order y chunks carries out,
  wfold_check eqA step seed order y chunks carries out = true ->
  out = fold_left step (wfold_stream order y) seed.
Proof. intros. apply wfold_check_spec in H. tauto. Qed.

(** The downstream relation can use both the exact fold and the producer's
    per-word evidence. Only words actually consumed need a publication. *)
Theorem wfold_check_compose : forall {A} eqA (step : A -> wfold_event -> A) seed order y chunks carries out
    (published : nat -> Z -> Prop) (Q : A -> Prop),
  wfold_check eqA step seed order y chunks carries out = true ->
  (forall i v, In (i,v) (concat chunks) -> published i v) ->
  ((forall i, In i order -> published i (y i)) ->
    Q (fold_left step (wfold_stream order y) seed)) ->
  Q out.
Proof.
  intros A eqA step seed order y chunks carries out published Q Check Source Tail.
  apply wfold_check_spec in Check as [Events [_ ->]]. apply Tail.
  intros i Member. apply Source. rewrite Events. apply in_map_iff.
  exists i. auto.
Qed.

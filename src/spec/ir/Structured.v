(** * Shared typed structured results and byte-memory state
    Runtime semantics for the index-only, signed SCF baseline.
    Region callbacks have explicit input values, memory, and result contracts. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition typed_region_result (A : Type) := (list A * byte_memory)%type.

Definition check_typed_region_result {A : Type} (check : list A -> bool)
    (o : execution_outcome (typed_region_result A)) : execution_outcome (typed_region_result A) :=
  bind_execution o (fun '(values, memory) =>
    if check values then Returned (values, memory)
    else Unsupported "region result types or values").

Theorem check_typed_region_result_typed : forall (A : Type) (check : list A -> bool) o values memory,
  check_typed_region_result check o = Returned (values, memory) ->
  check values = true.
Proof.
  intros A check [ [vs m] |r| |r|r] values memory H; cbn in H; try discriminate.
  destruct (check vs) eqn:E; [|discriminate].
  inversion H; subst. exact E.
Qed.

Definition signed_index_range (iw : index_width) (z : Z) : Prop :=
  - scalar_half iw Index <= z < scalar_half iw Index.
Definition signed_index_rangeb (iw : index_width) (z : Z) : bool :=
  (- scalar_half iw Index <=? z) && (z <? scalar_half iw Index).

Lemma signed_index_rangeb_spec : forall iw z,
  signed_index_rangeb iw z = true <-> signed_index_range iw z.
Proof. intros. unfold signed_index_rangeb, signed_index_range. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Definition typed_loop_body (A : Type) := Z -> list A -> byte_memory -> execution_outcome (typed_region_result A).

Fixpoint run_typed_for {A : Type} (fuel : nat) (iw : index_width) (check : list A -> bool)
    (body : typed_loop_body A) (iv upper step : Z) (values : list A) (memory : byte_memory)
    : execution_outcome (typed_region_result A) :=
  if iv <? upper then
    match fuel with
    | O => Exhausted
    | S rest =>
        if signed_index_rangeb iw (iv + step) then
          bind_execution (check_typed_region_result check (body iv values memory))
            (fun '(next_values, next_memory) =>
              run_typed_for rest iw check body (iv + step) upper step next_values next_memory)
        else Undefined "loop induction update overflow"
    end
  else Returned (values, memory).

Definition eval_typed_for {A : Type} (fuel : nat) (iw : index_width) (check : list A -> bool)
    (body : typed_loop_body A) (lower upper step : scalar_value)
    (values : list A) (memory : byte_memory) : execution_outcome (typed_region_result A) :=
  if scalar_arguments_check iw [Index; Index; Index] [lower; upper; step] &&
     check values then
    match lower, upper, step with
    | Bits _ lo, Bits _ hi, Bits _ delta =>
        let s := signed_bits iw Index delta in
        if 0 <? s then
          run_typed_for fuel iw check body (signed_bits iw Index lo) (signed_bits iw Index hi) s values memory
        else Undefined "nonpositive loop step"
    | _, _, _ => Undefined "poison loop control"
    end
  else Unsupported "loop input types or values".

Definition eval_typed_if {A : Type} (iw : index_width) (check : list A -> bool) (condition : scalar_value)
    (yes no : byte_memory -> execution_outcome (typed_region_result A)) (memory : byte_memory)
    : execution_outcome (typed_region_result A) :=
  if scalar_arguments_check iw [Integer W1] [condition] then
    match condition with
    | Bits _ z => check_typed_region_result check (if z =? 0 then no memory else yes memory)
    | Poison _ => Undefined "poison branch condition"
    end
  else Unsupported "branch condition type or value".

Lemma run_typed_for_zero_iterations : forall (A : Type) (check : list A -> bool) fuel iw body iv upper step values memory,
  upper <= iv -> run_typed_for fuel iw check body iv upper step values memory = Returned (values, memory).
Proof. intros. unfold run_typed_for. destruct fuel; rewrite (proj2 (Z.ltb_ge _ _) H); reflexivity. Qed.

Lemma run_typed_for_exhausted : forall (A : Type) (check : list A -> bool) iw body iv upper step values memory,
  iv < upper -> run_typed_for 0 iw check body iv upper step values memory = Exhausted.
Proof. intros. cbn. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

Theorem run_typed_for_result_typed : forall (A : Type) (check : list A -> bool) fuel iw body iv upper step values memory out m',
  check values = true ->
  run_typed_for fuel iw check body iv upper step values memory = Returned (out, m') ->
  check out = true.
Proof.
  intros A check. induction fuel as [|fuel IH]; intros iw body iv upper step values memory out m' Hv H;
    cbn in H; destruct (iv <? upper); try (inversion H; subst; assumption); try discriminate.
  destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
  destruct (check_typed_region_result check (body iv values memory)) as [[vs m]|r| |r|r] eqn:E;
    cbn in H; try discriminate.
  eapply IH; [eapply check_typed_region_result_typed; exact E|exact H].
Qed.

Theorem eval_typed_for_result_typed : forall (A : Type) (check : list A -> bool) fuel iw body lower upper step values memory out m',
  eval_typed_for fuel iw check body lower upper step values memory = Returned (out, m') ->
  check out = true.
Proof.
  intros. unfold eval_typed_for in H.
  destruct (scalar_arguments_check iw [Index; Index; Index] [lower; upper; step] &&
    check values) eqn:E; [|discriminate].
  apply Bool.andb_true_iff in E as [_ Ev].
  destruct lower, upper, step; try discriminate.
  destruct (0 <? signed_bits iw Index bits1); [|discriminate].
  eapply run_typed_for_result_typed; eassumption.
Qed.

Theorem eval_typed_if_result_typed : forall (A : Type) (check : list A -> bool) iw condition yes no memory out m',
  eval_typed_if iw check condition yes no memory = Returned (out, m') ->
  check out = true.
Proof.
  intros. unfold eval_typed_if in H.
  destruct (scalar_arguments_check iw [Integer W1] [condition]); [|discriminate].
  destruct condition; [|discriminate]. eapply check_typed_region_result_typed. exact H.
Qed.

Lemma eval_typed_if_true : forall (A : Type) (check : list A -> bool) iw yes no memory,
  eval_typed_if iw check (Bits (Integer W1) 1) yes no memory = check_typed_region_result check (yes memory).
Proof. intros. destruct iw; reflexivity. Qed.

Lemma eval_typed_if_false : forall (A : Type) (check : list A -> bool) iw yes no memory,
  eval_typed_if iw check (Bits (Integer W1) 0) yes no memory = check_typed_region_result check (no memory).
Proof. intros. destruct iw; reflexivity. Qed.

(** Framing can be instantiated with byte observations or allocation invariants. *)
Theorem run_typed_for_preserves_memory_predicate : forall (A : Type) (check : list A -> bool) fuel iw body P iv upper step values memory out m',
  (forall i vs m ys n, P m -> body i vs m = Returned (ys, n) -> P n) ->
  P memory -> run_typed_for fuel iw check body iv upper step values memory = Returned (out, m') -> P m'.
Proof.
  intros A check. induction fuel as [|fuel IH]; intros iw body P iv upper step values memory out m' Hb Hp H;
    cbn in H; destruct (iv <? upper); try (inversion H; subst; assumption); try discriminate.
  destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
  unfold check_typed_region_result in H.
  destruct (body iv values memory) as [[vs m]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (check vs); cbn in H; [|discriminate].
  eapply IH; [exact Hb|eapply Hb; eassumption|exact H].
Qed.

(** A sufficient finite bound. Body termination and representability are premises. *)
Theorem run_typed_for_bounded_total : forall (A : Type) (check : list A -> bool) fuel iw body iv upper step values memory,
  0 < step -> upper <= iv + Z.of_nat fuel * step ->
  (forall k, (k <= fuel)%nat -> signed_index_range iw (iv + Z.of_nat k * step)) ->
  check values = true ->
  (forall i vs m, check vs = true ->
    exists ys n, body i vs m = Returned (ys, n) /\ check ys = true) ->
  exists out m', run_typed_for fuel iw check body iv upper step values memory = Returned (out, m').
Proof.
  intros A check. induction fuel as [|fuel IH]; intros iw body iv upper step values memory Hs Hbound Hr Hv Hb.
  - exists values, memory. apply run_typed_for_zero_iterations. cbn in Hbound. lia.
  - cbn. destruct (iv <? upper) eqn:E.
    + assert (Hnext : signed_index_rangeb iw (iv + step) = true).
      { apply signed_index_rangeb_spec. specialize (Hr 1%nat ltac:(lia)).
        change (signed_index_range iw (iv + 1 * step)) in Hr. rewrite Z.mul_1_l in Hr. exact Hr. }
      rewrite Hnext. destruct (Hb iv values memory Hv) as [ys [n [Eb Ey]]].
      unfold check_typed_region_result. rewrite Eb. cbn. rewrite Ey. cbn.
      apply IH; try assumption.
      * rewrite Nat2Z.inj_succ in Hbound. lia.
      * intros k Hk. specialize (Hr (S k) ltac:(lia)). rewrite Nat2Z.inj_succ in Hr.
        replace (iv + step + Z.of_nat k * step) with (iv + (Z.of_nat k + 1) * step) by ring. exact Hr.
    + exists values, memory. reflexivity.
Qed.

(** Scalar entry points specialize the shared controller. *)
Definition region_result := typed_region_result scalar_value.
Definition check_region_result iw types := @check_typed_region_result scalar_value (scalar_arguments_check iw types).
Definition loop_body := typed_loop_body scalar_value.
Definition run_for fuel iw types := @run_typed_for scalar_value fuel iw (scalar_arguments_check iw types).
Definition eval_for fuel iw types := @eval_typed_for scalar_value fuel iw (scalar_arguments_check iw types).
Definition eval_if iw types := @eval_typed_if scalar_value iw (scalar_arguments_check iw types).
Theorem check_region_result_typed : forall iw types o values memory,
  check_region_result iw types o = Returned (values, memory) ->
  scalar_arguments_check iw types values = true.
Proof. intros. eapply check_typed_region_result_typed; eassumption. Qed.

Theorem run_for_zero_iterations : forall fuel iw types body iv upper step values memory,
  upper <= iv -> run_for fuel iw types body iv upper step values memory = Returned (values, memory).
Proof. intros. eapply run_typed_for_zero_iterations; eassumption. Qed.

Theorem run_for_exhausted : forall iw types body iv upper step values memory,
  iv < upper -> run_for 0 iw types body iv upper step values memory = Exhausted.
Proof. intros. eapply run_typed_for_exhausted; eassumption. Qed.

Theorem run_for_result_typed : forall fuel iw types body iv upper step values memory out m',
  scalar_arguments_check iw types values = true ->
  run_for fuel iw types body iv upper step values memory = Returned (out, m') ->
  scalar_arguments_check iw types out = true.
Proof. intros. eapply run_typed_for_result_typed; eassumption. Qed.

Theorem eval_for_result_typed : forall fuel iw types body lower upper step values memory out m',
  eval_for fuel iw types body lower upper step values memory = Returned (out, m') ->
  scalar_arguments_check iw types out = true.
Proof. intros. eapply eval_typed_for_result_typed; eassumption. Qed.

Theorem eval_if_result_typed : forall iw types condition yes no memory out m',
  eval_if iw types condition yes no memory = Returned (out, m') ->
  scalar_arguments_check iw types out = true.
Proof. intros. eapply eval_typed_if_result_typed; eassumption. Qed.

Theorem eval_if_true : forall iw types yes no memory,
  eval_if iw types (Bits (Integer W1) 1) yes no memory = check_region_result iw types (yes memory).
Proof. intros. eapply eval_typed_if_true; eassumption. Qed.

Theorem eval_if_false : forall iw types yes no memory,
  eval_if iw types (Bits (Integer W1) 0) yes no memory = check_region_result iw types (no memory).
Proof. intros. eapply eval_typed_if_false; eassumption. Qed.

Theorem run_for_preserves_memory_predicate : forall fuel iw types body P iv upper step values memory out m',
  (forall i vs m ys n, P m -> body i vs m = Returned (ys, n) -> P n) ->
  P memory -> run_for fuel iw types body iv upper step values memory = Returned (out, m') -> P m'.
Proof. intros. eapply run_typed_for_preserves_memory_predicate; eassumption. Qed.

Theorem run_for_bounded_total : forall fuel iw types body iv upper step values memory,
  0 < step -> upper <= iv + Z.of_nat fuel * step ->
  (forall k, (k <= fuel)%nat -> signed_index_range iw (iv + Z.of_nat k * step)) ->
  scalar_arguments_check iw types values = true ->
  (forall i vs m, scalar_arguments_check iw types vs = true ->
    exists ys n, body i vs m = Returned (ys, n) /\ scalar_arguments_check iw types ys = true) ->
  exists out m', run_for fuel iw types body iv upper step values memory = Returned (out, m').
Proof. intros. eapply run_typed_for_bounded_total; eassumption. Qed.

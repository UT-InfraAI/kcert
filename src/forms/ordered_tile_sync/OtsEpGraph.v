(** * The scalar epilogue graph of the ordered tile sync candidate (#1700).

    An epilogue maps the accumulator [acc] of an output and one word [bias]
    of a read-only caller view (read at an index of the output's row) to the
    published word, through a straight-line graph of strict Binary32
    operations: [arith.addf], [subf], [mulf], [divf] (nearest even),
    [math.fma], [arith.cmpf] and [arith.select]. Operands are the
    accumulator, the bias word, a Binary32 literal of the plan, or an
    earlier result; a select's condition is an earlier comparison. The
    published word is the last result.

    [ote_word] is the graph's word, computed with the very word functions of
    the ordered machines ([gt_binary_word], [gt_fma_word]) and the IR's
    comparison ([floating_compute_compare]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope Z_scope.

Inductive ote_operand := OteAcc | OteBias | OteLit (k : nat) | OteTmp (k : nat).

Inductive ote_op :=
  | OteBinary (op : floating_compute_binary_operation) (a b : ote_operand)
  | OteFma (a b c : ote_operand)
  | OteCompare (predicate : floating_predicate) (a b : ote_operand)
  | OteSelect (condition : nat) (a b : ote_operand).

(** The epilogue of a plan: its graph, its literals, and the extent of the
    read-only view it reads. *)
Record ots_ep_plan := {
  ote_graph : list ote_op;
  ote_lits : list Z;
  ote_bias_extent : Z
}.

(** ** Word semantics *)
Inductive ote_value := OvWord (w : Z) | OvFlag (b : bool).

Definition ote_compare predicate a b : bool :=
  match floating_compute_compare Binary32 predicate a b with Some true => true | _ => false end.

Definition ote_value_word (v : ote_value) : Z := match v with OvWord w => w | OvFlag _ => 0 end.
Definition ote_value_flag (v : ote_value) : bool := match v with OvFlag b => b | OvWord _ => false end.

Section Words.
Variables (acc bias : Z) (lits : list Z).

Definition ote_arg (temps : list ote_value) (o : ote_operand) : Z :=
  match o with
  | OteAcc => acc
  | OteBias => bias
  | OteLit k => nth k lits 0
  | OteTmp k => ote_value_word (nth k temps (OvWord 0))
  end.

Definition ote_step (temps : list ote_value) (op : ote_op) : ote_value :=
  match op with
  | OteBinary code a b => OvWord (gt_binary_word code (ote_arg temps a) (ote_arg temps b))
  | OteFma a b c => OvWord (gt_fma_word (ote_arg temps a) (ote_arg temps b) (ote_arg temps c))
  | OteCompare predicate a b => OvFlag (ote_compare predicate (ote_arg temps a) (ote_arg temps b))
  | OteSelect condition a b =>
      OvWord (if ote_value_flag (nth condition temps (OvWord 0)) then ote_arg temps a else ote_arg temps b)
  end.

Fixpoint ote_eval (temps : list ote_value) (ops : list ote_op) : list ote_value :=
  match ops with
  | [] => temps
  | op :: rest => ote_eval (temps ++ [ote_step temps op]) rest
  end.
End Words.

(** The published word of an output with accumulator [acc] and view word [bias]. *)
Definition ote_word (ep : ots_ep_plan) (acc bias : Z) : Z :=
  ote_value_word (last (ote_eval acc bias (ote_lits ep) [] (ote_graph ep)) (OvWord acc)).

Lemma ote_eval_app : forall acc bias lits temps first second,
  ote_eval acc bias lits temps (first ++ second) =
  ote_eval acc bias lits (ote_eval acc bias lits temps first) second.
Proof.
  intros acc bias lits temps first; revert temps; induction first as [|op rest IH]; intros temps second;
    [reflexivity | cbn [app ote_eval]; apply IH].
Qed.

Lemma ote_eval_length : forall acc bias lits ops temps,
  length (ote_eval acc bias lits temps ops) = (length temps + length ops)%nat.
Proof.
  intros acc bias lits ops; induction ops as [|op rest IH]; intros temps; cbn [ote_eval length];
    [lia | rewrite IH, length_app; cbn [length]; lia].
Qed.

Lemma ote_eval_prefix : forall acc bias lits ops temps k,
  (k < length temps)%nat -> nth k (ote_eval acc bias lits temps ops) (OvWord 0) = nth k temps (OvWord 0).
Proof.
  intros acc bias lits ops; induction ops as [|op rest IH]; intros temps k Hk; cbn [ote_eval]; [reflexivity|].
  rewrite IH by (rewrite length_app; cbn [length]; lia).
  rewrite app_nth1 by exact Hk; reflexivity.
Qed.

(** The [k]-th result of a graph. *)
Lemma ote_eval_nth : forall acc bias lits ops k,
  (k < length ops)%nat ->
  nth k (ote_eval acc bias lits [] ops) (OvWord 0) =
  ote_step acc bias lits (ote_eval acc bias lits [] (firstn k ops)) (nth k ops (OteSelect 0 OteAcc OteAcc)).
Proof.
  intros acc bias lits ops k Hk.
  rewrite <- (firstn_skipn k ops) at 1.
  rewrite ote_eval_app.
  remember (skipn k ops) as rest eqn:Rest.
  destruct rest as [|op more].
  - exfalso; assert (length (skipn k ops) = 0%nat) by (rewrite <- Rest; reflexivity).
    rewrite length_skipn in H; lia.
  - assert (Nth : nth k ops (OteSelect 0 OteAcc OteAcc) = op).
    { rewrite <- (firstn_skipn k ops), <- Rest, app_nth2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l, Nat.sub_diag by lia; reflexivity. }
    rewrite Nth; cbn [ote_eval].
    rewrite ote_eval_prefix by (rewrite length_app, ote_eval_length, length_firstn; cbn [length]; lia).
    rewrite app_nth2 by (rewrite ote_eval_length, length_firstn; cbn [length]; lia).
    rewrite ote_eval_length, length_firstn; cbn [length]; rewrite Nat.min_l, Nat.add_0_l, Nat.sub_diag by lia; reflexivity.
Qed.

(** ** Well-formedness *)
Definition ote_word_op (op : ote_op) : bool :=
  match op with OteCompare _ _ _ => false | _ => true end.

Definition ote_raw_okb (w : Z) : bool := (0 <=? w) && (w <? 2 ^ 32).

(** At position [k] of a graph: operands name the accumulator, the view word,
    a literal, or an earlier word result; a condition names an earlier
    comparison. *)
Definition ote_operand_okb (nlits : nat) (prefix : list ote_op) (o : ote_operand) : bool :=
  match o with
  | OteAcc | OteBias => true
  | OteLit k => Nat.ltb k nlits
  | OteTmp k => Nat.ltb k (length prefix) && ote_word_op (nth k prefix (OteCompare FloatAlwaysFalse OteAcc OteAcc))
  end.

Definition ote_op_okb (nlits : nat) (prefix : list ote_op) (op : ote_op) : bool :=
  match op with
  | OteBinary _ a b | OteCompare _ a b => ote_operand_okb nlits prefix a && ote_operand_okb nlits prefix b
  | OteFma a b c => ote_operand_okb nlits prefix a && ote_operand_okb nlits prefix b && ote_operand_okb nlits prefix c
  | OteSelect condition a b =>
      Nat.ltb condition (length prefix) &&
      negb (ote_word_op (nth condition prefix (OteBinary ComputeAdd OteAcc OteAcc))) &&
      ote_operand_okb nlits prefix a && ote_operand_okb nlits prefix b
  end.

Fixpoint ote_graph_okb (nlits : nat) (prefix ops : list ote_op) : bool :=
  match ops with
  | [] => true
  | op :: rest => ote_op_okb nlits prefix op && ote_graph_okb nlits (prefix ++ [op]) rest
  end.

(** The plan's checked epilogue: a nonempty graph of at most 16 operations
    whose last result is a word, at most 16 valid Binary32 literals. *)
Definition ote_okb (ep : ots_ep_plan) : bool :=
  ote_graph_okb (length (ote_lits ep)) [] (ote_graph ep) &&
  Nat.ltb 0 (length (ote_graph ep)) && Nat.leb (length (ote_graph ep)) 16 &&
  ote_word_op (last (ote_graph ep) (OteCompare FloatAlwaysFalse OteAcc OteAcc)) &&
  Nat.leb (length (ote_lits ep)) 16 && forallb ote_raw_okb (ote_lits ep).

Lemma ote_graph_okb_app : forall nlits prefix first second,
  ote_graph_okb nlits prefix (first ++ second) = true ->
  ote_graph_okb nlits prefix first = true /\ ote_graph_okb nlits (prefix ++ first) second = true.
Proof.
  intros nlits prefix first; revert prefix; induction first as [|op rest IH]; intros prefix second Ok;
    cbn [app ote_graph_okb] in *; [rewrite app_nil_r; split; [reflexivity | exact Ok]|].
  apply andb_true_iff in Ok as [Op Rest]; destruct (IH _ _ Rest) as [R1 R2].
  rewrite Op, R1; split; [reflexivity|]; rewrite <- app_assoc in R2; exact R2.
Qed.

(** The operation at position [k] is checked against the graph's first [k] operations. *)
Lemma ote_graph_okb_nth : forall nlits ops k,
  ote_graph_okb nlits [] ops = true -> (k < length ops)%nat ->
  ote_op_okb nlits (firstn k ops) (nth k ops (OteSelect 0 OteAcc OteAcc)) = true.
Proof.
  intros nlits ops k Ok Hk.
  rewrite <- (firstn_skipn k ops) in Ok.
  destruct (ote_graph_okb_app _ _ _ _ Ok) as [_ Rest].
  remember (skipn k ops) as rest eqn:R; destruct rest as [|op more].
  - assert (length (skipn k ops) = 0%nat) by (rewrite <- R; reflexivity); rewrite length_skipn in H; lia.
  - cbn [ote_graph_okb app] in Rest; apply andb_true_iff in Rest as [Op _].
    assert (Nth : nth k ops (OteSelect 0 OteAcc OteAcc) = op).
    { rewrite <- (firstn_skipn k ops), <- R, app_nth2 by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l, Nat.sub_diag by lia; reflexivity. }
    rewrite Nth; exact Op.
Qed.

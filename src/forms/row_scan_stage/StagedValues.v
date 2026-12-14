(** * FP32 values of the row scan.
    Every value is the raw bits of an FP32 number. The scan of a row folds the
    source's binary operation over the row's elements, starting from the source's
    initial value; the source and the staged candidate apply the same operation to
    the same operands in the same order. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingValue FloatingMode FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes RuntimeBinding.
From Kcert.Forms.row_scan_stage Require Import StagedStructured StagedSteps.
Import ListNotations.
Open Scope Z_scope.

Definition fb raw := FloatingBinding (FloatBits Binary32 raw).
Definition raw_ok raw := 0<=raw<2^32.

Lemma raw_ok_valid : forall raw,raw_ok raw -> floating_raw_valid Binary32 raw.
Proof. intros raw Range;unfold floating_raw_valid;change (floating_capacity Binary32) with (2^32);exact Range. Qed.
Lemma valid_raw_ok : forall raw,floating_raw_valid Binary32 raw -> raw_ok raw.
Proof. intros raw Range;unfold floating_raw_valid in Range;change (floating_capacity Binary32) with (2^32) in Range;exact Range. Qed.
Lemma raw_ok_validb : forall raw,raw_ok raw -> floating_raw_validb Binary32 raw=true.
Proof. intros raw Range;apply floating_raw_validb_spec,raw_ok_valid,Range. Qed.

(** The flat position of a row's scan position: the identity, or the mirror within its row for
    a reverse scan. The scans fold the source operation over [input_raw (mirror g)]. *)
Definition mirror (shape:staged_shape) (g:Z) := (g/shape_columns shape)*shape_columns shape+s_flip shape (g mod shape_columns shape).

Lemma mirror_row : forall shape row column,0<=column<shape_columns shape ->
  mirror shape (row*shape_columns shape+column)=row*shape_columns shape+s_flip shape column.
Proof.
  intros shape row column Range;unfold mirror.
  assert (Div:(row*shape_columns shape+column)/shape_columns shape=row).
  { rewrite Z.add_comm,Z.div_add by lia;rewrite Z.div_small by lia;lia. }
  assert (Mod:(row*shape_columns shape+column) mod shape_columns shape=column).
  { rewrite Z.add_comm,Z.mod_add by lia;apply Z.mod_small;lia. }
  rewrite Div,Mod;reflexivity.
Qed.
Lemma s_flip_range : forall shape column,0<=column<shape_columns shape -> 0<=s_flip shape column<shape_columns shape.
Proof. intros shape column Range;unfold s_flip;destruct (shape_reverse shape);lia. Qed.
Lemma s_flip_involutive : forall shape column,s_flip shape (s_flip shape column)=column.
Proof. intros shape column;unfold s_flip;destruct (shape_reverse shape);lia. Qed.
Lemma mirror_involutive : forall shape g,0<shape_columns shape -> mirror shape (mirror shape g)=g.
Proof.
  intros shape g Columns;pose proof (Z.mod_pos_bound g (shape_columns shape) Columns) as Mod.
  unfold mirror at 2;rewrite mirror_row by (apply s_flip_range;exact Mod).
  rewrite s_flip_involutive;rewrite Z.mul_comm;symmetry;apply Z.div_mod;lia.
Qed.
Lemma mirror_rows : forall shape g,0<shape_columns shape -> mirror shape g/shape_columns shape=g/shape_columns shape.
Proof.
  intros shape g Columns;pose proof (Z.mod_pos_bound g (shape_columns shape) Columns) as Mod;unfold mirror.
  rewrite Z.add_comm,Z.div_add by lia;rewrite Z.div_small by (apply s_flip_range;exact Mod);lia.
Qed.
Lemma mirror_columns : forall shape g,0<shape_columns shape -> mirror shape g mod shape_columns shape=s_flip shape (g mod shape_columns shape).
Proof.
  intros shape g Columns;pose proof (Z.mod_pos_bound g (shape_columns shape) Columns) as Mod;unfold mirror.
  rewrite Z.add_comm,Z.mod_add by lia;apply Z.mod_small,s_flip_range;exact Mod.
Qed.

(** Byte [r] of a little-endian 32-bit word. *)
Definition word_byte (word r:Z) := Z.land (Z.shiftr word (8*r)) 255.

Section Values.
Variable shape:staged_shape.
Variable input_raw:Z->Z.

Definition op_arguments acc x := if shape_acc_first shape then [fb acc;fb x] else [fb x;fb acc].
Definition op_raw acc x :=
  match binary_result (shape_operation shape) (op_arguments acc x) with FloatingBinding (FloatBits Binary32 r)=>r | _=>0 end.
Definition scan_raw base (count:nat) :=
  fold_left (fun acc column=>op_raw acc (input_raw (base+Z.of_nat column))) (seq 0 count) (shape_initial_bits shape).

(** How many elements precede a scanned cell's stored value: the inclusive scan stores the
    result of the cell's own element, the exclusive scan the carry before it. *)
Definition stored_count (count:nat) := if shape_exclusive shape then count else S count.

(** The masked element: the input word times the converted mask byte, with the source's operations. *)
Definition weight_raw (byte:Z) :=
  match eval_floating Index64 (shape_weight shape) [ScalarBinding (Bits (Integer W32) byte)] with
  | Returned (FloatingBinding (FloatBits Binary32 r))=>r | _=>0 end.
Definition product_raw (x weight:Z) :=
  match binary_result (shape_product shape) [fb x;fb weight] with FloatingBinding (FloatBits Binary32 r)=>r | _=>0 end.
Definition masked_raw (x word r:Z) := product_raw x (weight_raw (word_byte word r)).
(** The element a scan folds at flat position [g], from the input words and the mask words. *)
Definition scan_input (word mask_word:Z->Z) (g:Z) :=
  if shape_masked shape then masked_raw (word g) (mask_word (g/4)) (g mod 4) else word (mirror shape g).

Lemma scan_raw_zero : forall base,scan_raw base 0=shape_initial_bits shape.
Proof. reflexivity. Qed.
Lemma scan_raw_succ : forall base count,scan_raw base (S count)=op_raw (scan_raw base count) (input_raw (base+Z.of_nat count)).
Proof. intros base count;unfold scan_raw;rewrite seq_S,fold_left_app;reflexivity. Qed.

Lemma floating_result_raw_ok : forall operation args raw,floating_operation_result operation=FloatingType Binary32 ->
  eval_floating Index64 operation args=Returned (FloatingBinding (FloatBits Binary32 raw)) -> raw_ok raw.
Proof.
  intros operation args raw Result Eval;pose proof (eval_floating_return_typed _ _ _ _ Eval) as Typed.
  rewrite Result in Typed;cbn [runtime_binding_check floating_value_format floating_value_validb] in Typed.
  apply Bool.andb_true_iff in Typed as [_ Valid];apply valid_raw_ok,floating_raw_validb_spec,Valid.
Qed.
Lemma weight_raw_ok : forall byte,raw_ok (weight_raw byte).
Proof.
  intros byte;unfold weight_raw;destruct (eval_floating _ _ _) as [value| | | |] eqn:Eval;try (unfold raw_ok;lia).
  destruct value as [|view|[[| | | |] raw|format]|format view];try (unfold raw_ok;lia).
  exact (floating_result_raw_ok (shape_weight shape) _ _ eq_refl Eval).
Qed.
Lemma product_raw_ok : forall x weight,raw_ok (product_raw x weight).
Proof.
  intros x weight;unfold product_raw,binary_result;destruct (eval_floating _ _ _) as [value| | | |] eqn:Eval;try (unfold raw_ok;lia).
  destruct value as [|view|[[| | | |] raw|format]|format view];try (unfold raw_ok;lia).
  exact (floating_result_raw_ok (shape_product shape) _ _ eq_refl Eval).
Qed.
Lemma scan_input_ok : forall word mask_word,(forall g,raw_ok (word g)) -> forall g,raw_ok (scan_input word mask_word g).
Proof. intros word mask_word Words g;unfold scan_input,masked_raw;destruct (shape_masked shape);[apply product_raw_ok|apply Words]. Qed.

Lemma scan_input_unmasked : forall word mask_word g,shape_masked shape=false -> scan_input word mask_word g=word (mirror shape g).
Proof. intros word mask_word g Unmasked;unfold scan_input;rewrite Unmasked;reflexivity. Qed.

Section Binary.
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.

Theorem op_raw_exact : forall acc x,raw_ok acc -> raw_ok x ->
  eval_floating Index64 (shape_operation shape) (op_arguments acc x)=Returned (fb (op_raw acc x)) /\ raw_ok (op_raw acc x).
Proof.
  intros acc x Acc X;rewrite operation;unfold op_raw,op_arguments,fb;rewrite operation.
  destruct (shape_acc_first shape).
  - destruct (binary_result_exact mode code acc x (raw_ok_valid _ Acc) (raw_ok_valid _ X)) as [raw [Valid [Eval Result]]].
    rewrite Eval,Result;split;[reflexivity|apply valid_raw_ok,Valid].
  - destruct (binary_result_exact mode code x acc (raw_ok_valid _ X) (raw_ok_valid _ Acc)) as [raw [Valid [Eval Result]]].
    rewrite Eval,Result;split;[reflexivity|apply valid_raw_ok,Valid].
Qed.

Hypothesis inputs:forall g,raw_ok (input_raw g).
Hypothesis initial:raw_ok (shape_initial_bits shape).
Theorem scan_raw_ok : forall base count,raw_ok (scan_raw base count).
Proof.
  intros base count;induction count as [|count IH];[exact initial|].
  rewrite scan_raw_succ;exact (proj2 (op_raw_exact _ _ IH (inputs _))).
Qed.
End Binary.
End Values.

Lemma scan_raw_ext : forall shape first second,(forall g,first g=second g) ->
  forall base count,scan_raw shape first base count=scan_raw shape second base count.
Proof.
  intros shape first second Same base count;induction count as [|count IH];[reflexivity|].
  rewrite !scan_raw_succ,IH,Same;reflexivity.
Qed.

(** * The counted loop [for t = 0 to T step 1] of a persistent kernel

    [phase_obligations] asks for the bounds facts of the persistent loop ([ob_bounds], [ob_trip],
    [ob_trip_positive], [ob_range], [ob_phase_op], [ob_entry], [ob_step_positive]). For the loop every persistent
    kernel of the RNN family emits, lower [0], upper [T] and step [1] as index constants, and the phase launch's
    induction constant [t := G], they hold whenever [0 < T < 2^31 - 1], in both index widths.
    [counted_phase_op iw G] is the index constant [G mod 2^bits]; only [G < T] is ever emitted. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome Structured.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Interleaving.
From Kcert.Analyses Require Import grid.GridStructure.
Import ListNotations.
Local Open Scope Z_scope.

Definition index_constant (z : Z) : scalar_operation :=
  {| scalar_instruction := Constant z; scalar_operands := []; scalar_result := Index; scalar_properties := [] |}.

Definition counted_phase_op (iw : index_width) (G : nat) : scalar_operation :=
  index_constant (normalize_bits iw Index (Z.of_nat G)).

Lemma index_half_bound : forall iw, 2 ^ 31 <= scalar_half iw Index.
Proof. intros [|]; cbn; lia. Qed.

Lemma index_modulus_half : forall iw, scalar_modulus iw Index = 2 * scalar_half iw Index.
Proof. intros [|]; reflexivity. Qed.

Lemma eval_index_constant : forall iw z, 0 <= z < scalar_modulus iw Index ->
  eval_scalar iw (index_constant z) [] = Returned (make_bits iw Index z).
Proof.
  intros iw z Range.
  assert (Lit : value_wfb iw (Bits Index z) = true).
  { unfold value_wfb; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
  unfold eval_scalar, validate_scalar_operation, literal_check, index_constant;
    cbn [scalar_instruction scalar_operands scalar_result scalar_properties scalar_shape_check properties_check andb].
  rewrite Lit; reflexivity.
Qed.

Lemma normalize_small : forall iw z, 0 <= z < 2 ^ 31 -> normalize_bits iw Index z = z.
Proof.
  intros iw z Range; unfold normalize_bits; rewrite Z.mod_small; [reflexivity|].
  pose proof (index_half_bound iw); rewrite index_modulus_half; lia.
Qed.

Lemma signed_small : forall iw z, 0 <= z < 2 ^ 31 -> signed_bits iw Index z = z.
Proof.
  intros iw z Range; unfold signed_bits; rewrite normalize_small by exact Range.
  pose proof (index_half_bound iw); destruct (Z.geb_spec z (scalar_half iw Index)); lia.
Qed.

Lemma eval_counted_phase_op : forall iw G,
  eval_scalar iw (counted_phase_op iw G) [] = Returned (make_bits iw Index (0 + Z.of_nat G * 1)).
Proof.
  intros iw G; unfold counted_phase_op.
  assert (Pos : 0 < scalar_modulus iw Index) by (unfold scalar_modulus; lia).
  rewrite eval_index_constant by (unfold normalize_bits; apply Z.mod_pos_bound; exact Pos).
  unfold make_bits, normalize_bits; rewrite Z.mod_mod by lia; do 3 f_equal; lia.
Qed.

Section Counted.
Variables (spec : persistent_spec) (settings : interleaving_settings) (T : Z).
Local Notation iw := (launch_index_width (settings_limits settings)).
Hypothesis Lower : persistent_lower_operation spec = index_constant 0.
Hypothesis Upper : persistent_upper_operation spec = index_constant T.
Hypothesis Step : persistent_step_operation spec = index_constant 1.
Hypothesis Range : 0 < T < 2 ^ 31 - 1.

Lemma eval_small : forall z, 0 <= z < 2 ^ 31 -> eval_scalar iw (index_constant z) [] = Returned (make_bits iw Index z).
Proof.
  intros z R; apply eval_index_constant; pose proof (index_half_bound iw); rewrite index_modulus_half; lia.
Qed.


Theorem counted_bounds : persistent_bounds spec settings = Some (0, T, 1).
Proof.
  unfold persistent_bounds; rewrite Lower, Upper, Step, !eval_small by lia; unfold make_bits.
  rewrite !normalize_small, !signed_small by lia; reflexivity.
Qed.

Theorem counted_trip : forall G : nat, (G < Z.to_nat T)%nat <-> 0 + Z.of_nat G * 1 < T.
Proof. intros G; split; intros H; lia. Qed.

Theorem counted_trip_positive : (0 < Z.to_nat T)%nat.
Proof. lia. Qed.

Theorem counted_range : forall G : nat, (G < Z.to_nat T)%nat -> signed_index_rangeb iw (0 + (Z.of_nat G + 1) * 1) = true.
Proof.
  intros G Lt; apply signed_index_rangeb_spec; unfold signed_index_range.
  pose proof (index_half_bound iw); lia.
Qed.

Theorem counted_entry : exists vl vu vs,
  eval_scalar iw (persistent_lower_operation spec) [] = Returned vl /\
  eval_scalar iw (persistent_upper_operation spec) [] = Returned vu /\
  eval_scalar iw (persistent_step_operation spec) [] = Returned vs /\
  scalar_arguments_check iw [Index; Index; Index] [vl; vu; vs] = true.
Proof.
  rewrite Lower, Upper, Step; exists (make_bits iw Index 0), (make_bits iw Index T), (make_bits iw Index 1).
  rewrite !eval_small by lia; split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  unfold make_bits; rewrite !normalize_small by lia; cbn [scalar_arguments_check value_type value_wfb scalar_type_eqb].
  pose proof (index_half_bound iw); pose proof (index_modulus_half iw).
  repeat (apply andb_true_intro; split); try (apply Z.leb_le; lia); try (apply Z.ltb_lt; lia); reflexivity.
Qed.
End Counted.

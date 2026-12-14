(** * Safe addresses for a dilated padded window.
    A bounded remainder supplies an in-view address even at padded positions.
    Selection discards that load when the mathematical index is outside the
    input. The existing instruction admission proves the actual MLIR loads. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
Open Scope Z_scope.

Definition window_index position stride padding lane dilation :=
  position*stride-padding+lane*dilation.
Definition window_biased_index length position stride padding lane dilation :=
  position*stride+lane*dilation+(length-padding).
Definition window_safe_address length position stride padding lane dilation :=
  window_biased_index length position stride padding lane dilation mod length.
Definition window_validb length position stride padding lane dilation :=
  (length<=?window_biased_index length position stride padding lane dilation) &&
  (window_biased_index length position stride padding lane dilation<?2*length).

Theorem window_bias_exact : forall length position stride padding lane dilation,
  window_biased_index length position stride padding lane dilation=
    window_index position stride padding lane dilation+length.
Proof. intros;unfold window_biased_index,window_index;ring. Qed.
Theorem window_safe_address_bounded : forall length position stride padding lane dilation,
  0<length -> 0<=window_safe_address length position stride padding lane dilation<length.
Proof. intros;unfold window_safe_address;apply Z.mod_pos_bound;assumption. Qed.
Theorem window_validb_exact : forall length position stride padding lane dilation,
  window_validb length position stride padding lane dilation=true <->
    0<=window_index position stride padding lane dilation<length.
Proof.
  intros;unfold window_validb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt,window_bias_exact;lia.
Qed.
Theorem window_safe_address_exact : forall length position stride padding lane dilation,
  0<=window_index position stride padding lane dilation<length ->
  window_safe_address length position stride padding lane dilation=
    window_index position stride padding lane dilation.
Proof.
  intros;unfold window_safe_address;rewrite window_bias_exact,Z.add_mod by lia.
  rewrite Z.mod_same,Z.add_0_r,Z.mod_mod by lia;apply Z.mod_small;assumption.
Qed.
Theorem window_padding_selection : forall (A:Type) (read:Z->A) pad length position stride padding lane dilation,
  0<length ->
  (if window_validb length position stride padding lane dilation
   then read (window_safe_address length position stride padding lane dilation) else pad)=
  (if (0<=?window_index position stride padding lane dilation) &&
      (window_index position stride padding lane dilation<?length)
   then read (window_index position stride padding lane dilation) else pad).
Proof.
  intros;assert (E:window_validb length position stride padding lane dilation=
    ((0<=?window_index position stride padding lane dilation) && (window_index position stride padding lane dilation<?length))%bool).
  { apply Bool.eq_true_iff_eq;rewrite window_validb_exact,Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto. }
  rewrite <-E;destruct (window_validb _ _ _ _ _ _) eqn:Hvalid;[|reflexivity].
  apply window_validb_exact in Hvalid;rewrite window_safe_address_exact by exact Hvalid;reflexivity.
Qed.

Definition window_invalidb length position stride padding lane dilation :=
  (window_biased_index length position stride padding lane dilation<?length) ||
  (2*length<=?window_biased_index length position stride padding lane dilation).
Theorem window_invalidb_complement : forall length position stride padding lane dilation,
  window_invalidb length position stride padding lane dilation=
    negb (window_validb length position stride padding lane dilation).
Proof.
  intros;unfold window_invalidb,window_validb.
  apply Bool.eq_true_iff_eq;rewrite Bool.orb_true_iff,Bool.negb_true_iff,Bool.andb_false_iff.
  rewrite Z.ltb_lt,Z.leb_le,Z.leb_gt,Z.ltb_ge;tauto.
Qed.
Theorem window_invalid_padding_selection : forall (A:Type) (read:Z->A) pad length position stride padding lane dilation,
  0<length ->
  (if window_invalidb length position stride padding lane dilation then pad
   else read (window_safe_address length position stride padding lane dilation))=
  (if (0<=?window_index position stride padding lane dilation) &&
      (window_index position stride padding lane dilation<?length)
   then read (window_index position stride padding lane dilation) else pad).
Proof.
  intros;rewrite <-window_padding_selection by assumption;rewrite window_invalidb_complement.
  destruct (window_validb length position stride padding lane dilation);reflexivity.
Qed.

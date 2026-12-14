(** * Exact raw-value law for first-tie, last-NaN ordered maximum.
    The result is one of the original storage words; no arithmetic rounding,
    NaN canonicalization or signed-zero preference is introduced. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat.
From Kcert.Spec.ir Require Import FloatingConversions FloatingCompute.

Definition ordered_max_source_value (acc x:Z) (a v:spec_float) :=
  let acc_ordered := floating_compare_result FloatOrderedLessEqual (SFcompare a a) in
  let keep_acc := floating_compare_result FloatOrderedLessEqual (SFcompare v a) in
  let picked := if keep_acc then acc else x in
  let retain_nan := if acc_ordered then picked else acc in
  let x_ordered := floating_compare_result FloatOrderedLessEqual (SFcompare v v) in
  if x_ordered then retain_nan else x.
Definition ordered_max_compact_value (acc x:Z) (a v:spec_float) :=
  if floating_compare_result FloatOrderedGreater (SFcompare v a) ||
     floating_compare_result FloatUnordered (SFcompare v v)
  then x else acc.

Lemma ordered_max_self_comparison : forall value,
  SFcompare value value=match value with S754_nan=>None | _=>Some Eq end.
Proof.
  intros [sign|sign| |sign mantissa exponent];cbn [SFcompare];try (destruct sign;reflexivity).
  - reflexivity.
  - destruct sign;rewrite Z.compare_refl;fold (Pos.compare mantissa mantissa);
      rewrite Pos.compare_refl;reflexivity.
Qed.

Theorem ordered_max_value_identical : forall acc x a v,
  ordered_max_source_value acc x a v=ordered_max_compact_value acc x a v.
Proof.
  intros acc x a v;unfold ordered_max_source_value,ordered_max_compact_value.
  rewrite !ordered_max_self_comparison.
  destruct a as [sa|sa| |sa ma ea];destruct v as [sx|sx| |sx mx ex];
    cbn [SFcompare floating_compare_result];
    try (destruct sa);try (destruct sx);cbn;try reflexivity.
  all:destruct (Z.compare ex ea);cbn;try reflexivity;
    destruct (Pos.compare_cont Eq mx ma);reflexivity.
Qed.

Corollary ordered_max_raw_identical : forall format acc x,
  ordered_max_source_value acc x (floating_compute_decode format acc) (floating_compute_decode format x)=
  ordered_max_compact_value acc x (floating_compute_decode format acc) (floating_compute_decode format x).
Proof. intros;apply ordered_max_value_identical. Qed.

(** * Runtime (scaled) counts for the same-group checkers (#1639, after #1637).
    [same_group_checkb] (drop) reads the producer row count [R] and the consumer count [N] only
    through [group_counts] and uses them only in its range conjuncts ([0 <= R < half],
    [N = R*P*S], [N < half]). [same_group_keep_checkb] (keep), given a row bound [Rmax = Some u],
    uses the row count only in [0 <= R <= u] (the slice facts are bounded by [u]). So a check passed
    at one fixing of the count slots also passes at any other fixing whose counts satisfy those
    conjuncts. [SourcePipelineGroupScaled] re-instantiates a check made at [R = N = 0] at the
    runtime counts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexPrune SameGroupForm
  SameGroupKeepForm.
Import ListNotations.

Lemma same_group_checkb_recount :
  forall iw paramsA paramsB paramsF sepAB linked linkAF linkBF
         (fixedA fixedB fixedA' fixedB' : nat -> option Z) plan zR zP zN zR' zN' eb,
    group_counts paramsA paramsB fixedA fixedB (sgp_A plan) (sgp_B plan) = Some (zR, zP, zN) ->
    group_counts paramsA paramsB fixedA' fixedB' (sgp_A plan) (sgp_B plan) = Some (zR', zP, zN') ->
    affine_lookup (group_factsX (rename_of (sgp_sigma plan)) (rename_of (sgp_rho plan)) plan)
      (gfu_b (sgp_F plan)) = Some eb ->
    (0 <= zR' < scalar_half iw Index)%Z -> zN' = (zR' * zP * affine_row eb)%Z -> (zN' < scalar_half iw Index)%Z ->
    same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB plan = true ->
    same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA' fixedB' plan = true.
Proof.
  intros iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB fixedA' fixedB'
    plan zR zP zN zR' zN' eb Counts Counts' Eb HR HN HNlt Valid.
  unfold same_group_checkb in Valid |- *; cbv beta zeta in Valid |- *.
  rewrite Counts, Eb in Valid; rewrite Counts', Eb; cbv beta iota in Valid |- *.
  assert (R1 : Z.leb 0 zR' = true) by (apply Z.leb_le; lia).
  assert (R2 : Z.ltb zR' (scalar_half iw Index) = true) by (apply Z.ltb_lt; lia).
  assert (R6 : Z.eqb zN' (zR' * zP * affine_row eb) = true) by (apply Z.eqb_eq; exact HN).
  assert (R7 : Z.ltb zN' (scalar_half iw Index) = true) by (apply Z.ltb_lt; exact HNlt).
  rewrite R1, R2, R6, R7.
  repeat rewrite Bool.andb_true_iff in Valid |- *; tauto.
Qed.

Lemma same_group_keep_checkb_recount :
  forall iw paramsA paramsB paramsF sepAB linked linkAF linkBF
         (fixedA fixedB fixedA' fixedB' : nat -> option Z) u plan zR zP zQ zR2 zR',
    group_keep_counts paramsA paramsB fixedA fixedB (gkp_A plan) (gkp_B plan) = Some (zR, zP, zQ, zR2) ->
    group_keep_counts paramsA paramsB fixedA' fixedB' (gkp_A plan) (gkp_B plan) = Some (zR', zP, zQ, zR') ->
    (0 <= zR' <= u)%Z ->
    same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB (Some u) plan = true ->
    same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA' fixedB' (Some u) plan = true.
Proof.
  intros iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB fixedA' fixedB'
    u plan zR zP zQ zR2 zR' Counts Counts' HR Valid.
  unfold same_group_keep_checkb in Valid |- *; cbv beta zeta in Valid |- *.
  rewrite Counts in Valid; rewrite Counts'; cbv beta iota in Valid |- *.
  destruct (literal_of _ (gkf_dupper (gkp_F plan))); [|discriminate].
  destruct (affine_lookup _ (gkf_lo1 (gkp_F plan))); [|discriminate].
  destruct (affine_lookup _ (gkf_lo2 (gkp_F plan))); [|discriminate].
  assert (R1 : Z.leb 0 zR' = true) by (apply Z.leb_le; lia).
  assert (R2 : Z.leb zR' u = true) by (apply Z.leb_le; lia).
  rewrite R1, R2.
  repeat rewrite Bool.andb_true_iff in Valid |- *; tauto.
Qed.

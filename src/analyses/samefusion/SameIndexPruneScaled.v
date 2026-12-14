(** * Runtime (scaled) counts for the nest same-index prune checker (#1637).
    [same_index_prune_nest_checkb] reads the producer row count [R] and the consumer count [N]
    only through [nest_prune_counts], and uses them only in its range conjunct
    ([0 <= R < half], [N = R * P], [N < half]). So a check passed at one fixing of the two
    count slots also passes at any other fixing whose counts satisfy that conjunct, with the same
    column extent [P]. [SourcePipelineScaledFusion] uses this to re-instantiate a check made at
    [R = N = 0] at the runtime values [R = v], [N = v * P]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexPrune.
Import ListNotations.

Lemma same_index_prune_nest_checkb_recount :
  forall inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
         (fixedA fixedB fixedA' fixedB' : nat -> option Z) keep plan zR zP zB zR' zB',
    nest_prune_counts paramsA paramsB fixedA fixedB (spnp_A plan) (spnp_B plan) = Some (zR, zP, zB) ->
    nest_prune_counts paramsA paramsB fixedA' fixedB' (spnp_A plan) (spnp_B plan) = Some (zR', zP, zB') ->
    (0 <= zR' < scalar_half iw Index)%Z -> zB' = (zR' * zP)%Z -> (zB' < scalar_half iw Index)%Z ->
    same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
      fixedA fixedB keep plan = true ->
    same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
      fixedA' fixedB' keep plan = true.
Proof.
  intros inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF fixedA fixedB fixedA' fixedB'
    keep plan zR zP zB zR' zB' Counts Counts' HR HB HBlt Valid.
  unfold same_index_prune_nest_checkb in Valid |- *; cbv beta zeta in Valid |- *.
  rewrite Counts in Valid; rewrite Counts'; cbv beta iota in Valid |- *.
  assert (R1 : Z.leb 0 zR' = true) by (apply Z.leb_le; lia).
  assert (R2 : Z.ltb zR' (scalar_half iw Index) = true) by (apply Z.ltb_lt; lia).
  assert (R5 : Z.eqb zB' (zR' * zP) = true) by (apply Z.eqb_eq; exact HB).
  assert (R6 : Z.ltb zB' (scalar_half iw Index) = true) by (apply Z.ltb_lt; exact HBlt).
  rewrite R1, R2, R5, R6.
  repeat rewrite Bool.andb_true_iff in Valid |- *; tauto.
Qed.

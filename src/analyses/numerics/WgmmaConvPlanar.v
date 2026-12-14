(** * The linear guard-free machine on a single output depth plane

    A tile may straddle batches and its last batch may have only some output
    channels. Staging agrees at every descriptor address, and publication
    agrees as an ordered list, including at these boundaries. Thus each
    action preserves exactly the same progress and log from any start state. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction
  WgmmaConvContraction WgmmaConvUnguarded WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConv3dIm2col.
Import ListNotations.
Open Scope nat_scope.

Lemma wcf_staged_planar : forall s g rows plan w x t half image_a image_b,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  (wcf_staged s g rows plan w x t half image_a image_b <->
   wcv_staged s rows plan w x t half image_a image_b).
Proof.
  intros s [tw th linear] rows plan w x t half image_a image_b Valid One Linear.
  destruct linear; [|discriminate].
  pose proof (wc3_unit_a_planar s rows x t half Valid One) as A.
  change (forall i,wc_unit_a s {|wc_tw:=tw;wc_th:=th;wc_linear:=true|} rows x t half i=
                   wcv_unit_a s rows x t half i) in A.
  split; intros Staged st St; destruct (Staged st St) as [Left Right]; split;
    try exact Right; intros m k M K; rewrite (Left m k M K); [apply A|symmetry;apply A].
Qed.

Lemma wcf_values_planar : forall native s g rows plan t half image_a image_b value,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  (wcf_unit_values native s g rows plan t half image_a image_b value <->
   wcv_unit_values native s rows plan t half image_a image_b value).
Proof.
  intros native s [tw th linear] rows plan t half image_a image_b value Valid One Linear.
  destruct linear; [|discriminate].
  split.
  - intros Values m oc M Oc Row. apply (Values m oc M Oc); [|exact Row].
    exact (proj1 (wc3_slot_planar s t (64*half+m) Valid One)).
  - intros Values m oc M Oc _ Row. exact (Values m oc M Oc Row).
Qed.

Lemma wcf_outputs_planar : forall s g rows t half value,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  wc_unit_outputs s g rows t half value=wcv_unit_outputs s rows t half value.
Proof.
  intros s [tw th linear] rows t half value Valid One Linear.
  destruct linear; [|discriminate].
  change (wc_unit_outputs s wc_i2_geometry rows t half value=wcv_unit_outputs s rows t half value).
  unfold wc_unit_outputs,wcv_unit_outputs.
  apply flat_map_ext; intro m. apply flat_map_ext; intro oc.
  destruct (wc3_slot_planar s t (64*half+m) Valid One) as [Active Position].
  rewrite Active,Position. reflexivity.
Qed.

Theorem wcf_step_planar_iff : forall native s g rows plan grid w x unit state next,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  (wcf_step native s g rows plan grid w x unit state next <->
   wcv_step native s rows plan grid w x unit state next).
Proof.
  intros native s g rows plan grid w x unit state next Valid One Linear.
  assert (Tiles:wc_tiles s g rows=wcv_tiles s rows) by (unfold wc_tiles;rewrite Linear;reflexivity).
  split; intros Step; destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  - rewrite (wcf_outputs_planar s g rows t half value Valid One Linear).
    econstructor; [exact Unit|rewrite <-Tiles;exact Tile| |].
    + apply (proj1 (wcf_staged_planar _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Staged.
    + apply (proj1 (wcf_values_planar _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Values.
  - rewrite <-(wcf_outputs_planar s g rows t half value Valid One Linear).
    econstructor; [exact Unit|rewrite Tiles;exact Tile| |].
    + apply (proj2 (wcf_staged_planar _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Staged.
    + apply (proj2 (wcf_values_planar _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Values.
Qed.

Theorem wcf_run_planar_iff : forall native s g rows plan grid w x actions state final,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  (wcf_run native s g rows plan grid w x actions state final <->
   wcv_run native s rows plan grid w x actions state final).
Proof.
  intros native s g rows plan grid w x actions state final Valid One Linear.
  split; intro Run; induction Run as [state|action actions state middle final Step Run IH];
    [constructor| |constructor|]; econstructor; try exact IH.
  - apply (proj1 (wcf_step_planar_iff _ _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Step.
  - apply (proj2 (wcf_step_planar_iff _ _ _ _ _ _ _ _ _ _ _ Valid One Linear)),Step.
Qed.

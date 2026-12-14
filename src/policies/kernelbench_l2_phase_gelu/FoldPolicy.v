(** #1094: #36's channel minimum folded into the guard-free phase convs (phase_fold.py).

    Each fold stage is the existing im2col fold (WgmmaConvFoldRecipe, kind WcmMinOne: one group, the unit scale),
    so its stage relation is Tf32PipelineStage.wcm_mixed_stage_sound at [WcmOpMin policy_one], and every word it
    publishes satisfies [wcm_store_words s 1 images bias (WcmOpMin policy_one) raw i out] over its machine log.

    - [wcm_store36_exact]: such a word is #36's package minimum [l2pg36_minimum] (ChainPolicy) of logged words at its
      channel sites, the unit scale included: the word aligned.channel_minimum computes from y_j today.
    - [l2pg36_fold_sum]: the height sum over fold words, read row by row through any per-row choice of phase stage and
      output index (phase_sum's phase output map), is the package's [l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias)]
      for logged words [v h] of row [h]'s stage: the form AlignedPolicy.l2pg36_wgmma_original and
      l2pg36_wgmma_hw_original bound. The sum is the source's own order (h = 0..H-1), so no reassociation is involved. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders WgmmaFoldMachine.
From Kcert.Policies.kernelbench_l2_common Require Import WgmmaFoldPolicy.
From Kcert.Policies.kernelbench_l2_phase_gelu Require Import ChainPolicy.
Open Scope nat_scope.

(** A fold publication at the unit scale is the package minimum of logged words at its channel sites. *)
Corollary wcm_store36_exact s images bias raw i out n :
  0<tg_out_plane s -> tg_out_channels s=S n ->
  wcm_store_words s 1 images bias (WcmOpMin policy_one) raw i out ->
  let plane:=tg_out_plane s in let site:=wfold_channel_site (S n) plane (i/plane) (i mod plane) in
  (forall k word,k<=n -> In (site k,word) raw -> policy_finite (l2pg36_channel word (bias k))) ->
  exists v,(forall k,k<=n -> In (site k,v k) raw) /\ out=l2pg36_minimum n v bias.
Proof.
  intros Plane OC Store plane site Finite.
  destruct (wcm_store_certificate _ _ _ _ _ _ _ Plane Store) as [y [chunks [carries [Check Incl]]]].
  rewrite OC in Check. fold plane in Check.
  assert (Members:forall k,k<=n -> In (site k,y (site k)) raw).
  { intros k K. apply Incl. unfold wfold_channel_check in Check;apply wfold_check_spec in Check as [Events _].
    rewrite Events. apply in_map_iff. exists (site k);split;[reflexivity|].
    apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia]. }
  exists (fun k=>y (site k));split;[exact Members|].
  unfold l2pg36_minimum,l2pg36_channel.
  eapply wfold_channel_exact;[apply Nat.mod_upper_bound;lia| |exact Check].
  intros k K;apply Finite;[exact K|apply Members,K].
Qed.

Lemma l2pg36_sum_ext : forall H (a b:nat->Z), (forall h,h<H -> a h=b h) -> l2pg36_sum H a=l2pg36_sum H b.
Proof.
  unfold l2pg36_sum. induction H as [|H IH];intros a b Same;[reflexivity|].
  simpl. rewrite (IH a b) by (intros h I;apply Same;lia). rewrite (Same H) by lia. reflexivity.
Qed.

(** The height sum through a phase output map: row [h] reads the fold word [m h], published by the fold stage of
    shape [s h] at output index [idx h] over its log [raw h]. *)
Theorem l2pg36_fold_sum : forall H n (s:nat->tg_shape) images bias (raw:nat->list wfold_event) (idx:nat->nat)
    (m:nat->Z),
  let site:=fun h=>wfold_channel_site (S n) (tg_out_plane (s h)) (idx h/tg_out_plane (s h))
    (idx h mod tg_out_plane (s h)) in
  (forall h,h<H -> 0<tg_out_plane (s h) /\ tg_out_channels (s h)=S n /\
    wcm_store_words (s h) 1 images bias (WcmOpMin policy_one) (raw h) (idx h) (m h) /\
    forall k word,k<=n -> In (site h k,word) (raw h) -> policy_finite (l2pg36_channel word (bias k))) ->
  exists v:nat->nat->Z,(forall h k,h<H -> k<=n -> In (site h k,v h k) (raw h)) /\
    l2pg36_sum H m=l2pg36_sum H (fun h=>l2pg36_minimum n (v h) bias).
Proof.
  intros H n s images bias raw idx m site Rows.
  assert (Pick:forall H',H'<=H -> exists v:nat->nat->Z,forall h,h<H' ->
    (forall k,k<=n -> In (site h k,v h k) (raw h)) /\ m h=l2pg36_minimum n (v h) bias).
  { induction H' as [|H' IH];intros Le;[exists (fun _ _=>0%Z);intros h I;lia|].
    destruct (IH ltac:(lia)) as [v Prev].
    destruct (Rows H' ltac:(lia)) as [Plane [OC [Store Finite]]].
    destruct (wcm_store36_exact _ _ _ _ _ _ _ Plane OC Store Finite) as [w [Members Eq]].
    exists (fun h=>if Nat.eqb h H' then w else v h). intros h I.
    destruct (Nat.eqb_spec h H') as [->|Ne];[exact (conj Members Eq)|apply Prev;lia]. }
  destruct (Pick H (le_n H)) as [v All]. exists v. split.
  - intros h k I K. exact (proj1 (All h I) k K).
  - apply l2pg36_sum_ext. intros h I. exact (proj2 (All h I)).
Qed.

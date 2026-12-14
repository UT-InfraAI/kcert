(** Build the images required by each modeled convolution action directly
    at its descriptor addresses. Injectivity suffices for both the rounded
    staging of a guarded unit and the raw staging of a guard-free unit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaConvPlan.
Import ListNotations.
Open Scope nat_scope.

Definition wc_image_descriptor d :=
  (wg_swizzle_mode d=WgSwizzle64 \/ wg_swizzle_mode d=WgSwizzle128) /\
  (0<=wg_start d /\ 16*wg_stride d=8*wg_swizzle_width (wg_swizzle_mode d))%Z.

Lemma wc_plan_image_descriptors s grid ut st :
  wc_image_descriptor (wg_plan_a (wc_plan s grid 0) ut st) /\
  wc_image_descriptor (wg_plan_b (wc_plan s grid 0) ut st).
Proof.
  unfold wc_plan. assert (TR:wc_tapreuseb s=false) by reflexivity;rewrite TR.
  unfold wc_image_descriptor;cbn [wg_plan_a wg_plan_b].
  unfold wc_a_descriptor,wc_b_descriptor;cbn [wg_swizzle_mode wg_start wg_stride].
  unfold wc_swizzle,wc_stage_base,wc_stage_bytes,wc_sub_bytes,wc_a_bytes,wc_row_bytes,wc_chunk;
    destruct (Nat.eqb (wc_ic s mod 32) 0);
    cbn [Nat.eqb wg_swizzle_width];repeat split;try (left;reflexivity);try (right;reflexivity);
    try reflexivity;apply Z.div_pos;nia.
Qed.

Lemma wc_image_linear d r k : wc_image_descriptor d ->
  wg_linear_address d r k=(16*wg_start d+Z.of_nat r*wg_swizzle_width (wg_swizzle_mode d)+4*Z.of_nat k)%Z.
Proof.
  intros [[Mode|Mode] [Start Stride]];unfold wg_linear_address;rewrite Stride,Mode;
  pose proof (Nat.div_mod r 8 ltac:(lia));cbn [wg_swizzle_width];lia.
Qed.

Lemma wc_image_injective d r k r' k' :
  wc_image_descriptor d -> k<8 -> k'<8 ->
  wg_k_address d r k=wg_k_address d r' k' -> r=r' /\ k=k'.
Proof.
  intros Valid K K' Eq;unfold wg_k_address in Eq;rewrite !wc_image_linear in Eq by exact Valid.
  destruct Valid as [[Mode|Mode] [Start _]];rewrite Mode in Eq;
    apply wg_xor_swizzle_injective in Eq; cbn [wg_swizzle_bits] in *;
    change (wg_swizzle_width WgSwizzle64) with 64%Z in *;
    change (wg_swizzle_width WgSwizzle128) with 128%Z in *;try split;lia.
Qed.

Lemma wc_image_lookup d rows word r k :
  wc_image_descriptor d -> r<rows -> k<8 ->
  wg_image d rows word (wg_k_address d r k)=word r k.
Proof.
  intros D R K;unfold wg_image.
  destruct (find _ _) as [p|] eqn:F.
  - apply find_some in F as [Member Eq];apply Z.eqb_eq in Eq.
    destruct (wg_elements_bounds _ _ Member) as [_ Pk].
    destruct (wc_image_injective _ _ _ _ _ D Pk K Eq) as [Y X]. rewrite Y,X;reflexivity.
  - pose proof (find_none _ _ F (r,k) (wg_elements_in rows r k R K)) as No.
    cbn in No;rewrite Z.eqb_refl in No;discriminate.
Qed.

Lemma wc_rounded_images s g rows grid w x t half :
  exists ia ib,wc_staged s g rows (wc_plan s grid 0) w x t half ia ib.
Proof.
  set (u:=wc_unit_shape s);set (p:=wc_unit_plan (wc_plan s grid 0) (wc_unit_tile t half)).
  exists (fun st=>wg_image (wg_plan_a p 0 st) 64
    (fun m k=>wg_a_word u (wc_unit_a s g rows x t half) 0 m (8*st+k))),
    (fun st=>wg_image (wg_plan_b p 0 st) (wg_tile_n u)
    (fun n k=>wg_b_word u (wc_unit_b s w) 0 n (8*st+k))).
  intros st St;destruct (wc_plan_image_descriptors s grid (wc_unit_tile t half) st) as [A B].
  split;intros;rewrite wc_image_lookup by assumption;reflexivity.
Qed.

Lemma wc_raw_images s grid a w t half :
  exists ia ib,wcv_staged_with s a (wc_plan s grid 0) w t half ia ib.
Proof.
  set (p:=wc_unit_plan (wc_plan s grid 0) (wc_unit_tile t half)).
  exists (fun st=>wg_image (wg_plan_a p 0 st) 64
    (fun m k=>a (wg_index (wc_unit_shape s) m (8*st+k)))),
    (fun st=>wg_image (wg_plan_b p 0 st) (tg_out_channels s)
    (fun n k=>wc_unit_b s w (wg_index (wc_unit_shape s) n (8*st+k)))).
  intros st St;destruct (wc_plan_image_descriptors s grid (wc_unit_tile t half) st) as [A B].
  split;intros;rewrite wc_image_lookup by assumption;reflexivity.
Qed.

Lemma wc_printed_zero_base s :
  tg_out_channels s=32 \/ tg_out_channels s=64 \/ tg_out_channels s=128 ->
  wc_base_validb s 0=true.
Proof.
  intros [OC|[OC|OC]];unfold wc_base_validb,wc_ring_bytes,wc_stages,wc_blocks,wc_stage_bytes,
    wc_sub_bytes,wc_chunks_per_stage,wc_row_bytes,wc_a_rows,wc_chunk;
    change (wc_tapreuseb s) with false;change (wc_storesb s) with false;
    rewrite OC;destruct (wc_im2colb s), (Nat.eqb (wc_ic s mod 32) 0);reflexivity.
Qed.

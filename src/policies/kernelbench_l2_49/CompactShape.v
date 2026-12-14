(** The source predicate accepts the eight volumetric tap shapes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Analyses.tf32conv Require Import CompactVolumeSource.

Open Scope nat_scope.

Theorem l49_checked_shape_canonical : forall shape,
  wcvc_layoutb shape=true ->
  exists pad_d pad_h pad_w, pad_d<2 /\ pad_h<2 /\ pad_w<2 /\
  shape=wp3_shape 32 64 16 32 32 (S pad_d) (S pad_h) (S pad_w).
Proof.
  intros [oc ic depth height width kd kh kw sd sh sw dd dh dw pd ph pw bias flipped] Checked.
  unfold wcvc_layoutb,wcvc_axisb in Checked.
  cbn [tg_out_channels tg_in_channels tg_depth tg_height tg_width tg_kernel_d tg_kernel_h tg_kernel_w
    tg_stride_d tg_stride_h tg_stride_w tg_dilation_d tg_dilation_h tg_dilation_w tg_pad_d tg_pad_h tg_pad_w
    tg_bias tg_weight_flipped] in Checked.
  repeat rewrite andb_true_iff in Checked.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : (_ =? _)%nat=true |- _ => apply Nat.eqb_eq in H end.
  repeat match goal with H : (_ <=? _)%nat=true |- _ => apply Nat.leb_le in H end.
  repeat match goal with H : negb _=true |- _ => apply negb_true_iff in H end.
  match goal with H : (_ || _)=true |- _ => apply orb_true_iff in H; destruct H as [Span|Span] end.
  all: apply andb_true_iff in Span as [Width Padding]; apply Nat.eqb_eq in Width,Padding.
  all: subst; destruct kd as [|[|[|kd]]]; try lia; destruct kh as [|[|[|kh]]]; try lia.
  all: first [solve [exists 0,0,0;repeat split;reflexivity || lia]
      | solve [exists 0,0,1;repeat split;reflexivity || lia]
      | solve [exists 0,1,0;repeat split;reflexivity || lia]
      | solve [exists 0,1,1;repeat split;reflexivity || lia]
      | solve [exists 1,0,0;repeat split;reflexivity || lia]
      | solve [exists 1,0,1;repeat split;reflexivity || lia]
      | solve [exists 1,1,0;repeat split;reflexivity || lia]
      | solve [exists 1,1,1;repeat split;reflexivity || lia]].
Qed.

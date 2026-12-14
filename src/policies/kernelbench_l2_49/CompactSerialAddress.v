From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Analyses.tf32conv Require Import CompactVolumeSource.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactCrop CompactView CompactShape.
Local Open Scope Z_scope.

Lemma wcvs_tap_pitch pd ph pw :
  (pd<2)%nat -> (ph<2)%nat -> (pw<2)%nat ->
  let shape:=wp3_shape 32 64 16 32 32 (S pd) (S ph) (S pw) in
  Z.of_nat (tg_out_d shape)=16+Z.of_nat pd /\
  Z.of_nat (tg_out_h shape)=32+Z.of_nat ph /\
  Z.of_nat (tg_out_w shape)=32+Z.of_nat pw.
Proof.
  intros D H W. destruct pd as [|[|pd]], ph as [|[|ph]], pw as [|[|pw]]; try lia; vm_compute; auto.
Qed.

Lemma wcvs_row_position s row position :
  0<=position<wcvs_plane s ->
  pg_eval (row*wcvs_plane s+position) (wcvs_row s)=row /\
  pg_eval (row*wcvs_plane s+position) (wcvs_position s)=position.
Proof.
  intros P. unfold wcvs_row,wcvs_position. cbn [pg_eval]. split.
  - rewrite Z.div_add_l,Z.div_small by lia. ring.
  - rewrite Z.add_comm, Z_mod_plus_full. now apply Z.mod_small.
Qed.

Theorem wcvs_live_address s row position :
  wcvc_layoutb s=true -> 0<=row<1024 -> 0<=position<wcvs_plane s ->
  let pitch_d:=Z.of_nat (tg_out_d s) in let pitch_h:=Z.of_nat (tg_out_h s) in let pitch_w:=Z.of_nat (tg_out_w s) in
  let d:=position/pitch_w/pitch_h in let h:=(position/pitch_w) mod pitch_h in let w:=position mod pitch_w in
  let index:=row*wcvs_plane s+position in
  (if wcvs_ready s index then Some (pg_eval index (wcvs_word s)) else None) =
  if (pitch_d-16 <=? d) && (pitch_h-32 <=? h) && (pitch_w-32 <=? w)
  then Some (l49_phase_word_z row (d-(pitch_d-16)) (h-(pitch_h-32)) (w-(pitch_w-32))) else None.
Proof.
  intros Shape Row Position pd ph pw d h w index.
  pose proof (wcvs_row_position s row position Position) as Eval. fold index in Eval.
  destruct Eval as [R P].
  assert (Spatial : wcvs_plane s = pd*ph*pw).
  { unfold wcvs_plane,tg_out_plane,pd,ph,pw. now rewrite !Nat2Z.inj_mul. }
  assert (Positive : 0<pd /\ 0<ph /\ 0<pw).
  { destruct (l49_checked_shape_canonical _ Shape) as [a [b [c [A [B [C S]]]]]].
    pose proof (wcvs_tap_pitch _ _ _ A B C) as [PD [PH PW]].
    unfold pd,ph,pw. rewrite S. rewrite PD,PH,PW. lia. }
  assert (QD : 0<=d<pd).
  { unfold d. split; [apply Z.div_pos; [apply Z.div_pos|];lia|].
    apply Z.div_lt_upper_bound; [lia|]. apply Z.div_lt_upper_bound; [lia|].
    rewrite Spatial in Position. nia. }
  assert (QH : 0<=h<ph) by (apply Z.mod_pos_bound; lia).
  assert (QW : 0<=w<pw) by (apply Z.mod_pos_bound; lia).
  assert (Pad : 16<=pd /\ 32<=ph /\ 32<=pw).
  { destruct (l49_checked_shape_canonical _ Shape) as [a [b [c [A [B [C S]]]]]].
    pose proof (wcvs_tap_pitch _ _ _ A B C) as [PD [PH PW]].
    unfold pd,ph,pw. rewrite S. rewrite PD,PH,PW. lia. }
  unfold wcvs_ready,wcvs_word,wcvs_depth,wcvs_height,wcvs_width,wcvs_center.
  cbn [pg_eval].
  rewrite R,P. fold pd ph pw d h w. fold l49_phase_word_z.
  pose proof (l49_compact_crop_store row d h w (pd-16) (ph-32) (pw-32)
    Row ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Crop.
  cbv zeta in Crop. unfold l49_rotated in Crop.
  replace (16+(pd-16)) with pd in Crop by lia.
  replace (32+(ph-32)) with ph in Crop by lia.
  replace (32+(pw-32)) with pw in Crop by lia.
  exact Crop.
Qed.

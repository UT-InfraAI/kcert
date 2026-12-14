(** The scalar crop uses rotations to keep its padded indices unsigned.
    At a live position they select a compact phase word without wrapping. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith Lia.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactView.

Open Scope Z_scope.

Definition l49_rotated extent q padding := (q+extent) mod (extent+padding).
Definition l49_crop_axis extent q padding :=
  let compact := l49_rotated extent q padding in
  if compact <? extent then Some compact else None.

Lemma l49_rotation_crop : forall extent q padding,
  0 < extent -> 0 <= padding -> 0 <= q < extent+padding ->
  l49_crop_axis extent q padding = if padding <=? q then Some (q-padding) else None.
Proof.
  intros extent q padding E P Q. unfold l49_crop_axis,l49_rotated.
  destruct (Z.leb_spec0 padding q) as [Live|Halo].
  - assert (Rotated : (q+extent) mod (extent+padding)=q-padding).
    { symmetry. apply Z.mod_unique with (q:=1); [left; lia|ring]. }
    rewrite Rotated, (proj2 (Z.ltb_lt (q-padding) extent) ltac:(lia)). reflexivity.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_ge (q+extent) extent) ltac:(lia)). reflexivity.
Qed.

Definition l49_phase_word_z row d h w :=
  ((((row/64)*16+d)*32+h)*32+w)*64+row mod 64.

Lemma l49_phase_word_z_range : forall row d h w,
  0 <= row < 1024 -> 0 <= d < 16 -> 0 <= h < 32 -> 0 <= w < 32 ->
  0 <= l49_phase_word_z row d h w < l49_slice_words.
Proof.
  intros row d h w R D H W. unfold l49_phase_word_z,l49_slice_words.
  pose proof (Z.mod_pos_bound row 64 ltac:(lia)).
  pose proof (Z.div_mod row 64 ltac:(lia)). lia.
Qed.

Theorem l49_compact_crop_store : forall row d h w pad_d pad_h pad_w,
  0 <= row < 1024 -> 0 <= pad_d -> 0 <= pad_h -> 0 <= pad_w ->
  0 <= d < 16+pad_d -> 0 <= h < 32+pad_h -> 0 <= w < 32+pad_w ->
  let x:=l49_rotated 16 d pad_d in let y:=l49_rotated 32 h pad_h in let z:=l49_rotated 32 w pad_w in
  (if (x <? 16) && (y <? 32) && (z <? 32)
    then Some (l49_phase_word_z row x y z mod l49_slice_words) else None) =
  if (pad_d <=? d) && (pad_h <=? h) && (pad_w <=? w)
    then Some (l49_phase_word_z row (d-pad_d) (h-pad_h) (w-pad_w)) else None.
Proof.
  intros row d h w pad_d pad_h pad_w R D H W RD RH RW x y z.
  pose proof (l49_rotation_crop 16 d pad_d ltac:(lia) D RD) as XC.
  pose proof (l49_rotation_crop 32 h pad_h ltac:(lia) H RH) as YC.
  pose proof (l49_rotation_crop 32 w pad_w ltac:(lia) W RW) as ZC.
  unfold l49_crop_axis in XC, YC, ZC. fold x in XC. fold y in YC. fold z in ZC.
  destruct (x <? 16), (y <? 32), (z <? 32), (pad_d <=? d) eqn:LiveD,
    (pad_h <=? h) eqn:LiveH, (pad_w <=? w) eqn:LiveW;
    try discriminate; try reflexivity.
  apply (f_equal (fun option=>match option with Some index=>index | None=>0 end)) in XC, YC, ZC.
  cbn in XC, YC, ZC. rewrite XC, YC, ZC, Z.mod_small; [reflexivity|].
  apply Z.leb_le in LiveD, LiveH, LiveW.
  apply l49_phase_word_z_range; lia.
Qed.

(** The zero-corner im2col domain of the compact #49 schedule. The
    published live positions already account for the crop of each padded
    direct phase. The original flipped taps remain the load offsets. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TmaIm2col5.
From Kcert.Analyses.numerics Require Import WgmmaPhaseConv.

Open Scope Z_scope.

Definition l49_im2col_map volumes : im2col5_map :=
  {| i5_channels := 32; i5_width := 32; i5_height := 32;
     i5_depth := 16; i5_volumes := volumes;
     i5_lower_w := 0; i5_lower_h := 0; i5_lower_d := 0;
     i5_upper_w := 0; i5_upper_h := 0; i5_upper_d := 0;
     i5_pixels := 256 |}.

Definition l49_im2col_load destination first tap_w tap_h tap_d : im2col5_load :=
  {| i5_dst := destination; i5_c := 0; i5_w := first mod 32;
     i5_h := (first / 32) mod 32; i5_d := (first / 1024) mod 16;
     i5_n := first / 16384; i5_off_w := tap_w; i5_off_h := tap_h;
     i5_off_d := tap_d |}.

Lemma l49_im2col_linear :
  forall volumes destination first tap_w tap_h tap_d row,
  i5_linear (l49_im2col_map volumes)
    (l49_im2col_load destination first tap_w tap_h tap_d) row = first + row.
Proof.
  intros.
  unfold i5_linear, l49_im2col_load, l49_im2col_map, i5_box_w, i5_box_h, i5_box_d.
  cbn [i5_n i5_d i5_h i5_w i5_lower_w i5_lower_h i5_lower_d
    i5_upper_w i5_upper_h i5_upper_d i5_width i5_height i5_depth].
  repeat rewrite Z.sub_0_r.
  change (((first / 16384 * 16 + (first / 1024) mod 16) * 32 +
     (first / 32) mod 32) * 32 + first mod 32 + row = first + row).
  pose proof (Z.div_mod first 32 ltac:(lia)) as Width.
  pose proof (Z.div_mod (first / 32) 32 ltac:(lia)) as Height.
  pose proof (Z.div_mod (first / 1024) 16 ltac:(lia)) as Depth.
  assert (HQ : first / 32 / 32 = first / 1024) by (rewrite Z.div_div by lia; reflexivity).
  assert (DQ : first / 1024 / 16 = first / 16384) by (rewrite Z.div_div by lia; reflexivity).
  rewrite HQ in Height. rewrite DQ in Depth. lia.
Qed.

Theorem l49_im2col_element :
  forall volumes destination first tap_w tap_h tap_d row channel,
  let p := first + row in
  let n := p / 16384 in
  let d := (p / 1024) mod 16 + tap_d in
  let h := (p / 32) mod 32 + tap_h in
  let w := p mod 32 + tap_w in
  i5_element (l49_im2col_map volumes)
    (l49_im2col_load destination first tap_w tap_h tap_d) row channel =
  if (n <? volumes) && (0 <=? d) && (d <? 16) &&
     (0 <=? h) && (h <? 32) && (0 <=? w) && (w <? 32)
  then Some ((((n * 16 + d) * 32 + h) * 32 + w) * 32 + channel)
  else None.
Proof.
  intros. unfold i5_element, i5_pixel_n, i5_pixel_d, i5_pixel_h, i5_pixel_w.
  rewrite !l49_im2col_linear.
  unfold l49_im2col_load, l49_im2col_map, i5_box_w, i5_box_h, i5_box_d.
  cbn [i5_channels i5_width i5_height i5_depth i5_volumes i5_lower_w i5_lower_h i5_lower_d
    i5_upper_w i5_upper_h i5_upper_d i5_c i5_off_w i5_off_h i5_off_d].
  repeat rewrite Z.add_0_r. reflexivity.
Qed.

Theorem l49_im2col_valid :
  forall volumes destination first tap_w tap_h tap_d,
  0 < volumes -> 0 <= first < 16384 * volumes ->
  0 <= destination -> destination mod 1024 = 0 -> destination + 32768 <= 2^18 ->
  0 <= tap_w <= 1 -> 0 <= tap_h <= 1 -> 0 <= tap_d <= 1 ->
  i5_map_validb (l49_im2col_map volumes) = true /\
  i5_load_validb (l49_im2col_map volumes)
    (l49_im2col_load destination first tap_w tap_h tap_d) = true.
Proof.
  intros volumes destination first tap_w tap_h tap_d Vol First Dest Aligned Fits W H D.
  split.
  - unfold l49_im2col_map, i5_map_validb.
    cbn [i5_channels i5_width i5_height i5_depth i5_volumes i5_lower_w i5_lower_h i5_lower_d
      i5_upper_w i5_upper_h i5_upper_d i5_pixels i5_cornerb i5_box_w i5_box_h i5_box_d].
    assert ((0 <? volumes) = true) by (apply Z.ltb_lt; exact Vol).
    rewrite H0. reflexivity.
  - pose proof (Z.mod_pos_bound first 32 ltac:(lia)).
    pose proof (Z.mod_pos_bound (first / 32) 32 ltac:(lia)).
    pose proof (Z.mod_pos_bound (first / 1024) 16 ltac:(lia)).
    assert (0 <= first / 16384) by (apply Z.div_pos; lia).
    assert (first / 16384 < volumes) by (apply Z.div_lt_upper_bound; lia).
    unfold l49_im2col_map, l49_im2col_load, i5_load_validb, i5_box_w, i5_box_h, i5_box_d,
      i5_tx_bytes, i5_offsetb.
    cbn [i5_channels i5_width i5_height i5_depth i5_volumes i5_lower_w i5_lower_h i5_lower_d
      i5_upper_w i5_upper_h i5_upper_d i5_pixels i5_dst i5_c i5_w i5_h i5_d i5_n i5_off_w i5_off_h i5_off_d].
    repeat rewrite Bool.andb_true_iff.
    repeat split; try reflexivity; try (apply Z.leb_le; lia);
      try (apply Z.ltb_lt; lia); now apply Z.eqb_eq.
Qed.

(** Each 256-position block stays in fully active volumes. In particular
    the last block never reads a base pixel from an inactive batch. *)
Lemma l49_im2col_tile_live : forall volumes tile row,
  0 <= tile < 64 * volumes -> 0 <= row < 256 ->
  0 <= 256 * tile + row < 16384 * volumes.
Proof. intros; lia. Qed.

Open Scope nat_scope.

Lemma l49_phase_axis_taps : forall phase, phase < 2 ->
  wpc_taps 3 phase 1 = S phase /\ wpc_offset phase 1 = phase.
Proof.
  intros [|[|phase]] Phase; [split; reflexivity|split; reflexivity|lia].
Qed.

Theorem l49_phase_axis_crop :
  forall extent phase position tap, phase < 2 ->
  wpc_inside extent (wpc_taps 3 phase 1) (position + wpc_offset phase 1) tap =
    (position + tap <? extent) /\
  position + wpc_offset phase 1 + tap - (wpc_taps 3 phase 1 - 1) = position + tap.
Proof.
  intros extent phase position tap Phase.
  destruct (l49_phase_axis_taps phase Phase) as [Taps Offset].
  rewrite Taps, Offset. unfold wpc_inside.
  replace (S phase - 1) with phase by lia.
  assert (Low : (phase <=? position + phase + tap) = true) by (apply Nat.leb_le; lia).
  rewrite Low. cbn [andb].
  split; [|lia].
  destruct (Nat.ltb_spec (position + phase + tap) (phase + extent)),
    (Nat.ltb_spec (position + tap) extent); reflexivity || lia.
Qed.

Open Scope Z_scope.

Theorem l49_im2col_documented_placement :
  forall device volumes destination first tap_w tap_h tap_d tx input image,
  h100_tma_im2col5_conformance device ->
  0 < volumes -> 0 <= first < 16384 * volumes ->
  0 <= destination -> destination mod 1024 = 0 -> destination + 32768 <= 2^18 ->
  0 <= tap_w <= 1 -> 0 <= tap_h <= 1 -> 0 <= tap_d <= 1 ->
  let map := l49_im2col_map volumes in
  let load := l49_im2col_load destination first tap_w tap_h tap_d in
  device map load tx input image ->
  tx = 32768 /\
  forall row channel, 0 <= row < 256 -> 0 <= channel < 32 ->
  image (i5_address load row channel) =
    let p := first + row in
    let n := p / 16384 in
    let d := (p / 1024) mod 16 + tap_d in
    let h := (p / 32) mod 32 + tap_h in
    let w := p mod 32 + tap_w in
    if (n <? volumes) && (0 <=? d) && (d <? 16) &&
       (0 <=? h) && (h <? 32) && (0 <=? w) && (w <? 32)
    then input ((((n * 16 + d) * 32 + h) * 32 + w) * 32 + channel)
    else 0.
Proof.
  intros device volumes destination first tap_w tap_h tap_d tx input image [Complete Place]
    Vol First Dest Aligned Fits W H D map load Loaded.
  destruct (l49_im2col_valid volumes destination first tap_w tap_h tap_d Vol First Dest Aligned Fits W H D)
    as [MapValid LoadValid].
  split.
  - exact (Complete map load tx input image MapValid LoadValid Loaded).
  - intros row channel Row Channel.
    rewrite (Place map load tx input image MapValid LoadValid Loaded row channel Row Channel).
    unfold map, load, i5_value. rewrite l49_im2col_element.
    cbv zeta.
    match goal with |- context [if ?valid then _ else _] => destruct valid end; reflexivity.
Qed.

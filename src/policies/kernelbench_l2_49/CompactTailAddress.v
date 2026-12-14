(** The i32 bit fields printed by the compact channel kernel implement the
    phase read address; their widths do not depend on activity. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout.

Open Scope nat_scope.

Lemma l49_digit_or : forall high low width,
  low < 2^width -> Nat.lor (Nat.shiftl high width) low = high*2^width+low.
Proof.
  intros high low width Bound.
  assert (Low : Nat.land low (Nat.ones width)=low).
  { rewrite Nat.land_ones. now apply Nat.mod_small. }
  assert (High : Nat.land (Nat.shiftl high width) (Nat.ones width)=0).
  { rewrite Nat.land_ones, Nat.shiftl_mul_pow2. apply Nat.Div0.mod_mul. }
  assert (Apart : Nat.land (Nat.shiftl high width) low=0).
  { rewrite <- Low at 1. rewrite (Nat.land_comm low (Nat.ones width)), Nat.land_assoc, High.
    apply Nat.land_0_l. }
  rewrite <- Nat.lxor_lor, <- Nat.add_nocarry_lxor by exact Apart.
  now rewrite Nat.shiftl_mul_pow2.
Qed.

Lemma l49_three_digits : forall high middle low middle_width low_width,
  middle < 2^middle_width -> low < 2^low_width ->
  Nat.lor (Nat.lor (Nat.shiftl high (middle_width+low_width)) (Nat.shiftl middle low_width)) low =
  (high*2^middle_width+middle)*2^low_width+low.
Proof.
  intros high middle low middle_width low_width M L.
  rewrite (Nat.shiftl_mul_pow2 middle low_width).
  rewrite l49_digit_or by (rewrite Nat.pow_add_r; pose proof (Nat.pow_nonzero 2 low_width ltac:(lia)); nia).
  replace (high*2^(middle_width+low_width)+middle*2^low_width)
    with (Nat.shiftl (high*2^middle_width+middle) low_width)
    by (rewrite Nat.shiftl_mul_pow2, Nat.pow_add_r; nia).
  now rewrite l49_digit_or by exact L.
Qed.

Definition l49_parity_bits d h w :=
  Nat.lor (Nat.lor (Nat.shiftl (Nat.land d 1) 2) (Nat.shiftl (Nat.land h 1) 1)) (Nat.land w 1).
Definition l49_local_bits d h w :=
  Nat.lor (Nat.lor (Nat.shiftl (Nat.shiftr d 1) 10) (Nat.shiftl (Nat.shiftr h 1) 5)) (Nat.shiftr w 1).
Definition l49_channel_logit_bits b d h w channel :=
  let phase := l49_parity_bits d h w in
  let pixel := Nat.lor (Nat.lor (Nat.shiftl phase 18) (Nat.shiftl b 14)) (l49_local_bits d h w) in
  Nat.shiftl pixel 6+channel.

Lemma l49_parity_bits_decode : forall d h w,
  l49_parity_bits d h w = (d mod 2*2+h mod 2)*2+w mod 2.
Proof.
  intros d h w. unfold l49_parity_bits.
  assert (Mask : forall n, Nat.land n 1 = n mod 2).
  { intro n. exact (Nat.land_ones n 1). }
  rewrite !Mask.
  exact (l49_three_digits (d mod 2) (h mod 2) (w mod 2) 1 1
    (Nat.mod_upper_bound h 2 ltac:(lia)) (Nat.mod_upper_bound w 2 ltac:(lia))).
Qed.

Lemma l49_local_bits_decode : forall d h w,
  h < 64 -> w < 64 ->
  l49_local_bits d h w = (d/2*32+h/2)*32+w/2.
Proof.
  intros d h w H W. unfold l49_local_bits.
  rewrite !Nat.shiftr_div_pow2. change (2^1) with 2.
  assert (A:h/2<32) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (B:w/2<32) by (apply Nat.Div0.div_lt_upper_bound; lia).
  exact (l49_three_digits (d/2) (h/2) (w/2) 5 5 A B).
Qed.

Definition l49_pinned_size := pt_coords 16 32 32.

Theorem l49_channel_bitwise_address : forall b d h w channel,
  b < 16 -> d < 32 -> h < 64 -> w < 64 -> channel < 64 ->
  l49_channel_logit_bits b d h w channel =
  l49_phase_read_address l49_pinned_size 16 64 b channel
    (pt_pack (pt_double l49_pinned_size) (pt_coords d h w)).
Proof.
  intros b d h w channel B D H W C.
  unfold l49_phase_read_address, pt_plane_of, pt_local_of.
  rewrite pt_unpack_pack by (unfold pt_inside, l49_pinned_size, pt_double, pt_pair; simpl; auto).
  unfold l49_channel_logit_bits. rewrite l49_local_bits_decode by assumption.
  assert (D':d/2<16) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (H':h/2<32) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (W':w/2<32) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Local : (d/2*32+h/2)*32+w/2<16384).
  { change ((d/2*32+h/2)*32+w/2 < (16*32)*32).
    apply pt_digit_bound; [apply pt_digit_bound|]; assumption. }
  set (phase:=l49_parity_bits d h w).
  set (local:=(d/2*32+h/2)*32+w/2) in *.
  assert (Pixel : Nat.lor (Nat.lor (Nat.shiftl phase 18) (Nat.shiftl b 14)) local =
      (phase*16+b)*16384+local).
  { exact (l49_three_digits phase b local 4 14 B Local). }
  rewrite Pixel. unfold phase, local.
  rewrite Nat.shiftl_mul_pow2, l49_parity_bits_decode. reflexivity.
Qed.

Definition l49_output_digits pixel :=
  (Nat.land (Nat.shiftr pixel 12) 31,
   Nat.land (Nat.shiftr pixel 6) 63,
   Nat.land pixel 63).

Lemma l49_tile_output_digits : forall block warp iteration,
  warp < 8 -> iteration < 8 ->
  l49_output_digits (block*64+warp+8*iteration) =
  (block/64 mod 32, block mod 64, warp+8*iteration).
Proof.
  intros block warp iteration W I.
  assert (Row : warp+8*iteration<64) by lia.
  destruct (pt_divmod block 64 (warp+8*iteration) Row) as [Block Position].
  unfold l49_output_digits. rewrite !Nat.shiftr_div_pow2.
  assert (Mask31 : forall n, Nat.land n 31=n mod 32) by (intro;exact (Nat.land_ones n 5)).
  assert (Mask63 : forall n, Nat.land n 63=n mod 64) by (intro;exact (Nat.land_ones n 6)).
  rewrite Mask31, !Mask63.
  change (((block*64+warp+8*iteration)/(64*64) mod 32,
          (block*64+warp+8*iteration)/64 mod 64, (block*64+warp+8*iteration) mod 64) =
         (block/64 mod 32, block mod 64, warp+8*iteration)).
  rewrite <- Nat.Div0.div_div.
  replace (block*64+warp+8*iteration) with (block*64+(warp+8*iteration)) by lia.
  now rewrite Block, Position.
Qed.

Theorem l49_warp_phase_is_uniform : forall block warp iteration,
  warp < 8 -> iteration < 8 ->
  let '(d,h,w) := l49_output_digits (block*64+warp+8*iteration) in
  l49_parity_bits d h w = ((block/64 mod 32) mod 2*2+(block mod 64) mod 2)*2+warp mod 2.
Proof.
  intros block warp iteration W I. rewrite l49_tile_output_digits by assumption.
  rewrite l49_parity_bits_decode.
  replace (8*iteration) with ((4*iteration)*2) by lia.
  now rewrite Nat.Div0.mod_add.
Qed.

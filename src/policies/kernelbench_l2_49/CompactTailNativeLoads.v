(** The finisher's hoisted phase selection and compact pointer arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout CompactTailAddress CompactTailCaller CompactTailPixel.
Import ListNotations.
Local Open Scope nat_scope.

Definition l49_native_warp_phase block warp :=
  ((block/64 mod 32) mod 2*2+(block mod 64) mod 2)*2+warp mod 2.

Definition l49_native_phase_offset batch d h w channel :=
  Nat.shiftl (Nat.lor (Nat.shiftl batch 14) (l49_local_bits d h w)) 6+channel.

Definition l49_native_phase_word cfg context memory phases block warp iteration channel :=
  let '(d,h,w):=l49_output_digits (block*64+l49_compute_position warp iteration) in
  match nth_error phases (l49_native_warp_phase block warp) with
  | Some view=>tc_load_word cfg context memory view
      (Z.of_nat (l49_native_phase_offset (l49_tail_batch block) d h w channel))
  | None=>0%Z end.

Definition l49_native_load_logits cfg context memory phases bias block warp iteration channel :=
  policy_add (l49_native_phase_word cfg context memory phases block warp iteration channel)
    (tc_load_word cfg context memory bias (Z.of_nat channel)).

Lemma l49_local_block_digits : forall block warp iteration,
  warp<8 -> iteration<8 ->
  l49_output_digits (block*64+l49_compute_position warp iteration)=
  l49_output_digits (l49_tail_spatial block (l49_compute_position warp iteration)).
Proof.
  intros block warp iteration W I.
  unfold l49_tail_spatial,l49_compute_position,l49_blocks_per_batch.
  replace (32*64) with 2048 by reflexivity.
  set (local:=block mod 2048). set (batch:=block/2048).
  replace (block*64+(8*iteration+warp)) with (block*64+warp+8*iteration) by lia.
  replace (local*64+(8*iteration+warp)) with (local*64+warp+8*iteration) by lia.
  rewrite !l49_tile_output_digits by assumption.
  assert (Full:block=batch*2048+local).
  { unfold batch,local. rewrite (Nat.mul_comm (block/2048) 2048). apply Nat.div_mod_eq. }
  assert (Depth:block/64 mod 32=local/64 mod 32).
  { rewrite Full at 1. replace (batch*2048+local) with ((batch*32)*64+local) by lia.
    rewrite Nat.div_add_l by lia. replace (batch*32+local/64) with (local/64+batch*32) by lia.
    apply Nat.Div0.mod_add. }
  assert (Height:block mod 64=local mod 64).
  { rewrite Full at 1. replace (batch*2048+local) with (local+(batch*32)*64) by lia. apply Nat.Div0.mod_add. }
  now rewrite Depth,Height.
Qed.

Lemma l49_native_phase_offset_word : forall batch d h w channel,
  d<32 -> h<64 -> w<64 ->
  Z.of_nat (l49_native_phase_offset batch d h w channel)=
    (Z.of_nat (((batch*16+d/2)*32+h/2)*32+w/2)*64+Z.of_nat channel)%Z.
Proof.
  intros batch d h w channel D H W. unfold l49_native_phase_offset.
  assert (Local:(d/2*32+h/2)*32+w/2<2^14).
  { change ((d/2*32+h/2)*32+w/2<(16*32)*32). apply pt_digit_bound;[apply pt_digit_bound|];
      apply Nat.Div0.div_lt_upper_bound;assumption. }
  rewrite l49_local_bits_decode by assumption.
  rewrite l49_digit_or by exact Local. rewrite Nat.shiftl_mul_pow2.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul. change (Z.of_nat (2^6)) with 64%Z.
  f_equal. f_equal.
  repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul]. change (Z.of_nat (2^14)) with 16384%Z. ring.
Qed.

Theorem l49_native_load_logits_word : forall cfg context memory phases bias block warp iteration channel,
  warp<8 -> iteration<8 ->
  l49_native_load_logits cfg context memory phases bias block warp iteration channel=
    l49_pixel_logit cfg context memory phases bias (Z.of_nat (l49_tail_batch block))
      (Z.of_nat (l49_tail_spatial block (l49_compute_position warp iteration))) channel.
Proof.
  intros cfg context memory phases bias block warp iteration channel W I.
  set (pixel:=l49_tail_spatial block (l49_compute_position warp iteration)).
  assert (Pixel:pixel<131072).
  { unfold pixel,l49_tail_spatial,l49_compute_position.
    change ((block mod l49_blocks_per_batch)*64+(8*iteration+warp)<l49_blocks_per_batch*64).
    apply pt_digit_bound;[apply Nat.mod_upper_bound;unfold l49_blocks_per_batch|];lia. }
  set (batch:=l49_tail_batch block).
  unfold l49_native_load_logits,l49_native_phase_word,l49_pixel_logit,policy_add.
  fold batch pixel. rewrite l49_local_block_digits by assumption. fold pixel.
  pose proof (l49_pixel_native_mapping batch pixel Pixel) as Mapping.
  pose proof (l49_warp_phase_is_uniform block warp iteration W I) as Phase.
  replace (block*64+warp+8*iteration) with (block*64+l49_compute_position warp iteration) in Phase
    by (unfold l49_compute_position;lia).
  rewrite l49_local_block_digits in Phase by assumption. fold pixel in Phase.
  destruct (l49_output_digits pixel) as [[d h] w] eqn:Digits. cbn beta iota in Mapping,Phase.
  pose proof Digits as Canonical. rewrite l49_pixel_native_digits in Canonical by exact Pixel.
  injection Canonical as Depth Height Width.
  change (pixel/4096=d) in Depth.
  change ((pixel/64) mod 64=h) in Height.
  change (pixel mod 64=w) in Width.
  assert (D:d<32) by (rewrite <-Depth;apply Nat.Div0.div_lt_upper_bound;exact Pixel).
  assert (H:h<64) by (rewrite <-Height;apply Nat.mod_upper_bound;lia).
  assert (X:w<64) by (rewrite <-Width;apply Nat.mod_upper_bound;lia).
  rewrite (proj1 Mapping),(proj2 Mapping),l49_native_phase_offset_word by assumption.
  fold (l49_native_warp_phase block warp) in Phase. rewrite Phase.
  destruct (nth_error phases (l49_native_warp_phase block warp)) as [view|] eqn:Selected.
  - set (offset:=(Z.of_nat (((batch*16+d/2)*32+h/2)*32+w/2)*64+Z.of_nat channel)%Z).
    fold offset.
    assert (SelectWord:nth_error (map (fun descriptor=>tc_load_word cfg context memory descriptor offset) phases)
      (l49_native_warp_phase block warp)=Some (tc_load_word cfg context memory view offset)).
    { now rewrite nth_error_map,Selected. }
    exact (f_equal (fun word=>policy_add word (tc_load_word cfg context memory bias (Z.of_nat channel)))
      (eq_sym (@nth_error_nth Z _ _ _ 0%Z SelectWord))).
  - apply nth_error_None in Selected. rewrite nth_overflow by (rewrite length_map;exact Selected). reflexivity.
Qed.

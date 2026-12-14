(** The layout used between a packed NHWC producer and a linear NCHW consumer.
    A stripe can cross an image boundary. One address law covers either case. *)
From Stdlib Require Import Arith.PeanoNat ArithRing Lia.
From Kcert.Spec.machine Require Import TransposeTiles.
Open Scope nat_scope.

Definition snt_address channels stripe pixel channel :=
  ((pixel / stripe)*channels+channel)*stripe+pixel mod stripe.

Lemma snt_div_mod_base base outer inner :
  inner < base -> ((outer*base+inner)/base=outer /\ (outer*base+inner) mod base=inner).
Proof.
  intro Inner. split; symmetry.
  - apply Nat.div_unique with (r:=inner);[exact Inner|ring].
  - apply Nat.mod_unique with (q:=outer);[exact Inner|ring].
Qed.

Theorem snt_exact_transpose channels stripe pixel channel :
  0 < stripe -> channel < channels ->
  tt_input_index {|tt_channels:=stripe;tt_pixels:=channels;tt_rounded:=false|}
    (snt_address channels stripe pixel channel)=pixel*channels+channel.
Proof.
  intros Stripe Channel. unfold snt_address,tt_input_index;cbn.
  assert (Offset:pixel mod stripe < stripe) by (apply Nat.mod_upper_bound;lia).
  destruct (snt_div_mod_base stripe (pixel/stripe*channels+channel) (pixel mod stripe) Offset)
    as [StripeQuot StripeRem].
  rewrite StripeQuot,StripeRem.
  destruct (snt_div_mod_base channels (pixel/stripe) channel Channel) as [ChannelQuot ChannelRem].
  rewrite ChannelQuot,ChannelRem.
  assert (Digit:pixel/stripe*stripe+pixel mod stripe=pixel).
  { pose proof (Nat.div_mod pixel stripe ltac:(lia));lia. }
  now rewrite Digit.
Qed.

Theorem snt_stripe_address_in_bounds channels stripe pixel channel stripes :
  0 < stripe -> channel < channels -> pixel < stripes*stripe ->
  snt_address channels stripe pixel channel < (stripes*channels)*stripe.
Proof.
  intros Stripe Channel Pixel.
  assert (Tile:pixel/stripe<stripes) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Offset:pixel mod stripe < stripe) by (apply Nat.mod_upper_bound;lia).
  assert (Row:pixel/stripe*channels+channel<stripes*channels).
  { apply Nat.lt_le_trans with ((pixel/stripe+1)*channels).
    - rewrite Nat.mul_add_distr_r;lia.
    - apply Nat.mul_le_mono_r;lia. }
  unfold snt_address. apply Nat.lt_le_trans with ((pixel/stripe*channels+channel+1)*stripe).
  - rewrite Nat.mul_add_distr_r;lia.
  - apply Nat.mul_le_mono_r;lia.
Qed.

Theorem snt_checked_consumer_site channels plane stripe batches row position stripes :
  0 < stripe -> 0 < channels -> row < batches*channels -> position < plane ->
  batches*plane <= stripes*stripe ->
  let image:=row/channels in let channel:=row mod channels in let pixel:=image*plane+position in
  snt_address channels stripe pixel channel < (stripes*channels)*stripe /\
  tt_input_index {|tt_channels:=stripe;tt_pixels:=channels;tt_rounded:=false|}
    (snt_address channels stripe pixel channel)=pixel*channels+channel.
Proof.
  intros Stripe Channels Row Position Capacity;cbn zeta.
  assert (Image:row/channels<batches) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Channel:row mod channels<channels) by (apply Nat.mod_upper_bound;lia).
  assert (Pixel:row/channels*plane+position < batches*plane).
  { apply Nat.lt_le_trans with ((row/channels+1)*plane).
    - rewrite Nat.mul_add_distr_r;lia.
    - apply Nat.mul_le_mono_r;lia. }
  split; [apply snt_stripe_address_in_bounds;lia|now apply snt_exact_transpose].
Qed.


Theorem snt_unique_consumer_word channels stripe pixel channel pixel' channel' :
  0 < stripe -> channel < channels -> channel' < channels ->
  snt_address channels stripe pixel channel=snt_address channels stripe pixel' channel' ->
  pixel=pixel' /\ channel=channel'.
Proof.
  intros Stripe Channel Channel' Addresses.
  apply (f_equal (tt_input_index {|tt_channels:=stripe;tt_pixels:=channels;tt_rounded:=false|})) in Addresses.
  rewrite !snt_exact_transpose in Addresses by assumption.
  destruct (snt_div_mod_base channels pixel channel Channel) as [Pixel Chan].
  destruct (snt_div_mod_base channels pixel' channel' Channel') as [Pixel' Chan'].
  split.
  - now rewrite <-Pixel,<-Pixel',Addresses.
  - now rewrite <-Chan,<-Chan',Addresses.
Qed.


Definition snt_nchw_address channels plane pixel channel :=
  (pixel/plane*channels+channel)*plane + pixel mod plane.

(** A four-word aligned store stays in one image even when a stripe crosses
    the boundary. A physical packed input transpose does not need padding
    between consecutive images when their plane has a multiple of four words. *)
Theorem snt_nchw_quad channels plane4 group channel lane :
  0 < plane4 -> lane < 4 ->
  snt_nchw_address channels (4*plane4) (4*group+lane) channel =
  snt_nchw_address channels (4*plane4) (4*group) channel + lane.
Proof.
  intros Plane Lane.
  pose proof (Nat.div_mod_eq group plane4) as Group.
  pose proof (Nat.mod_upper_bound group plane4 ltac:(lia)) as R.
  assert (Coordinates:forall k,k<4 ->
    (4*group+k)/(4*plane4)=group/plane4 /\
    (4*group+k) mod (4*plane4)=4*(group mod plane4)+k).
  { intros k K.
    replace (4*group+k) with ((group/plane4)*(4*plane4)+(4*(group mod plane4)+k)) by nia.
    apply snt_div_mod_base;lia. }
  destruct (Coordinates lane Lane) as [Q Rem].
  destruct (Coordinates 0 ltac:(lia)) as [Q0 Rem0]. rewrite Nat.add_0_r in Q0,Rem0.
  unfold snt_nchw_address. rewrite Q,Q0,Rem,Rem0. lia.
Qed.

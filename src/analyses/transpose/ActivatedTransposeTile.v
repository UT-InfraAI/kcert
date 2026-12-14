(** Address, ownership and word transport for one shared-memory tile. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ArithRing Lia.
From Kcert.Analyses Require Import samefusion.StripedNhwcTranspose epilogue.ScalarEpilogue epilogue.ScalarEpilogueWord.
Import ListNotations.
Open Scope nat_scope.

Definition tat_load_site group lane := (group/16,4*(group mod 16)+lane).
Definition tat_store_site group lane := (4*(group mod 32)+lane,group/32).
Definition tat_shared pixel channel := pixel*64+Nat.lxor channel (pixel/4).

Theorem tat_load_unique pixel channel : pixel<128 -> channel<64 ->
  exists group lane, group<2048 /\ lane<4 /\ tat_load_site group lane=(pixel,channel) /\
    forall q r, q<2048 -> r<4 -> tat_load_site q r=(pixel,channel) -> group=q /\ lane=r.
Proof.
  intros Pixel Channel.
  pose proof (Nat.mod_upper_bound channel 4 ltac:(lia)) as Rem.
  pose proof (Nat.Div0.div_lt_upper_bound channel 4 16 ltac:(lia)) as Quot.
  pose proof (Nat.div_mod_eq channel 4) as Parts.
  exists (pixel*16+channel/4),(channel mod 4).
  destruct (snt_div_mod_base 16 pixel (channel/4) Quot) as [X Y].
  split;[lia|]. split;[lia|]. split.
  - unfold tat_load_site. rewrite X,Y. f_equal. lia.
  - intros q r Q R Site. unfold tat_load_site in Site. injection Site as X' Y'.
    pose proof (Nat.mod_upper_bound q 16 ltac:(lia)) as Rq.
    destruct (snt_div_mod_base 4 (q mod 16) r R) as [QC RC].
    change (q/16=pixel) in X'. change (4*(q mod 16)+r=channel) in Y'.
    assert (CQ:channel/4=q mod 16) by (rewrite <-Y', Nat.mul_comm;exact QC).
    assert (CR:channel mod 4=r) by (rewrite <-Y', Nat.mul_comm;exact RC).
    pose proof (Nat.div_mod_eq q 16). lia.
Qed.

Theorem tat_store_unique pixel channel : pixel<128 -> channel<64 ->
  exists group lane, group<2048 /\ lane<4 /\ tat_store_site group lane=(pixel,channel) /\
    forall q r, q<2048 -> r<4 -> tat_store_site q r=(pixel,channel) -> group=q /\ lane=r.
Proof.
  intros Pixel Channel.
  pose proof (Nat.mod_upper_bound pixel 4 ltac:(lia)) as Rem.
  pose proof (Nat.Div0.div_lt_upper_bound pixel 4 32 ltac:(lia)) as Quot.
  pose proof (Nat.div_mod_eq pixel 4) as Parts.
  exists (channel*32+pixel/4),(pixel mod 4).
  destruct (snt_div_mod_base 32 channel (pixel/4) Quot) as [X Y].
  split;[lia|]. split;[lia|]. split.
  - unfold tat_store_site. rewrite X,Y. f_equal. lia.
  - intros q r Q R Site. unfold tat_store_site in Site. injection Site as X' Y'.
    pose proof (Nat.mod_upper_bound q 32 ltac:(lia)) as Rq.
    destruct (snt_div_mod_base 4 (q mod 32) r R) as [QC RC].
    change (4*(q mod 32)+r=pixel) in X'. change (q/32=channel) in Y'.
    assert (PQ:pixel/4=q mod 32) by (rewrite <-X', Nat.mul_comm;exact QC).
    assert (PR:pixel mod 4=r) by (rewrite <-X', Nat.mul_comm;exact RC).
    pose proof (Nat.div_mod_eq q 32). lia.
Qed.

Lemma tat_xor_width a b : a<64 -> b<64 -> Nat.lxor a b<64.
Proof.
  intros A B. destruct (Nat.lxor a b) eqn:X;[lia|].
  assert (Pos:0<Nat.lxor a b) by (rewrite X;lia).
  assert (LA:Nat.log2 a<6).
  { destruct a as [|a];[exact (Nat.lt_0_succ 5)|].
    exact (proj1 (Nat.log2_lt_pow2 (S a) 6 (Nat.lt_0_succ a)) A). }
  assert (LB:Nat.log2 b<6).
  { destruct b as [|b];[exact (Nat.lt_0_succ 5)|].
    exact (proj1 (Nat.log2_lt_pow2 (S b) 6 (Nat.lt_0_succ b)) B). }
  rewrite <-X. change (Nat.lxor a b<2^6).
  apply (proj2(Nat.log2_lt_pow2 _ 6 Pos)).
  pose proof (Nat.log2_lxor a b). lia.
Qed.

Theorem tat_shared_range pixel channel : pixel<128 -> channel<64 -> tat_shared pixel channel<128*64.
Proof.
  intros P C. unfold tat_shared.
  pose proof (Nat.Div0.div_lt_upper_bound pixel 4 32 ltac:(lia)).
  pose proof (tat_xor_width channel (pixel/4) ltac:(lia) ltac:(lia)) as Width.
  apply Nat.lt_le_trans with ((pixel+1)*64).
  - rewrite Nat.mul_add_distr_r. change (pixel*64+Nat.lxor channel (pixel/4)<pixel*64+64).
    now apply Nat.add_lt_mono_l.
  - apply Nat.mul_le_mono_r. lia.
Qed.

Theorem tat_shared_unique pixel channel pixel' channel' :
  pixel<128 -> channel<64 -> pixel'<128 -> channel'<64 ->
  tat_shared pixel channel=tat_shared pixel' channel' -> pixel=pixel' /\ channel=channel'.
Proof.
  intros P C P' C'. unfold tat_shared. intro Same.
  pose proof (Nat.Div0.div_lt_upper_bound pixel 4 32 ltac:(lia)).
  pose proof (Nat.Div0.div_lt_upper_bound pixel' 4 32 ltac:(lia)).
  destruct (snt_div_mod_base 64 pixel _ (tat_xor_width channel (pixel/4) ltac:(lia) ltac:(lia))) as [A B].
  destruct (snt_div_mod_base 64 pixel' _ (tat_xor_width channel' (pixel'/4) ltac:(lia) ltac:(lia))) as [A' B'].
  rewrite Same,A' in A. rewrite Same,B' in B. subst pixel'. split;[reflexivity|].
  apply (f_equal (fun c=>Nat.lxor c (pixel/4))) in B.
  rewrite !Nat.lxor_assoc,!Nat.lxor_nilpotent,!Nat.lxor_0_r in B. now symmetry.
Qed.

(** Matching the load owner's logical word, channel and literal graph also
    matches the store owner's epilogue value, for every documented hardware
    interpretation supplied by the source machine. *)
Theorem tat_channel_word_transport hw root ops dot channel_id channel output load word other_load other_word :
  (forall view n,In view (ep_tail_views ops) -> load view n=other_load view n) -> word=other_word ->
  ep_word hw root ops dot [(channel_id,channel)] output load word =
  ep_word hw root ops dot [(channel_id,channel)] output other_load other_word.
Proof. intros Same ->. now apply ep_word_load_ext. Qed.

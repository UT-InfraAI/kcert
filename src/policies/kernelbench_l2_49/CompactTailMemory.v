(** The channel kernel publishes one transposed tile. A write site maps
    to the shared word produced by that output channel and spatial point. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Reals.Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Numerics.output Require Import Tf32PipelineStage WgmmaSplitReduceCover.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout CompactTailAddress
  CompactTailCaller CompactView CompactPhaseWord CompactArithmetic CompactTailRow.
Import ListNotations.
Local Open Scope nat_scope.

Definition l49_tail_compute_slot warp iteration lane part :=
  l49_tile_slot (lane+32*part) (l49_compute_position warp iteration).

Definition l49_tail_read_slot warp iteration lane segment :=
  l49_tile_slot (l49_write_channel warp iteration) (l49_write_position lane segment).

Theorem l49_tail_read_slot_computed : forall warp iteration lane segment,
  warp<8 -> iteration<8 -> lane<32 -> segment<2 ->
  let channel:=l49_write_channel warp iteration in
  let position:=l49_write_position lane segment in
  exists producer step thread part,
    producer<8 /\ step<8 /\ thread<32 /\ part<2 /\
    thread+32*part=channel /\ l49_compute_position producer step=position /\
    l49_tail_compute_slot producer step thread part=l49_tail_read_slot warp iteration lane segment.
Proof.
  intros warp iteration lane segment W I L S channel position.
  assert (C:channel<64) by (unfold channel,l49_write_channel;lia).
  assert (P:position<64) by (unfold position,l49_write_position;lia).
  destruct (l49_tile_compute_and_write_cover _ _ C P) as (Owner & Step & Position & _).
  exists (position mod 8),(position/8),(channel mod 32),(channel/32).
  assert (Part:channel/32<2) by (apply Nat.Div0.div_lt_upper_bound;exact C).
  assert (Thread:channel mod 32<32) by (apply Nat.mod_upper_bound;lia).
  assert (Channel:channel mod 32+32*(channel/32)=channel).
  { rewrite Nat.add_comm. symmetry. apply Nat.div_mod_eq. }
  repeat split;try assumption. unfold l49_tail_compute_slot,l49_tail_read_slot.
  rewrite Channel,Position. reflexivity.
Qed.

Definition l49_tail_publication batches (value:nat->nat->nat->Z) (log:list (nat*Z)) :=
  (forall address raw,In (address,raw) log ->
    exists block warp iteration lane segment,
      block<32768 /\ l49_tail_batch block<batches /\
      warp<8 /\ iteration<8 /\ lane<32 /\ segment<2 /\
      address=l49_tail_store_index block warp iteration lane segment /\
      raw=value (l49_tail_batch block) (l49_write_channel warp iteration)
        (l49_tail_spatial block (l49_write_position lane segment))) /\
  (forall block warp iteration lane segment,
    block<32768 -> l49_tail_batch block<batches ->
    warp<8 -> iteration<8 -> lane<32 -> segment<2 ->
    In (l49_tail_store_index block warp iteration lane segment,
      value (l49_tail_batch block) (l49_write_channel warp iteration)
        (l49_tail_spatial block (l49_write_position lane segment))) log).

Definition l49_tail_block_log batches (value:nat->nat->nat->Z) block :=
  if l49_tail_batch block<?batches then
    flat_map (fun warp=>flat_map (fun iteration=>flat_map (fun lane=>map (fun segment=>
      (l49_tail_store_index block warp iteration lane segment,
       value (l49_tail_batch block) (l49_write_channel warp iteration)
         (l49_tail_spatial block (l49_write_position lane segment))))
      (seq 0 2)) (seq 0 32)) (seq 0 8)) (seq 0 8)
  else [].

Definition l49_tail_log batches value :=
  flat_map (l49_tail_block_log batches value) (seq 0 32768).

Theorem l49_tail_log_publication : forall batches value,
  l49_tail_publication batches value (l49_tail_log batches value).
Proof.
  intros batches value. unfold l49_tail_publication,l49_tail_log. split.
  - intros address raw Member.
    apply in_flat_map in Member as [block [Block Member]].
    unfold l49_tail_block_log in Member.
    destruct (l49_tail_batch block<?batches) eqn:Active;[|contradiction].
    apply Nat.ltb_lt in Active.
    apply in_flat_map in Member as [warp [Warp Member]].
    apply in_flat_map in Member as [iteration [Iteration Member]].
    apply in_flat_map in Member as [lane [Lane Member]].
    apply in_map_iff in Member as [segment [Pair Segment]].
    injection Pair as Address Raw.
    exists block,warp,iteration,lane,segment.
    apply in_seq in Block,Warp,Iteration,Lane,Segment. cbn [Nat.add] in *.
    repeat split;lia.
  - intros block warp iteration lane segment Block Active Warp Iteration Lane Segment.
    apply in_flat_map. exists block. split;[apply in_seq;lia|].
    unfold l49_tail_block_log. rewrite (proj2 (Nat.ltb_lt _ _) Active).
    apply in_flat_map. exists warp. split;[apply in_seq;lia|].
    apply in_flat_map. exists iteration. split;[apply in_seq;lia|].
    apply in_flat_map. exists lane. split;[apply in_seq;lia|].
    apply in_map_iff. exists segment. split;[reflexivity|apply in_seq;lia].
Qed.

Lemma l49_logical_store_injective : forall batch channel spatial other c p,
  channel<64 -> spatial<pt_volume (pt_double l49_pinned_size) ->
  c<64 -> p<pt_volume (pt_double l49_pinned_size) ->
  l49_output_address l49_pinned_size 64 batch channel spatial=
    l49_output_address l49_pinned_size 64 other c p ->
  batch=other /\ channel=c /\ spatial=p.
Proof.
  intros batch channel spatial other c p C S C' S' Same.
  pose proof (l49_output_decode_address l49_pinned_size 64 batch channel spatial C S) as Left.
  pose proof (l49_output_decode_address l49_pinned_size 64 other c p C' S') as Right.
  cbv zeta in Left,Right. rewrite Same in Left. rewrite Right in Left. symmetry in Left.
  split;[exact (f_equal (fun t:nat*nat*nat=>fst (fst t)) Left)|].
  split;[exact (f_equal (fun t:nat*nat*nat=>snd (fst t)) Left)|].
  exact (f_equal (fun t:nat*nat*nat=>snd t) Left).
Qed.

Theorem l49_tail_active_word_published : forall cfg cells batches value log batch channel spatial,
  batches<=16 -> batch<batches -> channel<64 -> spatial<pt_volume (pt_double l49_pinned_size) ->
  l49_tail_publication batches value log ->
  let index:=l49_output_address l49_pinned_size 64 batch channel spatial in
  read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat index)%Z 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 (value batch channel spatial)).
Proof.
  intros cfg cells batches value log batch channel spatial Capacity B C S [Only Every] index.
  destruct (l49_tail_store_covers batches batch channel spatial Capacity B C S)
    as (block & warp & iteration & lane & segment & Block & Active & Warp & Iteration & Lane & Segment & Address).
  pose proof (Every _ _ _ _ _ Block Active Warp Iteration Lane Segment) as Present.
  rewrite Address in Present. fold index in Present.
  assert (Written:exists word,In (index,word) log) by eauto.
  destruct (wp_latest_published _ _ Written) as [word [Latest Member]].
  destruct (Only _ _ Member)
    as (other & w & i & l & s & Other & Active' & W & I & L & S' & Address' & ->).
  destruct (l49_tail_store_coordinates other w i l s W I L S') as [C' P'].
  destruct (l49_logical_store_injective batch channel spatial (l49_tail_batch other)
    (l49_write_channel w i) (l49_tail_spatial other (l49_write_position l s)) C S C' P' Address')
    as [Batch [Channel Spatial]].
  rewrite Batch,Channel,Spatial. now apply wp_latest_stored_bytes.
Qed.

Theorem l49_tail_inactive_word_untouched : forall cfg cells batches value log index,
  batches*64*pt_volume (pt_double l49_pinned_size)<=index ->
  l49_tail_publication batches value log ->
  read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat index)%Z 4 =
    read_bytes cells (4*Z.of_nat index)%Z 4.
Proof.
  intros cfg cells batches value log index Inactive [Only _].
  apply l49_unpublished_word_untouched. intros word Member.
  destruct (Only _ _ Member) as (block & warp & iteration & lane & segment &
    Block & Active & Warp & Iteration & Lane & Segment & -> & Value).
  pose proof (l49_tail_stores_only_active_words _ _ _ _ _ _ Active Warp Iteration Lane Segment). lia.
Qed.

Theorem l49_tail_publishes_serial_word : forall hw cfg cells batches logits spread batch channel spatial word,
  fp32_hardware_documented hw ->
  batches<=16 -> batch<batches -> channel<64 -> spatial<pt_volume (pt_double l49_pinned_size) ->
  let row:=logits batch spatial in
  (forall j,j<64 -> policy_finite (row j)) ->
  (forall a b,a<64 -> b<64 -> (fp32_word_real (row a)-fp32_word_real (row b)<=spread)%R) ->
  let terms:=l49_row_term hw row (l49_owned_maximum row) in
  let probability:=l49_native_probability hw terms channel in
  let divisor:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 probability)) in
  policy_finite probability ->
  (bpow radix2 (-126)<=Rabs (fp32_word_real divisor)<bpow radix2 126)%R ->
  l49_serial_channel_word hw row channel=Some word ->
  let idx:=l49_output_address l49_pinned_size 64 batch channel spatial in
  let values:=fun b c s=>l49_native_channel_word hw (logits b s) c in
  read_bytes (wp_log_cells cfg (l49_tail_log batches values) cells) (4*Z.of_nat idx)%Z 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 word).
Proof.
  intros hw cfg cells batches logits spread batch channel spatial word
    Documented Capacity B C S row Finite Span terms probability divisor Q Range Serial idx values.
  pose proof (l49_native_channel_matches_serial hw row spread channel
    Documented Finite Span C Q Range) as Same.
  rewrite Serial in Same. injection Same as Equal. rewrite Equal.
  apply (l49_tail_active_word_published cfg cells batches values);try assumption.
  apply l49_tail_log_publication.
Qed.

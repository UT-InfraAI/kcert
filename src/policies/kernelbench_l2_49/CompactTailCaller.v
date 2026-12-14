(** The tail launches all output tiles. Its uniform batch guard implies
    that its entire input tile has been written by the phase stages. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout CompactTailAddress.

Open Scope nat_scope.

Definition l49_blocks_per_batch := 32*64.
Definition l49_tail_batch block := block / l49_blocks_per_batch.
Definition l49_tail_spatial block position := (block mod l49_blocks_per_batch)*64+position.

Lemma l49_tail_tile_batch : forall block position,
  position < 64 ->
  let pixel := block*64+position in
  pixel / pt_volume (pt_double l49_pinned_size) = l49_tail_batch block /\
  pixel mod pt_volume (pt_double l49_pinned_size) = l49_tail_spatial block position.
Proof.
  intros block position P pixel.
  assert (B : block mod l49_blocks_per_batch < l49_blocks_per_batch).
  { apply Nat.mod_upper_bound. unfold l49_blocks_per_batch;lia. }
  pose proof (pt_digit_bound _ _ _ _ B P) as Local.
  unfold pixel, l49_tail_batch, l49_tail_spatial.
  change (pt_volume (pt_double l49_pinned_size)) with (l49_blocks_per_batch*64).
  replace (block*64+position) with
    ((block/l49_blocks_per_batch)*(l49_blocks_per_batch*64)+(block mod l49_blocks_per_batch*64+position)).
  - apply pt_divmod. exact Local.
  - pose proof (Nat.div_mod_eq block l49_blocks_per_batch). nia.
Qed.

Definition l49_tail_store_index block warp iteration lane segment :=
  l49_output_address l49_pinned_size 64
    (l49_tail_batch block) (l49_write_channel warp iteration)
    (l49_tail_spatial block (l49_write_position lane segment)).

Lemma l49_tail_store_coordinates : forall block warp iteration lane segment,
  warp<8 -> iteration<8 -> lane<32 -> segment<2 ->
  l49_write_channel warp iteration<64 /\
  l49_tail_spatial block (l49_write_position lane segment)<pt_volume (pt_double l49_pinned_size).
Proof.
  intros block warp iteration lane segment W I L S. split.
  - unfold l49_write_channel;lia.
  - unfold l49_tail_spatial,l49_write_position.
    change (pt_volume (pt_double l49_pinned_size)) with (l49_blocks_per_batch*64).
    apply pt_digit_bound;[apply Nat.mod_upper_bound;unfold l49_blocks_per_batch|];lia.
Qed.

Corollary l49_tail_stores_only_active_words : forall batches block warp iteration lane segment,
  l49_tail_batch block<batches -> warp<8 -> iteration<8 -> lane<32 -> segment<2 ->
  l49_tail_store_index block warp iteration lane segment <
    batches*64*pt_volume (pt_double l49_pinned_size).
Proof.
  intros batches block warp iteration lane segment Active W I L S.
  destruct (l49_tail_store_coordinates block warp iteration lane segment W I L S) as [Channel Spatial].
  unfold l49_tail_store_index. apply l49_output_address_active;assumption.
Qed.

Theorem l49_tail_store_covers : forall batches batch channel spatial,
  batches<=16 -> batch<batches -> channel<64 -> spatial<pt_volume (pt_double l49_pinned_size) ->
  exists block warp iteration lane segment,
    block<32768 /\ l49_tail_batch block<batches /\
    warp<8 /\ iteration<8 /\ lane<32 /\ segment<2 /\
    l49_tail_store_index block warp iteration lane segment=l49_output_address l49_pinned_size 64 batch channel spatial.
Proof.
  intros batches batch channel spatial B Active C P.
  set (tile:=spatial/64). set (local:=spatial mod 64).
  assert (Tile:tile<l49_blocks_per_batch).
  { unfold tile,l49_blocks_per_batch. apply Nat.Div0.div_lt_upper_bound. exact P. }
  assert (Local:local<64) by (apply Nat.mod_upper_bound;lia).
  destruct (pt_divmod batch l49_blocks_per_batch tile Tile) as [Batch TileAt].
  destruct (l49_tile_compute_and_write_cover _ _ C Local)
    as [_ [_ [_ [Warp [Iteration [WriteChannel [Lane [Segment WritePosition]]]]]]]].
  exists (batch*l49_blocks_per_batch+tile),(channel mod 8),(channel/8),(local mod 32),(local/32).
  unfold l49_tail_store_index,l49_tail_batch,l49_tail_spatial.
  rewrite Batch,TileAt,WriteChannel,WritePosition.
  replace (tile*64+local) with spatial by (unfold tile,local;rewrite (Nat.mul_comm (spatial/64) 64);apply Nat.div_mod_eq).
  repeat split; try assumption.
  change (batch*l49_blocks_per_batch+tile<16*l49_blocks_per_batch).
  apply pt_digit_bound;lia.
Qed.

Theorem l49_tail_store_unique : forall block warp iteration lane segment other w i l s,
  warp<8 -> iteration<8 -> lane<32 -> segment<2 -> w<8 -> i<8 -> l<32 -> s<2 ->
  l49_tail_store_index block warp iteration lane segment=l49_tail_store_index other w i l s ->
  block=other /\ warp=w /\ iteration=i /\ lane=l /\ segment=s.
Proof.
  intros block warp iteration lane segment other w i l s W I L S W' I' L' S' Eq.
  destruct (l49_tail_store_coordinates block warp iteration lane segment W I L S) as [Channel Spatial].
  destruct (l49_tail_store_coordinates other w i l s W' I' L' S') as [Channel' Spatial'].
  unfold l49_tail_store_index in Eq.
  pose proof (l49_output_decode_address l49_pinned_size 64 (l49_tail_batch block)
    (l49_write_channel warp iteration) (l49_tail_spatial block (l49_write_position lane segment))
    Channel Spatial) as Left.
  pose proof (l49_output_decode_address l49_pinned_size 64 (l49_tail_batch other)
    (l49_write_channel w i) (l49_tail_spatial other (l49_write_position l s)) Channel' Spatial') as Right.
  cbv zeta in Left,Right. rewrite Eq in Left.
  assert (Batch:l49_tail_batch block=l49_tail_batch other) by congruence.
  assert (Channels:l49_write_channel warp iteration=l49_write_channel w i) by congruence.
  assert (Positions:l49_tail_spatial block (l49_write_position lane segment)=
    l49_tail_spatial other (l49_write_position l s)) by congruence.
  unfold l49_tail_spatial,l49_write_position in Positions.
  destruct (pt_divmod (block mod l49_blocks_per_batch) 64 (32*segment+lane) ltac:(lia)) as [Tile Local].
  destruct (pt_divmod (other mod l49_blocks_per_batch) 64 (32*s+l) ltac:(lia)) as [Tile' Local'].
  rewrite Positions,Tile' in Tile. rewrite Positions,Local' in Local.
  assert (Block:block=other).
  { unfold l49_tail_batch in Batch.
    rewrite (Nat.div_mod_eq block l49_blocks_per_batch),(Nat.div_mod_eq other l49_blocks_per_batch).
    now rewrite Batch,<-Tile. }
  unfold l49_write_channel in Channels. repeat split;lia.
Qed.

Theorem l49_tail_active_accesses : forall rows batches block warp iteration lane part,
  batches <= 16 -> batches*64 <= rows -> l49_tail_batch block < batches ->
  warp < 8 -> iteration < 8 -> lane < 32 -> part < 2 ->
  let batch := l49_tail_batch block in
  let position := l49_tail_spatial block (l49_compute_position warp iteration) in
  let channel := lane+32*part in
  let phase := pt_plane_of l49_pinned_size position in
  let read := l49_phase_read_address l49_pinned_size 16 64 batch channel position in
  batch*64+channel < rows /\
  phase < 8 /\
  phase*l49_phase_words l49_pinned_size 16 64 <= read <
    phase*l49_phase_words l49_pinned_size 16 64 + l49_phase_words l49_pinned_size batches 64 /\
  l49_output_address l49_pinned_size 64 batch channel position <
    batches*64*pt_volume (pt_double l49_pinned_size).
Proof.
  intros rows batches block warp iteration lane part B R Active W I L P batch position channel phase read.
  assert (C : channel<64) by (unfold channel;lia).
  assert (S : position<pt_volume (pt_double l49_pinned_size)).
  { unfold position,l49_tail_spatial,l49_compute_position.
    change (pt_volume (pt_double l49_pinned_size)) with (l49_blocks_per_batch*64).
    apply pt_digit_bound; [apply Nat.mod_upper_bound; unfold l49_blocks_per_batch|]; lia. }
  split; [lia|].
  unfold phase,read.
  pose proof (l49_logical_read_active l49_pinned_size 16 64 batches batch channel position B Active C S) as Reads.
  cbv zeta in Reads. split; [exact (proj1 Reads)|]. split; [exact (proj2 Reads)|].
  apply l49_output_address_active; assumption.
Qed.

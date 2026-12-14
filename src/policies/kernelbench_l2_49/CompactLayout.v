(** Compact phase-major logits and the contiguous logical output of #49.
    Each phase stores exactly the live spatial positions in NDHWC order. The
    batch capacity is part of the workspace stride and is independent of the
    active prefix. The finishing stage writes NCDHW words. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.

Open Scope nat_scope.

Definition l49_phase_words size capacity channels :=
  capacity * pt_volume size * channels.

Definition l49_compact_address size capacity channels phase batch spatial channel :=
  ((phase * capacity + batch) * pt_volume size + spatial) * channels + channel.

Definition l49_output_address size channels batch channel spatial :=
  (batch * channels + channel) * pt_volume (pt_double size) + spatial.

Definition l49_phase_read_address size capacity channels batch channel spatial :=
  l49_compact_address size capacity channels (pt_plane_of size spatial) batch
    (pt_local_of size spatial) channel.

Lemma l49_compact_active_interval :
  forall size capacity channels active phase batch spatial channel,
  active <= capacity -> batch < active -> spatial < pt_volume size ->
  channel < channels ->
  phase * l49_phase_words size capacity channels <=
    l49_compact_address size capacity channels phase batch spatial channel <
    phase * l49_phase_words size capacity channels + l49_phase_words size active channels.
Proof.
  intros size capacity channels active phase batch spatial channel A B S C.
  unfold l49_compact_address, l49_phase_words.
  pose proof (pt_digit_bound _ _ _ _ B S) as Pixel.
  pose proof (pt_digit_bound _ _ _ _ Pixel C) as Word.
  nia.
Qed.

Lemma l49_compact_phase_separated :
  forall size capacity channels active phase other batch spatial channel other_batch other_spatial other_channel,
  active <= capacity -> phase <> other ->
  batch < active -> other_batch < active ->
  spatial < pt_volume size -> other_spatial < pt_volume size ->
  channel < channels -> other_channel < channels ->
  l49_compact_address size capacity channels phase batch spatial channel <>
  l49_compact_address size capacity channels other other_batch other_spatial other_channel.
Proof.
  intros size capacity channels active phase other batch spatial channel other_batch other_spatial other_channel
    A NE B B' S S' C C' Equal.
  pose proof (l49_compact_active_interval _ _ _ _ phase _ _ _ A B S C) as Left.
  pose proof (l49_compact_active_interval _ _ _ _ other _ _ _ A B' S' C') as Right.
  set (stride := l49_phase_words size capacity channels) in *.
  assert (Prefix : l49_phase_words size active channels <= stride).
  { unfold stride, l49_phase_words. now apply Nat.mul_le_mono_r, Nat.mul_le_mono_r. }
  assert (Disjoint : forall first second, first < second ->
    first * stride + stride <= second * stride).
  { intros first second Less.
    replace (first * stride + stride) with (Nat.succ first * stride) by apply Nat.mul_succ_l.
    now apply Nat.mul_le_mono_r. }
  destruct (Nat.lt_ge_cases phase other) as [Less|Greater].
  - specialize (Disjoint phase other Less). lia.
  - assert (other < phase) by lia. specialize (Disjoint other phase H). lia.
Qed.

Definition l49_compact_decode size capacity channels word :=
  (word / channels / pt_volume size / capacity,
   word / channels / pt_volume size mod capacity,
   word / channels mod pt_volume size, word mod channels).

Lemma l49_compact_decode_address :
  forall size capacity channels phase batch spatial channel,
  batch < capacity -> spatial < pt_volume size -> channel < channels ->
  l49_compact_decode size capacity channels
    (l49_compact_address size capacity channels phase batch spatial channel) =
    (phase, batch, spatial, channel).
Proof.
  intros size capacity channels phase batch spatial channel B S C.
  unfold l49_compact_decode, l49_compact_address.
  destruct (pt_divmod ((phase * capacity + batch) * pt_volume size + spatial) channels channel C)
    as [Pixel Channel].
  destruct (pt_divmod (phase * capacity + batch) (pt_volume size) spatial S) as [Volume Position].
  destruct (pt_divmod phase capacity batch B) as [Phase Batch].
  now rewrite Pixel, Channel, Volume, Position, Phase, Batch.
Qed.

Theorem l49_compact_read_after_phase_write :
  forall size capacity channels phase batch spatial channel,
  phase < 8 -> spatial < pt_volume size ->
  l49_phase_read_address size capacity channels batch channel (pt_logical size phase spatial) =
  l49_compact_address size capacity channels phase batch spatial channel.
Proof.
  intros size capacity channels phase batch spatial channel P S.
  destruct (pt_phase_to_logical _ _ _ P S) as [_ [Phase Position]].
  unfold l49_phase_read_address. now rewrite Phase, Position.
Qed.

Theorem l49_logical_read_active :
  forall size capacity channels active batch channel logical,
  active <= capacity -> batch < active -> channel < channels ->
  logical < pt_volume (pt_double size) ->
  let phase := pt_plane_of size logical in
  phase < 8 /\
  phase * l49_phase_words size capacity channels <=
     l49_phase_read_address size capacity channels batch channel logical <
  phase * l49_phase_words size capacity channels + l49_phase_words size active channels.
Proof.
  intros size capacity channels active batch channel logical A B C L phase.
  destruct (pt_logical_to_phase _ _ L) as [P [S _]].
  split; [exact P|].
  apply l49_compact_active_interval; assumption.
Qed.

Lemma l49_output_address_active :
  forall size active channels batch channel spatial,
  batch < active -> channel < channels -> spatial < pt_volume (pt_double size) ->
  l49_output_address size channels batch channel spatial <
  active * channels * pt_volume (pt_double size).
Proof.
  intros. unfold l49_output_address.
  apply pt_digit_bound; [apply pt_digit_bound|]; assumption.
Qed.

Lemma l49_output_decode_address :
  forall size channels batch channel spatial,
  channel < channels -> spatial < pt_volume (pt_double size) ->
  let word := l49_output_address size channels batch channel spatial in
    (word / pt_volume (pt_double size) / channels,
     word / pt_volume (pt_double size) mod channels,
     word mod pt_volume (pt_double size)) = (batch, channel, spatial).
Proof.
  intros size channels batch channel spatial C S word.
  unfold word, l49_output_address.
  destruct (pt_divmod (batch * channels + channel) (pt_volume (pt_double size)) spatial S)
    as [Row Spatial].
  destruct (pt_divmod batch channels channel C) as [Batch Channel].
  now rewrite Row, Spatial, Batch, Channel.
Qed.

Lemma l49_volume_of_double : forall size,
  pt_volume (pt_double size) = 8 * pt_volume size.
Proof.
  intros [d h w].
  unfold pt_double, pt_pair, pt_volume; simpl. nia.
Qed.

Lemma l49_compact_capacity :
  forall size capacity channels,
  8 * l49_phase_words size capacity channels =
  capacity * channels * pt_volume (pt_double size).
Proof.
  intros. rewrite l49_volume_of_double. unfold l49_phase_words. nia.
Qed.

(** Warp lane [l] reads channels [l] and [32+l] of its position.
    Its partner values occupy separate consecutive channel intervals. *)
Lemma l49_lane_reads :
  forall size capacity phase batch spatial lane,
  lane < 32 ->
  let base := l49_compact_address size capacity 64 phase batch spatial 0 in
  l49_compact_address size capacity 64 phase batch spatial lane = base + lane /\
  l49_compact_address size capacity 64 phase batch spatial (32 + lane) = base + 32 + lane /\
  base + 32 + lane < base + 64.
Proof.
  intros. unfold base, l49_compact_address. lia.
Qed.

(** The 256-thread finish uses eight warps per CTA. Each producer
    iteration owns one position per warp. The consumers read one channel
    per warp and two 32-position segments per channel. *)
Definition l49_tile_slot channel position := channel * 65 + position.
Definition l49_compute_position warp iteration := 8 * iteration + warp.
Definition l49_write_position lane segment := 32 * segment + lane.
Definition l49_write_channel warp iteration := 8 * iteration + warp.

Lemma l49_tile_slot_range :
  forall channel position, channel < 64 -> position < 64 ->
  l49_tile_slot channel position < 64 * 65 /\
  l49_tile_slot channel position mod 65 <> 64.
Proof.
  intros channel position C P. unfold l49_tile_slot.
  destruct (pt_divmod channel 65 position ltac:(lia)) as [_ Position].
  rewrite Position. split; lia.
Qed.

Lemma l49_tile_slot_injective :
  forall channel position other_channel other_position,
  position < 64 -> other_position < 64 ->
  l49_tile_slot channel position = l49_tile_slot other_channel other_position ->
  channel = other_channel /\ position = other_position.
Proof.
  intros channel position other_channel other_position P P' Equal.
  unfold l49_tile_slot in Equal.
  destruct (pt_divmod channel 65 position ltac:(lia)) as [C X].
  destruct (pt_divmod other_channel 65 other_position ltac:(lia)) as [C' X'].
  split; congruence.
Qed.

Theorem l49_tile_compute_and_write_cover :
  forall channel position, channel < 64 -> position < 64 ->
  position mod 8 < 8 /\ position / 8 < 8 /\
  l49_compute_position (position mod 8) (position / 8) = position /\
  channel mod 8 < 8 /\ channel / 8 < 8 /\
  l49_write_channel (channel mod 8) (channel / 8) = channel /\
  position mod 32 < 32 /\ position / 32 < 2 /\
  l49_write_position (position mod 32) (position / 32) = position.
Proof.
  intros channel position C P.
  repeat split; try (apply Nat.mod_upper_bound; lia);
    try (apply Nat.Div0.div_lt_upper_bound; lia).
  - unfold l49_compute_position. symmetry. apply Nat.div_mod_eq.
  - unfold l49_write_channel. symmetry. apply Nat.div_mod_eq.
  - unfold l49_write_position. symmetry. apply Nat.div_mod_eq.
Qed.

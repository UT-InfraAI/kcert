(** The four cropped NHWC planes of the 256 by 256 stride-two output. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Analyses Require Import samefusion.StripedNhwcTranspose transpose.ActivatedTransposeTile.

Open Scope nat_scope.

Definition ptt_width (odd : bool) := if odd then 129 else 128.
Definition ptt_plane odd_h odd_w := ptt_width odd_h * ptt_width odd_w.
Definition ptt_offset (odd_h odd_w : bool) :=
  (if odd_h then ptt_width odd_w else 0) + (if odd_w then 1 else 0).
Definition ptt_pixel odd_h odd_w batch hq wq :=
  batch * ptt_plane odd_h odd_w + hq * ptt_width odd_w + wq + ptt_offset odd_h odd_w.

Definition ptt_physical_site odd_h odd_w batch hq wq channel :=
  ptt_pixel odd_h odd_w batch hq wq * 64 + channel.

Lemma ptt_cropped_plane odd_h odd_w batch hq wq :
  hq < 128 -> wq < 128 ->
  batch * ptt_plane odd_h odd_w <= ptt_pixel odd_h odd_w batch hq wq <
  (batch + 1) * ptt_plane odd_h odd_w.
Proof. destruct odd_h, odd_w; unfold ptt_pixel, ptt_plane, ptt_offset, ptt_width; lia. Qed.

Theorem ptt_original_word odd_h odd_w batch batches hq wq channel :
  batch < batches -> hq < 128 -> wq < 128 -> channel < 64 ->
  (ptt_pixel odd_h odd_w batch hq wq mod (batches * ptt_plane odd_h odd_w)) * 64 + channel =
    ptt_physical_site odd_h odd_w batch hq wq channel /\
  ptt_physical_site odd_h odd_w batch hq wq channel < batches * ptt_plane odd_h odd_w * 64.
Proof.
  intros Batch H W C.
  pose proof (ptt_cropped_plane odd_h odd_w batch hq wq H W) as [_ P].
  assert (Limit : ptt_pixel odd_h odd_w batch hq wq < batches * ptt_plane odd_h odd_w).
  { eapply Nat.lt_le_trans; [exact P|]. apply Nat.mul_le_mono_r. lia. }
  unfold ptt_physical_site. rewrite Nat.mod_small by exact Limit. split; lia.
Qed.

Definition ptt_phase_number (odd_h odd_w : bool) := (if odd_h then 2 else 0) + (if odd_w then 1 else 0).
Definition ptt_old_read {A} (load : nat -> nat -> A) batches batch hq wq channel odd_h odd_w :=
  load (ptt_phase_number odd_h odd_w)
    ((ptt_pixel odd_h odd_w batch hq wq mod (batches * ptt_plane odd_h odd_w)) * 64 + channel).

Theorem ptt_selected_word {A} (load : nat -> nat -> A) batches batch hq wq channel (odd_h odd_w : bool) :
  batch < batches -> hq < 128 -> wq < 128 -> channel < 64 ->
  let read := ptt_old_read load batches batch hq wq channel in
  (if odd_h then (if odd_w then read true true else read true false)
   else (if odd_w then read false true else read false false)) =
  load (ptt_phase_number odd_h odd_w) (ptt_physical_site odd_h odd_w batch hq wq channel).
Proof.
  intros B H W C. cbn zeta.
  pose proof (proj1 (ptt_original_word odd_h odd_w batch batches hq wq channel B H W C)) as Address.
  destruct odd_h, odd_w; unfold ptt_old_read; now rewrite Address.
Qed.

Theorem ptt_input_quad odd_h odd_w batch batches hq wq group :
  batch < batches -> hq < 128 -> wq < 128 -> group < 16 ->
  ptt_physical_site odd_h odd_w batch hq wq (4*group) mod 4 = 0 /\
  ptt_physical_site odd_h odd_w batch hq wq (4*group) + 3 < batches * ptt_plane odd_h odd_w * 64.
Proof.
  intros Batch H W G.
  destruct (ptt_original_word odd_h odd_w batch batches hq wq (4*group+3) Batch H W ltac:(lia)) as [_ Last].
  unfold ptt_physical_site in Last |- *.
  split; [|lia].
  replace (ptt_pixel odd_h odd_w batch hq wq * 64 + 4 * group) with
    ((ptt_pixel odd_h odd_w batch hq wq * 16 + group) * 4) by lia.
  now apply Nat.Div0.mod_mul.
Qed.

(** The two width parities occupy separate halves of the load owners. Each
    256-thread round has a fixed width parity and adjacent pixel quads in
    the same producer plane. The ordinary store mapping is unchanged. *)
Definition ptt_load_pixel pixel := 2 * (pixel mod 64) + pixel / 64.
Definition ptt_inverse_pixel pixel := pixel / 2 + 64 * (pixel mod 2).

Lemma ptt_load_pixel_parts pixel : pixel < 128 ->
  ptt_load_pixel pixel < 128 /\
  ptt_load_pixel pixel / 2 = pixel mod 64 /\ ptt_load_pixel pixel mod 2 = pixel / 64.
Proof.
  intro P. assert (Hi : pixel / 64 < 2) by now apply Nat.Div0.div_lt_upper_bound.
  pose proof (Nat.mod_upper_bound pixel 64 ltac:(lia)) as Lo.
  unfold ptt_load_pixel. rewrite Nat.mul_comm with (n:=2).
  destruct (snt_div_mod_base 2 (pixel mod 64) (pixel / 64) Hi) as [Q R].
  split; [lia|auto].
Qed.

Lemma ptt_load_pixel_inverse pixel : pixel < 128 ->
  ptt_load_pixel (ptt_inverse_pixel pixel) = pixel /\ ptt_inverse_pixel pixel < 128.
Proof.
  intro P. assert (Hi : pixel / 2 < 64) by now apply Nat.Div0.div_lt_upper_bound.
  pose proof (Nat.mod_upper_bound pixel 2 ltac:(lia)) as Lo.
  pose proof (Nat.div_mod_eq pixel 2) as Parts.
  unfold ptt_inverse_pixel. rewrite Nat.add_comm, Nat.mul_comm with (n:=64).
  destruct (snt_div_mod_base 64 (pixel mod 2) (pixel / 2) Hi) as [Q R].
  unfold ptt_load_pixel. rewrite Q, R. split; lia.
Qed.

Definition ptt_load_site group lane :=
  let '(pixel, channel) := tat_load_site group lane in (ptt_load_pixel pixel, channel).

Theorem ptt_phase_load_unique pixel channel : pixel < 128 -> channel < 64 ->
  exists group lane, group < 2048 /\ lane < 4 /\ ptt_load_site group lane = (pixel, channel) /\
    forall other word, other < 2048 -> word < 4 ->
      ptt_load_site other word = (pixel, channel) -> group = other /\ lane = word.
Proof.
  intros P C. destruct (ptt_load_pixel_inverse pixel P) as [Hit Inv].
  destruct (tat_load_unique (ptt_inverse_pixel pixel) channel Inv C) as [g [l [G [L [At Unique]]]]].
  exists g,l. split; [exact G|]. split; [exact L|]. split.
  - now unfold ptt_load_site; rewrite At, Hit.
  - intros other word Other Word Site.
    unfold ptt_load_site, tat_load_site in Site. injection Site as Pixel Channel.
    change (ptt_load_pixel (other / 16) = pixel) in Pixel.
    change (4 * (other mod 16) + word = channel) in Channel.
    assert (Bound : other / 16 < 128) by now apply Nat.Div0.div_lt_upper_bound.
    destruct (ptt_load_pixel_parts (other / 16) Bound) as [_ [Q R]].
    rewrite Pixel in Q, R. pose proof (Nat.div_mod_eq (other / 16) 64) as Parts.
    apply Unique; try assumption. unfold tat_load_site, ptt_inverse_pixel. f_equal; lia.
Qed.

(** Each unrolled 256-thread round uses one width parity. *)
Theorem ptt_round_parity thread round : thread < 256 -> round < 8 ->
  ptt_load_pixel ((thread + 256 * round) / 16) mod 2 = round / 4.
Proof.
  intros Thread Round.
  assert (Slot : (thread + 256 * round) / 16 < 128).
  { apply Nat.Div0.div_lt_upper_bound. lia. }
  destruct (ptt_load_pixel_parts _ Slot) as [_ [_ Parity]].
  rewrite Parity, Nat.Div0.div_div. change ((thread + 256 * round) / 1024 = round / 4).
  pose proof (Nat.div_mod_eq round 4) as Parts.
  pose proof (Nat.mod_upper_bound round 4 ltac:(lia)) as Remainder.
  assert (Site : thread + 256 * round = round / 4 * 1024 + (thread + 256 * (round mod 4))) by lia.
  rewrite Site.
  exact (proj1 (snt_div_mod_base 1024 (round/4) (thread+256*(round mod 4)) ltac:(lia))).
Qed.

(** A half-row tile never crosses a 256-pixel row. Its start also keeps
    the original width parity and cropped horizontal coordinate. *)
Theorem ptt_tile_coordinates tile pixel : pixel < 128 ->
  (tile * 128 + pixel) / 256 = tile / 2 /\
  ((tile * 128 + pixel) mod 256) / 2 = (tile mod 2) * 64 + pixel / 2 /\
  ((tile * 128 + pixel) mod 256) mod 2 = pixel mod 2.
Proof.
  intro P. pose proof (Nat.mod_upper_bound tile 2 ltac:(lia)) as R.
  pose proof (Nat.div_mod_eq tile 2) as T.
  assert (Site : tile * 128 + pixel = tile / 2 * 256 + (tile mod 2 * 128 + pixel)) by lia.
  rewrite Site. destruct (snt_div_mod_base 256 (tile / 2) (tile mod 2 * 128 + pixel) ltac:(lia)) as [Q Rem].
  rewrite Q, Rem. split; [reflexivity|].
  pose proof (Nat.div_mod_eq pixel 2) as A. pose proof (Nat.mod_upper_bound pixel 2 ltac:(lia)) as P2.
  assert (Rest : tile mod 2 * 128 + pixel = (tile mod 2 * 64 + pixel / 2) * 2 + pixel mod 2) by lia.
  rewrite Rest. now apply snt_div_mod_base.
Qed.

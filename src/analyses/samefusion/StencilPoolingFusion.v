(** Word-level fusion laws for ordered window operations. The caller supplies the
    exact floating step and finalizer, including their raw-word tie and NaN rules. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
Import ListNotations.

Definition spf_window_checkb extent window :=
  forallb (fun entry => match entry with Some index => index <? extent | None => true end) window.

Lemma spf_window_check_sound extent window :
  spf_window_checkb extent window = true ->
  forall i, In (Some i) window -> i < extent.
Proof.
  unfold spf_window_checkb; rewrite forallb_forall.
  intros Check i Member; apply Nat.ltb_lt, (Check (Some i)), Member.
Qed.

Record spf_axis := {
  spf_extent : nat;
  spf_kernel : nat;
  spf_stride : nat;
  spf_dilation : nat;
  spf_pad_before : nat
}.

Definition spf_coordinate axis output tap :=
  (Z.of_nat (output * spf_stride axis + tap * spf_dilation axis) -
   Z.of_nat (spf_pad_before axis))%Z.

Definition spf_liveb axis coordinate :=
  ((0 <=? coordinate) && (coordinate <? Z.of_nat (spf_extent axis)))%Z.

Definition spf_tap height width oh ow kh kw :=
  let h := spf_coordinate height oh kh in
  let w := spf_coordinate width ow kw in
  if spf_liveb height h && spf_liveb width w
  then Some (Z.to_nat h * spf_extent width + Z.to_nat w)
  else None.

Definition spf_window2 height width oh ow :=
  flat_map (fun kh => map (spf_tap height width oh ow kh) (seq 0 (spf_kernel width)))
           (seq 0 (spf_kernel height)).

Lemma spf_live_bound axis coordinate :
  spf_liveb axis coordinate = true -> Z.to_nat coordinate < spf_extent axis.
Proof.
  unfold spf_liveb; rewrite andb_true_iff,Z.leb_le,Z.ltb_lt; lia.
Qed.

Theorem spf_window2_checked height width oh ow :
  spf_window_checkb (spf_extent height * spf_extent width) (spf_window2 height width oh ow) = true.
Proof.
  unfold spf_window_checkb,spf_window2; apply forallb_forall.
  intros entry Member; apply in_flat_map in Member as [kh [_ Member]].
  apply in_map_iff in Member as [kw [<- _]]; unfold spf_tap.
  destruct (spf_liveb height (spf_coordinate height oh kh) &&
            spf_liveb width (spf_coordinate width ow kw)) eqn:Live; [|reflexivity].
  apply andb_true_iff in Live as [H W].
  apply spf_live_bound in H; apply spf_live_bound in W.
  apply Nat.ltb_lt; nia.
Qed.

Fixpoint spf_population (window : list (option nat)) :=
  match window with
  | [] => 0
  | Some _ :: rest => S (spf_population rest)
  | None :: rest => spf_population rest
  end.

Definition spf_denominator (include_padding : bool) window :=
  if include_padding then length window else spf_population window.

Section Window.
Context {Word Acc : Type}.

Fixpoint spf_words (padding : option Word) (load : nat -> Word) window :=
  match window with
  | [] => []
  | Some i :: rest => load i :: spf_words padding load rest
  | None :: rest =>
      let tail := spf_words padding load rest in
      match padding with Some value => value :: tail | None => tail end
  end.

Lemma spf_words_ext padding load1 load2 extent window :
  spf_window_checkb extent window = true ->
  (forall i, i < extent -> load1 i = load2 i) ->
  spf_words padding load1 window = spf_words padding load2 window.
Proof.
  induction window as [|[i|] rest IH]; intros Check Equal; [reflexivity| |].
  - cbn [spf_window_checkb forallb] in Check; apply andb_true_iff in Check as [Live Tail].
    cbn [spf_words]; rewrite Equal by now apply Nat.ltb_lt.
    now rewrite IH.
  - cbn [spf_window_checkb forallb] in Check.
    cbn [spf_words]; now rewrite IH.
Qed.

Definition spf_pool (step : Acc -> Word -> Acc) (finish : nat -> Acc -> Word)
    initial include_padding padding load window :=
  finish (spf_denominator include_padding window) (fold_left step (spf_words padding load window) initial).

Theorem spf_fuse_producer extent window step finish initial include_padding padding
    (source : nat -> Word) (producer : nat -> Word -> Word) materialized :
  spf_window_checkb extent window = true ->
  (forall i, i < extent -> materialized i = producer i (source i)) ->
  spf_pool step finish initial include_padding padding materialized window =
  spf_pool step finish initial include_padding padding (fun i => producer i (source i)) window.
Proof.
  intros Bounds Values; unfold spf_pool.
  rewrite (spf_words_ext padding materialized (fun i => producer i (source i)) extent window Bounds Values).
  reflexivity.
Qed.

Theorem spf_fuse_consumer input_extent output_extent windows coordinates step finish initial
    include_padding padding load materialized (reduce : Acc -> nat -> Word -> Acc) seed :
  (forall i, In i coordinates -> i < output_extent) ->
  (forall i, i < output_extent -> spf_window_checkb input_extent (windows i) = true) ->
  (forall i, i < output_extent ->
    materialized i = spf_pool step finish initial include_padding padding load (windows i)) ->
  fold_left (fun carry i => reduce carry i (materialized i)) coordinates seed =
  fold_left (fun carry i =>
    reduce carry i (spf_pool step finish initial include_padding padding load (windows i))) coordinates seed /\
  (forall i index, In i coordinates -> In (Some index) (windows i) -> index < input_extent).
Proof.
  intros Active Valid Values; split.
  - revert seed Active; induction coordinates as [|i rest IH]; intros seed Active; [reflexivity|].
    cbn [fold_left]; rewrite Values by (apply Active; now left).
    apply IH; intros j Member; apply Active; now right.
  - intros i index Owner Tap. eapply spf_window_check_sound; [apply Valid,Active,Owner|exact Tap].
Qed.
End Window.

(** #65 uses the valid, stride-four, dilation-one 4 by 4 window. This is
    the address computed by both the original tap loop and the unrolled
    loop inside the ordered channel sum. *)
Definition spf65_axis extent :=
  {| spf_extent := extent; spf_kernel := 4; spf_stride := 4;
     spf_dilation := 1; spf_pad_before := 0 |}.

Definition spf65_positions height width := (height / 4) * (width / 4).
Definition spf65_window height width position :=
  spf_window2 (spf65_axis height) (spf65_axis width)
    (position / (width / 4)) (position mod (width / 4)).

Definition spf65_local_offset width position kh kw :=
  (position / (width / 4)) * (4 * width) +
  (position mod (width / 4)) * 4 + (kh * width + kw).

Theorem spf65_tap_exact height width position kh kw :
  position < spf65_positions height width -> kh < 4 -> kw < 4 ->
  spf_tap (spf65_axis height) (spf65_axis width)
    (position / (width / 4)) (position mod (width / 4)) kh kw =
  Some (spf65_local_offset width position kh kw).
Proof.
  unfold spf65_positions; intros Position KH KW.
  assert (Width : 0 < width / 4) by nia.
  assert (Row : position / (width / 4) < height / 4)
    by (apply Nat.Div0.div_lt_upper_bound; nia).
  pose proof (Nat.mod_upper_bound position (width / 4) ltac:(lia)) as Column.
  pose proof (Nat.div_mod height 4 ltac:(lia)) as Height.
  pose proof (Nat.div_mod width 4 ltac:(lia)) as WidthDiv.
  assert (H : position / (width / 4) * 4 + kh < height) by nia.
  assert (W : position mod (width / 4) * 4 + kw < width) by nia.
  unfold spf_tap, spf_liveb, spf_coordinate, spf65_axis; cbn [spf_stride spf_dilation spf_pad_before spf_extent].
  rewrite !Nat.mul_1_r, !Z.sub_0_r.
  assert (LH : ((0 <=? Z.of_nat (position / (width / 4) * 4 + kh)) &&
       (Z.of_nat (position / (width / 4) * 4 + kh) <? Z.of_nat height))%Z = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  assert (LW : ((0 <=? Z.of_nat (position mod (width / 4) * 4 + kw)) &&
       (Z.of_nat (position mod (width / 4) * 4 + kw) <? Z.of_nat width))%Z = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  rewrite LH,LW; cbn [andb]; rewrite !Nat2Z.id; unfold spf65_local_offset; f_equal; nia.
Qed.

Theorem spf65_window_exact height width position :
  position < spf65_positions height width ->
  spf65_window height width position =
    flat_map (fun kh => map (fun kw => Some (spf65_local_offset width position kh kw)) (seq 0 4)) (seq 0 4).
Proof.
  intros Position; unfold spf65_window,spf_window2; cbn [spf65_axis spf_kernel].
  set (original := fun kh => map (spf_tap (spf65_axis height) (spf65_axis width)
    (position / (width / 4)) (position mod (width / 4)) kh) (seq 0 4)).
  set (unrolled := fun kh => map (fun kw => Some (spf65_local_offset width position kh kw)) (seq 0 4)).
  assert (Rows : forall kh, In kh (seq 0 4) -> original kh = unrolled kh).
  { intros kh KH; unfold original,unrolled; apply map_ext_in; intros kw KW.
    apply in_seq in KH,KW; apply spf65_tap_exact; lia. }
  assert (Bounded : forall rows, Forall (fun kh => In kh (seq 0 4)) rows ->
    flat_map original rows = flat_map unrolled rows).
  { induction rows; intros Bounded; [reflexivity|].
    inversion Bounded; subst; cbn [flat_map]; rewrite Rows by assumption.
    now rewrite IHrows. }
  apply Bounded,Forall_forall; auto.
Qed.

Corollary spf65_window_lane_order height width position :
  position < spf65_positions height width ->
  spf65_window height width position =
    map (fun lane => Some (spf65_local_offset width position (lane / 4) (lane mod 4))) (seq 0 16).
Proof. intros Active; rewrite spf65_window_exact by exact Active; reflexivity. Qed.

Definition spf65_serial_tap_address width row_base position lane :=
  row_base + ((position / (width / 4)) * 4 + lane / 4) * width +
              ((position mod (width / 4)) * 4 + lane mod 4).

Definition spf65_inline_tap_address width row_base position lane :=
  row_base + spf65_local_offset width position (lane / 4) (lane mod 4).

Lemma spf65_tap_addresses_agree width row_base position lane :
  spf65_serial_tap_address width row_base position lane =
  spf65_inline_tap_address width row_base position lane.
Proof. unfold spf65_serial_tap_address,spf65_inline_tap_address,spf65_local_offset; nia. Qed.

Lemma spf65_crop_lane_live height width position lane :
  position < spf65_positions height width -> lane < 16 ->
  spf65_inline_tap_address width 0 position lane < height * width.
Proof.
  intros Active Lane.
  pose proof (spf_window2_checked (spf65_axis height) (spf65_axis width)
    (position / (width / 4)) (position mod (width / 4))) as Safe.
  change (spf_window_checkb (height * width) (spf65_window height width position) = true) in Safe.
  unfold spf65_inline_tap_address; rewrite Nat.add_0_l.
  eapply spf_window_check_sound; [exact Safe|].
  rewrite spf65_window_lane_order by exact Active.
  apply in_map_iff; exists lane; split; [reflexivity|apply in_seq; lia].
Qed.

Corollary spf65_average_divisor height width position :
  position < spf65_positions height width ->
  spf_denominator true (spf65_window height width position) = 16.
Proof. intros Active; rewrite spf65_window_exact by exact Active; reflexivity. Qed.

Definition spf65_pool_slot positions channels image channel position :=
  (image * channels + channel) * positions + position.

Lemma spf65_row_slot_exact positions channels image channel position :
  channel < channels -> position < positions ->
  let slot := spf65_pool_slot positions channels image channel position in
  ((slot / positions) / channels, (slot / positions) mod channels, slot mod positions) =
    (image,channel,position).
Proof.
  intros Channel Position; unfold spf65_pool_slot; cbn zeta.
  replace ((image * channels + channel) * positions + position)
    with (position + (image * channels + channel) * positions) by lia.
  assert (Row : (position + (image * channels + channel) * positions) / positions =
                image * channels + channel) by (rewrite Nat.div_add, Nat.div_small by lia; lia).
  rewrite Row, Nat.Div0.mod_add, (Nat.mod_small _ _ Position).
  replace (image * channels + channel) with (channel + image * channels) by lia.
  rewrite Nat.div_add, Nat.div_small by lia.
  now rewrite Nat.Div0.mod_add, (Nat.mod_small _ _ Channel), Nat.add_0_l.
Qed.

Theorem spf65_pool_slot_live images positions channels image channel position :
  image < images -> channel < channels -> position < positions ->
  spf65_pool_slot positions channels image channel position < images * channels * positions.
Proof.
  unfold spf65_pool_slot; intros Image Channel Position.
  assert (LastRow : S (image * channels + channel) <= images * channels) by nia.
  eapply Nat.lt_le_trans with (m := S (image * channels + channel) * positions).
  - nia.
  - now apply Nat.mul_le_mono_r.
Qed.

Theorem spf65_channel_sum_exact {Word : Type} height width channels position image
    (source : nat -> Word) (materialized : nat -> Word) (bias : nat -> Word)
    (add : Word -> Word -> Word) (average_sigmoid : nat -> Word -> Word) zero :
  position < spf65_positions height width ->
  let width_out := spf65_positions height width in
  let load channel offset := add (source ((image * channels + channel) * (height * width) + offset)) (bias channel) in
  (forall channel, channel < channels ->
    materialized (spf65_pool_slot width_out channels image channel position) =
    spf_pool add average_sigmoid zero true None (load channel) (spf65_window height width position)) ->
  fold_left (fun acc channel => add acc (materialized (spf65_pool_slot width_out channels image channel position)))
    (seq 0 channels) zero =
  fold_left (fun acc channel => add acc
    (average_sigmoid 16
      (fold_left add (flat_map (fun kh => map (fun kw => load channel
        (spf65_local_offset width position kh kw)) (seq 0 4)) (seq 0 4)) zero))) (seq 0 channels) zero.
Proof.
  intros Active width_out load Materialized.
  assert (Expand : forall channel, channel < channels ->
    materialized (spf65_pool_slot width_out channels image channel position) =
    average_sigmoid 16 (fold_left add
      (flat_map (fun kh => map (fun kw => load channel (spf65_local_offset width position kh kw))
        (seq 0 4)) (seq 0 4)) zero)).
  { intros channel Bound; rewrite Materialized by exact Bound.
    unfold spf_pool; rewrite spf65_average_divisor,spf65_window_exact by exact Active; reflexivity. }
  assert (forall order, Forall (fun channel => channel < channels) order ->
    forall acc, fold_left (fun acc channel => add acc (materialized (spf65_pool_slot width_out channels image channel position)))
      order acc =
    fold_left (fun acc channel => add acc
      (average_sigmoid 16 (fold_left add
        (flat_map (fun kh => map (fun kw => load channel (spf65_local_offset width position kh kw))
          (seq 0 4)) (seq 0 4)) zero))) order acc) as Fold.
  { induction order; intros Bounds acc; [reflexivity|].
    inversion Bounds; subst; cbn [fold_left]; rewrite Expand by assumption.
    now apply IHorder. }
  apply Fold, Forall_forall; intros channel Member; apply in_seq in Member; lia.
Qed.

Example spf_padded_denominators :
  spf_denominator true [None; Some 1; Some 2; None] = 4 /\
  spf_denominator false [None; Some 1; Some 2; None] = 2.
Proof. split; reflexivity. Qed.

Example spf_refuses_out_of_extent :
  spf_window_checkb 3 [None; Some 1; Some 3] = false.
Proof. reflexivity. Qed.

Example spf_lower_left_window_row_major :
  let height := {| spf_extent := 3; spf_kernel := 2; spf_stride := 1;
                   spf_dilation := 1; spf_pad_before := 0 |} in
  let width := {| spf_extent := 4; spf_kernel := 2; spf_stride := 1;
                  spf_dilation := 1; spf_pad_before := 1 |} in
  spf_window2 height width 1 0 = [None; Some 4; None; Some 8].
Proof. reflexivity. Qed.

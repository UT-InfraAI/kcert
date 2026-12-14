(** Word publication for #52's post-activation moment fragments. The anchor of
    a channel is shared across images. Each fragment sees the word published
    by the activation, including at partial half-tile and image boundaries. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyMoments.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.numerics Require Import WgmmaFoldOrders WgmmaFoldFragments.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
Import ListNotations.
Open Scope nat_scope.

Definition l252_post_mish (activate : Z -> Z) (bias : nat -> Z) channel raw :=
  activate (policy_add raw (bias channel)).

Definition l252_anchor_word activate bias channels (first : nat -> Z) row :=
  l252_post_mish activate bias (row mod channels) (first (row mod channels)).

Lemma l252_anchor_at_channel activate bias channels first image channel :
  channel < channels ->
  l252_anchor_word activate bias channels first (image * channels + channel) =
  l252_post_mish activate bias channel (first channel).
Proof.
  intros InChannel.
  unfold l252_anchor_word.
  replace ((image * channels + channel) mod channels) with channel
    by (apply Nat.mod_unique with (q := image); lia).
  reflexivity.
Qed.

Definition l252_anchor_init activate bias channels rows first : list (nat * Z) :=
  map (fun row => (row, l252_anchor_word activate bias channels first row)) (seq 0 rows).

Theorem l252_anchor_init_exact activate bias channels rows first row word :
  In (row,word) (l252_anchor_init activate bias channels rows first) <->
  row < rows /\ word = l252_anchor_word activate bias channels first row.
Proof.
  unfold l252_anchor_init; rewrite in_map_iff; split.
  - intros [r [Equal At]]. injection Equal as -> ->.
    apply in_seq in At; split; [lia|reflexivity].
  - intros [Bound ->]. exists row; split; [reflexivity|apply in_seq; lia].
Qed.

Corollary l252_anchor_init_shared activate bias channels rows first image channel word :
  channel < channels ->
  In (image * channels + channel,word) (l252_anchor_init activate bias channels rows first) ->
  word = l252_post_mish activate bias channel (first channel).
Proof.
  intros C Init. apply l252_anchor_init_exact in Init as [_ ->].
  now apply l252_anchor_at_channel.
Qed.

Definition l252_compact_anchor_init activate bias channels first : list Z :=
  map (fun channel => l252_post_mish activate bias channel (first channel)) (seq 0 channels).

Theorem l252_compact_anchor_matches_expanded activate bias channels rows first row word :
  0 < channels -> In (row,word) (l252_anchor_init activate bias channels rows first) ->
  nth_error (l252_compact_anchor_init activate bias channels first) (row mod channels) = Some word.
Proof.
  intros Channels Init. apply l252_anchor_init_exact in Init as [_ ->].
  assert (Channel : row mod channels < channels) by (apply Nat.mod_upper_bound; lia).
  unfold l252_compact_anchor_init, l252_anchor_word.
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) Channel).
  reflexivity.
Qed.

Definition l252_conv_first shape weight input channel := tg_source_chain shape weight input 0 channel 0.

Theorem l252_conv_anchor_shared activate bias shape weight input rows image channel word :
  channel < tg_out_channels shape ->
  In (image * tg_out_channels shape + channel,word)
    (l252_anchor_init activate bias (tg_out_channels shape) rows (l252_conv_first shape weight input)) ->
  word = l252_post_mish activate bias channel (tg_source_chain shape weight input 0 channel 0).
Proof.
  intros C Init.
  exact (l252_anchor_init_shared activate bias (tg_out_channels shape) rows
    (l252_conv_first shape weight input) image channel word C Init).
Qed.

Definition l252_half_partials activate bias plane channels rows slots base first tile half (conv : nat -> nat -> Z) :=
  wmf_tile_partials_rows plane channels rows slots base (l252_anchor_word activate bias channels first) tile half
    (fun slot channel => l252_post_mish activate bias channel (conv slot channel)).

Theorem l252_half_partials_from_activated_publication activate bias shape geometry rows slots base first tile half conv :
  tg_shape_validb shape=true -> tg_out_d shape=1 -> wc_linear geometry=true ->
  0 < tg_out_channels shape -> half < 2 ->
  forall i word,
    In (i,word)
        (l252_half_partials activate bias (tg_out_plane shape) (tg_out_channels shape) rows slots base first tile half conv) ->
    wmf_rows_partial_words (tg_out_plane shape) (tg_out_channels shape) rows slots base
      (l252_anchor_word activate bias (tg_out_channels shape) first)
      (wc_unit_outputs shape geometry rows tile half
        (fun slot channel => l252_post_mish activate bias channel (conv slot channel))) i word.
Proof.
  intros Shape Depth Linear Channels Half i word Published.
  unfold l252_half_partials in Published.
  eapply wmf_tile_partial_words_rows; eassumption.
Qed.

Definition l252_fragment_component activate bias channels plane first conv image channel slot component :=
  wmf_pair_word component
    (wmf_fold (l252_post_mish activate bias channel (first channel))
      (fun p => l252_post_mish activate bias channel (conv (wfold_channel_site channels plane image p channel)))
      (wmf_frag plane image slot)).

Definition l252_fragment_word channels slots base channel iteration component :=
  base + 2 * (((iteration / slots) * channels + channel) * slots + (iteration mod slots)) + component.

Theorem l252_finish_channel_exact activate bias channels plane images slots base first conv channel component
    (partials : nat -> Z) :
  0 < slots -> channel < channels -> component < 2 ->
  (forall image slot, image < images -> slot < slots ->
    partials (base + 2 * ((image * channels + channel) * slots + slot) + component) =
      l252_fragment_component activate bias channels plane first conv image channel slot component) ->
  wmf_combine (images * slots) (fun k => partials (l252_fragment_word channels slots base channel k component)) =
  wmf_combine (images * slots)
    (fun k => l252_fragment_component activate bias channels plane first conv (k / slots) channel (k mod slots) component).
Proof.
  intros Slots Channel Component Written; apply wmf_combine_ext.
  intros k K; unfold l252_fragment_word; apply Written.
  - apply Nat.Div0.div_lt_upper_bound; nia.
  - apply Nat.mod_upper_bound; lia.
Qed.
Definition l252_training_words anchor sum1 sum2 elements degrees eps old_mean old_var momentum keep :=
  let mean := policy_moments_mean_word anchor sum1 elements in
  let variance := policy_moments_variance_word sum1 sum2 elements in
  let denom := policy_sqrt (policy_add variance eps) in
  let unbiased := policy_divide (policy_multiply variance elements) degrees in
  (mean, denom,
   policy_add (policy_multiply old_mean keep) (policy_multiply mean momentum),
   policy_add (policy_multiply old_var keep) (policy_multiply unbiased momentum)).

Theorem l252_fragment_training_exact activate bias channels plane images slots base first conv channel
    (partials : nat -> Z) elements degrees eps old_mean old_var momentum keep :
  0 < slots -> channel < channels ->
  (forall image slot component, image < images -> slot < slots -> component < 2 ->
    partials (base + 2 * ((image * channels + channel) * slots + slot) + component) =
      l252_fragment_component activate bias channels plane first conv image channel slot component) ->
  let read_sum component := wmf_combine (images * slots)
    (fun k => partials (l252_fragment_word channels slots base channel k component)) in
  let exact_sum component := wmf_combine (images * slots)
    (fun k => l252_fragment_component activate bias channels plane first conv (k / slots) channel (k mod slots) component) in
  let anchor := l252_post_mish activate bias channel (first channel) in
  l252_training_words anchor (read_sum 0) (read_sum 1) elements degrees eps old_mean old_var momentum keep =
  l252_training_words anchor (exact_sum 0) (exact_sum 1) elements degrees eps old_mean old_var momentum keep.
Proof.
  intros Slot Channel Written read_sum exact_sum anchor.
  assert (Both : forall component, component < 2 -> read_sum component = exact_sum component).
  { intros component C; unfold read_sum,exact_sum; eapply l252_finish_channel_exact; try eassumption.
    intros image slot I S; now apply Written. }
  now rewrite (Both 0 ltac:(lia)), (Both 1 ltac:(lia)).
Qed.

Definition l252_software_anchor := l252_anchor_word l2cn52_word.
Definition l252_software_half_partials := l252_half_partials l2cn52_word.

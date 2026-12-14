(** Exact word semantics for fusing a materialized layout conversion with a pointwise
    consumer. The spatial digit can stand for any contiguous group of spatial axes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.

Definition alf_index major_extent minor_extent batch major minor :=
  (batch * major_extent + major) * minor_extent + minor.

Definition alf_decode major_extent minor_extent index :=
  (index / minor_extent / major_extent, index / minor_extent mod major_extent,
   index mod minor_extent).

Lemma alf_digit width high low :
  low < width -> (high * width + low) / width = high /\ (high * width + low) mod width = low.
Proof.
  intros Bound; split.
  - symmetry; apply Nat.div_unique with (r := low); lia.
  - symmetry; apply Nat.mod_unique with (q := high); lia.
Qed.

Lemma alf_decode_index a b n j k :
  j < a -> k < b -> alf_decode a b (alf_index a b n j k) = (n,j,k).
Proof.
  intros J K; unfold alf_decode, alf_index.
  destruct (alf_digit b (n*a+j) k K) as [Q R]; rewrite Q,R.
  destruct (alf_digit a n j J) as [Q' R']; now rewrite Q',R'.
Qed.

Lemma alf_index_decode a b i :
  0 < a -> 0 < b ->
  let '(n,j,k) := alf_decode a b i in alf_index a b n j k = i.
Proof.
  intros A B; unfold alf_decode,alf_index.
  pose proof (Nat.div_mod (i/b) a ltac:(lia)) as Outer.
  pose proof (Nat.div_mod i b ltac:(lia)) as Inner.
  replace ((i / b / a) * a + (i / b) mod a) with (i/b) by nia.
  nia.
Qed.

Lemma alf_index_bound a b batches n j k :
  n < batches -> j < a -> k < b -> alf_index a b n j k < batches*a*b.
Proof.
  unfold alf_index; intros N J K.
  assert (H: n*a+j < batches*a) by nia.
  nia.
Qed.

Lemma alf_decode_bound a b batches i :
  0 < a -> 0 < b -> i < batches*a*b ->
  let '(n,j,k) := alf_decode a b i in n < batches /\ j < a /\ k < b.
Proof.
  intros A B Bound; unfold alf_decode.
  assert (J: (i/b) mod a < a) by (apply Nat.mod_upper_bound; lia).
  assert (K: i mod b < b) by (apply Nat.mod_upper_bound; lia).
  assert (Q: i/b < batches*a) by (apply Nat.Div0.div_lt_upper_bound; nia).
  repeat split; try assumption.
  apply Nat.Div0.div_lt_upper_bound; nia.
Qed.

Definition alf_cf_to_cl channels spatial index :=
  let '(n,c,p) := alf_decode channels spatial index in alf_index spatial channels n p c.

Definition alf_cl_to_cf channels spatial index :=
  let '(n,p,c) := alf_decode spatial channels index in alf_index channels spatial n c p.

Theorem alf_cf_to_cl_bijection channels spatial batches :
  0 < channels -> 0 < spatial ->
  let extent := batches*channels*spatial in
  (forall i, i < extent -> alf_cf_to_cl channels spatial i < extent /\
    alf_cl_to_cf channels spatial (alf_cf_to_cl channels spatial i) = i) /\
  (forall j, j < extent -> alf_cl_to_cf channels spatial j < extent /\
    alf_cf_to_cl channels spatial (alf_cl_to_cf channels spatial j) = j).
Proof.
  intros C P extent; split.
  - intros i I.
    pose proof (alf_decode_bound _ _ _ _ C P I) as B.
    pose proof (alf_index_decode _ _ i C P) as E.
    unfold alf_cf_to_cl at 1 2.
    destruct (alf_decode channels spatial i) as [[n c] p].
    destruct B as [N [Ch S]]; split.
    + unfold extent; replace (batches*channels*spatial) with (batches*spatial*channels) by nia.
      now apply alf_index_bound.
    + unfold alf_cl_to_cf; now rewrite alf_decode_index by assumption.
  - intros j J.
    assert (J':j < batches*spatial*channels) by (unfold extent in J; nia).
    pose proof (alf_decode_bound _ _ _ _ P C J') as B.
    pose proof (alf_index_decode _ _ j P C) as E.
    unfold alf_cl_to_cf at 1 2.
    destruct (alf_decode spatial channels j) as [[n p] c].
    destruct B as [N [S Ch]]; split.
    + now apply alf_index_bound.
    + unfold alf_cf_to_cl; now rewrite alf_decode_index by assumption.
Qed.

Inductive alf_layout := ALFChannelsFirst | ALFChannelsLast.

Definition alf_gather output channels spatial :=
  match output with
  | ALFChannelsFirst => alf_cf_to_cl channels spatial
  | ALFChannelsLast => alf_cl_to_cf channels spatial
  end.

Lemma alf_gather_bound layout channels spatial batches i :
  0 < channels -> 0 < spatial -> i < batches*channels*spatial ->
  alf_gather layout channels spatial i < batches*channels*spatial.
Proof.
  intros C P I; destruct (alf_cf_to_cl_bijection _ _ batches C P) as [First Last].
  destruct layout; [exact (proj1 (First i I))|exact (proj1 (Last i I))].
Qed.

Definition alf_strides layout channels spatial :=
  match layout with
  | ALFChannelsFirst => (channels*spatial,spatial,1)
  | ALFChannelsLast => (channels*spatial,1,channels)
  end.

Definition alf_strides_checkb layout channels spatial batch_stride channel_stride spatial_stride :=
  let '(batch,channel,pixel) := alf_strides layout channels spatial in
  (0 <? channels) && (0 <? spatial) &&
  (batch_stride =? batch) && (channel_stride =? channel) && (spatial_stride =? pixel).

Lemma alf_strides_check_sound layout channels spatial batch_stride channel_stride spatial_stride :
  alf_strides_checkb layout channels spatial batch_stride channel_stride spatial_stride = true ->
  0 < channels /\ 0 < spatial /\
  (batch_stride,channel_stride,spatial_stride) = alf_strides layout channels spatial.
Proof.
  unfold alf_strides_checkb.
  destruct (alf_strides layout channels spatial) as [[b c] p].
  rewrite !andb_true_iff,!Nat.ltb_lt,!Nat.eqb_eq; intros [[[[C P] ->] ->] ->]; auto.
Qed.

Definition alf_offset strides n c p :=
  let '(batch,channel,pixel) := strides in n*batch+c*channel+p*pixel.

Theorem alf_declared_offset_gather output channels spatial dst src n c p :
  dst = alf_strides output channels spatial ->
  src = alf_strides (match output with ALFChannelsFirst => ALFChannelsLast
                                      | ALFChannelsLast => ALFChannelsFirst end) channels spatial ->
  c < channels -> p < spatial ->
  alf_gather output channels spatial (alf_offset dst n c p) = alf_offset src n c p.
Proof.
  intros -> -> C P; destruct output; cbn [alf_offset alf_strides alf_gather].
  - replace (n*(channels*spatial)+c*spatial+p*1) with (alf_index channels spatial n c p)
      by (unfold alf_index; nia).
    unfold alf_cf_to_cl; rewrite alf_decode_index by assumption; unfold alf_index; nia.
  - replace (n*(channels*spatial)+c*1+p*channels) with (alf_index spatial channels n p c)
      by (unfold alf_index; nia).
    unfold alf_cl_to_cf; rewrite alf_decode_index by assumption; unfold alf_index; nia.
Qed.

Definition alf_drop_checkb scratch output observed :=
  negb (scratch =? output) && negb (existsb (Nat.eqb scratch) observed).

Definition alf_views_checkb input scratch output observed :=
  negb (input =? scratch) && negb (input =? output) && alf_drop_checkb scratch output observed.

Lemma alf_drop_check_sound scratch output observed :
  alf_drop_checkb scratch output observed = true ->
  scratch <> output /\ ~ In scratch observed.
Proof.
  unfold alf_drop_checkb; rewrite andb_true_iff,!negb_true_iff,Nat.eqb_neq.
  intros [Separate Dead]; split; [exact Separate|].
  intros Live; assert (E:existsb (Nat.eqb scratch) observed=true).
  { apply existsb_exists. exists scratch; split; [exact Live|apply Nat.eqb_refl]. }
  congruence.
Qed.

Section ExactWords.
Context {Word : Type}.

Definition alf_write (memory : nat -> nat -> Word) view extent (value : nat -> Word) :=
  fun address i => if (address =? view) && (i <? extent) then value i else memory address i.

Definition alf_materialized memory scratch output layout channels spatial extent
    (produce pointwise : nat -> Word -> Word) (input : nat -> Word) :=
  let first := alf_write memory scratch extent (fun i => produce i (input i)) in
  alf_write first output extent
    (fun i => pointwise i (first scratch (alf_gather layout channels spatial i))).

Definition alf_fused memory output layout channels spatial extent
    (produce pointwise : nat -> Word -> Word) (input : nat -> Word) :=
  alf_write memory output extent (fun i =>
    let j := alf_gather layout channels spatial i in pointwise i (produce j (input j))).

Theorem alf_fuse_exact memory scratch output layout channels spatial batches observed produce pointwise input :
  0 < channels -> 0 < spatial -> alf_drop_checkb scratch output observed = true ->
  let extent := batches * channels * spatial in
  forall view i, In view observed ->
  alf_materialized memory scratch output layout channels spatial extent produce pointwise input view i =
  alf_fused memory output layout channels spatial extent produce pointwise input view i.
Proof.
  intros C P Drop extent view i Observed.
  apply alf_drop_check_sound in Drop as [_ Dead].
  assert (Other: (view =? scratch)=false) by (apply Nat.eqb_neq; intros ->; contradiction).
  unfold alf_materialized, alf_fused, alf_write.
  destruct (view =? output) eqn:Out,(i <? extent) eqn:I; rewrite ?Other; try reflexivity.
  apply Nat.ltb_lt in I.
  assert (Range: (alf_gather layout channels spatial i <? extent)=true).
  { apply Nat.ltb_lt; apply (alf_gather_bound layout _ _ batches); assumption. }
  now rewrite Nat.eqb_refl,Range.
Qed.

Theorem alf_fuse_checked memory input_view scratch output layout channels spatial batches observed
    batch_stride channel_stride spatial_stride produce pointwise :
  alf_strides_checkb layout channels spatial batch_stride channel_stride spatial_stride = true ->
  alf_views_checkb input_view scratch output observed = true ->
  let extent := batches * channels * spatial in
  forall view i, In view observed ->
  alf_materialized memory scratch output layout channels spatial extent produce pointwise
    (memory input_view) view i =
  alf_fused memory output layout channels spatial extent produce pointwise (memory input_view) view i.
Proof.
  intros Strides Views.
  apply alf_strides_check_sound in Strides as [C [P _]].
  unfold alf_views_checkb in Views; apply andb_true_iff in Views as [_ Drop].
  now apply alf_fuse_exact.
Qed.
End ExactWords.

Example alf_reject_non_bijective_stride :
  alf_strides_checkb ALFChannelsFirst 4 (5*7) (4*5*7) 1 1 = false.
Proof. reflexivity. Qed.

Example alf_reject_live_intermediate : alf_drop_checkb 1 2 (1::2::nil) = false.
Proof. reflexivity. Qed.

Example alf_reject_aliased_output : alf_drop_checkb 2 2 (2::nil) = false.
Proof. reflexivity. Qed.

Example alf_reject_aliased_input : alf_views_checkb 1 1 2 (2::nil) = false.
Proof. reflexivity. Qed.

Example alf_nhwc_to_nchw_index :
  alf_gather ALFChannelsFirst 4 (5*7) ((2*4+3)*(5*7)+19) =
  (2*(5*7)+19)*4+3.
Proof. reflexivity. Qed.

Example alf_ncdhw_to_ndhwc_index :
  alf_gather ALFChannelsLast 4 (3*5*7) ((2*(3*5*7)+87)*4+3) =
  (2*4+3)*(3*5*7)+87.
Proof. reflexivity. Qed.

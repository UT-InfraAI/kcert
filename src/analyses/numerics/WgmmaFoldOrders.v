(** Address and FP32 word order of the im2col consumers. All spatial
    coordinates below are in the output image. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingConversions.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicyChains.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace.
Import ListNotations.
Open Scope nat_scope.

Definition wfold_pixel channels height width b c h w :=
  ((b*channels+c)*height+h)*width+w.
Definition wfold_channel_site channels plane b p c := (b*channels+c)*plane+p.
Definition wfold_pool_site width row_base oh ow lane :=
  row_base+(2*oh+lane/2)*width+(2*ow+lane mod 2).

Lemma wfold_pool_inside : forall height width oh ow lane,
  oh<height/2 -> ow<width/2 -> lane<4 ->
  2*oh+lane/2<height /\ 2*ow+lane mod 2<width.
Proof.
  intros. pose proof (Nat.div_mod_eq height 2). pose proof (Nat.div_mod_eq width 2).
  pose proof (Nat.mod_upper_bound lane 2 ltac:(lia)).
  assert (lane/2<2) by (apply Nat.Div0.div_lt_upper_bound; lia). lia.
Qed.

Definition wfold_order (site : nat -> nat) count := map site (seq 0 count).

(** The index recursion is the increasing-k source loop, independent of
    the segmentation and of the order in which CTAs finished. *)
Fixpoint wfold_indexed {A} (step : nat -> A -> A) seed count :=
  match count with
  | O => seed
  | S k => step k (wfold_indexed step seed k)
  end.

Lemma wfold_indexed_source : forall A (step : A -> wfold_event -> A) site y seed count,
  fold_left step (wfold_stream (wfold_order site count) y) seed =
  wfold_indexed (fun k acc => step acc (site k, y (site k))) seed count.
Proof.
  intros. induction count as [|k IH]; [reflexivity|].
  unfold wfold_stream, wfold_order in *. rewrite seq_S, !map_app, fold_left_app.
  exact (f_equal (fun acc => step acc (site k,y (site k))) IH).
Qed.

Theorem wfold_checked_order : forall A eqA (step : A -> wfold_event -> A)
    site y seed count chunks carries out,
  wfold_check eqA step seed (wfold_order site count) y chunks carries out = true ->
  out = wfold_indexed (fun k acc => step acc (site k, y (site k))) seed count.
Proof. intros. rewrite <- wfold_indexed_source. eapply wfold_check_sound; eassumption. Qed.

Definition wfold_min acc x :=
  if policy_compare FloatOrderedLessEqual acc acc then
    if policy_compare FloatOrderedLessEqual acc x then acc else x
  else acc.
Definition wfold_pos_inf : Z := 2139095040.
Definition wfold_max acc x :=
  if policy_compare FloatOrderedLessEqual x x then
    if policy_compare FloatOrderedLessEqual acc acc then
      if policy_compare FloatOrderedLessEqual x acc then acc else x
    else acc
  else x.

Definition wfold_word_step {A} (op : A -> Z -> A) (pre : nat -> Z -> Z)
    (acc : A) (e : wfold_event) := op acc (pre (fst e) (snd e)).

Definition wfold_channel_check channels plane b p bias scale :=
  let site := wfold_channel_site channels plane b p in
  let pre i v := policy_multiply (policy_add v (bias ((i/plane) mod channels))) scale in
  wfold_check Z.eq_dec (wfold_word_step wfold_min pre) wfold_pos_inf (wfold_order site channels).

Definition wfold_pool_check (average : bool) width row_base oh ow pre y chunks carries out :=
  let order := wfold_order (wfold_pool_site width row_base oh ow) 4 in
  if average then
    (* The final stored word includes the strict division by four. *)
    let sum := last carries 0%Z in
    wfold_check Z.eq_dec (wfold_word_step policy_add pre) 0%Z order y chunks carries sum &&
    Z.eqb out (policy_divide sum 1082130432)
  else
    wfold_check Z.eq_dec (wfold_word_step wfold_max pre) policy_negative_infinity
      order y chunks carries out.

Definition wfold_pair := (Z*Z)%type.
Definition wfold_pair_eq_dec (x y : wfold_pair) : {x=y}+{x<>y}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition wfold_zero := (0%Z,0%Z).
Definition wfold_pair_add (acc term : wfold_pair) :=
  (policy_add (fst acc) (fst term), policy_add (snd acc) (snd term)).
Definition wfold_moment_step anchor acc z :=
  let d := policy_subtract z anchor in
  wfold_pair_add acc (d,policy_multiply d d).

(** #17 uses the first pixel of this batch/channel. Training BatchNorm
    (#52) uses the first pixel of batch zero of this activated channel. *)
Definition wfold_anchor (batch_norm : bool) channels height width b c :=
  wfold_pixel channels height width (if batch_norm then 0 else b) c 0 0.
Definition wfold_column_site channels height width b c col h :=
  wfold_pixel channels height width b c h col.
Definition wfold_partial_site (batch_norm : bool) batches channels width b c col :=
  (if batch_norm then c*batches+b else b*channels+c)*width+col.

Definition wfold_column_check batch_norm channels height width b c col pre (y : nat -> Z) :=
  let anchor := wfold_anchor batch_norm channels height width b c in
  wfold_check wfold_pair_eq_dec
    (wfold_word_step (wfold_moment_step (pre anchor (y anchor))) pre) wfold_zero
    (wfold_order (wfold_column_site channels height width b c col) height) y.

Definition wfold_column batch_norm channels height width b c col (z : nat -> Z) :=
  let anchor := z (wfold_anchor batch_norm channels height width b c) in
  wfold_indexed (fun h acc => wfold_moment_step anchor acc
    (z (wfold_column_site channels height width b c col h))) wfold_zero height.

Theorem wfold_column_exact : forall batch_norm channels height width b c col pre y chunks carries out,
  wfold_column_check batch_norm channels height width b c col pre y chunks carries out = true ->
  out = wfold_column batch_norm channels height width b c col (fun i => pre i (y i)).
Proof. intros. apply wfold_checked_order in H. exact H. Qed.

Definition wfold_pair_sum count (f : nat -> wfold_pair) :=
  wfold_indexed (fun k acc => wfold_pair_add acc (f k)) wfold_zero count.

Lemma wfold_pair_sum_ext : forall count f g,
  (forall k, k<count -> f k=g k) -> wfold_pair_sum count f=wfold_pair_sum count g.
Proof.
  unfold wfold_pair_sum. induction count; intros f g E; [reflexivity|].
  cbn [wfold_indexed]. rewrite E by lia. rewrite (IHcount f g) by (intros; apply E; lia).
  reflexivity.
Qed.

(** Both statistics consume the same column partials as the unfused
    pipeline. #52's extra combine folds batches separately for each column. *)
Definition wfold_stats (batch_norm : bool) batches width b (column : nat -> nat -> wfold_pair) :=
  wfold_pair_sum width (fun col => if batch_norm
    then wfold_pair_sum batches (fun batch => column batch col) else column b col).

Theorem wfold_moments_exact : forall (batch_norm : bool) batches channels height width b c pre y
    (partial : nat -> wfold_pair) chunks carries,
  (forall batch col, (if batch_norm then batch<batches else batch=b) -> col<width ->
    wfold_column_check batch_norm channels height width batch c col pre y
      (chunks batch col) (carries batch col)
      (partial (wfold_partial_site batch_norm batches channels width batch c col)) = true) ->
  wfold_stats batch_norm batches width b (fun batch col =>
    partial (wfold_partial_site batch_norm batches channels width batch c col)) =
  wfold_stats batch_norm batches width b (fun batch col =>
    wfold_column batch_norm channels height width batch c col (fun i => pre i (y i))).
Proof.
  intros. apply wfold_pair_sum_ext. intros col Col. destruct batch_norm.
  - apply wfold_pair_sum_ext. intros batch B. eapply wfold_column_exact, H; assumption.
  - eapply wfold_column_exact, H; auto.
Qed.

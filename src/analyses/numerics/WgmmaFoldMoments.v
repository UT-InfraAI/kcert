(** Independent tile writes for a shifted-moments column. The first
    fragment may collapse to one carry pair. Each later fragment emits
    its deviation/square terms so the consumer can continue the two
    source-order FP32 folds. A one-element fragment costs one pair.
    Every tile uses the separately supplied common anchor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyMoments PolicyChains.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders.
Import ListNotations.

Definition wfold_terms anchor z :=
  let d:=policy_subtract z anchor in (d,policy_multiply d d).

Definition wfold_packets anchor (pre : nat -> Z -> Z) (chunks : list (list wfold_event)) :=
  match chunks with
  | [] => []
  | first :: rest =>
      [fold_left (wfold_word_step (wfold_moment_step anchor) pre) first wfold_zero] ::
      map (map (fun e => wfold_terms anchor (pre (fst e) (snd e)))) rest
  end.

Definition wfold_finish_packets (packets : list (list wfold_pair)) :=
  match concat packets with
  | [] => wfold_zero
  | initial :: terms => fold_left wfold_pair_add terms initial
  end.

Lemma wfold_terms_fold : forall events anchor pre seed,
  fold_left wfold_pair_add (map (fun e => wfold_terms anchor (pre (fst e) (snd e))) events) seed =
  fold_left (wfold_word_step (wfold_moment_step anchor) pre) events seed.
Proof. induction events; intros; [reflexivity|apply IHevents]. Qed.

Theorem wfold_packets_exact : forall chunks anchor pre,
  wfold_finish_packets (wfold_packets anchor pre chunks) =
  fold_left (wfold_word_step (wfold_moment_step anchor) pre) (concat chunks) wfold_zero.
Proof.
  intros [|first rest] anchor pre; [reflexivity|].
  cbn [wfold_finish_packets wfold_packets concat app]. rewrite <-concat_map.
  rewrite fold_left_app. apply wfold_terms_fold.
Qed.

Definition wfold_packet_check batch_norm channels height width b c col pre (y : nat -> Z)
    chunks packets out :=
  let anchor := wfold_anchor batch_norm channels height width b c in
  let order := wfold_order (wfold_column_site channels height width b c col) height in
  if list_eq_dec wfold_event_eq_dec (concat chunks) (wfold_stream order y) then
    if list_eq_dec (list_eq_dec wfold_pair_eq_dec) packets (wfold_packets (pre anchor (y anchor)) pre chunks) then
      if wfold_pair_eq_dec out (wfold_finish_packets packets) then true else false
    else false
  else false.

Theorem wfold_packet_check_spec : forall batch_norm channels height width b c col pre y chunks packets out,
  let anchor:=wfold_anchor batch_norm channels height width b c in
  let order:=wfold_order (wfold_column_site channels height width b c col) height in
  wfold_packet_check batch_norm channels height width b c col pre y chunks packets out=true <->
  concat chunks=wfold_stream order y /\
  packets=wfold_packets (pre anchor (y anchor)) pre chunks /\
  out=wfold_column batch_norm channels height width b c col (fun i => pre i (y i)).
Proof.
  intros. unfold wfold_packet_check. fold order anchor.
  destruct (list_eq_dec wfold_event_eq_dec _ _) as [Events|]; [|intuition congruence].
  destruct (list_eq_dec (list_eq_dec wfold_pair_eq_dec) _ _) as [->|]; [|intuition congruence].
  rewrite wfold_packets_exact, Events. unfold order. rewrite wfold_indexed_source.
  destruct (wfold_pair_eq_dec _ _); unfold wfold_column,anchor in *; intuition congruence.
Qed.

(** Component-wise source words. [policy_moment_square] squares the
    rounded subtraction. Independent packet replay plugs into both
    levels of [wfold_stats] just like a checked carry trace. *)
Lemma wfold_column_words : forall batch_norm channels height width b c col z,
  let anchor:=z (wfold_anchor batch_norm channels height width b c) in
  let lane h:=z (wfold_column_site channels height width b c col h) in
  wfold_column batch_norm channels height width b c col z =
    (policy_fold (fun h acc => policy_add acc (policy_moment_term lane anchor h)) 0%Z height,
     policy_fold (fun h acc => policy_add acc (policy_moment_square lane anchor h)) 0%Z height).
Proof.
  intros. assert (Words : forall count,
    wfold_indexed (fun h acc => wfold_moment_step anchor acc (lane h)) wfold_zero count =
    (policy_fold (fun h acc => policy_add acc (policy_moment_term lane anchor h)) 0%Z count,
     policy_fold (fun h acc => policy_add acc (policy_moment_square lane anchor h)) 0%Z count)).
  { induction count; [reflexivity|]. cbn [wfold_indexed policy_fold]. rewrite IHcount. reflexivity. }
  exact (Words height).
Qed.

Definition wfold_source_sum count (terms : nat -> wfold_pair) :=
  (policy_fold (fun k acc => policy_add acc (fst (terms k))) 0%Z count,
   policy_fold (fun k acc => policy_add acc (snd (terms k))) 0%Z count).

Lemma wfold_pair_sum_words : forall count terms,
  wfold_pair_sum count terms=wfold_source_sum count terms.
Proof.
  intros. unfold wfold_pair_sum,wfold_source_sum.
  induction count; [reflexivity|]. cbn [wfold_indexed policy_fold]. rewrite IHcount. reflexivity.
Qed.

(** Reference order of moments_fold(raw), moments_fold(partial) for #52,
    then stats. Each component has its own ordinary source word fold. *)
Definition wfold_source_stats (batch_norm : bool) batches channels height width b c (z : nat -> Z) :=
  let raw batch col :=
    let lane h:=z (wfold_column_site channels height width batch c col h) in
    let k:=z (wfold_anchor batch_norm channels height width batch c) in
    (policy_fold (fun h acc => policy_add acc (policy_moment_term lane k h)) 0%Z height,
     policy_fold (fun h acc => policy_add acc (policy_moment_square lane k h)) 0%Z height) in
  wfold_source_sum width (fun col => if batch_norm
    then wfold_source_sum batches (fun batch => raw batch col) else raw b col).

Theorem wfold_packet_totals : forall (batch_norm : bool) batches channels height width b c pre y
    chunks packets (partial : nat -> wfold_pair),
  (forall batch col, (if batch_norm then batch<batches else batch=b) -> col<width ->
    wfold_packet_check batch_norm channels height width batch c col pre y
      (chunks batch col) (packets batch col)
      (partial (wfold_partial_site batch_norm batches channels width batch c col))=true) ->
  wfold_stats batch_norm batches width b (fun batch col =>
    partial (wfold_partial_site batch_norm batches channels width batch c col)) =
  wfold_source_stats batch_norm batches channels height width b c (fun i => pre i (y i)).
Proof.
  intros batch_norm batches channels height width b c pre y chunks packets partial Checked.
  assert (Column : forall batch col, (if batch_norm then batch<batches else batch=b) -> col<width ->
    partial (wfold_partial_site batch_norm batches channels width batch c col) =
    wfold_column batch_norm channels height width batch c col (fun i => pre i (y i))).
  { intros batch col B C. pose proof (Checked batch col B C) as Check.
    apply wfold_packet_check_spec in Check as [_ [_ Exact]]. exact Exact. }
  unfold wfold_stats,wfold_source_stats. rewrite <-wfold_pair_sum_words.
  apply wfold_pair_sum_ext. intros col C. destruct batch_norm.
  - rewrite <-wfold_pair_sum_words. apply wfold_pair_sum_ext. intros batch B.
    rewrite (Column batch col B C). apply wfold_column_words.
  - rewrite (Column b col eq_refl C). apply wfold_column_words.
Qed.

Corollary wfold_packet_carry_trace : forall batch_norm channels height width b c col pre y
    chunks packets out,
  wfold_packet_check batch_norm channels height width b c col pre y chunks packets out=true ->
  exists carries, wfold_column_check batch_norm channels height width b c col pre y chunks carries out=true.
Proof.
  intros. apply wfold_packet_check_spec in H as [Events [_ Exact]].
  unfold wfold_column_check. eexists. apply wfold_check_spec.
  split; [exact Events|]. split; [reflexivity|].
  rewrite wfold_indexed_source. exact Exact.
Qed.

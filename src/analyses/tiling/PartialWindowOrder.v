(** * A single partial-window loop preserves the complete iteration sequence.
    This concerns iteration positions, independent of the callback arithmetic.
    Decoded controller, integer representability, memory effects and collective
    phase binding are separate obligations of a consumer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Import ListNotations.

Definition partial_window_count (width count:nat) := (count+width-1)/width.
Definition partial_window_indices (width count group:nat) :=
  seq (group*width) (Nat.min width (count-group*width)).
Definition partial_window_prefix (width count groups:nat) :=
  flat_map (partial_window_indices width count) (seq 0 groups).

Lemma partial_window_next_prefix_length : forall width count base,
  base<count ->
  base+Nat.min width(count-base)=Nat.min count(base+width).
Proof.
  intros width count base Below.
  destruct(Nat.le_ge_cases width(count-base)).
  - rewrite Nat.min_l by lia;rewrite Nat.min_r by lia;lia.
  - rewrite Nat.min_r by lia;rewrite Nat.min_l by lia;lia.
Qed.

Theorem partial_windows_prefix_exact_order : forall groups width count,
  partial_window_prefix width count groups=seq 0(Nat.min count(groups*width)).
Proof.
  induction groups as[|groups IH];intros width count.
  - cbn[partial_window_prefix];rewrite Nat.min_0_r;reflexivity.
  - unfold partial_window_prefix in *;rewrite seq_S,flat_map_app,IH.
    cbn[flat_map Nat.add];rewrite app_nil_r.
    unfold partial_window_indices.
    destruct(Nat.lt_ge_cases(groups*width)count)as[Before|After].
    + rewrite Nat.min_r by lia.
      rewrite<-seq_app;cbn[Nat.add].
      rewrite(partial_window_next_prefix_length width count(groups*width)Before).
      replace(S groups*width)with(groups*width+width)by lia;reflexivity.
    + replace(count-groups*width)with 0 by lia;try rewrite Nat.min_0_r;cbn[seq].
      rewrite app_nil_r;rewrite!Nat.min_l by lia;reflexivity.
Qed.

Theorem partial_window_count_bounds : forall width count,
  0<width ->
  count<=partial_window_count width count*width /\
  partial_window_count width count*width<=count+width-1.
Proof.
  intros width count Positive;unfold partial_window_count.
  pose proof(Nat.div_mod(count+width-1)width ltac:(lia)).
  pose proof(Nat.mod_upper_bound(count+width-1)width ltac:(lia)).
  split;nia.
Qed.

Theorem partial_window_group_active : forall width count group,
  0<width ->
  (group<partial_window_count width count <-> group*width<count).
Proof.
  intros width count group Positive.
  destruct(partial_window_count_bounds width count Positive)as[Cover Upper].
  split;intros;nia.
Qed.

Theorem partial_window_has_no_padding : forall width count group index,
  In index(partial_window_indices width count group) ->
  group*width<=index<count /\ index<group*width+width.
Proof.
  intros width count group index Inside;unfold partial_window_indices in Inside.
  apply in_seq in Inside.
  pose proof(Nat.le_min_l width(count-group*width)).
  pose proof(Nat.le_min_r width(count-group*width)).
  assert(group*width<count)by nia;split;lia.
Qed.

Theorem partial_windows_complete_exact_order : forall width count,
  0<width ->
  partial_window_prefix width count(partial_window_count width count)=seq 0 count.
Proof.
  intros width count Positive;rewrite partial_windows_prefix_exact_order.
  rewrite Nat.min_l;[reflexivity|exact(proj1(partial_window_count_bounds width count Positive))].
Qed.

Theorem partial_windows_fold_exact_order : forall(A:Type)(step:A->nat->A)seed width count,
  0<width ->
  fold_left step(partial_window_prefix width count(partial_window_count width count))seed=
  fold_left step(seq 0 count)seed.
Proof. intros;rewrite partial_windows_complete_exact_order by assumption;reflexivity. Qed.

Lemma grouped_fold_is_flat_fold : forall(A:Type)(step:A->nat->A)(window:nat->list nat)groups seed,
  fold_left(fun state group=>fold_left step(window group)state)groups seed=
  fold_left step(flat_map window groups)seed.
Proof.
  intros A step window groups;induction groups as[|group rest IH];intros seed;[reflexivity|].
  cbn[fold_left flat_map];rewrite fold_left_app;apply IH.
Qed.

Theorem partial_windows_grouped_fold_exact_order : forall(A:Type)(step:A->nat->A)seed width count,
  0<width ->
  fold_left(fun state group=>fold_left step(partial_window_indices width count group)state)
    (seq 0(partial_window_count width count))seed=fold_left step(seq 0 count)seed.
Proof.
  intros;rewrite grouped_fold_is_flat_fold.
  change(fold_left step(partial_window_prefix width count(partial_window_count width count))seed=
    fold_left step(seq 0 count)seed).
  apply partial_windows_fold_exact_order;assumption.
Qed.

Lemma filter_source_positions : forall length start count,
  filter(fun index=>Nat.ltb index count)(seq start length)=
  seq start(Nat.min length(count-start)).
Proof.
  induction length as[|length IH];intros start count;[reflexivity|].
  cbn[seq filter];destruct(Nat.ltb_spec start count)as[Before|After].
  - rewrite IH;replace(count-start)with(S(count-S start))by lia;reflexivity.
  - rewrite IH;replace(count-start)with 0 by lia;replace(count-S start)with 0 by lia.
    now rewrite!Nat.min_0_r.
Qed.

Lemma guarded_fold_is_filtered_fold : forall(A:Type)(step:A->nat->A)(active:nat->bool)positions seed,
  fold_left(fun state index=>if active index then step state index else state)positions seed=
  fold_left step(filter active positions)seed.
Proof.
  intros A step active positions;induction positions as[|index rest IH];intros seed;[reflexivity|].
  cbn[fold_left filter];destruct(active index);apply IH.
Qed.

Theorem guarded_full_window_is_exact_partial_fold : forall(A:Type)(step:A->nat->A)seed width count group,
  fold_left(fun state index=>if Nat.ltb index count then step state index else state)
    (seq(group*width)width)seed=
  fold_left step(partial_window_indices width count group)seed.
Proof.
  intros;rewrite guarded_fold_is_filtered_fold,filter_source_positions;reflexivity.
Qed.

(** Coverage and warp participation for the standalone vector GroupNorm. *)
From Stdlib Require Import Arith.PeanoNat Lia.
Open Scope nat_scope.

Definition hvg_local_column lane word := 4*lane+word.
Definition hvg_flat_column group lane word := 64*group+hvg_local_column lane word.

Lemma hvg_vector_store_covers : forall groups offset,
  offset<64*groups ->
  exists group lane word,group<groups /\ lane<16 /\ word<4 /\ hvg_flat_column group lane word=offset.
Proof.
  intros groups offset O.
  exists (offset/64),(offset mod 64/4),(offset mod 64 mod 4).
  pose proof (Nat.div_mod offset 64 ltac:(lia)).
  pose proof (Nat.mod_upper_bound offset 64 ltac:(lia)).
  pose proof (Nat.div_mod (offset mod 64) 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (offset mod 64) 4 ltac:(lia)).
  unfold hvg_flat_column,hvg_local_column;repeat split;lia.
Qed.
Lemma hvg_vector_store_unique : forall i j a b x y,
  a<16 -> b<16 -> x<4 -> y<4 -> hvg_flat_column i a x=hvg_flat_column j b y ->
  i=j /\ a=b /\ x=y.
Proof. unfold hvg_flat_column,hvg_local_column;intros;lia. Qed.
Lemma hvg_vector_store_aligned : forall group lane,
  hvg_flat_column group lane 0 mod 4=0.
Proof.
  intros;unfold hvg_flat_column,hvg_local_column.
  replace (64*group+(4*lane+0)) with ((16*group+lane)*4) by lia.
  apply Nat.Div0.mod_mul.
Qed.
(** Each warp works on two adjacent groups at a time. The loop's active
    extent is a multiple of 64, and its step is a multiple of sixteen. *)
Lemma hvg_full_warp_participates : forall clusters block warp iteration rows,
  let even:=16*block+2*warp+16*clusters*iteration in
  even<64*rows <-> S even<64*rows.
Proof. intros;unfold even;lia. Qed.

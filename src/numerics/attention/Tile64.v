(** * 64-row CTA and 64-key tiles for dense and causal self-attention.

    An active query row always has at least one key. The last tile's loop
    bound is its live width, so it never evaluates a masked word. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations.
From Kcert.Numerics.attention Require Import TiledRow RowOutput Decomposed.
Open Scope nat_scope.

Definition sdpa_query_row (block lane:nat) := 64*block+lane.
Definition sdpa_live_keys (causal:bool) (keys row:nat) :=
 if causal then Nat.min keys (S row) else keys.
Definition sdpa_tiles (live:nat) := (live+63)/64.
Definition sdpa_key_width (live tile:nat) := Nat.min 64 (live-64*tile).

Lemma sdpa_query_owner : forall row, sdpa_query_row (row/64) (row mod 64)=row /\ row mod 64<64.
Proof.
 intros;unfold sdpa_query_row;split;[symmetry;apply Nat.div_mod|apply Nat.mod_upper_bound];lia.
Qed.

Lemma sdpa_query_owner_unique : forall a b x y,
 x<64 -> y<64 -> sdpa_query_row a x=sdpa_query_row b y -> a=b /\ x=y.
Proof. unfold sdpa_query_row;intros;lia. Qed.

Lemma sdpa_key_prefix : forall live tile,
 attention_count (sdpa_key_width live) tile = Nat.min live (64*tile).
Proof.
 intros live tile;induction tile as [|t IH];[cbn;lia|].
 cbn [attention_count]; rewrite IH;unfold sdpa_key_width;lia.
Qed.

Lemma sdpa_tile_geometry : forall live, 0<live<=16384 ->
 0<sdpa_tiles live<=256 /\
 (forall t,t<sdpa_tiles live -> 0<sdpa_key_width live t<=64) /\
 attention_count (sdpa_key_width live) (sdpa_tiles live)=live.
Proof.
 intros live Live;unfold sdpa_tiles;rewrite sdpa_key_prefix.
 pose proof (Nat.div_mod (live+63) 64 ltac:(lia)) as D.
 pose proof (Nat.mod_upper_bound (live+63) 64 ltac:(lia)) as R.
 assert (Limit:16384=64*256) by (vm_compute;reflexivity).
 split;[lia|split;[intros t T;unfold sdpa_key_width;lia|lia]].
Qed.

Definition sdpa_scaled_score (scale:option Z) (dot:nat->Z) j :=
 match scale with None => dot j | Some w => policy_multiply (dot j) w end.

Theorem sdpa_tile64_row : forall causal keys row scale dot value low,
 row < keys -> keys<=16384 ->
 let live:=sdpa_live_keys causal keys row in
 let score:=sdpa_scaled_score scale dot in
 (forall j,j<live -> policy_finite (score j) /\ (low<=fp32_word_real (score j)<=low+33)%R /\
  policy_finite (value j) /\ (Rabs (fp32_word_real (value j))<=1)%R) ->
 let fused := attention_output (sdpa_key_width live) score value (sdpa_tiles live) in
 let reference := attention_reference live score value in
 policy_finite fused /\ policy_finite reference /\
 (Rabs (fp32_word_real fused - fp32_word_real reference)<=62/10000)%R.
Proof.
 intros causal keys row scale dot value low Row Size live score Inputs fused reference.
 assert (Live:0<live<=16384) by (unfold live,sdpa_live_keys;destruct causal;lia).
 destruct (sdpa_tile_geometry live Live) as [Tiles [Widths Count]].
 pose proof (attention_fused_vs_decomposed (sdpa_key_width live) (sdpa_tiles live) score value low
   ltac:(intros t T;apply Widths;exact T) Tiles ltac:(rewrite Count;lia)
   ltac:(unfold attention_inputs;rewrite Count;exact Inputs)) as H.
 cbn zeta in H;rewrite Count in H;exact H.
Qed.

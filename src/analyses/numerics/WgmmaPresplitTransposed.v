(** * The batched NN B of L1 #3 through the tiled transpose (L1 #3, h100@v0).

    The batched pre-split pipeline of L1 #3 splits B, stored [batches x K x N], with the layout
    [PresplitBatchColumns N] ([bnn]): every W_B word is a scattered 4-byte load of B, and that stage is 4.1 of the
    pipeline's 8.6 ms. The transposed form (bench/problems/kernelbench_tf32_wgmma/presplit_pipeline.py [b_chunk])
    first runs the exact tiled transpose kernel (#470, core/TransposeRefinement.v) on B viewed as
    [batches * K/Cc] images of [Cc] channels and [N] pixels: its output T holds, at [(b'*N + p)*Cc + c], the word
    [B[(b'*Cc + c)*N + p]] ([tt_input_index], spec/machine/TransposeTiles.v). Then a pre-split stage reads T K-major
    in chunks of [Cc] terms ([bkt], [wbt_view]): row [r] (batch [r/N], column [r mod N]), term [k] is
    [T[((r/N*(K/Cc) + k/Cc)*N + r mod N)*Cc + k mod Cc]].

    This file shows that the words the [bkt] stage writes from T are the words the [bnn] stage writes from B
    ([wbt_written], [wbt_written_lead]), whenever T holds what the transpose machine publishes. So the batched
    pre-split caller theorems (numerics/output/WgmmaPresplitCallerRefinement.v
    [source_api_presplit_tf32_wgmma_caller_batched_at]) apply unchanged to the transposed pipeline, with
    [layout = PresplitBatchColumns N] over the caller's B. Nothing here involves the device. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm PresplitStage TransposeTiles.
Open Scope nat_scope.

(** The operand the [bkt] stage splits, as a [PresplitRows] operand of [K] terms per row. *)
Definition wbt_view (N K Cc:nat) (T:nat->Z) (j:nat) : Z :=
  let r:=j/K in let k:=j mod K in T (((r/N*(K/Cc)+k/Cc)*N+r mod N)*Cc+k mod Cc).

(** [T] holds the transpose of [B] viewed as [images] images of [Cc] channels and [N] pixels. *)
Definition wbt_transposed (images N Cc:nat) (B T:nat->Z) :=
  forall index,index<images*N*Cc -> T index=B (tt_input_index {|tt_channels:=Cc;tt_pixels:=N;tt_rounded:=false|} index).

(** [presplit_words] depends on the operand only through its words at the rows and terms in range. *)
Lemma presplit_words_operand_ext : forall l1 l2 R K X1 X2,
  (forall r k,r<R -> k<K -> presplit_operand l1 R K X1 r k=presplit_operand l2 R K X2 r k) ->
  forall i,i<2*(R*presplit_pitch K) -> presplit_words l1 R K X1 i=presplit_words l2 R K X2 i.
Proof.
  intros l1 l2 R K X1 X2 Same i I;unfold presplit_words;cbv zeta.
  assert (Kp0:0<presplit_pitch K)
    by (destruct (Nat.eq_dec (presplit_pitch K) 0) as [Z|];[rewrite Z,Nat.mul_0_r in I;lia|lia]).
  set (Kp:=presplit_pitch K) in *;set (q:=i mod (R*Kp)).
  destruct (Nat.ltb_spec (q mod Kp) K) as [Lt|Ge];[|reflexivity].
  assert (Q:q<R*Kp) by (unfold q;apply Nat.mod_upper_bound;nia).
  assert (Rr:q/Kp<R) by (apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite (Same (q/Kp) ((q mod Kp) mod K) Rr (Nat.mod_upper_bound (q mod Kp) K ltac:(lia)));reflexivity.
Qed.

Theorem wbt_operand : forall batches N K Cc (B T:nat->Z) r k,0<N -> 0<Cc -> K mod Cc=0 ->
  wbt_transposed (batches*(K/Cc)) N Cc B T -> r<batches*N -> k<K ->
  presplit_operand PresplitRows (batches*N) K (wbt_view N K Cc T) r k=
  presplit_operand (PresplitBatchColumns N) (batches*N) K B r k.
Proof.
  intros batches N K Cc B T r k N0 C0 Div Tr Rr Kk;unfold presplit_operand,wbt_view;cbv zeta.
  assert (D:(r*K+k)/K=r) by (symmetry;apply (Nat.div_unique _ _ _ k);lia).
  assert (Mo:(r*K+k) mod K=k) by (symmetry;apply (Nat.mod_unique _ _ r);lia).
  rewrite D,Mo.
  set (J:=K/Cc).
  assert (KJ:K=J*Cc) by (unfold J;pose proof (Nat.div_mod K Cc ltac:(lia));lia).
  pose proof (Nat.mod_upper_bound r N ltac:(lia)) as Rn.
  pose proof (Nat.mod_upper_bound k Cc ltac:(lia)) as Kc.
  assert (Kq:k/Cc<J) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Rb:r/N<batches) by (apply Nat.Div0.div_lt_upper_bound;lia).
  set (b':=r/N*J+k/Cc).
  assert (Bb:b'<batches*J) by (unfold b';nia).
  assert (Ix:(b'*N+r mod N)*Cc+k mod Cc<batches*J*N*Cc).
  { assert (b'*N+r mod N<batches*J*N) by nia.
    assert ((b'*N+r mod N)*Cc+k mod Cc<(b'*N+r mod N+1)*Cc) by nia.
    assert ((b'*N+r mod N+1)*Cc<=batches*J*N*Cc) by (apply Nat.mul_le_mono_r;lia).
    lia. }
  rewrite (Tr _ Ix).
  unfold tt_input_index;cbn [tt_channels tt_pixels].
  assert (E1:((b'*N+r mod N)*Cc+k mod Cc)/Cc=b'*N+r mod N)
    by (symmetry;apply (Nat.div_unique _ _ _ (k mod Cc));lia).
  assert (E2:((b'*N+r mod N)*Cc+k mod Cc) mod Cc=k mod Cc)
    by (symmetry;apply (Nat.mod_unique _ _ (b'*N+r mod N));lia).
  assert (E3:(b'*N+r mod N)/N=b') by (symmetry;apply (Nat.div_unique _ _ _ (r mod N));lia).
  assert (E4:(b'*N+r mod N) mod N=r mod N) by (symmetry;apply (Nat.mod_unique _ _ b');lia).
  rewrite E1,E2,E3,E4;f_equal;unfold b'.
  pose proof (Nat.div_mod k Cc ltac:(lia)).
  rewrite KJ;nia.
Qed.

(** The words the [bkt] stage writes from the transpose of B are the words the [bnn] stage writes from B. *)
Theorem wbt_written : forall batches N K Cc (B T W:nat->Z),0<N -> 0<Cc -> K mod Cc=0 ->
  wbt_transposed (batches*(K/Cc)) N Cc B T ->
  presplit_written PresplitRows (batches*N) K (wbt_view N K Cc T) W ->
  presplit_written (PresplitBatchColumns N) (batches*N) K B W.
Proof.
  intros batches N K Cc B T W N0 C0 Div Tr Written i I.
  rewrite (Written i I);apply presplit_words_operand_ext;[|exact I].
  intros r k R Kk;exact (wbt_operand batches N K Cc B T r k N0 C0 Div Tr R Kk).
Qed.

(** The same with no leading zero term, in the form of the batched caller theorems ([L = 0]). *)
Theorem wbt_written_lead : forall batches N K Cc (B T W:nat->Z),0<N -> 0<Cc -> K mod Cc=0 ->
  wbt_transposed (batches*(K/Cc)) N Cc B T ->
  presplit_written PresplitRows (batches*N) K (wbt_view N K Cc T) W ->
  presplit_written (PresplitBatchColumns N) (batches*N) (K+0)
    (presplit_lead (PresplitBatchColumns N) (batches*N) K 0 B) W.
Proof.
  intros batches N K Cc B T W N0 C0 Div Tr Written i I.
  rewrite Nat.add_0_r in I|-*.
  rewrite (Written i I);apply presplit_words_operand_ext;[|exact I].
  intros r k R Kk;rewrite (wbt_operand batches N K Cc B T r k N0 C0 Div Tr R Kk).
  unfold presplit_operand,presplit_lead;cbv zeta;rewrite Nat.add_0_r.
  pose proof (Nat.mod_upper_bound r N ltac:(lia)) as Rn.
  set (q:=r/N*(K*N)+k*N+r mod N).
  assert (Q:q mod (K*N)=k*N+r mod N) by (symmetry;apply (Nat.mod_unique _ _ (r/N));unfold q;nia).
  assert (D:q/(K*N)=r/N) by (symmetry;apply (Nat.div_unique _ _ _ (k*N+r mod N));unfold q;nia).
  assert (E:(k*N+r mod N)/N=k) by (symmetry;apply (Nat.div_unique _ _ _ (r mod N));lia).
  assert (F:(k*N+r mod N) mod N=r mod N) by (symmetry;apply (Nat.mod_unique _ _ k);lia).
  rewrite Q,D,E,F,Nat.sub_0_r;cbn [Nat.ltb Nat.leb];destruct k;reflexivity.
Qed.

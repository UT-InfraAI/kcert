(** * Cooperative 64-by-64 attention staging

    A CTA's 64 lanes issue successive contiguous 64-word copies. At the
    publication barrier, a consumer may observe any interleaving of those
    writes. All live slots contain their own global input, and every slot
    outside the key tail contains zero. This applies separately to Q, K, V. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Numerics.attention Require Import Tile64.
Import ListNotations.
Open Scope nat_scope.

Definition sdpa_slot lane copy := 64*copy+lane.
Definition sdpa_global_addr pair length dim row col := (pair*length+row)*dim+col.

Lemma sdpa_slot_owner : forall dim cell, cell<64*dim ->
 exists lane copy,lane<64 /\ copy<dim /\ sdpa_slot lane copy=cell.
Proof.
 intros dim cell C;exists (cell mod 64),(cell/64);split;[apply Nat.mod_upper_bound;lia|].
 split;[apply Nat.div_lt_upper_bound;lia|unfold sdpa_slot;symmetry;apply Nat.div_mod;lia].
Qed.
Lemma sdpa_slot_unique : forall l1 l2 c1 c2,l1<64 -> l2<64 ->
 sdpa_slot l1 c1=sdpa_slot l2 c2 -> l1=l2 /\ c1=c2.
Proof. unfold sdpa_slot;intros;lia. Qed.

Definition sdpa_stage_word (input:nat->Z) pair length dim tile cell :=
 let row:=64*tile+cell/dim in
 if row <? length then input (sdpa_global_addr pair length dim row (cell mod dim)) else 0%Z.

(** [order] contains the slots written before the barrier. The state is
    explicit, so a read after the barrier can be related to the last writer. *)
Definition sdpa_store (word:nat->Z) (mem:nat->Z) (slot:nat) :=
 fun cell=>if Nat.eqb cell slot then word slot else mem cell.
Definition sdpa_publish word order initial := fold_left (sdpa_store word) order initial.

Lemma sdpa_publish_word : forall word order initial cell,
 sdpa_publish word order initial cell=if in_dec Nat.eq_dec cell order then word cell else initial cell.
Proof.
 intros word order;induction order as [|a tail IH];intros initial cell;[reflexivity|].
 change (sdpa_publish word tail (sdpa_store word initial a) cell =
  if in_dec Nat.eq_dec cell (a::tail) then word cell else initial cell).
 rewrite IH;unfold sdpa_store;destruct (in_dec Nat.eq_dec cell (a::tail)) as [Inside|Outside];
 destruct (in_dec Nat.eq_dec cell tail) as [Tail|Absent];try reflexivity.
 - destruct Inside as [->|InTail];[rewrite Nat.eqb_refl;reflexivity|contradiction].
 - exfalso;apply Outside;right;exact Tail.
 - destruct (cell =? a) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;exfalso;apply Outside;left;reflexivity|reflexivity].
Qed.

Theorem sdpa_shared_read : forall input pair length dim tile row col order initial,
 row<64 -> col<dim -> Permutation order (seq 0 (64*dim)) ->
 let addr:=sdpa_global_addr pair length dim (64*tile+row) col in
 sdpa_publish (sdpa_stage_word input pair length dim tile) order initial (row*dim+col)=
 if (64*tile+row) <? length then input addr else 0%Z.
Proof.
 intros input pair length dim tile row col order initial R C Order addr.
 rewrite sdpa_publish_word;destruct (in_dec Nat.eq_dec (row*dim+col) order) as [_|Missing].
 - unfold sdpa_stage_word,addr.
   rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;rewrite Nat.add_0_r.
   replace (row*dim+col) with (col+row*dim) by lia.
   rewrite Nat.mod_add by lia;rewrite Nat.mod_small by lia;reflexivity.
 - exfalso;apply Missing;apply (Permutation_in _ (Permutation_sym Order));apply in_seq;nia.
Qed.

Lemma sdpa_fma_ext : forall n q k q' k',
 (forall j,j<n -> q j=q' j /\ k j=k' j) ->
 policy_fma_chain q k n=policy_fma_chain q' k' n.
Proof.
 induction n as [|n IH];intros q k q' k' E;[reflexivity|].
 change (policy_fma (q n) (k n) (policy_fma_chain q k n)=
         policy_fma (q' n) (k' n) (policy_fma_chain q' k' n)).
 destruct (E n ltac:(lia)) as [A B];rewrite A,B,IH with (q':=q') (k':=k');auto.
Qed.

Theorem sdpa_shared_dot : forall q k pair length dim qtile klane qlane ktile qo ko qi ki,
 qlane<64 -> klane<64 -> (64*qtile+qlane)<length -> (64*ktile+klane)<length ->
 Permutation qo (seq 0 (64*dim)) -> Permutation ko (seq 0 (64*dim)) ->
 let shared_q:=sdpa_publish (sdpa_stage_word q pair length dim qtile) qo qi in
 let shared_k:=sdpa_publish (sdpa_stage_word k pair length dim ktile) ko ki in
 policy_fma_chain (fun d=>shared_q (qlane*dim+d)) (fun d=>shared_k (klane*dim+d)) dim=
 policy_fma_chain (fun d=>q (sdpa_global_addr pair length dim (64*qtile+qlane) d))
                  (fun d=>k (sdpa_global_addr pair length dim (64*ktile+klane) d)) dim.
Proof.
 intros q k pair len dim qt kl ql kt qo ko qi ki Q K QR KR Oq Ok sq sk.
 apply Nat.ltb_lt in QR,KR.
 assert (Each:forall d,d<dim -> sq (ql*dim+d)=q (sdpa_global_addr pair len dim (64*qt+ql) d) /\
   sk (kl*dim+d)=k (sdpa_global_addr pair len dim (64*kt+kl) d)).
 { intros d D;unfold sq,sk;rewrite !sdpa_shared_read by assumption;rewrite QR,KR;auto. }
 apply sdpa_fma_ext;exact Each.
Qed.

(** L3's packed key tensor has shape [pairs,dim,length]. The shared
    tile still has shape [64,dim], so the dot reads the same shared slots. *)
Definition sdpa_packed_addr pair len dim row col := pair*len*dim+col*len+row.
Definition sdpa_packed_word (input:nat->Z) pair len dim tile cell :=
 let row:=64*tile+cell/dim in
 if row <? len then input (sdpa_packed_addr pair len dim row (cell mod dim)) else 0%Z.

Lemma sdpa_packed_read : forall input pair len dim tile row col order initial,
 row<64 -> col<dim -> Permutation order (seq 0 (64*dim)) ->
 sdpa_publish (sdpa_packed_word input pair len dim tile) order initial (row*dim+col)=
 if (64*tile+row) <? len then input (sdpa_packed_addr pair len dim (64*tile+row) col) else 0%Z.
Proof.
 intros input pair len dim tile row col order initial R C Order.
 rewrite sdpa_publish_word;destruct (in_dec Nat.eq_dec (row*dim+col) order) as [_|Missing].
 - unfold sdpa_packed_word.
   rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;rewrite Nat.add_0_r.
   replace (row*dim+col) with (col+row*dim) by lia.
   rewrite Nat.mod_add by lia;rewrite Nat.mod_small by lia;reflexivity.
 - exfalso;apply Missing;apply (Permutation_in _ (Permutation_sym Order));apply in_seq;nia.
Qed.

Theorem sdpa_packed_dot : forall q k pair len dim qt kt ql kl qo ko qi ki,
 ql<64 -> kl<64 -> 64*qt+ql<len -> 64*kt+kl<len ->
 Permutation qo (seq 0 (64*dim)) -> Permutation ko (seq 0 (64*dim)) ->
 let sq:=sdpa_publish (sdpa_stage_word q pair len dim qt) qo qi in
 let sk:=sdpa_publish (sdpa_packed_word k pair len dim kt) ko ki in
 policy_fma_chain (fun d=>sq (ql*dim+d)) (fun d=>sk (kl*dim+d)) dim=
 policy_fma_chain (fun d=>q (sdpa_global_addr pair len dim (64*qt+ql) d))
                  (fun d=>k (sdpa_packed_addr pair len dim (64*kt+kl) d)) dim.
Proof.
 intros q k pair len dim qt kt ql kl qo ko qi ki Q K QR KR Oq Ok sq sk.
 apply Nat.ltb_lt in QR,KR;apply sdpa_fma_ext;intros d D.
 unfold sq,sk;rewrite sdpa_shared_read,sdpa_packed_read by assumption;rewrite QR,KR;auto.
Qed.

(** The archived six-stage BMM loads the left operand at row*K+i and
    the right at (row/512)*K*N+i*N+column. Connect those physical word
    addresses and the exact integer RNA operation to the norm guard and
    the source word chains. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Analyses.attention Require Import SdpaNormGuard.
From Kcert.Numerics.attention Require Import GptSplitPv MmaScore.
Import ListNotations.
Open Scope Z_scope.

Definition gpt_source_rna w :=
 if 2139095040 <? Z.land w 2147483647 then 2143289344 else Z.land ((w+4096) mod 4294967296) 4294959104.
Lemma gpt_source_rna_word : forall w,floating_raw_valid Binary32 w -> gpt_source_rna w=tf32_rna_word w.
Proof.
 intros w V;unfold gpt_source_rna,tf32_rna_word;change (2139095040 <? Z.land w 2147483647) with (tf32_nan_wordb w).
 destruct (tf32_nan_wordb w) eqn:E;[reflexivity|]. pose proof (tf32_non_nan_bound w V E) as B.
 change (w+4096<4294967296) in B;change (0<=w<4294967296) in V;rewrite Z.mod_small by lia;reflexivity.
Qed.

Definition gpt_source_step (split:bool) a b acc :=
 let ha:=gpt_source_rna a in let hb:=gpt_source_rna b in
 if split then let la:=gpt_source_rna (gt_binary_word ComputeSubtract a ha) in
               let lb:=gpt_source_rna (gt_binary_word ComputeSubtract b hb) in
   gt_fma_word ha hb (gt_fma_word ha lb (gt_fma_word la hb acc))
 else gt_fma_word ha hb acc.
Lemma gpt_source_binary_valid : forall op x y,floating_raw_valid Binary32 (gt_binary_word op x y).
Proof.
 intros;unfold gt_binary_word;destruct (floating_compute_binary Binary32 NearestEven op x y) as [r|] eqn:E;
 [eapply floating_compute_binary_valid;exact E|change (0<=0<4294967296);lia].
Qed.
Theorem gpt_source_rounded_step : forall split a b acc,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
 gpt_source_step split a b acc=(if split then gt_split_step a b acc else gt_tf32_step a b acc).
Proof.
 intros s a b c A B;destruct s;unfold gpt_source_step;rewrite !gpt_source_rna_word by
  (assumption || apply gpt_source_binary_valid);reflexivity.
Qed.

Open Scope nat_scope.
Definition gpt_address_right len dim cols row i col := row/len*(dim*cols)+(i*cols+col).
Definition gpt_loaded_chain split len dim cols row col (a b:nat->Z) :=
 fold_left (fun acc i=>gpt_source_step split (a (row*dim+i)) (b (gpt_address_right len dim cols row i col)) acc) (seq 0 dim) 0%Z.
Theorem gpt_source_chain_order : forall split len dim cols row col a b,
 let x:=fun i=>a (row*dim+i) in let y:=fun i=>b (gpt_address_right len dim cols row i col) in
 (forall i,i<dim -> floating_raw_valid Binary32 (x i) /\ floating_raw_valid Binary32 (y i)) ->
 gpt_loaded_chain split len dim cols row col a b=
 if split then gpt_split_chain x y dim else policy_fma_chain (sdpa_mma_round x) (sdpa_mma_round y) dim.
Proof.
 intros s len d cols r c a b x y W;unfold gpt_loaded_chain;fold x y.
 assert (Fold:forall n,n<=d ->
 fold_left (fun acc i=>gpt_source_step s (x i) (y i) acc) (seq 0 n) 0%Z=
 if s then gpt_split_chain x y n else policy_fma_chain (sdpa_mma_round x) (sdpa_mma_round y) n).
 { induction n as [|n IH];intros N;[destruct s;reflexivity|].
   rewrite seq_S,fold_left_app;cbn [fold_left Nat.add]. rewrite IH by lia.
   destruct (W n ltac:(lia)) as [A B];rewrite gpt_source_rounded_step by assumption;destruct s;reflexivity. }
 apply Fold;lia.
Qed.

(** This is the exact address fed to the integer norm check; the global
    query/key row [head*len+j] selects the correct per-head packed K. *)
Lemma gpt_source_addr_key : forall len d head row j i,0<len -> row<len -> j<len ->
 Z.of_nat (gpt_address_right len d len (head*len+row) i j)=
 sdpa_norm_index true (Z.of_nat len) (Z.of_nat d) (Z.of_nat (head*len+j)) (Z.of_nat i).
Proof.
 intros len d h r j i L R J;unfold gpt_address_right,sdpa_norm_index.
 assert (A:(h*len+r)/len=h) by (symmetry;apply Nat.div_unique with (r:=r);lia).
 assert (B:(h*len+j)/len=h) by (symmetry;apply Nat.div_unique with (r:=j);lia).
 assert (C:(h*len+j) mod len=j) by (symmetry;apply Nat.mod_unique with (q:=h);lia).
 rewrite A,<-Nat2Z.inj_div,<-Nat2Z.inj_mod,B,C;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;ring.
Qed.
Theorem gpt_source_addr_value : forall len d head row j col,0<len -> row<len ->
 gpt_address_right len len d (head*len+row) j col=(head*len+j)*d+col.
Proof.
 intros len d h row j c L R;unfold gpt_address_right.
 assert ((h*len+row)/len=h) by (symmetry;apply Nat.div_unique with (r:=row);lia);rewrite H,Nat.mul_add_distr_r,!Nat.mul_assoc;lia.
Qed.

(** * Source-bound numerical policy of the split-K GEMM of KernelBench L1 #6 (#425).
    [split_output] is the two-stage source of [split.py] for one output
    [(i, c)], operation by operation: slice [q < S] is the k-ascending FP32
    FMA chain from [+0] over its [KS] positions (the [partials] stage), and
    the [reduce] stage folds the [S] slice words from [+0] by FP32 additions
    in increasing [q]. [split_slice_source] shows that a slice is the chain
    [gt_chain] that the tiled pass publishes for workspace row [q*M + i] of
    the batched layout ([A[(r/M)*KS + (r mod M)*K + k]], [B[(r/M)*KS*N + k*N + c]]);
    the [reduce] stage maps its fold exactly ([loop.map_output_folds]).

    [split_bound] holds for every finite input word whose absolute product
    sum [T = sum |a_k b_k|] is at most [2^120] (which excludes overflow), with
    no sign premise:
      [|C - sum a_k b_k| <= ((1+u)^(S+KS) - 1) T + S KS (1+u)^(S+KS) 2^-150].
    At the original split ([S = 512], [KS = 1024]) [split_original_bound] gives
      [|C - sum a_k b_k| <= 3/32765 T + 2^-130],   [3/32765 < 9.16e-5].
    [split_original_nonnegative] is the evaluator's criterion against the
    exact product when the words are non-negative (as [torch.rand] gives):
    then [T = |sum a_k b_k|] and [|C - exact| <= 1e-4 + 1e-4 |exact|]. The v1
    contract cannot state that premise, so the sign is a property of the
    pinned inputs, not of the contract; the agreement with the cuBLAS Model
    is measured (README). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyBracket PolicyChains.
Import ListNotations.
Open Scope R_scope.


(** [a q k] and [b q k] are the A and B words of slice [q], position [k]. *)
Definition split_slice width (a b:nat->nat->Z) q := policy_fma_chain (a q) (b q) width.
Definition split_output slices width (a b:nat->nat->Z) := policy_fold (fun q acc=>policy_add acc (split_slice width a b q)) 0%Z slices.
Definition split_exact slices width (a b:nat->nat->Z) := policy_sum slices (fun q=>policy_product_sum (a q) (b q) width).
Definition split_abs slices width (a b:nat->nat->Z) := policy_sum slices (fun q=>policy_product_abs (a q) (b q) width).

Lemma split_slice_abs_nonneg : forall width (a b:nat->nat->Z) q,0<=policy_product_abs (a q) (b q) width.
Proof. intros width a b q;apply policy_sum_nonneg;intros;apply Rabs_pos. Qed.

Theorem split_bound : forall slices width (a b:nat->nat->Z),
 (forall q k,(q<slices)%nat -> (k<width)%nat -> policy_finite (a q k) /\ policy_finite (b q k)) ->
 INR (slices+width)*fp32_u<=/2 -> split_abs slices width a b<=bpow radix2 120 ->
 policy_finite (split_output slices width a b) /\
 Rabs (fp32_word_real (split_output slices width a b)-split_exact slices width a b)<=
  ((1+fp32_u)^(slices+width)-1)*split_abs slices width a b+INR slices*(INR width*(1+fp32_u)^(slices+width)*policy_tiny).
Proof.
 intros slices width a b Words Small Total.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 assert (Pow:forall m,(m<=slices+width)%nat -> 1<=(1+fp32_u)^m<=2).
 { intros m M;split;[apply policy_pow_ge_one;lra|].
   pose proof (policy_pow_upper fp32_u m ltac:(lra)) as E.
   assert (INR m*fp32_u<=/2).
   { eapply Rle_trans;[|exact Small];apply Rmult_le_compat_r;[lra|apply le_INR;exact M]. }
   assert (exp (INR m*fp32_u)<=exp (/2)) by (apply policy_exp_monotone;lra).
   assert (exp (/2)<=/(1-/2)) by (apply policy_exp_small_upper;lra).
   lra. }
 assert (NS:INR slices<=INR (slices+width)) by (apply le_INR;lia);assert (NK:INR width<=INR (slices+width)) by (apply le_INR;lia).
 assert (Count:INR (slices+width)<=8388608).
 { apply Rmult_le_reg_r with fp32_u;[lra|rewrite fp32_u_value in *;lra]. }
 pose proof (pos_INR slices);pose proof (pos_INR width).
 rewrite policy_tiny_value in Tiny|-*.
 assert (Overflow:bpow radix2 120*4+16777218*(8388608*2*/1427247692705959881058285969449495136382746624)<=policy_overflow).
 { unfold policy_overflow;change (bpow radix2 120) with 1329227995784915872903807060280344576;lra. }
 assert (B120:0<bpow radix2 120) by apply bpow_gt_0.
 (* each slice *)
 assert (Slice:forall q,(q<slices)%nat -> policy_finite (split_slice width a b q) /\
   Rabs (fp32_word_real (split_slice width a b q)-policy_product_sum (a q) (b q) width)<=
   ((1+fp32_u)^width-1)*policy_product_abs (a q) (b q) width+INR width*(1+fp32_u)^width*/1427247692705959881058285969449495136382746624).
 { intros q Q;rewrite <-policy_tiny_value;apply policy_fma_chain_error.
   - intros k K;exact (Words q k Q K).
   - rewrite policy_tiny_value.
     assert (TQ:policy_product_abs (a q) (b q) width<=split_abs slices width a b).
     { unfold split_abs;apply (policy_sum_term slices (fun q=>policy_product_abs (a q) (b q) width) q Q).
       intros;apply (split_slice_abs_nonneg width a b). }
     destruct (Pow width ltac:(lia)) as [_ P2].
     pose proof (split_slice_abs_nonneg width a b q).
     assert ((1+fp32_u)^width*policy_product_abs (a q) (b q) width<=2*bpow radix2 120) by nra.
     assert ((INR width+1)*(1+fp32_u)^width<=16777218) by nra.
     assert ((INR width+1)*(1+fp32_u)^width*/1427247692705959881058285969449495136382746624<=
       16777218*/1427247692705959881058285969449495136382746624) by (apply Rmult_le_compat_r;lra).
     lra. }
 (* the join *)
 set (alpha:=(1+fp32_u)^width-1);set (beta:=INR width*(1+fp32_u)^width*/1427247692705959881058285969449495136382746624).
 assert (A0:0<=alpha) by (unfold alpha;pose proof (Pow width ltac:(lia));lra).
 assert (B0:0<=beta) by (unfold beta;pose proof (Pow width ltac:(lia));apply Rmult_le_pos;[nra|lra]).
 destruct (policy_add_fold_error (split_slice width a b) (fun q=>policy_product_sum (a q) (b q) width)
   (fun q=>policy_product_abs (a q) (b q) width) alpha beta slices A0 B0) as [Finite Error].
 - intros q Q;exact (proj1 (Slice q Q)).
 - intros q _;apply policy_sum_abs_le;intros;lra.
 - intros q Q;exact (proj2 (Slice q Q)).
 - fold (split_abs slices width a b).
   destruct (Pow slices ltac:(lia)) as [PS0 PS];destruct (Pow width ltac:(lia)) as [PK0 PK].
   assert (1+alpha<=2) by (unfold alpha;lra).
   assert (0<=split_abs slices width a b) by (apply policy_sum_nonneg;intros;apply (split_slice_abs_nonneg width a b)).
   assert ((1+fp32_u)^slices*(1+alpha)<=4) by nra.
   assert ((1+fp32_u)^slices*(1+alpha)*split_abs slices width a b<=4*bpow radix2 120) by nra.
   assert (beta<=8388608*2*/1427247692705959881058285969449495136382746624).
   { unfold beta;apply Rmult_le_compat_r;[lra|nra]. }
   assert ((INR slices+1)*(1+fp32_u)^slices<=16777218) by nra.
   assert ((INR slices+1)*(1+fp32_u)^slices*beta<=16777218*(8388608*2*/1427247692705959881058285969449495136382746624)).
   { apply Rmult_le_compat;[nra|lra|lra|lra]. }
   lra.
 - split;[exact Finite|].
   fold (split_abs slices width a b) in Error;unfold split_output.
   replace ((1+fp32_u)^slices*(1+alpha)) with ((1+fp32_u)^(slices+width)) in Error by (unfold alpha;rewrite pow_add;ring).
   unfold beta in Error.
   replace (INR slices*(1+fp32_u)^slices*(INR width*(1+fp32_u)^width*/1427247692705959881058285969449495136382746624)) with
     (INR slices*(INR width*(1+fp32_u)^(slices+width)*/1427247692705959881058285969449495136382746624)) in Error
     by (rewrite pow_add;ring).
   exact Error.
Qed.

(** ** The original split: [S = 512] slices of [KS = 1024] *)
Lemma split_inr_1536 : INR (512+1024)=1536.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma split_inr_512 : INR 512=512.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma split_inr_1024 : INR 1024=1024.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma split_original_gamma : (1+fp32_u)^(512+1024)-1<=3/32765.
Proof.
 pose proof policy_u_range as U.
 assert (G:(1+fp32_u)^(512+1024)-1<=INR (512+1024)*fp32_u/(1-INR (512+1024)*fp32_u)).
 { apply policy_gamma_bound;[lra|rewrite fp32_u_value,split_inr_1536;lra]. }
 rewrite fp32_u_value,split_inr_1536 in G.
 replace (1536*/16777216/(1-1536*/16777216)) with (3/32765) in G by field;exact G.
Qed.

Theorem split_original_bound : forall a b,
 (forall q k,(q<512)%nat -> (k<1024)%nat -> policy_finite (a q k) /\ policy_finite (b q k)) ->
 split_abs 512 1024 a b<=bpow radix2 120 ->
 policy_finite (split_output 512 1024 a b) /\
 Rabs (fp32_word_real (split_output 512 1024 a b)-split_exact 512 1024 a b)<=
  3/32765*split_abs 512 1024 a b+bpow radix2 (-130).
Proof.
 intros a b Words Total.
 assert (Small:INR (512+1024)*fp32_u<=/2).
 { rewrite fp32_u_value,split_inr_1536;lra. }
 destruct (split_bound 512 1024 a b Words Small Total) as [Finite Error].
 split;[exact Finite|].
 pose proof split_original_gamma as G.
 assert (T0:0<=split_abs 512 1024 a b) by (apply policy_sum_nonneg;intros;apply split_slice_abs_nonneg).
 pose proof policy_u_range as U.
 assert (P2:(1+fp32_u)^(512+1024)<=2) by lra.
 assert (Tail:INR 512*(INR 1024*(1+fp32_u)^(512+1024)*policy_tiny)<=bpow radix2 (-130)).
 { rewrite policy_tiny_value,split_inr_512,split_inr_1024.
   change (bpow radix2 (-130)) with (/1361129467683753853853498429727072845824).
   assert (1024*(1+fp32_u)^(512+1024)<=2048) by lra.
   assert (512*(1024*(1+fp32_u)^(512+1024))<=1048576) by lra.
   assert (HE:512*(1024*(1+fp32_u)^(512+1024)*/1427247692705959881058285969449495136382746624)=
     512*(1024*(1+fp32_u)^(512+1024))*/1427247692705959881058285969449495136382746624) by ring.
   rewrite HE;apply Rle_trans with (1048576*/1427247692705959881058285969449495136382746624);[|lra].
   apply Rmult_le_compat_r;lra. }
 assert (((1+fp32_u)^(512+1024)-1)*split_abs 512 1024 a b<=3/32765*split_abs 512 1024 a b)
   by (apply Rmult_le_compat_r;lra).
 lra.
Qed.

(** With non-negative words the absolute product sum is the exact product, and
    the bound meets [allclose(atol = rtol = 1e-4)] against it. *)
Theorem split_original_nonnegative : forall a b,
 (forall q k,(q<512)%nat -> (k<1024)%nat -> policy_finite (a q k) /\ policy_finite (b q k) /\
   0<=fp32_word_real (a q k) /\ 0<=fp32_word_real (b q k)) ->
 split_abs 512 1024 a b<=bpow radix2 120 ->
 policy_finite (split_output 512 1024 a b) /\
 Rabs (fp32_word_real (split_output 512 1024 a b)-split_exact 512 1024 a b)<=
  /10000+/10000*Rabs (split_exact 512 1024 a b).
Proof.
 intros a b Words Total.
 destruct (split_original_bound a b (fun q k Q K=>conj (proj1 (Words q k Q K)) (proj1 (proj2 (Words q k Q K)))) Total)
   as [Finite Error].
 split;[exact Finite|].
 assert (Same:split_abs 512 1024 a b=split_exact 512 1024 a b).
 { unfold split_abs,split_exact;apply policy_sum_ext;intros q Q.
   unfold policy_product_abs,policy_product_sum;apply policy_sum_ext;intros k K.
   destruct (Words q k Q K) as [_ [_ [A B]]];apply Rabs_pos_eq;nra. }
 assert (T0:0<=split_exact 512 1024 a b) by (rewrite <-Same;apply policy_sum_nonneg;intros;apply split_slice_abs_nonneg).
 rewrite Same in Error;rewrite (Rabs_pos_eq (split_exact 512 1024 a b)) by exact T0.
 change (bpow radix2 (-130)) with (/1361129467683753853853498429727072845824) in Error.
 lra.
Qed.

(** ** The slices are the tiled pass's published chains *)
Definition split_stage_layout (M N K Sl:nat) : gt_layout :=
  {|gt_a_transposed:=false;gt_b_transposed:=false;gt_b_pitch:=0;gt_batch_rows:=M;gt_batch_stride:=K/Sl*N;
    gt_a_batched:=true;gt_a_batch_stride:=K/Sl;gt_batch_shift:=false|}.
Definition split_stage_shape (M N K Sl:nat) : gt_shape :=
  {|gt_rows_cap:=Sl*M;gt_columns:=N;gt_pitch:=K;gt_arith:=GtFma;gt_operands:=split_stage_layout M N K Sl;
    gt_mask:=GtMaskNone|}.

Lemma split_fold_seq : forall (step:nat->Z->Z) n acc,
  policy_fold step acc n=fold_left (fun acc' k=>step k acc') (seq 0 n) acc.
Proof.
  intros step n acc;induction n as [|n IH];[reflexivity|].
  rewrite seq_S,fold_left_app;cbn [policy_fold fold_left];rewrite IH;reflexivity.
Qed.

Lemma split_fold_ext : forall (f g:Z->nat->Z) l acc,(forall acc' k,In k l -> f acc' k=g acc' k) ->
  fold_left f l acc=fold_left g l acc.
Proof.
  intros f g l;induction l as [|k l IH];intros acc Same;[reflexivity|].
  cbn [fold_left];rewrite Same by (left;reflexivity);apply IH;intros;apply Same;right;assumption.
Qed.

(** Workspace row [q*M + i] of the partials stage, column [c], is slice [q] of output [(i, c)]. *)
Theorem split_slice_source : forall M N K Sl (A B:nat->Z) q i c,
  (i<M)%nat ->
  split_slice (K/Sl) (fun q k=>A (i*K+q*(K/Sl)+k)%nat) (fun q k=>B ((q*(K/Sl)+k)*N+c)%nat) q=
  gt_chain (split_stage_shape M N K Sl) A B (K/Sl) (q*M+i) c.
Proof.
  intros M N K Sl A B q i c I.
  unfold split_slice,policy_fma_chain,gt_chain;rewrite split_fold_seq.
  apply split_fold_ext;intros acc k _.
  unfold gt_step,gt_a_index,gt_b_index,gt_b_inner;cbn [split_stage_shape split_stage_layout gt_arith gt_operands
    gt_a_transposed gt_a_batched gt_a_batch_stride gt_batch_rows gt_batch_stride gt_b_transposed gt_pitch gt_columns].
  destruct M as [|M'];[lia|].
  assert (D:((q*S M'+i)/S M'=q)%nat) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  assert (R:((q*S M'+i) mod S M'=i)%nat) by (rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia).
  rewrite D,R;unfold policy_fma,gt_fma_word.
  replace (q*(K/Sl)+i*K+k)%nat with (i*K+q*(K/Sl)+k)%nat by lia.
  replace (q*(K/Sl*N)+(k*N+c))%nat with ((q*(K/Sl)+k)*N+c)%nat by nia.
  reflexivity.
Qed.

(** * Numerical-policy library (#425): signed FMA chains and sequential folds.
    The other policy modules bound sums of non-negative words. This module
    bounds folds of signed terms, for every finite input:

    - [policy_fma_error]: one FP32 FMA has relative error [u] plus [2^-150];
    - [policy_fold_error]: a fold from [+0] whose step [j] rounds
      [acc + x_j] with relative error [u] plus [t], where [x_j] approximates
      [y_j] within [alpha |y|-bound + beta], is within
      [((1+u)^n (1+alpha) - 1) * sum Y + n (1+u)^n (beta + t)] of [sum y];
    - [policy_fma_chain_error]: a k-ascending FMA chain from [+0] is within
      [((1+u)^n - 1) * sum |a_k b_k| + n (1+u)^n 2^-150] of [sum a_k b_k];
    - [policy_add_fold_error]: a fold of words by FP32 additions from [+0]
      carries the errors of its terms with one more factor [(1+u)] per step.

    The only premise is that the magnitudes stay below [2^127], which
    excludes overflow. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyBracket.
Open Scope R_scope.

Definition policy_fma x y z := match floating_compute_fma Binary32 NearestEven x y z with Some r=>r | None=>0%Z end.

Theorem policy_fma_error : forall x y z,policy_finite x -> policy_finite y -> policy_finite z ->
 Rabs (fp32_word_real x*fp32_word_real y+fp32_word_real z)<=policy_overflow ->
 policy_finite (policy_fma x y z) /\
 fp32_word_real (policy_fma x y z)=fp32_round (fp32_word_real x*fp32_word_real y+fp32_word_real z) /\
 Rabs (fp32_word_real (policy_fma x y z)-(fp32_word_real x*fp32_word_real y+fp32_word_real z))<=
  fp32_u*Rabs (fp32_word_real x*fp32_word_real y+fp32_word_real z)+policy_tiny.
Proof.
 intros x y z [XV X] [YV Y] [ZV Z] Bound.
 destruct (floating_compute_fma_total Binary32 NearestEven x y z XV YV ZV) as [r Computed].
 assert (Same:policy_fma x y z=r) by (unfold policy_fma;rewrite Computed;reflexivity);rewrite Same.
 pose proof Computed as Reference;rewrite floating_compute_fma_reference in Reference.
 pose proof (floating_fma_valid _ _ _ _ _ _ Reference) as RV.
 apply floating_fma_decoded in Reference.
 destruct (reference_fma_finite Binary32 NearestEven _ _ _ X Y Z (fp32_below_overflow _ Bound)) as [Value Finite].
 rewrite <-Reference in Value,Finite.
 split;[split;[exact RV|exact Finite]|].
 assert (Real:fp32_word_real r=fp32_round (fp32_word_real x*fp32_word_real y+fp32_word_real z)) by exact Value.
 split;[exact Real|rewrite Real;apply fp32_round_error].
Qed.

(** ** Sequential folds *)
Fixpoint policy_fold (step:nat->Z->Z) (acc:Z) (n:nat) : Z :=
 match n with O=>acc | S k=>step k (policy_fold step acc k) end.

(** Step [j] rounds [acc + x j]: relative error [u], absolute error [t]. *)
Definition policy_step_rounds (step:nat->Z->Z) (x:nat->R) (t:R) (n:nat) :=
 forall j acc,(j<n)%nat -> policy_finite acc -> Rabs (fp32_word_real acc+x j)<=policy_overflow ->
 policy_finite (step j acc) /\
 Rabs (fp32_word_real (step j acc)-(fp32_word_real acc+x j))<=fp32_u*Rabs (fp32_word_real acc+x j)+t.

Lemma policy_sum_Y_nonneg : forall n (y Y:nat->R),(forall j,(j<n)%nat -> Rabs (y j)<=Y j) ->
 forall j,(j<n)%nat -> 0<=Y j.
Proof. intros n y Y Bound j J;pose proof (Bound j J);pose proof (Rabs_pos (y j));lra. Qed.
Lemma policy_sum_abs_le : forall n (y Y:nat->R),(forall j,(j<n)%nat -> Rabs (y j)<=Y j) ->
 Rabs (policy_sum n y)<=policy_sum n Y.
Proof.
 induction n as [|n IH];intros y Y Bound;cbn [policy_sum];[rewrite Rabs_R0;lra|].
 pose proof (IH y Y (fun j J=>Bound j ltac:(lia))) as Rest;pose proof (Bound n ltac:(lia)) as Last.
 pose proof (Rabs_triang (policy_sum n y) (y n));lra.
Qed.

Lemma policy_sum_prefix : forall n m f,(m<=n)%nat -> (forall i,(i<n)%nat->0<=f i) -> policy_sum m f<=policy_sum n f.
Proof.
 induction n as [|n IH];intros m f M Pos;[replace m with 0%nat by lia;lra|].
 destruct (Nat.eq_dec m (S n)) as [->|Other];[lra|].
 cbn [policy_sum];pose proof (Pos n ltac:(lia));pose proof (IH m f ltac:(lia) (fun i I=>Pos i ltac:(lia)));lra.
Qed.

Theorem policy_fold_error : forall step (x y Y:nat->R) alpha beta t n,
 0<=alpha -> 0<=beta -> 0<=t ->
 policy_step_rounds step x t n ->
 (forall j,(j<n)%nat -> Rabs (y j)<=Y j) ->
 (forall j,(j<n)%nat -> Rabs (x j-y j)<=alpha*Y j+beta) ->
 (1+fp32_u)^n*(1+alpha)*policy_sum n Y+(INR n+1)*(1+fp32_u)^n*(beta+t)<=policy_overflow ->
 policy_finite (policy_fold step 0%Z n) /\
 Rabs (fp32_word_real (policy_fold step 0%Z n)-policy_sum n y)<=
  ((1+fp32_u)^n*(1+alpha)-1)*policy_sum n Y+INR n*(1+fp32_u)^n*(beta+t).
Proof.
 intros step x y Y alpha beta t n A0 B0 T0 Steps Ys Xs Room.
 pose proof policy_u_range as U.
 pose proof (policy_sum_Y_nonneg n y Y Ys) as YN.
 assert (SumY:forall m,(m<=n)%nat -> 0<=policy_sum m Y /\ policy_sum m Y<=policy_sum n Y).
 { intros m M;split;[apply policy_sum_nonneg;intros i I;apply YN;lia|apply policy_sum_prefix;[exact M|exact YN]]. }
 pose proof (pos_INR n) as NN.
 assert (Pn:1<=(1+fp32_u)^n) by (apply policy_pow_ge_one;lra).
 assert (Inv:forall m,(m<=n)%nat ->
   policy_finite (policy_fold step 0%Z m) /\
   Rabs (fp32_word_real (policy_fold step 0%Z m)-policy_sum m y)<=
    ((1+fp32_u)^m*(1+alpha)-1)*policy_sum m Y+INR m*(1+fp32_u)^m*(beta+t)).
 { induction m as [|m IH];intros M.
   - cbn [policy_fold policy_sum pow INR];destruct policy_zero_finite as [Zero ZeroValue].
     rewrite ZeroValue;split;[exact Zero|rewrite Rminus_0_r,Rabs_R0;lra].
   - destruct (IH ltac:(lia)) as [Finite Error];clear IH.
     cbn [policy_fold policy_sum].
     set (acc:=policy_fold step 0%Z m) in *.
     set (a:=fp32_word_real acc) in *.
     set (D:=policy_sum m y) in *;set (R:=policy_sum m Y) in *.
     set (e:=Rabs (a-D)) in *.
     set (am:=(1+fp32_u)^m*(1+alpha)-1) in *;set (bm:=INR m*(1+fp32_u)^m*(beta+t)) in *.
     pose proof (SumY m ltac:(lia)) as [R0 RN].
     pose proof (SumY (S m) ltac:(lia)) as [R1 RN1];cbn [policy_sum] in R1,RN1;fold R in R1,RN1.
     pose proof (Ys m ltac:(lia)) as Ym;pose proof (Xs m ltac:(lia)) as Xm;pose proof (YN m ltac:(lia)) as Ym0.
     pose proof (policy_sum_abs_le m y Y (fun j J=>Ys j ltac:(lia))) as DR;fold D R in DR.
     assert (Pm:1<=(1+fp32_u)^m) by (apply policy_pow_ge_one;lra).
     assert (PmN:(1+fp32_u)^m<=(1+fp32_u)^n) by (apply policy_pow_monotone;[lra|lia]).
     assert (AM:alpha<=am) by (unfold am;nra).
     assert (AMn:1+am<=(1+fp32_u)^n*(1+alpha)) by (unfold am;nra).
     assert (Mn:INR m+1<=INR n+1) by (apply Rplus_le_compat_r,le_INR;lia).
     assert (BM:bm+beta<=(INR n+1)*(1+fp32_u)^n*(beta+t)).
     { unfold bm;pose proof (pos_INR m).
       assert (INR m*(1+fp32_u)^m*(beta+t)<=INR m*(1+fp32_u)^n*(beta+t)).
       { apply Rmult_le_compat_r;[lra|apply Rmult_le_compat_l;[lra|exact PmN]]. }
       assert (beta<=(1+fp32_u)^n*(beta+t)) by nra.
       assert (INR m*(1+fp32_u)^n*(beta+t)+(1+fp32_u)^n*(beta+t)=(INR m+1)*(1+fp32_u)^n*(beta+t)) by ring.
       assert ((INR m+1)*(1+fp32_u)^n*(beta+t)<=(INR n+1)*(1+fp32_u)^n*(beta+t)).
       { apply Rmult_le_compat_r;[nra|apply Rmult_le_compat_r;lra]. }
       lra. }
     (* the rounded value [a + x_m] stays in range *)
     assert (XY:Rabs (x m)<=Y m+alpha*Y m+beta).
     { pose proof (Rabs_triang (x m-y m) (y m));replace (x m-y m+y m) with (x m) in * by ring;lra. }
     assert (Sum:Rabs (a+x m)<=(R+Y m)+e+(alpha*Y m+beta)).
     { replace (a+x m) with ((a-D)+D+(x m-y m)+y m) by ring.
       pose proof (Rabs_triang ((a-D)+D+(x m-y m)) (y m)).
       pose proof (Rabs_triang ((a-D)+D) (x m-y m)).
       pose proof (Rabs_triang (a-D) D).
       unfold e;lra. }
     assert (InRange:Rabs (a+x m)<=policy_overflow).
     { assert ((1+am)*(R+Y m)<=(1+fp32_u)^n*(1+alpha)*policy_sum n Y).
       { apply Rmult_le_compat;[lra|lra|exact AMn|lra]. }
       assert (alpha*Y m<=am*Y m) by (apply Rmult_le_compat_r;lra).
       assert (am*R+am*Y m=am*(R+Y m)) by ring.
       lra. }
     destruct (Steps m acc ltac:(lia) Finite InRange) as [Next Rounded];fold a in Rounded.
     split;[exact Next|].
     set (a':=fp32_word_real (step m acc)) in *.
     assert (Total:Rabs (a'-(D+y m))<=fp32_u*Rabs (a+x m)+t+e+(alpha*Y m+beta)).
     { replace (a'-(D+y m)) with ((a'-(a+x m))+(a-D)+(x m-y m)) by ring.
       pose proof (Rabs_triang ((a'-(a+x m))+(a-D)) (x m-y m)).
       pose proof (Rabs_triang (a'-(a+x m)) (a-D)).
       unfold e;lra. }
     assert (Inner:fp32_u*Rabs (a+x m)<=fp32_u*((R+Y m)+e+(alpha*Y m+beta))) by (apply Rmult_le_compat_l;lra).
     (* collect: (u + (1+u) am) (R + Y m) + (1+u) (bm + beta) + t *)
     assert (Collect:fp32_u*((R+Y m)+e+(alpha*Y m+beta))+t+e+(alpha*Y m+beta)<=
       (fp32_u+(1+fp32_u)*am)*(R+Y m)+(1+fp32_u)*(bm+beta)+t).
     { assert (alpha*Y m<=am*Y m) by (apply Rmult_le_compat_r;lra).
       assert ((1+fp32_u)*(e+alpha*Y m)<=(1+fp32_u)*(am*R+bm+am*Y m)) by (apply Rmult_le_compat_l;lra).
       nra. }
     assert (Factor:fp32_u+(1+fp32_u)*am=(1+fp32_u)^S m*(1+alpha)-1) by (unfold am;cbn [pow];ring).
     assert (Tiny:(1+fp32_u)*(bm+beta)+t<=INR (S m)*(1+fp32_u)^S m*(beta+t)).
     { unfold bm;rewrite S_INR;cbn [pow].
       assert (Q:1+fp32_u<=(1+fp32_u)*(1+fp32_u)^m) by nra.
       assert (Q2:(1+fp32_u)*(beta+t)<=(1+fp32_u)*(1+fp32_u)^m*(beta+t)) by (apply Rmult_le_compat_r;lra).
       assert ((1+fp32_u)*beta+t<=(1+fp32_u)*(1+fp32_u)^m*(beta+t)) by nra.
       nra. }
     rewrite Factor in Collect;lra. }
 exact (Inv n (le_n n)).
Qed.

(** ** FMA chains *)
Definition policy_fma_chain (a b:nat->Z) n := policy_fold (fun k acc=>policy_fma (a k) (b k) acc) 0%Z n.
Definition policy_product_sum (a b:nat->Z) n := policy_sum n (fun k=>fp32_word_real (a k)*fp32_word_real (b k)).
Definition policy_product_abs (a b:nat->Z) n := policy_sum n (fun k=>Rabs (fp32_word_real (a k)*fp32_word_real (b k))).

Theorem policy_fma_chain_error : forall a b n,
 (forall k,(k<n)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 (1+fp32_u)^n*policy_product_abs a b n+(INR n+1)*(1+fp32_u)^n*policy_tiny<=policy_overflow ->
 policy_finite (policy_fma_chain a b n) /\
 Rabs (fp32_word_real (policy_fma_chain a b n)-policy_product_sum a b n)<=
  ((1+fp32_u)^n-1)*policy_product_abs a b n+INR n*(1+fp32_u)^n*policy_tiny.
Proof.
 intros a b n Words Room.
 pose proof policy_constants_positive as [_ [Tiny _]].
 set (p:=fun k=>fp32_word_real (a k)*fp32_word_real (b k)).
 destruct (policy_fold_error (fun k acc=>policy_fma (a k) (b k) acc) p p (fun k=>Rabs (p k)) 0 0 policy_tiny n
   ltac:(lra) ltac:(lra) ltac:(lra)) as [Finite Error].
 - intros j acc J Acc Range;destruct (Words j J) as [Aj Bj].
   rewrite Rplus_comm in Range|-*.
   destruct (policy_fma_error (a j) (b j) acc Aj Bj Acc Range) as [F [_ E]].
   split;[exact F|exact E].
 - intros j _;lra.
 - intros j _;rewrite Rminus_diag,Rabs_R0,Rmult_0_l,Rplus_0_l;lra.
 - rewrite Rplus_0_r,Rmult_1_r,Rplus_0_l;exact Room.
 - split;[exact Finite|].
   rewrite Rplus_0_r,Rmult_1_r,Rplus_0_l in Error;exact Error.
Qed.

(** ** Folds of words by FP32 additions from [+0] *)
Theorem policy_add_fold_error : forall (w:nat->Z) (y Y:nat->R) alpha beta n,
 0<=alpha -> 0<=beta ->
 (forall j,(j<n)%nat -> policy_finite (w j)) ->
 (forall j,(j<n)%nat -> Rabs (y j)<=Y j) ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (w j)-y j)<=alpha*Y j+beta) ->
 (1+fp32_u)^n*(1+alpha)*policy_sum n Y+(INR n+1)*(1+fp32_u)^n*beta<=policy_overflow ->
 policy_finite (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n) /\
 Rabs (fp32_word_real (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n)-policy_sum n y)<=
  ((1+fp32_u)^n*(1+alpha)-1)*policy_sum n Y+INR n*(1+fp32_u)^n*beta.
Proof.
 intros w y Y alpha beta n A0 B0 Words Ys Ws Room.
 destruct (policy_fold_error (fun j acc=>policy_add acc (w j)) (fun j=>fp32_word_real (w j)) y Y alpha beta 0 n
   A0 B0 ltac:(lra)) as [Finite Error].
 - intros j acc J Acc Range.
   destruct (policy_add_relative acc (w j) Acc (Words j J) Range) as [F [_ E]].
   split;[exact F|lra].
 - exact Ys.
 - exact Ws.
 - rewrite Rplus_0_r;exact Room.
 - rewrite Rplus_0_r in Error;split;[exact Finite|exact Error].
Qed.

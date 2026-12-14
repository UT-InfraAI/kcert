(** * Numerical-policy library (#418): relative-error accumulation for nonnegative words.
    [policy_word w lo hi a] says that [w] is a finite FP32 word whose real value
    [q >= 0] lies in [[lo - a, hi + a]] with [0 <= lo <= hi] and [a >= 0]: a
    relative envelope [lo, hi] of an exact nonnegative quantity plus an absolute
    term [a] collecting exponential and product underflow. Additions multiply the
    envelope by [1 -/+ u] and add no absolute term; products and quotients add
    [2^-150]. A fold of [n] additions from a word, or of [n] terms from [+0],
    accumulates [(1 -/+ u)^n], resp. [(1 -/+ u)^(n-1)]: the [gamma_n] bound of a
    nonnegative sum or tree. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicySums PolicyOperations.
Open Scope R_scope.

Definition policy_bracket (q lo hi a:R) := 0<=lo<=hi /\ 0<=a /\ lo-a<=q<=hi+a /\ 0<=q.
Definition policy_word w lo hi a := policy_finite w /\ policy_bracket (fp32_word_real w) lo hi a.
Fixpoint policy_fold_add acc n (term:nat->Z) :=
 match n with O=>acc | S k=>policy_add (policy_fold_add acc k term) (term k) end.

Lemma policy_u_range : 0<fp32_u<1/1000.
Proof. rewrite fp32_u_value;lra. Qed.
Lemma policy_grow : forall u y,0<=u -> 0<=y -> y<=(1+u)*y.
Proof. intros u y U Y;pose proof (Rmult_le_pos u y U Y);lra. Qed.
Lemma policy_word_weaken : forall w lo hi a lo' hi' a',policy_word w lo hi a ->
 0<=lo'<=lo -> hi<=hi' -> a<=a' -> policy_word w lo' hi' a'.
Proof. intros w lo hi a lo' hi' a' [F [Order [A [Range P]]]] Lo Hi Abs;split;[exact F|repeat split;lra]. Qed.
Lemma policy_word_upper : forall w lo hi a,policy_word w lo hi a -> fp32_word_real w<=hi+a.
Proof. intros w lo hi a [_ [_ [_ [Range _]]]];lra. Qed.
Lemma policy_word_nonneg : forall w lo hi a,policy_word w lo hi a -> 0<=fp32_word_real w /\ 0<=lo<=hi /\ 0<=a.
Proof. intros w lo hi a [_ [Order [A [_ P]]]];repeat split;lra. Qed.
Lemma policy_word_exact : forall w,policy_finite w -> 0<=fp32_word_real w ->
 policy_word w (fp32_word_real w) (fp32_word_real w) 0.
Proof. intros w F P;split;[exact F|repeat split;lra]. Qed.

Theorem policy_word_add : forall x y lo1 hi1 a1 lo2 hi2 a2,
 policy_word x lo1 hi1 a1 -> policy_word y lo2 hi2 a2 -> hi1+a1+(hi2+a2)<=policy_overflow ->
 policy_word (policy_add x y) ((1-fp32_u)*(lo1+lo2)) ((1+fp32_u)*(hi1+hi2)) ((1+fp32_u)*(a1+a2)).
Proof.
 intros x y lo1 hi1 a1 lo2 hi2 a2 [FX [O1 [A1 [R1 P1]]]] [FY [O2 [A2 [R2 P2]]]] Bound.
 pose proof policy_u_range as U.
 assert (Sum:Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow) by (rewrite Rabs_pos_eq;lra).
 destruct (policy_add_relative x y FX FY Sum) as [F [_ Error]].
 pose proof (policy_add_nonneg x y FX FY P1 P2 Sum) as P.
 rewrite (Rabs_pos_eq (fp32_word_real x+fp32_word_real y)) in Error by lra;apply Rabs_le_inv in Error.
 rewrite fp32_u_value in *.
 split;[exact F|repeat split;lra].
Qed.
Theorem policy_word_add_zero : forall x y lo hi a,policy_finite x -> fp32_word_real x=0 ->
 policy_word y lo hi a -> hi+a<=policy_overflow -> policy_word (policy_add x y) lo hi a.
Proof.
 intros x y lo hi a X Zero [FY B] Bound;pose proof B as [_ [_ [Range P]]].
 destruct (policy_add_zero_left x y X FY Zero ltac:(rewrite Rabs_pos_eq;lra)) as [F Value].
 split;[exact F|rewrite Value;exact B].
Qed.
Lemma policy_product_lower : forall x y lo1 a1 lo2 a2,0<=x -> 0<=y -> 0<=lo1 -> 0<=lo2 -> 0<=a1 -> 0<=a2 ->
 lo1-a1<=x -> lo2-a2<=y -> lo1*lo2-(a1*lo2+a2*lo1)<=x*y.
Proof.
 intros x y lo1 a1 lo2 a2 X Y L1 L2 A1 A2 R1 R2.
 destruct (Rle_dec a1 lo1) as [S1|S1];destruct (Rle_dec a2 lo2) as [S2|S2].
 - assert ((lo1-a1)*(lo2-a2)<=x*y) by (apply Rmult_le_compat;lra);nra.
 - assert (0<=x*y) by nra;nra.
 - assert (0<=x*y) by nra;nra.
 - assert (0<=x*y) by nra;nra.
Qed.
Theorem policy_word_multiply : forall x y lo1 hi1 a1 lo2 hi2 a2,
 policy_word x lo1 hi1 a1 -> policy_word y lo2 hi2 a2 -> (hi1+a1)*(hi2+a2)<=policy_overflow ->
 policy_word (policy_multiply x y) ((1-fp32_u)*(lo1*lo2)) ((1+fp32_u)*(hi1*hi2))
  ((1+fp32_u)*(a1*hi2+a2*hi1+a1*a2)+policy_tiny).
Proof.
 intros x y lo1 hi1 a1 lo2 hi2 a2 [FX [O1 [A1 [R1 P1]]]] [FY [O2 [A2 [R2 P2]]]] Bound.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 assert (Upper:fp32_word_real x*fp32_word_real y<=(hi1+a1)*(hi2+a2)) by (apply Rmult_le_compat;lra).
 assert (Positive:0<=fp32_word_real x*fp32_word_real y) by nra.
 assert (Product:Rabs (fp32_word_real x*fp32_word_real y)<=policy_overflow) by (rewrite Rabs_pos_eq;lra).
 destruct (policy_multiply_error x y FX FY Product) as [F [_ Error]].
 pose proof (policy_multiply_nonneg x y FX FY P1 P2 Product) as P.
 pose proof (policy_product_lower _ _ lo1 a1 lo2 a2 P1 P2 ltac:(lra) ltac:(lra) A1 A2 ltac:(lra) ltac:(lra)) as Lower.
 rewrite (Rabs_pos_eq (fp32_word_real x*fp32_word_real y)) in Error by lra;apply Rabs_le_inv in Error.
 assert (lo1*lo2<=hi1*hi2) by (apply Rmult_le_compat;lra).
 assert (a1*lo2+a2*lo1<=a1*hi2+a2*hi1+a1*a2) by nra.
 assert (0<=lo1*lo2) by nra;assert (0<=a1*hi2+a2*hi1+a1*a2) by nra.
 assert ((hi1+a1)*(hi2+a2)=hi1*hi2+(a1*hi2+a2*hi1+a1*a2)) by ring.
 rewrite fp32_u_value in *.
 split;[exact F|repeat split;lra].
Qed.
Theorem policy_word_multiply_one : forall x lo hi a,policy_word x lo hi a -> hi+a<=policy_overflow ->
 policy_word (policy_multiply x policy_one) lo hi a.
Proof.
 intros x lo hi a [FX B] Bound;pose proof B as [_ [_ [Range P]]].
 destruct (policy_multiply_one x FX ltac:(rewrite Rabs_pos_eq;lra)) as [F Value].
 split;[exact F|rewrite Value;exact B].
Qed.
(** The reciprocal [1 / S] of a word bounded away from zero. *)
Theorem policy_word_reciprocal : forall s lo hi a,policy_word s lo hi a -> 0<lo-a ->
 /(lo-a)<=policy_overflow ->
 policy_word (policy_divide policy_one s) ((1-fp32_u)/(hi+a)) ((1+fp32_u)/(lo-a)) policy_tiny.
Proof.
 intros s lo hi a [FS [O [A [R P]]]] Away Bound.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 destruct policy_one_finite as [One OneValue].
 assert (Nonzero:fp32_word_real s<>0) by lra.
 assert (Range:/(hi+a)<=/fp32_word_real s<=/(lo-a)) by (split;apply Rinv_le_contravar;lra).
 assert (Quotient:Rabs (fp32_word_real policy_one/fp32_word_real s)<=policy_overflow).
 { rewrite OneValue,Rabs_pos_eq;unfold Rdiv;rewrite Rmult_1_l;[lra|left;apply Rinv_0_lt_compat;lra]. }
 destruct (policy_divide_error policy_one s One FS Nonzero Quotient) as [F [Value Error]].
 rewrite OneValue in Value,Error;unfold Rdiv in Value,Error;rewrite Rmult_1_l in Value,Error.
 assert (Inverse:0</fp32_word_real s) by (apply Rinv_0_lt_compat;lra).
 rewrite (Rabs_pos_eq (/fp32_word_real s)) in Error by lra;apply Rabs_le_inv in Error.
 assert (Nonneg:0<=fp32_word_real (policy_divide policy_one s)) by (rewrite Value;apply policy_round_nonneg;lra).
 assert (Order:/(hi+a)<=/(lo-a)) by lra.
 split;[exact F|unfold Rdiv;repeat split;try nra;
  apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]].
Qed.

(** Sequential sums. *)
Lemma policy_fold_add_first : forall n acc term,
 policy_fold_add acc (S n) term=policy_fold_add (policy_add acc (term 0%nat)) n (fun j=>term (S j)).
Proof.
 induction n as [|n IH];intros acc term;[reflexivity|].
 change (policy_fold_add acc (S (S n)) term) with (policy_add (policy_fold_add acc (S n) term) (term (S n))).
 rewrite IH;reflexivity.
Qed.
Theorem policy_fold_add_word : forall n acc lo0 hi0 a0 term lo hi a,
 policy_word acc lo0 hi0 a0 -> (forall j,(j<n)%nat->policy_word (term j) (lo j) (hi j) (a j)) ->
 (1+fp32_u)^n*(hi0+a0+policy_sum n (fun j=>hi j+a j))<=policy_overflow ->
 policy_word (policy_fold_add acc n term) ((1-fp32_u)^n*(lo0+policy_sum n lo))
  ((1+fp32_u)^n*(hi0+policy_sum n hi)) ((1+fp32_u)^n*(a0+policy_sum n a)).
Proof.
 pose proof policy_u_range as U.
 induction n as [|n IH];intros acc lo0 hi0 a0 term lo hi a Acc Terms Bound;cbn [policy_fold_add].
 - cbn;rewrite !Rmult_1_l,!Rplus_0_r;exact Acc.
 - assert (Positive:forall j,(j<S n)%nat->0<=lo j<=hi j /\ 0<=a j).
   { intros j Range;destruct (policy_word_nonneg _ _ _ _ (Terms j Range)) as [_ [O A]];split;assumption. }
   pose proof (policy_word_nonneg _ _ _ _ Acc) as [_ [O0 A0]].
   pose proof (policy_pow_ge_one fp32_u n ltac:(lra)) as Grow.
   pose proof (policy_pow_lower_range fp32_u n ltac:(lra)) as Shrink.
   assert (Step:(1+fp32_u)^S n=(1+fp32_u)*(1+fp32_u)^n) by reflexivity.
   assert (StepQ:(1-fp32_u)^S n=(1-fp32_u)*(1-fp32_u)^n) by reflexivity.
   rewrite Step,StepQ;rewrite Step in Bound;cbn [policy_sum] in Bound|-*.
   rewrite policy_sum_plus in Bound.
   assert (SumLo:0<=policy_sum n lo) by (apply policy_sum_nonneg;intros j Range;destruct (Positive j ltac:(lia));lra).
   assert (SumLoHi:policy_sum n lo<=policy_sum n hi)
    by (apply policy_sum_le;intros j Range;destruct (Positive j ltac:(lia));lra).
   assert (SumA:0<=policy_sum n a) by (apply policy_sum_nonneg;intros j Range;destruct (Positive j ltac:(lia));lra).
   destruct (Positive n ltac:(lia)) as [On An].
   assert (Previous:(1+fp32_u)^n*(hi0+a0+policy_sum n (fun j=>hi j+a j))<=policy_overflow).
   { rewrite policy_sum_plus.
     set (P:=(1+fp32_u)^n) in *;set (Hs:=policy_sum n hi) in *;set (As:=policy_sum n a) in *.
     assert (P*(hi0+a0+(Hs+As))<=P*(hi0+a0+(Hs+As+(hi n+a n)))) by (apply Rmult_le_compat_l;lra).
     assert (P*(hi0+a0+(Hs+As+(hi n+a n)))<=(1+fp32_u)*(P*(hi0+a0+(Hs+As+(hi n+a n)))))
      by (apply policy_grow;[lra|apply Rmult_le_pos;lra]).
     replace (hi0+a0+(Hs+hi n+(As+a n))) with (hi0+a0+(Hs+As+(hi n+a n))) in Bound by ring.
     lra. }
   specialize (IH acc lo0 hi0 a0 term lo hi a Acc ltac:(intros j Range;apply Terms;lia) Previous).
   rewrite policy_sum_plus in Previous.
   set (P:=(1+fp32_u)^n) in *;set (Q:=(1-fp32_u)^n) in *.
   set (Hs:=policy_sum n hi) in *;set (As:=policy_sum n a) in *;set (Ls:=policy_sum n lo) in *.
   assert (Whole:P*(hi0+Hs)+P*(a0+As)+(hi n+a n)<=policy_overflow).
   { assert (P*(hi0+a0+(Hs+As))+(hi n+a n)<=P*(hi0+a0+(Hs+As+(hi n+a n)))).
     { assert (1*(hi n+a n)<=P*(hi n+a n)) by (apply Rmult_le_compat_r;lra);nra. }
     assert (P*(hi0+a0+(Hs+As+(hi n+a n)))<=(1+fp32_u)*(P*(hi0+a0+(Hs+As+(hi n+a n)))))
      by (apply policy_grow;[lra|apply Rmult_le_pos;lra]).
     replace (hi0+a0+(Hs+hi n+(As+a n))) with (hi0+a0+(Hs+As+(hi n+a n))) in Bound by ring.
     replace (P*(hi0+Hs)+P*(a0+As)) with (P*(hi0+a0+(Hs+As))) by ring.
     lra. }
   eapply policy_word_weaken;[apply policy_word_add;[exact IH|exact (Terms n ltac:(lia))|lra]| | |].
   + split;[apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra]|].
     assert (Q*lo n<=lo n) by nra.
     replace ((1-fp32_u)*Q*(lo0+(Ls+lo n))) with ((1-fp32_u)*(Q*(lo0+Ls)+Q*lo n)) by ring.
     apply Rmult_le_compat_l;lra.
   + assert (hi n<=P*hi n) by nra.
     replace ((1+fp32_u)*P*(hi0+(Hs+hi n))) with ((1+fp32_u)*(P*(hi0+Hs)+P*hi n)) by ring.
     apply Rmult_le_compat_l;lra.
   + assert (a n<=P*a n) by nra.
     replace ((1+fp32_u)*P*(a0+(As+a n))) with ((1+fp32_u)*(P*(a0+As)+P*a n)) by ring.
     apply Rmult_le_compat_l;lra.
Qed.
Theorem policy_fold_add_zero_word : forall n term lo hi a,
 (forall j,(j<S n)%nat->policy_word (term j) (lo j) (hi j) (a j)) ->
 (1+fp32_u)^n*policy_sum (S n) (fun j=>hi j+a j)<=policy_overflow ->
 policy_word (policy_fold_add 0%Z (S n) term) ((1-fp32_u)^n*policy_sum (S n) lo)
  ((1+fp32_u)^n*policy_sum (S n) hi) ((1+fp32_u)^n*policy_sum (S n) a).
Proof.
 intros n term lo hi a Terms Bound.
 pose proof policy_u_range as U.
 rewrite policy_fold_add_first,!policy_sum_shift.
 rewrite policy_sum_shift in Bound.
 destruct policy_zero_finite as [Zero ZeroValue].
 pose proof (policy_word_nonneg _ _ _ _ (Terms 0%nat ltac:(lia))) as [_ [O0 A0]].
 assert (Rest:0<=policy_sum n (fun j=>hi (S j)+a (S j))).
 { apply policy_sum_nonneg;intros j Range;destruct (policy_word_nonneg _ _ _ _ (Terms (S j) ltac:(lia)))
    as [_ [O A]];lra. }
 pose proof (policy_pow_ge_one fp32_u n ltac:(lra)).
 apply policy_fold_add_word.
 - apply policy_word_add_zero;[exact Zero|exact ZeroValue|apply Terms;lia|nra].
 - intros j Range;apply Terms;lia.
 - lra.
Qed.
(** [gamma_n] for a sequential sum of [n+1] exact nonnegative words from [+0]:
    [n] rounded additions, [|S - sum| <= ((1+u)^n - 1) sum]. *)
Theorem policy_fold_add_exact : forall n term,
 (forall j,(j<S n)%nat->policy_finite (term j) /\ 0<=fp32_word_real (term j)) ->
 (1+fp32_u)^n*policy_sum (S n) (fun j=>fp32_word_real (term j))<=policy_overflow ->
 policy_finite (policy_fold_add 0%Z (S n) term) /\
 0<=fp32_word_real (policy_fold_add 0%Z (S n) term) /\
 Rabs (fp32_word_real (policy_fold_add 0%Z (S n) term)-policy_sum (S n) (fun j=>fp32_word_real (term j)))<=
  ((1+fp32_u)^n-1)*policy_sum (S n) (fun j=>fp32_word_real (term j)).
Proof.
 intros n term Terms Bound.
 pose proof policy_u_range as U.
 assert (Words:forall j,(j<S n)%nat->policy_word (term j) (fp32_word_real (term j)) (fp32_word_real (term j)) 0).
 { intros j Range;destruct (Terms j Range);apply policy_word_exact;assumption. }
 pose proof (policy_fold_add_zero_word n term (fun j=>fp32_word_real (term j)) (fun j=>fp32_word_real (term j))
  (fun _=>0) Words) as Fold.
 rewrite policy_sum_const,Rmult_0_r,Rmult_0_r in Fold.
 assert (Sum:policy_sum (S n) (fun j=>fp32_word_real (term j)+0)=policy_sum (S n) (fun j=>fp32_word_real (term j)))
  by (apply policy_sum_ext;intros;ring).
 rewrite Sum in Fold;specialize (Fold Bound).
 destruct Fold as [F [_ [_ [Range P]]]].
 set (s:=policy_sum (S n) (fun j=>fp32_word_real (term j))) in *.
 assert (SPos:0<=s) by (apply policy_sum_nonneg;intros j J;apply Terms;exact J).
 pose proof (policy_pow_bernoulli fp32_u n ltac:(lra)) as Up.
 pose proof (policy_pow_lower fp32_u n ltac:(lra)) as Down.
 split;[exact F|split;[exact P|apply Rabs_le;split]].
 - assert (1-(1-fp32_u)^n<=(1+fp32_u)^n-1) by lra.
   assert ((1-(1-fp32_u)^n)*s<=((1+fp32_u)^n-1)*s) by (apply Rmult_le_compat_r;lra).
   lra.
 - lra.
Qed.

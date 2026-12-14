(** * Proved building blocks for a candidate software exponential.
    Taylor truncation and generic positive Horner/squaring envelopes are proved.
    FP32 engine instantiation, all-domain boundaries and public admission remain open. *)
From Stdlib Require Import Reals.Reals Reals.SeqSeries Arith.Factorial Lia Lra Psatz.
Open Scope R_scope.
Definition exp_term (x:R) (n:nat) := / INR (fact n) * x^n.
Definition exp_polynomial (x:R) (degree:nat) := sum_f_R0 (exp_term x) degree.
Definition exp_tail_term (x:R) (degree n:nat) :=
  if Nat.leb n degree then 0 else exp_term x n.
Lemma exp_series_cv : forall x,Un_cv (fun n=>exp_polynomial x n) (exp x).
Proof. intros x;unfold exp,exp_polynomial,exp_term;destruct (exist_exp x) as [v Hv];exact Hv. Qed.
Lemma exp_tail_zero : forall x degree n,(n<=degree)%nat -> sum_f_R0 (exp_tail_term x degree) n=0.
Proof.
 intros x degree n;induction n;intros Le.
 - reflexivity.
 - rewrite tech5,IHn by lia;unfold exp_tail_term.
   assert (E:Nat.leb (S n) degree=true) by (apply Nat.leb_le;lia).
   rewrite E;ring.
Qed.
Lemma exp_tail_partial : forall x degree n,(degree<=n)%nat ->
 sum_f_R0 (exp_tail_term x degree) n=exp_polynomial x n-exp_polynomial x degree.
Proof.
 intros x degree n Le;induction Le.
 - rewrite exp_tail_zero by lia;ring.
 - unfold exp_polynomial in *;rewrite !tech5,IHLe.
   unfold exp_tail_term.
   assert (E:Nat.leb (S m) degree=false) by (apply Nat.leb_gt;lia).
   rewrite E;ring.
Qed.
Lemma exp_tail_cv : forall x degree,
 Un_cv (fun n=>sum_f_R0 (exp_tail_term x degree) n) (exp x-exp_polynomial x degree).
Proof.
 intros x degree eps Positive.
 destruct (exp_series_cv x eps Positive) as [N Limit].
 exists (Nat.max N degree);intros n Large.
 rewrite exp_tail_partial by lia.
 unfold Rdist in *.
 replace (exp_polynomial x n-exp_polynomial x degree-(exp x-exp_polynomial x degree))
  with (exp_polynomial x n-exp x) by ring.
 apply Limit;lia.
Qed.
Lemma exp_term_nonnegative : forall x n,0<=x -> 0<=exp_term x n.
Proof.
 intros x n Positive;unfold exp_term;apply Rmult_le_pos.
 - left;apply Rinv_0_lt_compat;apply INR_fact_lt_0.
 - apply pow_le;exact Positive.
Qed.
Lemma exp_tail_major : forall x degree n,0<=x ->
 Rabs (exp_tail_term x degree n)<= /INR (fact (S degree))*x^n.
Proof.
 intros x degree n Positive;unfold exp_tail_term;destruct (Nat.leb n degree) eqn:Le.
 - rewrite Rabs_R0;apply Rmult_le_pos;[left;apply Rinv_0_lt_compat;apply INR_fact_lt_0|apply pow_le;assumption].
 - rewrite Rabs_pos_eq by (apply exp_term_nonnegative;assumption).
   unfold exp_term;apply Rmult_le_compat_r;[apply pow_le;assumption|].
   apply Rinv_le_contravar;[apply INR_fact_lt_0|].
   apply le_INR;apply fact_le;apply Nat.leb_gt in Le;lia.
Qed.
Lemma scaled_geometric_sum : forall x c n,
 sum_f_R0 (fun k=>c*x^k) n=c*sum_f_R0 (fun k=>1*x^k) n.
Proof. intros x c n;induction n;[cbn;ring|rewrite !tech5,IHn;ring]. Qed.
Lemma constant_cv : forall c,Un_cv (fun _=>c) c.
Proof.
 intros c eps Positive;exists 0%nat;intros n Large;unfold Rdist.
 replace (c-c) with 0 by ring;rewrite Rabs_R0;assumption.
Qed.
Lemma scaled_geometric_cv : forall x c,0<=x<1 ->
 Un_cv (fun n=>sum_f_R0 (fun k=>c*x^k) n) (c*/(1-x)).
Proof.
 intros x c Range;assert (A:Rabs x<1) by (rewrite Rabs_pos_eq by lra;lra).
 pose proof (CV_mult (fun _=>c) (fun n=>sum_f_R0 (fun k=>1*x^k) n)
  c (/(1-x)) (constant_cv c) (GP_infinite x A)) as Limit.
 intros eps Positive;destruct (Limit eps Positive) as [N Bound].
 exists N;intros n Large;rewrite scaled_geometric_sum;apply Bound;assumption.
Qed.
Theorem exp_positive_taylor_remainder : forall x degree,0<=x<1 ->
 Rabs (exp x-exp_polynomial x degree)<=
   /INR (fact (S degree))*x^(S degree)/(1-x).
Proof.
 intros x degree Range.
 pose proof (sum_maj1 (fun n _=>exp_tail_term x degree n)
  (fun n=> /INR (fact (S degree))*x^n) 0
  (exp x-exp_polynomial x degree)
  (/INR (fact (S degree))*/(1-x)) degree
  (exp_tail_cv x degree)
  (scaled_geometric_cv x (/INR (fact (S degree))) Range)
  (fun n=>exp_tail_major x degree n (proj1 Range))) as Bound.
 unfold SP in Bound;rewrite exp_tail_zero in Bound by lia.
 rewrite Rminus_0_r in Bound.
 rewrite scaled_geometric_sum in Bound.
 assert (Sum:sum_f_R0 (fun k:nat=>1*x^k) degree=sum_f_R0 (fun k:nat=>x^k) degree).
 { apply sum_eq;intros;ring. }
 rewrite Sum,tech3 in Bound by lra.
 replace (/INR (fact (S degree))*/(1-x)-
  /INR (fact (S degree))*((1-x^S degree)/(1-x)))
  with (/INR (fact (S degree))*x^S degree/(1-x)) in Bound by (field;repeat split;try apply INR_fact_neq_0;lra).
 exact Bound.
Qed.
Lemma degree_ten_factorial : INR (fact 11)=39916800.
Proof. repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];ring. Qed.
Theorem exp_degree_ten_reduced_remainder : forall x,0<=x<=13/16 ->
 Rabs (exp x-exp_polynomial x 10)<=1/50000000.
Proof.
 intros x Range.
 eapply Rle_trans;[apply exp_positive_taylor_remainder;lra|].
 change (/INR (fact 11)*x^11/(1-x)<=1/50000000).
 rewrite degree_ten_factorial.
 pose proof (pow_incr x (13/16) 11 ltac:(lra)) as Power.
 apply (Rmult_le_reg_r (1-x));[lra|].
 unfold Rdiv at 1;rewrite Rmult_assoc,Rinv_l by lra;rewrite Rmult_1_r.
 assert (Nonnegative:0<= /(39916800:R)) by (left;apply Rinv_0_lt_compat;lra).
 assert (Bound: /(39916800:R)*x^11 <= /39916800*(13/16)^11)
  by (apply Rmult_le_compat_l;assumption).
 assert (Constant: /39916800*(13/16)^11 <= (1/50000000)*(1-13/16)).
 { cbn [pow];lra. }
 nra.
Qed.
From Stdlib Require Import Lists.List.
Import ListNotations.
Fixpoint positive_horner x coefficients : R := match coefficients with
 | []=>0 | coefficient::tail=>coefficient+x*positive_horner x tail end.
Fixpoint rounded_horner (round:R->R) x coefficients : R := match coefficients with
 | []=>0 | [coefficient]=>coefficient
 | coefficient::tail=>round (coefficient+x*rounded_horner round x tail) end.
Definition positive_coefficient_coupling unit exact rounded :=
  0<=exact /\ (1-unit)*exact<=rounded<=(1+unit)*exact.
Lemma unit_power_bounds : forall a n,0<=a<=1 -> 0<=a^n<=1.
Proof. intros a n Range;induction n;cbn;split;try nra. Qed.
Lemma positive_horner_nonnegative : forall x unit exact rounded,
 0<=x -> Forall2 (positive_coefficient_coupling unit) exact rounded ->
 0<=positive_horner x exact.
Proof.
 intros x unit exact rounded Nonnegative Coupled;induction Coupled;cbn;[lra|].
 unfold positive_coefficient_coupling in H;destruct H as [Positive Bound].
 apply Rplus_le_le_0_compat;[assumption|apply Rmult_le_pos;assumption].
Qed.
Theorem positive_rounded_horner_envelope : forall round unit x exact rounded,
 0<=unit<1 -> 0<=x ->
 (forall value,0<=value -> (1-unit)*value<=round value<=(1+unit)*value) ->
 Forall2 (positive_coefficient_coupling unit) exact rounded ->
 (1-unit)^(length exact)*positive_horner x exact<=rounded_horner round x rounded<=
 (1+unit)^(length exact)*positive_horner x exact.
Proof.
 intros round unit x exact rounded Unit X Rounding Coupled;induction Coupled.
 - cbn;lra.
 - destruct H as [Coefficient CoefficientBound].
   destruct Coupled as [|a b exact rounded Relation Rest].
   + cbn in *;nra.
   + assert (TailCoupled:Forall2 (positive_coefficient_coupling unit) (a::exact) (b::rounded)) by (constructor;assumption).
     pose proof (positive_horner_nonnegative _ _ _ _ X TailCoupled) as ExactPositive.
     assert (LowerPower:(1-unit)^length (a::exact)<=1-unit).
     { cbn [length pow];pose proof (unit_power_bounds (1-unit) (length exact) ltac:(lra));nra. }
     assert (UpperPower:1+unit<=(1+unit)^length (a::exact)).
     { cbn [length pow];pose proof (pow_R1_Rle (1+unit) (length exact) ltac:(lra));nra. }
     assert (PowerPositive:0<=(1-unit)^length (a::exact)) by (apply pow_le;lra).
     assert (RoundedPositive:0<=rounded_horner round x (b::rounded)) by nra.
     assert (PrePositive:0<=y+x*rounded_horner round x (b::rounded)) by nra.
     specialize (Rounding _ PrePositive).
     change ((1-unit)*(1-unit)^length (a::exact)*(x0+x*positive_horner x (a::exact))<=
       round (y+x*rounded_horner round x (b::rounded))<=
       (1+unit)*(1+unit)^length (a::exact)*(x0+x*positive_horner x (a::exact))).
     destruct IHCoupled as [TailLower TailUpper].
     assert (CoefficientLower:(1-unit)^length (a::exact)*x0<=y) by nra.
     assert (CoefficientUpper:y<=(1+unit)^length (a::exact)*x0) by nra.
     assert (TermLower:x*((1-unit)^length (a::exact)*positive_horner x (a::exact))<=
       x*rounded_horner round x (b::rounded)) by (apply Rmult_le_compat_l;assumption).
     assert (TermUpper:x*rounded_horner round x (b::rounded)<=
       x*((1+unit)^length (a::exact)*positive_horner x (a::exact)))
       by (apply Rmult_le_compat_l;assumption).
     assert (PreLower:(1-unit)^length (a::exact)*(x0+x*positive_horner x (a::exact))<=
       y+x*rounded_horner round x (b::rounded)) by nra.
     assert (PreUpper:y+x*rounded_horner round x (b::rounded)<=
       (1+unit)^length (a::exact)*(x0+x*positive_horner x (a::exact))) by nra.
     split.
     * replace ((1-unit)*(1-unit)^length (a::exact)*(x0+x*positive_horner x (a::exact)))
        with ((1-unit)*((1-unit)^length (a::exact)*(x0+x*positive_horner x (a::exact)))) by ring.
       eapply Rle_trans;[apply Rmult_le_compat_l;[lra|exact PreLower]|exact (proj1 Rounding)].
     * replace ((1+unit)*(1+unit)^length (a::exact)*(x0+x*positive_horner x (a::exact)))
        with ((1+unit)*((1+unit)^length (a::exact)*(x0+x*positive_horner x (a::exact)))) by ring.
       eapply Rle_trans;[exact (proj2 Rounding)|apply Rmult_le_compat_l;[lra|exact PreUpper]].
Qed.
Fixpoint rounded_squares (round:R->R) count value := match count with
 | O=>value | S count=>let previous:=rounded_squares round count value in round (previous*previous) end.
Fixpoint squaring_envelope factor count value := match count with
 | O=>value | S count=>let previous:=squaring_envelope factor count value in factor*(previous*previous) end.
Theorem rounded_squares_envelope : forall round unit count value lower upper,
 0<=unit<1 -> 0<=lower -> lower<=value<=upper ->
 (forall x,0<=x -> (1-unit)*x<=round x<=(1+unit)*x) ->
 0<=squaring_envelope (1-unit) count lower /\
 squaring_envelope (1-unit) count lower<=rounded_squares round count value<=
 squaring_envelope (1+unit) count upper.
Proof.
 intros round unit count;induction count;intros value lower upper Unit Positive Initial Rounding.
 - cbn;auto.
 - destruct (IHcount _ _ _ Unit Positive Initial Rounding) as [LowerPositive [Lower Upper]].
   assert (PreviousPositive:0<=rounded_squares round count value) by lra.
   assert (UpperPositive:0<=squaring_envelope (1+unit) count upper) by lra.
   assert (SquarePositive:0<=rounded_squares round count value*rounded_squares round count value)
    by (apply Rmult_le_pos;assumption).
   specialize (Rounding _ SquarePositive).
   assert (SquareLower:squaring_envelope (1-unit) count lower*squaring_envelope (1-unit) count lower<=
    rounded_squares round count value*rounded_squares round count value) by nra.
   assert (SquareUpper:rounded_squares round count value*rounded_squares round count value<=
    squaring_envelope (1+unit) count upper*squaring_envelope (1+unit) count upper) by nra.
   cbn [squaring_envelope rounded_squares];split;[apply Rmult_le_pos;[lra|nra]|split].
   + eapply Rle_trans;[apply Rmult_le_compat_l;[lra|exact SquareLower]|exact (proj1 Rounding)].
   + eapply Rle_trans;[exact (proj2 Rounding)|apply Rmult_le_compat_l;[lra|exact SquareUpper]].
Qed.
Theorem squaring_envelope_closed : forall count factor value,
 squaring_envelope factor count value=factor^((2^count-1)%nat)*value^((2^count)%nat).
Proof.
 intros count;induction count;intros factor value.
 - cbn;ring.
 - cbn [squaring_envelope];rewrite IHcount.
   assert (Nonzero:(2^count<>0)%nat) by (apply Nat.pow_nonzero;lia).
   replace (2^S count)%nat with (2^count*2)%nat by (cbn;nia).
   replace (2^count*2-1)%nat with (1+(2^count-1)*2)%nat by nia.
   rewrite pow_add,!pow_mult;cbn [pow];ring.
Qed.
Lemma exp_natural_multiple : forall value count,
 exp (INR count*value)=(exp value)^count.
Proof.
 intros value count;induction count.
 - cbn;rewrite Rmult_0_l,exp_0;reflexivity.
 - rewrite S_INR;replace ((INR count+1)*value) with (value+INR count*value) by ring.
   rewrite exp_plus,IHcount;reflexivity.
Qed.
From Flocq.Core Require Import Core.
From Flocq.Prop Require Import Relative.
From Kcert.Spec.numerics Require Import FloatingRounding FloatingUnits FloatingArithmetic FlocqBridge.
Open Scope R_scope.
Theorem reference_nearest_normal_error : forall format value,
 bpow radix2 (floating_unit_exponent format+reference_precision format-1)%Z<=Rabs value ->
 Rabs (reference_round format NearestEven value-value)<=
 bpow radix2 (-reference_precision format)%Z*Rabs value.
Proof.
 intros format value Normal.
 pose proof (relative_error_N_FLT radix2 (floating_unit_exponent format) (reference_precision format)
  (reference_precision_positive format) (fun x=>negb (Z.even x)) value Normal) as Error.
 rewrite nearest_precision_factor in Error;exact Error.
Qed.

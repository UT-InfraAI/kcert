(** * Declared exponentials as word contracts (#1061).
    [softmax_exp_contract E eps] states what the row-softmax bounds use of a declared FP32 exponential [E] on
    words: for every finite nonpositive word [c], [E c] is a finite nonnegative word with
    [(1-eps) exp c - 2^-125 <= E c <= (1+eps) exp c + 2^-125], and [E (-inf) = +0].

    Instances: the declared [fp32-exp-approx/v1] graph ([policy_exp], [eps = 2^-20], from
    [policy_exp_nonpositive]) and the declared [fp32-exp-software/v2] scalar ([software_exp],
    [eps = 10^-4], from the proved [fp32_exp_guarded_finite_accuracy] of its contract
    [|E c - exp c| <= 10^-4 exp c + 2^-150]).

    [contract_subtract_exp] is the shifted exponential [E (fl (x - y))] of finite words [x <= y]: the
    subtraction scales the exact difference by a factor in [[1-u, 1+u]], or overflows to [-inf], where
    [E] gives [+0]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingSoftware FloatingExpGuarded.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound FloatingExpCoupling FloatingExpSmall FloatingExpFinal FloatingExpHorner FloatingExpBudget
 PolicySums PolicyOperations.
Open Scope R_scope.

Record softmax_exp_contract (E:Z->Z) (eps:R) : Prop := {
  contract_eps : 0<=eps<=1/1000;
  contract_nonpositive : forall c,policy_finite c -> fp32_word_real c<=0 ->
    policy_finite (E c) /\ 0<=fp32_word_real (E c) /\
    (1-eps)*exp (fp32_word_real c)-policy_exp_floor<=fp32_word_real (E c)<=
     (1+eps)*exp (fp32_word_real c)+policy_exp_floor;
  contract_negative_infinity : E policy_negative_infinity=0%Z }.

(** ** [fp32-exp-approx/v1] *)
Theorem approx_exp_contract : softmax_exp_contract policy_exp policy_exp_relative.
Proof.
 pose proof policy_constants_positive as [_ [_ [Floor Relative]]].
 split.
 - unfold policy_exp_relative;lra.
 - intros c C Negative;destruct (policy_exp_nonpositive c C Negative) as [F [P [Lo Hi]]].
   split;[exact F|split;[exact P|split;lra]].
 - exact policy_exp_negative_infinity.
Qed.

(** ** [fp32-exp-software/v2] *)
Definition software_exp (x:Z) : Z := match fp32_exp_guarded x with Some r=>r | None=>0%Z end.
Definition software_exp_relative : R := /10000.

Lemma software_exp_negative_infinity : software_exp policy_negative_infinity=0%Z.
Proof. vm_compute;reflexivity. Qed.

(** A finite FP32 value above [-2^-150] is nonnegative: the negative values nearest zero are [-2^-149]. *)
Lemma softmax_word_above_tiny : forall w,-bpow radix2 (-150)<fp32_word_real w -> 0<=fp32_word_real w.
Proof.
 intros w Above.
 destruct (Rle_lt_dec 0 (fp32_word_real w)) as [P|N];[exact P|exfalso].
 pose proof (policy_word_format w) as Format.
 set (v:=fp32_word_real w) in *.
 assert (NZ:v<>0) by lra.
 pose proof (cexp_ge_bpow radix2 (FLT_exp (-149) 24) v) as _.
 rewrite Format in N,Above.
 set (m:=Ztrunc (scaled_mantissa radix2 (FLT_exp (-149) 24) v)) in *.
 set (e:=cexp radix2 (FLT_exp (-149) 24) v) in *.
 assert (E:(-149<=e)%Z) by (unfold e,cexp,FLT_exp;lia).
 unfold F2R in N,Above;cbn [Fnum Fexp] in N,Above.
 pose proof (bpow_gt_0 radix2 e) as EPos.
 assert (M:(m<=-1)%Z).
 { destruct (Z_le_gt_dec m (-1)) as [L|G];[exact L|].
   assert (0<=IZR m) by (apply IZR_le;lia);nra. }
 assert (IZR m<= -1) by (apply IZR_le in M;exact M).
 assert (bpow radix2 (-150)<bpow radix2 e) by (apply bpow_lt;lia).
 nra.
Qed.

Theorem software_exp_contract : softmax_exp_contract software_exp software_exp_relative.
Proof.
 pose proof policy_constants_positive as [_ [_ [Floor _]]].
 split.
 - unfold software_exp_relative;lra.
 - intros c [Valid Finite] Negative.
   destruct (floating_software_defined SoftwareFP32ExpV2 c Valid) as [r [Computed RValid]].
   cbn [floating_software_compute] in Computed.
   assert (Same:software_exp c=r) by (unfold software_exp;rewrite Computed;reflexivity).
   rewrite Same.
   destruct (fp32_exp_guarded_finite_accuracy c r Valid Finite Computed) as [[RFinite Bound]|[_ Over]].
   + unfold fp32_exp_relative_budget,fp32_exp_subnormal_error in Bound;apply Rabs_le_inv in Bound.
     pose proof (exp_pos (fp32_word_real c)) as EPos.
     assert (Tiny:bpow radix2 (-150)<=policy_exp_floor/1024).
     { rewrite fp32_tiny_value,policy_exp_floor_value;lra. }
     assert (Small:bpow radix2 (-150)<policy_exp_floor) by lra.
     assert (P:0<=fp32_word_real r).
     { apply softmax_word_above_tiny.
       assert (0<=1/10000*exp (fp32_word_real c)) by lra.
       assert (0<(1-1/10000)*exp (fp32_word_real c)) by nra.
       pose proof (bpow_gt_0 radix2 (-150));lra. }
     split;[split;assumption|split;[exact P|unfold software_exp_relative;split;lra]].
   + exfalso.
     assert (One:exp (fp32_word_real c)<=1) by (rewrite <-exp_0;apply policy_exp_monotone;exact Negative).
     assert (F:1/2<=fp32_exp_factor_lower).
     { unfold fp32_exp_factor_lower,fp32_exp_unit,fp32_exp_taylor_budget.
       pose proof (policy_pow_lower (1/16777216) 1537 ltac:(lra)) as P.
       pose proof (policy_pow_lower (1/50000000) 128 ltac:(lra)) as Q.
       pose proof (policy_pow_lower_range (1/16777216) 1537 ltac:(lra)) as PR.
       pose proof (policy_pow_lower_range (1/50000000) 128 ltac:(lra)) as QR.
       rewrite INR_IZR_INZ in P,Q;cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in P,Q.
       set (p:=(1-1/16777216)^1537) in *;set (q:=(1-1/50000000)^128) in *.
       assert (0.99<=p) by lra;assert (0.99<=q) by lra.
       assert (0.99*0.99<=p*q) by (apply Rmult_le_compat;lra).
       lra. }
     assert (340282366920938463463374607431768211456*(1/2)<=
      340282366920938463463374607431768211456*fp32_exp_factor_lower) by (apply Rmult_le_compat_l;lra).
     lra.
 - exact software_exp_negative_infinity.
Qed.

(** ** The shifted exponential under a contract *)
Lemma contract_far_floor : forall d eps,0<=eps<=1 -> d<= -policy_overflow ->
 (1-eps)*exp ((1+fp32_u)*d)<=policy_exp_floor.
Proof.
 intros d eps Eps Far.
 assert (Small:exp ((1+fp32_u)*d)<=exp (-87)).
 { apply policy_exp_monotone;unfold policy_overflow in Far;rewrite fp32_u_value;nra. }
 pose proof expa_exp_87;pose proof (exp_pos ((1+fp32_u)*d));unfold policy_exp_floor;nra.
Qed.

Theorem contract_subtract_exp : forall E eps x y,softmax_exp_contract E eps ->
 policy_finite x -> policy_finite y -> fp32_word_real x<=fp32_word_real y ->
 policy_finite (E (policy_subtract x y)) /\ 0<=fp32_word_real (E (policy_subtract x y)) /\
 (1-eps)*exp ((1+fp32_u)*(fp32_word_real x-fp32_word_real y))-policy_exp_floor<=
  fp32_word_real (E (policy_subtract x y))<=
  (1+eps)*exp ((1-fp32_u)*(fp32_word_real x-fp32_word_real y))+policy_exp_floor.
Proof.
 intros E eps x y Contract X Y Order.
 pose proof policy_constants_positive as [U [_ [Floor _]]].
 pose proof (contract_eps _ _ Contract) as Eps.
 destruct (policy_subtract_nonpositive x y X Y Order) as [[C [Range Negative]]|[Infinite Far]].
 - destruct (contract_nonpositive _ _ Contract _ C Negative) as [F [P [Lo Hi]]].
   pose proof (policy_exp_monotone _ _ (proj1 Range));pose proof (policy_exp_monotone _ _ (proj2 Range)).
   split;[exact F|split;[exact P|split;nra]].
 - rewrite Infinite,(contract_negative_infinity _ _ Contract).
   destruct policy_zero_finite as [Zero ZeroValue];rewrite ZeroValue.
   split;[exact Zero|split;[lra|]].
   pose proof (contract_far_floor _ eps ltac:(lra) Far).
   pose proof (exp_pos ((1-fp32_u)*(fp32_word_real x-fp32_word_real y)));split;nra.
Qed.

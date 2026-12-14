(** * A signed FP32 accumulator for tiled forward attention (#1161).

    Each tile rescales the previous accumulator with a strict multiply,
    then incorporates one value at a time by a strict FMA.  The magnitude
    in [attention_close] is the sum of absolute weighted contributions.
    This permits cancellation, including a zero exact answer. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 FloatingExpApproximation PolicyOperations PolicySums PolicyBracket PolicyChains PolicySoftmaxWords.
From Kcert.Numerics.online Require Import RescaledSum.
Open Scope R_scope.

Definition attention_weight_error : R := 3/1000000.

(** For the bounded-logit configuration, absorb the exp underflow floor
    into a relative weight error. exp(-33) >= (1/2)^66 by Bernoulli. *)
Lemma attention_weight_floor : forall d, -33 <= d ->
 policy_exp_floor <= /100000000 * exp d.
Proof.
 intros d D.
 pose proof (exp_ineq1_le (-/2)) as H.
 assert (L: (/2)^66 <= (exp (-/2))^66) by (apply pow_incr;lra).
 rewrite <-exp_natural_multiple in L.
 replace (INR 66 * - /2) with (-33) in L by (simpl;field).
 pose proof (policy_exp_monotone _ _ D).
 rewrite policy_exp_floor_value. lra.
Qed.

Lemma attention_shifted_weight : forall x m,
 policy_finite x -> policy_finite m -> 0 <= fp32_word_real m - fp32_word_real x <= 33 ->
 let w := policy_shifted_exp x m in let t := exp (fp32_word_real x - fp32_word_real m) in
 policy_finite w /\ 0 <= fp32_word_real w /\
 Rabs (fp32_word_real w - t) <= attention_weight_error * t.
Proof.
 intros x m X M D;cbn zeta.
 destruct (policy_shifted_exp_bound x m 33 X M ltac:(lra) ltac:(lra)
   ltac:(rewrite fp32_u_value;lra)) as [F [P [Lo Hi]]].
 pose proof (attention_weight_floor (fp32_word_real x-fp32_word_real m) ltac:(lra)).
 pose proof (exp_pos (fp32_word_real x-fp32_word_real m)).
 unfold policy_term_low,policy_term_high,policy_exp_relative in Lo,Hi.
 rewrite fp32_u_value in Lo,Hi. unfold attention_weight_error.
 split;[exact F|split;[exact P|apply Rabs_le;split;lra]].
Qed.

Definition attention_close (w:Z) (x mass k b:R) :=
 policy_finite w /\ Rabs x <= mass /\
 Rabs (fp32_word_real w - x) <= (k-1)*mass+b.

Lemma attention_close_zero : attention_close 0%Z 0 0 1 0.
Proof.
 destruct policy_zero_finite as [F V];split;[exact F|].
 rewrite V,Rminus_diag,Rabs_R0;split;lra.
Qed.

Lemma attention_abs_from_error : forall a x, Rabs a <= Rabs x + Rabs (a-x).
Proof. intros;replace a with (x+(a-x)) at 1 by ring;apply Rabs_triang. Qed.

Lemma attention_close_size : forall w x mass k b,attention_close w x mass k b ->
 Rabs (fp32_word_real w) <= k*mass+b.
Proof.
 intros w x mass k b [_ [X E]];pose proof (attention_abs_from_error (fp32_word_real w) x);lra.
Qed.

Definition attention_rescale_growth := (1+fp32_u)*(1+attention_weight_error).
Definition attention_add_growth := 1+fp32_u.

(** The maximum change multiplies both the signed sum and its absolute
    mass by the same exact factor. *)
Theorem attention_rescale : forall acc x mass k b factor f,
 attention_close acc x mass k b -> 1<=k -> 0<=b ->
 policy_finite factor -> 0<=fp32_word_real factor -> 0<=f<=1 ->
 Rabs (fp32_word_real factor-f)<=attention_weight_error*f ->
 (k*mass+b)*(1+attention_weight_error)<=policy_overflow ->
 attention_close (policy_multiply acc factor) (x*f) (mass*f)
   (attention_rescale_growth*k) (attention_rescale_growth*b+policy_tiny).
Proof.
 intros acc x mass k b factor f Close K B F P Fr Weight Room.
 pose proof (attention_close_size _ _ _ _ _ Close) as Size.
 destruct Close as [A [X Err]].
 set (a:=fp32_word_real acc) in *. set (g:=fp32_word_real factor) in *.
 pose proof (Rabs_pos x);pose proof (Rabs_pos a).
 assert (W:0<=attention_weight_error) by (unfold attention_weight_error;lra).
 apply Rabs_le_inv in Weight as [WL WU].
 assert (Mag:Rabs (a*g)<=(k*mass+b)*((1+attention_weight_error)*f)).
 { rewrite Rabs_mult,(Rabs_pos_eq g) by lra. apply Rmult_le_compat;try lra;nra. }
 assert (Overflow:Rabs (a*g)<=policy_overflow).
 { eapply Rle_trans;[exact Mag|]. eapply Rle_trans;[|exact Room].
   apply Rmult_le_compat_l;[lra|nra]. }
 destruct (policy_multiply_error _ _ A F Overflow) as [Finite [_ Round]].
 fold a g in Round.
 assert (Diff:Rabs (a*g-x*f) <= ((k-1)*mass+b)*((1+attention_weight_error)*f)
                                   + mass*(attention_weight_error*f)).
 { replace (a*g-x*f) with ((a-x)*g+x*(g-f)) by ring.
   eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult,(Rabs_pos_eq g) by lra.
   apply Rplus_le_compat.
   - apply Rmult_le_compat;try apply Rabs_pos;lra.
   - apply Rmult_le_compat;try apply Rabs_pos;[exact X|apply Rabs_le;split;lra]. }
 split;[exact Finite|split].
 - rewrite Rabs_mult,(Rabs_pos_eq f) by lra;apply Rmult_le_compat_r;lra.
 - set (r:=fp32_word_real (policy_multiply acc factor)) in *.
   replace (r-x*f) with ((r-a*g)+(a*g-x*f)) by ring.
   eapply Rle_trans;[apply Rabs_triang|].
   pose proof policy_u_range as U.
   assert (UR:fp32_u*Rabs (a*g)<=fp32_u*((k*mass+b)*((1+attention_weight_error)*f)))
     by (apply Rmult_le_compat_l;lra).
   assert (Bf:attention_rescale_growth*b*f<=attention_rescale_growth*b).
   { unfold attention_rescale_growth.
     apply Rmult_le_reg_r with 1;[lra|].
     assert (0<=(1+fp32_u)*(1+attention_weight_error)*b) by
       (repeat apply Rmult_le_pos;lra).
     nra. }
   unfold attention_rescale_growth in *;lra.
Qed.

Theorem attention_accumulate : forall acc x mass k b weight t value,
 attention_close acc x mass k b -> 1+attention_weight_error<=k ->
 policy_finite weight -> policy_finite value -> 0<=fp32_word_real weight -> 0<=t ->
 Rabs (fp32_word_real weight-t)<=attention_weight_error*t ->
 k*(mass+t*Rabs (fp32_word_real value))+b<=policy_overflow ->
 attention_close (policy_fma weight value acc)
   (x+t*fp32_word_real value) (mass+t*Rabs (fp32_word_real value))
   (attention_add_growth*k) (attention_add_growth*b+policy_tiny).
Proof.
 intros acc x mass k b weight t value Close K F V P T Weight Room.
 pose proof (attention_close_size _ _ _ _ _ Close) as Size.
 destruct Close as [A [X Err]].
 set (a:=fp32_word_real acc) in *. set (g:=fp32_word_real weight) in *.
 set (v:=fp32_word_real value) in *.
 assert (W:0<=attention_weight_error) by (unfold attention_weight_error;lra).
 pose proof (Rabs_pos v);pose proof (Rabs_pos x).
 assert (G:g<=(1+attention_weight_error)*t) by (apply Rabs_le_inv in Weight;lra).
 assert (Term:g*Rabs v<=(1+attention_weight_error)*t*Rabs v) by (apply Rmult_le_compat_r;lra).
 assert (Grow:(1+attention_weight_error)*t*Rabs v<=k*t*Rabs v).
 { apply Rmult_le_compat_r;[lra|apply Rmult_le_compat_r;lra]. }
 assert (Mag:Rabs (g*v+a)<=k*(mass+t*Rabs v)+b).
 { eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_pos_eq g) by lra. lra. }
 destruct (policy_fma_error _ _ _ F V A (Rle_trans _ _ _ Mag Room)) as [Finite [_ Round]].
 fold a g v in Round.
 split;[exact Finite|split].
 - eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_pos_eq t) by lra;lra.
 - set (r:=fp32_word_real (policy_fma weight value acc)) in *.
   replace (r-(x+t*v)) with ((r-(g*v+a))+((g-t)*v+(a-x))) by ring.
   eapply Rle_trans;[apply Rabs_triang|].
   pose proof (Rabs_triang ((g-t)*v) (a-x)) as Diff.
   rewrite Rabs_mult in Diff.
   assert (WE:Rabs (g-t)*Rabs v<=(attention_weight_error*t)*Rabs v) by (apply Rmult_le_compat_r;lra).
   pose proof policy_u_range as U.
   assert (UR:fp32_u*Rabs (g*v+a)<=fp32_u*(k*(mass+t*Rabs v)+b))
     by (apply Rmult_le_compat_l;lra).
   unfold attention_add_growth;lra.
Qed.

(** * The rescaled online sum (#1061): error accumulation of [s' = s * f + t_0 + ... + t_(L-1)].
    An online softmax (and a fused attention denominator) keeps a running maximum [m] and a sum [s] of
    exponentials relative to it. When the maximum grows to [m'], the sum is rescaled by
    [f = exp (m - m')] and the new terms [t_l = exp (v_l - m')] are added in order.

    A state is a nonnegative word [s] in the bracket [policy_word s (lo D) (hi U) a] of PolicyBracket.v,
    where [D] and [U] are the exact masses [sum exp ((1 +/- u) (v_j - mu))] of the values seen so far
    relative to the current maximum [mu]; [lo], [hi] are the accumulated relative factors and [a] the
    absolute (underflow) term. The subtraction roundings of the arguments are carried inside the masses
    as the exponents [(1 +/- u)], so they never enter [lo] and [hi] (they are averaged at the end, see
    PolicyTelescoping.v).

    [rescaled_step] is one step: the product with a factor word in the bracket of [exp (mu - nu)] and
    the fold of [L] term words in the brackets of [exp (v_l - nu)], under one declared exponential of
    relative error [eps] and floor [2^-125] ([softmax_exp_contract]). The masses move to the new maximum
    by [rescaled_mass_shift] ([exp (c (v - mu)) exp (c (mu - nu)) = exp (c (v - nu))]), so after the
    step the state is again a bracket relative to [nu]: the relative factors gain [(1 -/+ u)^(L+1)
    (1 -/+ eps)] and the absolute term the product and term floors. A step without terms ([L = 0])
    is the final rescale of a partial sum to the row maximum. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicySums PolicyOperations PolicySelection
 PolicyBracket PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract.
Open Scope R_scope.

Definition rescaled_lower (v mu:R) := exp ((1+fp32_u)*(v-mu)).
Definition rescaled_upper (v mu:R) := exp ((1-fp32_u)*(v-mu)).
(** The bracket of a declared exponential of a nonpositive exact difference [d]. *)
Definition rescaled_exp_word w d eps :=
 policy_word w ((1-eps)*exp ((1+fp32_u)*d)) ((1+eps)*exp ((1-fp32_u)*d)) policy_exp_floor.
(** The absolute term after the product of a state [(hiU, a)] with a factor of [exp (mu - nu)]. *)
Definition rescaled_product_absolute a hiU eps mu nu :=
 (1+fp32_u)*(a*((1+eps)*exp ((1-fp32_u)*(mu-nu)))+policy_exp_floor*hiU+a*policy_exp_floor)+policy_tiny.

Lemma rescaled_constants : 0<fp32_u<1/1000 /\ 0<policy_tiny<1/1000 /\ 0<policy_exp_floor<1/1000.
Proof. rewrite fp32_u_value,policy_tiny_value,policy_exp_floor_value;lra. Qed.

Lemma rescaled_mass_shift : forall c n (v:nat->R) mu nu,
 policy_sum n (fun j=>exp (c*(v j-mu)))*exp (c*(mu-nu))=policy_sum n (fun j=>exp (c*(v j-nu))).
Proof.
 intros c n v mu nu;rewrite Rmult_comm,<-policy_sum_scale;apply policy_sum_ext;intros j _.
 rewrite Rmult_comm,policy_weight_telescope;reflexivity.
Qed.

Lemma rescaled_weight_order : forall d,d<=0 -> 0<exp ((1+fp32_u)*d)<=exp ((1-fp32_u)*d) /\ exp ((1-fp32_u)*d)<=1.
Proof.
 intros d D;pose proof rescaled_constants as [[U0 U1] _].
 split;[split;[apply exp_pos|apply policy_exp_monotone;nra]|].
 apply Rle_trans with (exp 0);[apply policy_exp_monotone;nra|rewrite exp_0;lra].
Qed.

(** The declared exponential of [fl (x - y)] for finite words [x <= y]. *)
Theorem rescaled_exp_contract : forall E eps x y,softmax_exp_contract E eps ->
 policy_finite x -> policy_finite y -> fp32_word_real x<=fp32_word_real y ->
 rescaled_exp_word (E (policy_subtract x y)) (fp32_word_real x-fp32_word_real y) eps.
Proof.
 intros E eps x y Contract X Y Order.
 pose proof (contract_eps _ _ Contract) as Eps;pose proof rescaled_constants as [_ [_ [F0 _]]].
 destruct (contract_subtract_exp E eps x y Contract X Y Order) as [F [P [Lo Hi]]].
 destruct (rescaled_weight_order (fp32_word_real x-fp32_word_real y) ltac:(lra)) as [[W0 W1] _].
 split;[exact F|repeat split;nra].
Qed.
(** A factor selected as exactly [1] when the maximum does not grow. *)
Theorem rescaled_one_word : forall eps,0<=eps<=1/1000 -> rescaled_exp_word policy_one 0 eps.
Proof.
 intros eps Eps;pose proof rescaled_constants as [_ [_ [F0 _]]].
 destruct policy_one_finite as [One Value].
 unfold rescaled_exp_word;rewrite !Rmult_0_r,exp_0.
 split;[exact One|rewrite Value;repeat split;lra].
Qed.

(** ** One step *)
Theorem rescaled_step : forall s f L (t:nat->Z) (v:nat->R) mu nu eps lo hi a D U,
 0<=eps<=1/1000 -> mu<=nu -> 0<=lo -> 0<=D ->
 policy_word s (lo*D) (hi*U) a ->
 rescaled_exp_word f (mu-nu) eps ->
 (forall l,(l<L)%nat->v l<=nu /\ rescaled_exp_word (t l) (v l-nu) eps) ->
 (hi*U+a)*((1+eps)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor)<=policy_overflow ->
 (1+fp32_u)^L*((1+fp32_u)*(hi*U*((1+eps)*exp ((1-fp32_u)*(mu-nu))))+rescaled_product_absolute a (hi*U) eps mu nu+
   policy_sum L (fun l=>(1+eps)*rescaled_upper (v l) nu+policy_exp_floor))<=policy_overflow ->
 policy_word (policy_fold_add (policy_multiply s f) L t)
  ((1-fp32_u)^L*((1-fp32_u)*(lo*(1-eps))*(D*exp ((1+fp32_u)*(mu-nu)))+
    (1-eps)*policy_sum L (fun l=>rescaled_lower (v l) nu)))
  ((1+fp32_u)^L*((1+fp32_u)*(hi*(1+eps))*(U*exp ((1-fp32_u)*(mu-nu)))+
    (1+eps)*policy_sum L (fun l=>rescaled_upper (v l) nu)))
  ((1+fp32_u)^L*(rescaled_product_absolute a (hi*U) eps mu nu+INR L*policy_exp_floor)).
Proof.
 intros s f L t v mu nu eps lo hi a D U Eps Order Lo0 D0 State Factor Terms ProductRoom FoldRoom.
 pose proof (policy_word_multiply s f _ _ _ _ _ _ State Factor ProductRoom) as Product.
 pose proof (policy_fold_add_word L (policy_multiply s f) _ _ _ t
  (fun l=>(1-eps)*rescaled_lower (v l) nu) (fun l=>(1+eps)*rescaled_upper (v l) nu) (fun _=>policy_exp_floor)
  Product ltac:(intros l Range;exact (proj2 (Terms l Range))) FoldRoom) as Fold.
 rewrite !policy_sum_scale,policy_sum_const in Fold.
 eapply policy_word_weaken;[exact Fold| | |].
 - pose proof rescaled_constants as [[U0 U1] _].
   pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
   assert (0<=policy_sum L (fun l=>rescaled_lower (v l) nu))
    by (apply policy_sum_nonneg;intros;left;apply exp_pos).
   pose proof (exp_pos ((1+fp32_u)*(mu-nu))).
   split;[|right;ring].
   apply Rmult_le_pos;[lra|].
   apply Rplus_le_le_0_compat;[|nra].
   apply Rmult_le_pos;[apply Rmult_le_pos;nra|nra].
 - right;ring.
 - right;reflexivity.
Qed.

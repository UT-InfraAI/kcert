(** * Source-bound numerical policy of [online-partials-approx/v1] (#418).
    [softmax_output] is the six-stage source of [workload.py] on one row,
    operation by operation: the same strict nearest-even FP32 additions,
    subtractions, products and division ([floating_compute_binary]), the same
    ordered comparisons and selections ([floating_compute_compare]) and the
    declared [fp32-exp-approx/v1] graph, in the same order. A tree is
    [(steps, lanes, rows2, width2)]; a row has [steps * columns] words with
    [columns = rows2 * width2 * lanes].

    [softmax_online_bound] proves, for the original tree [(16, 16, 24, 64)] and
    every row of [393216] finite words, that every output satisfies
    [|Y_i - y_i| <= 3.96e-5 * y_i + 2.2e-8] against the exact real softmax. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingValue FloatingResult FloatingCompute FloatingSoftware FloatingOps.
Import ListNotations.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingExpApproximation FloatingApproxRounding PolicySums PolicyOperations
 PolicySelection PolicyBracket PolicyTelescoping.
Open Scope R_scope.

(** ** The six source stages on one row *)
(** Stage 1, one step of one packet: [m' = max(m, x_0..x_{L-1})],
    [f = (m' <= m) ? 1 : exp(m - m')], [s' = ((s*f) + t_0) + ... + t_{L-1}] with
    [t_l = (x_l <= -inf) ? +0 : exp(x_l - m')]. *)
Definition softmax_term (v next:Z) :=
 if policy_compare FloatOrderedLessEqual v policy_negative_infinity then 0%Z
 else policy_exp (policy_subtract v next).
Definition softmax_rescale (m next:Z) :=
 if policy_compare FloatOrderedLessEqual next m then policy_one else policy_exp (policy_subtract m next).
Definition softmax_step L (lane:nat->Z) (state:Z*Z) :=
 let next:=policy_max_fold (fst state) L lane in
 (next,policy_fold_add (policy_multiply (snd state) (softmax_rescale (fst state) next)) L
   (fun l=>softmax_term (lane l) next)).
Fixpoint softmax_partial L C (x:nat->Z) p k :=
 match k with O=>(policy_negative_infinity,0%Z)
 | S j=>softmax_step L (fun l=>x (j*C+p*L+l)%nat) (softmax_partial L C x p j) end.
Definition softmax_columns L R W2 := (R*W2*L)%nat.
Definition softmax_width T L R W2 := (T*softmax_columns L R W2)%nat.
Definition softmax_pm T L R W2 x p := fst (softmax_partial L (softmax_columns L R W2) x p T).
Definition softmax_ps T L R W2 x p := snd (softmax_partial L (softmax_columns L R W2) x p T).
(** Stages 2 and 3: ordered maxima of the [[rows2, width2]] view of the packet maxima. *)
Definition softmax_q T L R W2 x c :=
 policy_max_fold policy_negative_infinity R (fun r=>softmax_pm T L R W2 x (r*W2+c)%nat).
Definition softmax_maximum T L R W2 x := policy_max_fold policy_negative_infinity W2 (softmax_q T L R W2 x).
(** Stages 4 and 5: [acc + ps_j * exp(pm_j - M)] over rows from [+0], the row
    fold from [+0], and the strict division [1 / S]. *)
Definition softmax_scaled T L R W2 x j :=
 policy_multiply (softmax_ps T L R W2 x j)
  (policy_exp (policy_subtract (softmax_pm T L R W2 x j) (softmax_maximum T L R W2 x))).
Definition softmax_t T L R W2 x c := policy_fold_add 0%Z R (fun r=>softmax_scaled T L R W2 x (r*W2+c)%nat).
Definition softmax_total T L R W2 x := policy_fold_add 0%Z W2 (softmax_t T L R W2 x).
Definition softmax_inverse T L R W2 x := policy_divide policy_one (softmax_total T L R W2 x).
(** Stage 6: [y_i = exp(x_i - M) * inverse]. *)
Definition softmax_output T L R W2 x i :=
 policy_multiply (policy_exp (policy_subtract (x i) (softmax_maximum T L R W2 x))) (softmax_inverse T L R W2 x).
(** The exact real softmax of the row. *)
Definition softmax_exact W (x:nat->Z) i :=
 exp (fp32_word_real (x i))/policy_sum W (fun j=>exp (fp32_word_real (x j))).

(** ** Correspondence with the source operations
    The decoder of normalized sources ([construct_floating_core]) maps
    [arith.addf], [arith.subf], [arith.mulf] and [arith.divf] without
    attributes to [FloatBinary Binary32 NearestEven], [arith.cmpf] to
    [FloatCompare Binary32], [arith.select] to [FloatSelect Binary32], and
    [math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}] to
    [FloatSoftwareUnary SoftwareFP32ExpApproxV1]. On valid words the source
    evaluation [eval_floating] of each of them returns exactly the word of the
    model operation used above. *)
Definition softmax_word w := FloatingBinding (FloatBits Binary32 w).
Lemma softmax_word_check : forall iw w,floating_raw_valid Binary32 w ->
 runtime_binding_check iw (FloatingType Binary32) (softmax_word w)=true.
Proof. intros iw w Valid;cbn;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity. Qed.
Theorem softmax_binary_source : forall iw operation x y,
 floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 eval_floating iw (FloatBinary Binary32 NearestEven operation) [softmax_word x;softmax_word y]=
  Returned (softmax_word (policy_binary operation x y)).
Proof.
 intros iw operation x y X Y;unfold eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite !softmax_word_check by assumption;cbn [andb].
 cbn [eval_floating_payload softmax_word];unfold policy_binary.
 destruct (floating_compute_binary_total Binary32 NearestEven operation x y X Y) as [r Computed].
 rewrite Computed;cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (softmax_word r);rewrite softmax_word_check by (eapply floating_compute_binary_valid;exact Computed).
 reflexivity.
Qed.
Theorem softmax_exp_source : forall iw x,floating_raw_valid Binary32 x ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [softmax_word x]=Returned (softmax_word (policy_exp x)).
Proof.
 intros iw x X;unfold eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite softmax_word_check by assumption;cbn [andb].
 cbn [eval_floating_payload softmax_word floating_software_compute].
 rewrite (policy_exp_some x X);cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (softmax_word (policy_exp x));rewrite softmax_word_check
  by (eapply (floating_software_valid SoftwareFP32ExpApproxV1);exact (policy_exp_some x X)).
 reflexivity.
Qed.
Theorem softmax_compare_source : forall iw predicate x y,
 floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 eval_floating iw (FloatCompare Binary32 predicate) [softmax_word x;softmax_word y]=
  Returned (ScalarBinding (make_bits iw (Integer W1) (if policy_compare predicate x y then 1 else 0)%Z)).
Proof.
 intros iw predicate x y X Y;unfold eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite !softmax_word_check by assumption;cbn [andb].
 cbn [eval_floating_payload softmax_word];unfold policy_compare.
 destruct (floating_compute_compare_total Binary32 predicate x y X Y) as [b Computed].
 rewrite Computed;cbn [bind_execution floating_operation_result runtime_binding_check].
 rewrite make_bits_type;cbn [scalar_type_eqb andb].
 replace (value_wfb iw (make_bits iw (Integer W1) (if b then 1 else 0)%Z)) with true
  by (symmetry;apply value_wfb_spec;apply make_bits_well_formed).
 destruct (scalar_type_eqb (Integer W1) (Integer W1)) eqn:Same;[reflexivity|].
 destruct (integer_width_eqb W1 W1) eqn:Width;cbn in Same;rewrite ?Width in Same;discriminate.
Qed.
Theorem softmax_select_source : forall iw condition yes no,
 floating_raw_valid Binary32 yes -> floating_raw_valid Binary32 no ->
 value_wfb iw (Bits (Integer W1) condition)=true ->
 eval_floating iw (FloatSelect Binary32) [ScalarBinding (Bits (Integer W1) condition);softmax_word yes;softmax_word no]=
  Returned (softmax_word (if (condition=?0)%Z then no else yes)).
Proof.
 intros iw condition yes no Yes No Condition.
 rewrite floating_select_exact.
 - destruct (condition=?0)%Z;reflexivity.
 - cbn [floating_operation_operands runtime_arguments_check].
   rewrite !softmax_word_check by assumption.
   cbn [runtime_binding_check value_type];rewrite Condition;reflexivity.
 - destruct (condition=?0)%Z;apply softmax_word_check;assumption.
Qed.

(** ** Envelopes of the packet partial sums *)
Definition softmax_upper_weight (x:nat->Z) mu i := exp ((1-fp32_u)*(fp32_word_real (x i)-mu)).
Definition softmax_lower_weight (x:nat->Z) mu i := exp ((1+fp32_u)*(fp32_word_real (x i)-mu)).
Definition softmax_packet (w:nat->R) L C p k := policy_sum k (fun j=>policy_sum L (fun l=>w (j*C+p*L+l)%nat)).
(** Factors after [S k] steps: [S k] exponentials, [k] rescale products and
    [L * S k] additions on every path. *)
Definition softmax_high L k := (1+policy_exp_relative)^(S k)*(1+fp32_u)^(k+L*S k).
Definition softmax_low L k := (1-policy_exp_relative)^(S k)*(1-fp32_u)^(k+L*S k).
Definition softmax_gain L := (1+fp32_u)^(S L)*(1+policy_exp_relative+policy_exp_floor).
Definition softmax_input L T :=
 (1+fp32_u)^L*((1+fp32_u)*(policy_exp_floor*(2*INR (L*T)))+policy_tiny+INR L*policy_exp_floor).
Fixpoint softmax_absolute L T k :=
 match k with O=>softmax_input L T | S j=>softmax_gain L*softmax_absolute L T j+softmax_input L T end.

Lemma softmax_constants : 0<fp32_u<1/1000 /\ 0<policy_tiny<1/1000 /\ 0<policy_exp_floor<1/1000 /\
 0<policy_exp_relative<1/1000.
Proof.
 rewrite fp32_u_value,policy_tiny_value,policy_exp_floor_value;unfold policy_exp_relative;lra.
Qed.
Lemma softmax_exp_le_one : forall y,y<=0 -> exp y<=1.
Proof. intros y Negative;rewrite <-exp_0;apply policy_exp_monotone;exact Negative. Qed.
Lemma softmax_front : forall h,0<=h<=2 ->
 0<=(1+fp32_u)*((1+policy_exp_relative)*h)<=3 /\ h<=(1+fp32_u)*((1+policy_exp_relative)*h).
Proof.
 intros h Range;pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 assert (1<=(1+fp32_u)*(1+policy_exp_relative)<=3/2) by (split;nra).
 replace ((1+fp32_u)*((1+policy_exp_relative)*h)) with ((1+fp32_u)*(1+policy_exp_relative)*h) by ring.
 split;[split;nra|nra].
Qed.
Lemma softmax_packet_shift : forall c (x:nat->Z) mu nu L C p k,
 softmax_packet (fun i=>exp (c*(fp32_word_real (x i)-mu))) L C p k*exp (c*(mu-nu))=
 softmax_packet (fun i=>exp (c*(fp32_word_real (x i)-nu))) L C p k.
Proof.
 intros c x mu nu L C p k;unfold softmax_packet;rewrite Rmult_comm,<-policy_sum_scale.
 apply policy_sum_ext;intros j _;rewrite <-policy_sum_scale;apply policy_sum_ext;intros l _.
 rewrite Rmult_comm,policy_weight_telescope;reflexivity.
Qed.
Lemma softmax_lower_shift : forall (x:nat->Z) mu nu L C p k,
 softmax_packet (softmax_lower_weight x mu) L C p k*exp ((1+fp32_u)*(mu-nu))=
 softmax_packet (softmax_lower_weight x nu) L C p k.
Proof. intros;unfold softmax_lower_weight;apply softmax_packet_shift. Qed.
Lemma softmax_upper_shift : forall (x:nat->Z) mu nu L C p k,
 softmax_packet (softmax_upper_weight x mu) L C p k*exp ((1-fp32_u)*(mu-nu))=
 softmax_packet (softmax_upper_weight x nu) L C p k.
Proof. intros;unfold softmax_upper_weight;apply softmax_packet_shift. Qed.
Lemma softmax_packet_nonneg : forall w L C p k,(forall i,0<=w i) -> 0<=softmax_packet w L C p k.
Proof.
 intros w L C p k Positive;unfold softmax_packet;apply policy_sum_nonneg;intros;apply policy_sum_nonneg;intros;apply Positive.
Qed.
Lemma softmax_packet_bounded : forall (x:nat->Z) mu L C p k,
 (forall j l,(j<k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu) ->
 softmax_packet (softmax_upper_weight x mu) L C p k<=INR k*INR L.
Proof.
 intros x mu L C p k Below;unfold softmax_packet.
 apply policy_sum_bounded;intros j Range.
 rewrite <-(Rmult_1_r (INR L));apply policy_sum_bounded;intros l Lane.
 unfold softmax_upper_weight;apply softmax_exp_le_one.
 pose proof (Below j l Range Lane);destruct softmax_constants as [[U0 U1] _];nra.
Qed.
Lemma softmax_lower_le_upper : forall (x:nat->Z) mu i,fp32_word_real (x i)<=mu ->
 softmax_lower_weight x mu i<=softmax_upper_weight x mu i.
Proof.
 intros x mu i Below;unfold softmax_lower_weight,softmax_upper_weight;apply policy_exp_monotone.
 destruct softmax_constants as [[U0 U1] _];nra.
Qed.
Lemma softmax_packet_lower_le_upper : forall (x:nat->Z) mu L C p k,
 (forall j l,(j<k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu) ->
 softmax_packet (softmax_lower_weight x mu) L C p k<=softmax_packet (softmax_upper_weight x mu) L C p k.
Proof.
 intros x mu L C p k Below;unfold softmax_packet;apply policy_sum_le;intros j Range;apply policy_sum_le;intros l Lane.
 apply softmax_lower_le_upper;apply Below;assumption.
Qed.

Lemma softmax_low_range : forall L k,0<=softmax_low L k<=1.
Proof.
 intros L k;unfold softmax_low;pose proof softmax_constants as [U [_ [_ E]]].
 pose proof (policy_pow_lower_range policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_lower_range fp32_u (k+L*S k) ltac:(lra));nra.
Qed.
Lemma softmax_high_ge_one : forall L k,1<=softmax_high L k.
Proof.
 intros L k;unfold softmax_high;pose proof softmax_constants as [U [_ [_ E]]].
 pose proof (policy_pow_ge_one policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (k+L*S k) ltac:(lra));nra.
Qed.
Lemma softmax_high_monotone : forall L j k,(j<=k)%nat -> softmax_high L j<=softmax_high L k.
Proof.
 intros L j k Order;unfold softmax_high;pose proof softmax_constants as [U [_ [_ E]]].
 pose proof (policy_pow_monotone policy_exp_relative (S j) (S k) ltac:(lra) ltac:(lia)).
 pose proof (policy_pow_monotone fp32_u (j+L*S j) (k+L*S k) ltac:(lra) ltac:(nia)).
 pose proof (policy_pow_ge_one policy_exp_relative (S j) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (j+L*S j) ltac:(lra)).
 apply Rmult_le_compat;lra.
Qed.
Lemma softmax_gain_ge_one : forall L,1<=softmax_gain L.
Proof.
 intros L;unfold softmax_gain;pose proof softmax_constants as [U [_ [B E]]].
 pose proof (policy_pow_ge_one fp32_u (S L) ltac:(lra));nra.
Qed.
Lemma softmax_input_nonneg : forall L T,0<=softmax_input L T.
Proof.
 intros L T;unfold softmax_input;pose proof softmax_constants as [U [V [B E]]].
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra));pose proof (pos_INR (L*T));pose proof (pos_INR L).
 apply Rmult_le_pos;[lra|].
 assert (0<=policy_exp_floor*(2*INR (L*T))) by nra;assert (0<=INR L*policy_exp_floor) by nra;nra.
Qed.
Lemma softmax_absolute_nonneg : forall L T k,0<=softmax_absolute L T k.
Proof.
 intros L T k;induction k as [|k IH];cbn [softmax_absolute];pose proof (softmax_input_nonneg L T);
  [lra|pose proof (softmax_gain_ge_one L);nra].
Qed.
Lemma softmax_absolute_monotone : forall L T j k,(j<=k)%nat -> softmax_absolute L T j<=softmax_absolute L T k.
Proof.
 intros L T j k Order;induction Order as [|k Order IH];[lra|cbn [softmax_absolute]].
 pose proof (softmax_gain_ge_one L);pose proof (softmax_input_nonneg L T);pose proof (softmax_absolute_nonneg L T k);nra.
Qed.

(** The lane terms of one step against the new maximum [next]. *)
Lemma softmax_term_finite : forall v next,policy_finite v -> policy_finite next ->
 softmax_term v next=policy_exp (policy_subtract v next).
Proof.
 intros v next V N;unfold softmax_term;rewrite policy_compare_above_negative_infinity by exact V;reflexivity.
Qed.
Lemma softmax_lanes : forall L (lane:nat->Z) next r lo hi a,
 policy_finite next -> (forall l,(l<L)%nat->policy_finite (lane l) /\ fp32_word_real (lane l)<=fp32_word_real next) ->
 policy_word r lo hi a -> (1+fp32_u)^L*(hi+a+INR L*3)<=policy_overflow ->
 policy_word (policy_fold_add r L (fun l=>softmax_term (lane l) next))
  ((1-fp32_u)^L*(lo+(1-policy_exp_relative)*
    policy_sum L (fun l=>exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))))
  ((1+fp32_u)^L*(hi+(1+policy_exp_relative)*
    policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))))
  ((1+fp32_u)^L*(a+INR L*policy_exp_floor)).
Proof.
 intros L lane next r lo hi a N Lanes Acc Bound.
 pose proof softmax_constants as [U [V [B E]]].
 assert (Terms:forall l,(l<L)%nat->policy_word (softmax_term (lane l) next)
  ((1-policy_exp_relative)*exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))
  ((1+policy_exp_relative)*exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))) policy_exp_floor).
 { intros l Range;destruct (Lanes l Range) as [F Below].
   rewrite softmax_term_finite by assumption.
   destruct (policy_subtract_exp _ _ F N Below) as [G [P [Lo Hi]]].
   pose proof (exp_pos ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))).
   assert (exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))<=
    exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))) by (apply policy_exp_monotone;nra).
   split;[exact G|repeat split;nra]. }
 assert (Sum:forall c d,policy_sum L (fun l=>c*exp (d*(fp32_word_real (lane l)-fp32_word_real next)))=
  c*policy_sum L (fun l=>exp (d*(fp32_word_real (lane l)-fp32_word_real next)))) by (intros;apply policy_sum_scale).
 pose proof (policy_fold_add_word L r lo hi a (fun l=>softmax_term (lane l) next) _ _ (fun _=>policy_exp_floor)
  Acc Terms) as Fold.
 rewrite !Sum,policy_sum_const in Fold;apply Fold.
 rewrite policy_sum_plus,Sum,policy_sum_const.
 assert (Weights:policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))<=INR L*1).
 { apply policy_sum_bounded;intros l Range;apply softmax_exp_le_one.
   destruct (Lanes l Range);nra. }
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra));pose proof (pos_INR L).
 assert (hi+a+((1+policy_exp_relative)*policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))
  +INR L*policy_exp_floor)<=hi+a+INR L*3) by nra.
 eapply Rle_trans;[|exact Bound];apply Rmult_le_compat_l;lra.
Qed.

(** ** Stage 1: the online maximum and rescaled sum of one packet *)
Lemma softmax_multiply_zero : policy_multiply 0%Z 0%Z=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma softmax_packet_succ : forall w L C p k,
 softmax_packet w L C p (S k)=softmax_packet w L C p k+policy_sum L (fun l=>w (k*C+p*L+l)%nat).
Proof. reflexivity. Qed.
Lemma softmax_low_succ : forall L k,
 softmax_low L (S k)=(1-fp32_u)^L*((1-fp32_u)*((1-policy_exp_relative)*softmax_low L k)) /\
 softmax_low L (S k)<=(1-fp32_u)^L*(1-policy_exp_relative).
Proof.
 intros L k;pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_low;replace (S k+L*S (S k))%nat with (L+S (k+L*S k))%nat by lia.
 rewrite pow_add;change ((1-policy_exp_relative)^S (S k)) with ((1-policy_exp_relative)*(1-policy_exp_relative)^S k).
 change ((1-fp32_u)^S (k+L*S k)) with ((1-fp32_u)*(1-fp32_u)^(k+L*S k)).
 split;[ring|].
 pose proof (policy_pow_lower_range policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_lower_range fp32_u (k+L*S k) ltac:(lra)).
 pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
 assert (0<=(1-fp32_u)*(1-fp32_u)^(k+L*S k)<=1) by nra.
 assert (0<=(1-policy_exp_relative)^S k*((1-fp32_u)*(1-fp32_u)^(k+L*S k))<=1) by nra.
 replace ((1-policy_exp_relative)*(1-policy_exp_relative)^S k*((1-fp32_u)^L*((1-fp32_u)*(1-fp32_u)^(k+L*S k))))
  with ((1-fp32_u)^L*(1-policy_exp_relative)*((1-policy_exp_relative)^S k*((1-fp32_u)*(1-fp32_u)^(k+L*S k))))
  by ring.
 assert (0<=(1-fp32_u)^L*(1-policy_exp_relative)) by nra.
 rewrite <-(Rmult_1_r ((1-fp32_u)^L*(1-policy_exp_relative))) at 2;apply Rmult_le_compat_l;lra.
Qed.
Lemma softmax_high_succ : forall L k,
 softmax_high L (S k)=(1+fp32_u)^L*((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)) /\
 (1+fp32_u)^L*(1+policy_exp_relative)<=softmax_high L (S k).
Proof.
 intros L k;pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_high;replace (S k+L*S (S k))%nat with (L+S (k+L*S k))%nat by lia.
 rewrite pow_add;change ((1+policy_exp_relative)^S (S k)) with ((1+policy_exp_relative)*(1+policy_exp_relative)^S k).
 change ((1+fp32_u)^S (k+L*S k)) with ((1+fp32_u)*(1+fp32_u)^(k+L*S k)).
 split;[ring|].
 pose proof (policy_pow_ge_one policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (k+L*S k) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra)).
 assert (1<=(1+fp32_u)*(1+fp32_u)^(k+L*S k)) by nra.
 assert (1<=(1+policy_exp_relative)^S k*((1+fp32_u)*(1+fp32_u)^(k+L*S k))) by nra.
 replace ((1+policy_exp_relative)*(1+policy_exp_relative)^S k*((1+fp32_u)^L*((1+fp32_u)*(1+fp32_u)^(k+L*S k))))
  with ((1+fp32_u)^L*(1+policy_exp_relative)*((1+policy_exp_relative)^S k*((1+fp32_u)*(1+fp32_u)^(k+L*S k))))
  by ring.
 assert (0<=(1+fp32_u)^L*(1+policy_exp_relative)) by nra.
 rewrite <-(Rmult_1_r ((1+fp32_u)^L*(1+policy_exp_relative))) at 1;apply Rmult_le_compat_l;lra.
Qed.
Lemma softmax_count_bound : forall L T k,(k<=T)%nat -> INR k*INR L<=INR (L*T).
Proof. intros L T k Order;rewrite <-mult_INR;apply le_INR;nia. Qed.

Theorem softmax_partial_invariant : forall T L C x p k,
 (0<L)%nat -> (k<T)%nat ->
 (forall j l,(j<=k)%nat->(l<L)%nat->policy_finite (x (j*C+p*L+l)%nat)) ->
 softmax_high L (Nat.pred T)<=2 -> softmax_absolute L T (Nat.pred T)<=1 -> INR (L*T)<=1048576 ->
 (1+fp32_u)^(S L)<=2 ->
 policy_finite (fst (softmax_partial L C x p (S k))) /\
 (forall j l,(j<=k)%nat->(l<L)%nat->
   fp32_word_real (x (j*C+p*L+l)%nat)<=fp32_word_real (fst (softmax_partial L C x p (S k)))) /\
 (exists j l,(j<=k)%nat /\ (l<L)%nat /\
   fp32_word_real (x (j*C+p*L+l)%nat)=fp32_word_real (fst (softmax_partial L C x p (S k)))) /\
 policy_word (snd (softmax_partial L C x p (S k)))
  (softmax_low L k*softmax_packet (softmax_lower_weight x (fp32_word_real (fst (softmax_partial L C x p (S k)))))
    L C p (S k))
  (softmax_high L k*softmax_packet (softmax_upper_weight x (fp32_word_real (fst (softmax_partial L C x p (S k)))))
    L C p (S k))
  (softmax_absolute L T k).
Proof.
 intros T L C x p k Lanes Steps Finite High Absolute Count Grow.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 assert (GrowL:(1+fp32_u)^L<=2).
 { pose proof (policy_pow_monotone fp32_u L (S L) ltac:(lra) ltac:(lia));lra. }
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra)) as GrowL1.
 assert (LCount:INR L<=INR (L*T)) by (apply le_INR;nia).
 pose proof (pos_INR L) as LPos.
 assert (Overflow:2*(2*1048576+2+1048576*3)<=policy_overflow) by (unfold policy_overflow;lra).
 revert Steps Finite;induction k as [|k IH];intros Steps Finite.
 - cbn [softmax_partial];unfold softmax_step;cbn [fst snd].
   set (lane:=fun l=>x (0*C+p*L+l)%nat).
   assert (LaneFinite:forall l,(l<L)%nat->policy_finite (lane l)) by (intros l R;apply Finite;lia).
   destruct (policy_max_fold_negative_infinity L lane Lanes LaneFinite) as [NF [Upper [l0 [L0 Attained]]]].
   set (next:=policy_max_fold policy_negative_infinity L lane) in *.
   assert (Rescale:softmax_rescale policy_negative_infinity next=0%Z).
   { unfold softmax_rescale;rewrite policy_compare_above_negative_infinity by exact NF;cbn.
     rewrite policy_subtract_from_negative_infinity by exact NF;apply policy_exp_negative_infinity. }
   rewrite Rescale,softmax_multiply_zero.
   destruct policy_zero_finite as [Z0 ZV].
   pose proof (policy_word_exact 0%Z Z0 ltac:(rewrite ZV;lra)) as Zero;rewrite ZV in Zero.
   pose proof (softmax_lanes L lane next 0%Z 0 0 0 NF
    ltac:(intros l R;split;[apply LaneFinite;exact R|apply Upper;exact R]) Zero ltac:(nra)) as Sum.
   split;[exact NF|split;[|split]].
   + intros j l J R;replace j with 0%nat by lia;apply Upper;exact R.
   + exists 0%nat,l0;split;[lia|split;[exact L0|symmetry;exact Attained]].
   + eapply policy_word_weaken;[exact Sum| | |].
     * unfold softmax_low,softmax_packet,softmax_lower_weight;cbn [policy_sum].
       replace (0+L*1)%nat with L by lia;rewrite pow_1.
       set (Sigma:=policy_sum L (fun l=>exp ((1+fp32_u)*(fp32_word_real (x (0*C+p*L+l)%nat)-fp32_word_real next)))).
       assert (0<=Sigma) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
       pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
       split;[apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra]|right;unfold lane,Sigma;ring].
     * unfold softmax_high,softmax_packet,softmax_upper_weight;cbn [policy_sum].
       replace (0+L*1)%nat with L by lia;rewrite pow_1;unfold lane;cbn beta;lra.
     * cbn [softmax_absolute];unfold softmax_input.
       assert (0<=(1+fp32_u)*(policy_exp_floor*(2*INR (L*T)))+policy_tiny) by (pose proof (pos_INR (L*T));assert (0<=policy_exp_floor*(2*INR (L*T))) by (apply Rmult_le_pos;lra);pose proof (Rmult_le_pos (1+fp32_u) _ ltac:(lra) H0);lra).
       apply Rmult_le_compat_l;lra.
 - change (softmax_partial L C x p (S (S k))) with
    (softmax_step L (fun l=>x (S k*C+p*L+l)%nat) (softmax_partial L C x p (S k))).
   destruct (IH ltac:(lia) ltac:(intros j l J R;apply Finite;[lia|exact R])) as [MF [Below [Seen Partial]]].
   set (state:=softmax_partial L C x p (S k)) in *.
   set (mu:=fp32_word_real (fst state)) in *.
   unfold softmax_step;cbn [fst snd].
   set (lane:=fun l=>x (S k*C+p*L+l)%nat).
   assert (LaneFinite:forall l,(l<L)%nat->policy_finite (lane l)) by (intros l R;apply Finite;lia).
   destruct (policy_max_fold_finite L (fst state) lane MF LaneFinite) as [NF [Grows [Upper Attained]]].
   set (next:=policy_max_fold (fst state) L lane) in *.
   set (nu:=fp32_word_real next) in *;fold mu in Grows.
   assert (HighK:softmax_high L k<=2) by (pose proof (softmax_high_monotone L k (Nat.pred T) ltac:(lia));lra).
   assert (AbsK:softmax_absolute L T k<=1) by (pose proof (softmax_absolute_monotone L T k (Nat.pred T) ltac:(lia));lra).
   pose proof (softmax_absolute_nonneg L T k) as AbsPos.
   pose proof (softmax_high_ge_one L k) as HighPos.
   pose proof (softmax_low_range L k) as LowRange.
   assert (BelowMu:forall j l,(j<S k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu)
    by (intros j l J R;apply Below;[lia|exact R]).
   pose proof (softmax_packet_bounded x mu L C p (S k) BelowMu) as Mass.
   pose proof (softmax_count_bound L T (S k) ltac:(lia)) as MassCount.
   assert (UpperPos:0<=softmax_packet (softmax_upper_weight x mu) L C p (S k))
    by (apply softmax_packet_nonneg;intros;left;apply exp_pos).
   assert (LowerPos:0<=softmax_packet (softmax_lower_weight x nu) L C p (S k))
    by (apply softmax_packet_nonneg;intros;left;apply exp_pos).
   assert (UpperNuPos:0<=softmax_packet (softmax_upper_weight x nu) L C p (S k))
    by (apply softmax_packet_nonneg;intros;left;apply exp_pos).
   set (aR:=(1+fp32_u)*(softmax_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+
     policy_exp_floor*(2*INR (L*T)))+policy_tiny).
   assert (HiS:softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k)<=2*1048576)
    by (apply Rmult_le_compat;lra).
   pose proof (pos_INR (L*T)) as CountPos.
   assert (FloorCount:0<=policy_exp_floor*(2*INR (L*T))<=1).
   { rewrite policy_exp_floor_value;split;[apply Rmult_le_pos;lra|lra]. }
   assert (AbsGrow:0<=softmax_absolute L T k*(1+policy_exp_relative+policy_exp_floor)<=2) by (split;nra).
   assert (aRRange:softmax_absolute L T k<=aR<=4) by (unfold aR;split;nra).
   assert (Rescaled:policy_word (policy_multiply (snd state) (softmax_rescale (fst state) next))
     ((1-fp32_u)*((1-policy_exp_relative)*softmax_low L k)*softmax_packet (softmax_lower_weight x nu) L C p (S k))
     ((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)*softmax_packet (softmax_upper_weight x nu) L C p (S k))
     aR).
   { unfold softmax_rescale;destruct (policy_compare FloatOrderedLessEqual next (fst state)) eqn:Same.
     - apply (proj1 (policy_less_equal_real _ _ NF MF)) in Same.
       assert (Equal:nu=mu) by (unfold nu,mu in *;lra).
       rewrite Equal.
       assert (LowerMu:0<=softmax_packet (softmax_lower_weight x mu) L C p (S k))
        by (apply softmax_packet_nonneg;intros;left;apply exp_pos).
       assert (Bound:softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k)+
        softmax_absolute L T k<=policy_overflow) by lra.
       assert (Shrink:0<=(1-fp32_u)*(1-policy_exp_relative)<=1) by (split;nra).
       assert (Expand:1<=(1+fp32_u)*(1+policy_exp_relative)) by nra.
       eapply policy_word_weaken;[apply (policy_word_multiply_one _ _ _ _ Partial Bound)| | |].
       + split;[apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|lra]|].
         apply Rmult_le_compat_r;[lra|].
         replace ((1-fp32_u)*((1-policy_exp_relative)*softmax_low L k)) with
          ((1-fp32_u)*(1-policy_exp_relative)*softmax_low L k) by ring.
         rewrite <-(Rmult_1_l (softmax_low L k)) at 2;apply Rmult_le_compat_r;lra.
       + apply Rmult_le_compat_r;[lra|].
         replace ((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)) with
          ((1+fp32_u)*(1+policy_exp_relative)*softmax_high L k) by ring.
         rewrite <-(Rmult_1_l (softmax_high L k)) at 1;apply Rmult_le_compat_r;lra.
       + lra.
     - assert (Less:mu<nu).
       { destruct (Rle_lt_dec nu mu) as [Le|Lt];[|exact Lt].
         apply (proj2 (policy_less_equal_real _ _ NF MF)) in Le;rewrite Le in Same;discriminate. }
       destruct (policy_subtract_exp (fst state) next MF NF ltac:(unfold mu,nu in Less;lra)) as [FF [FP [FLo FHi]]].
       fold mu nu in FLo,FHi.
       pose proof (exp_pos ((1+fp32_u)*(mu-nu))) as EL.
       pose proof (exp_pos ((1-fp32_u)*(mu-nu))) as EH.
       assert (FactorOrder:exp ((1+fp32_u)*(mu-nu))<=exp ((1-fp32_u)*(mu-nu))) by (apply policy_exp_monotone;nra).
       assert (FactorOne:exp ((1-fp32_u)*(mu-nu))<=1) by (apply softmax_exp_le_one;nra).
       assert (Factor:policy_word (policy_exp (policy_subtract (fst state) next))
         ((1-policy_exp_relative)*exp ((1+fp32_u)*(mu-nu))) ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))
         policy_exp_floor) by (split;[exact FF|repeat split;nra]).
       assert (ProductBound:(softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k)+
         softmax_absolute L T k)*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor)<=policy_overflow).
       { assert (0<=softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k)+softmax_absolute L T k) by nra.
         assert ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor<=2) by nra.
         assert ((softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k)+softmax_absolute L T k)*
          ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor)<=
          (2*1048576+1)*2) by (apply Rmult_le_compat;nra).
         lra. }
       pose proof (policy_word_multiply _ _ _ _ _ _ _ _ Partial Factor ProductBound) as Product.
       rewrite <-(softmax_lower_shift x mu nu),<-(softmax_upper_shift x mu nu).
       eapply policy_word_weaken;[exact Product| | |].
       + split.
         * apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|].
           apply Rmult_le_pos;[apply softmax_packet_nonneg;intros;left;apply exp_pos|lra].
         * right;ring.
       + right;ring.
       + unfold aR.
         assert (softmax_absolute L T k*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))<=
          softmax_absolute L T k*(1+policy_exp_relative)) by (apply Rmult_le_compat_l;nra).
         assert (policy_exp_floor*(softmax_high L k*softmax_packet (softmax_upper_weight x mu) L C p (S k))<=
          policy_exp_floor*(2*INR (L*T))).
         { apply Rmult_le_compat_l;[lra|].
           assert (2*1048576<=2*INR (L*T)\/True) by (right;exact I).
           apply Rle_trans with (2*(INR (S k)*INR L));[apply Rmult_le_compat;lra|lra]. }
         nra. }
   assert (RescaledBound:(1+fp32_u)^L*((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)*
     softmax_packet (softmax_upper_weight x nu) L C p (S k)+aR+INR L*3)<=policy_overflow).
   { assert (UpperNu:softmax_packet (softmax_upper_weight x nu) L C p (S k)<=INR (S k)*INR L).
     { apply softmax_packet_bounded;intros j l J R;pose proof (BelowMu j l J R);lra. }
     destruct (softmax_front (softmax_high L k) ltac:(lra)) as [[Front0 Front] _].
     assert ((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)*
      softmax_packet (softmax_upper_weight x nu) L C p (S k)<=3*1048576) by (apply Rmult_le_compat;lra).
     assert (0<=(1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)*
      softmax_packet (softmax_upper_weight x nu) L C p (S k)) by (apply Rmult_le_pos;lra).
     assert ((1+fp32_u)^L*((1+fp32_u)*((1+policy_exp_relative)*softmax_high L k)*
      softmax_packet (softmax_upper_weight x nu) L C p (S k)+aR+INR L*3)<=2*(3*1048576+4+1048576*3))
      by (apply Rmult_le_compat;lra).
     unfold policy_overflow in *;lra. }
   pose proof (softmax_lanes L lane next _ _ _ _ NF
    ltac:(intros l R;split;[apply LaneFinite;exact R|apply Upper;exact R]) Rescaled RescaledBound) as Sum.
   split;[exact NF|split;[|split]].
   + intros j l J R;destruct (Nat.eq_dec j (S k)) as [->|Other];[apply Upper;exact R|].
     pose proof (Below j l ltac:(lia) R);lra.
   + destruct Attained as [Same|[l [R Same]]].
     * destruct Seen as [j [l [J [R Value]]]];exists j,l;split;[lia|split;[exact R|]].
       fold nu;rewrite Same;exact Value.
     * exists (S k),l;split;[lia|split;[exact R|symmetry;exact Same]].
   + destruct (softmax_low_succ L k) as [LowStep LowBound].
     destruct (softmax_high_succ L k) as [HighStep HighBound].
     rewrite (softmax_packet_succ (softmax_lower_weight x nu) L C p (S k)),(softmax_packet_succ (softmax_upper_weight x nu) L C p (S k)).
     eapply policy_word_weaken;[exact Sum| | |].
     * set (SigmaD:=policy_sum L (fun l=>softmax_lower_weight x nu (S k*C+p*L+l)%nat)).
       assert (0<=SigmaD) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
       pose proof (softmax_low_range L (S k)).
       split;[apply Rmult_le_pos;lra|].
       unfold lane;cbn beta;fold nu.
       change (policy_sum L (fun l=>exp ((1+fp32_u)*(fp32_word_real (x (S k*C+p*L+l)%nat)-nu)))) with SigmaD.
       pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
       rewrite Rmult_plus_distr_l.
       replace ((1-fp32_u)^L*((1-fp32_u)*((1-policy_exp_relative)*softmax_low L k)*
         softmax_packet (softmax_lower_weight x nu) L C p (S k)+(1-policy_exp_relative)*SigmaD))
        with (softmax_low L (S k)*softmax_packet (softmax_lower_weight x nu) L C p (S k)+
         (1-fp32_u)^L*(1-policy_exp_relative)*SigmaD) by (rewrite LowStep;ring).
       apply Rplus_le_compat_l;apply Rmult_le_compat_r;lra.
     * set (SigmaU:=policy_sum L (fun l=>softmax_upper_weight x nu (S k*C+p*L+l)%nat)).
       assert (0<=SigmaU) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
       unfold lane;cbn beta;fold nu.
       change (policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (x (S k*C+p*L+l)%nat)-nu)))) with SigmaU.
       apply Rle_trans with (softmax_high L (S k)*softmax_packet (softmax_upper_weight x nu) L C p (S k)+
         (1+fp32_u)^L*(1+policy_exp_relative)*SigmaU).
       -- right;rewrite HighStep;ring.
       -- rewrite (Rmult_plus_distr_l (softmax_high L (S k)));apply Rplus_le_compat_l;apply Rmult_le_compat_r;lra.
     * cbn [softmax_absolute];unfold softmax_gain,softmax_input,aR.
       change ((1+fp32_u)^S L) with ((1+fp32_u)*(1+fp32_u)^L);right;ring.
Qed.

(** ** Row layout: element [k*C + (r*W2+c)*L + l] is lane [l] of packet
    [r*W2+c] at step [k]. *)
Definition softmax_row_finite W (x:nat->Z) := forall i,(i<W)%nat->policy_finite (x i).
Lemma softmax_index_bound : forall T L R W2 k p l,(k<T)%nat -> (p<R*W2)%nat -> (l<L)%nat ->
 (k*softmax_columns L R W2+p*L+l<softmax_width T L R W2)%nat.
Proof.
 intros T L R W2 k p l K P Lane;unfold softmax_width,softmax_columns.
 assert (p*L+l<R*W2*L)%nat by nia;assert (k*(R*W2*L)+R*W2*L<=T*(R*W2*L))%nat by nia;lia.
Qed.
Lemma softmax_index_decompose : forall T L R W2 i,(0<L)%nat -> (0<W2)%nat -> (0<R)%nat ->
 (i<softmax_width T L R W2)%nat ->
 exists k r c l,(k<T)%nat /\ (r<R)%nat /\ (c<W2)%nat /\ (l<L)%nat /\
  i=(k*softmax_columns L R W2+(r*W2+c)*L+l)%nat.
Proof.
 intros T L R W2 i Lanes Width Rows Range;unfold softmax_width,softmax_columns in *.
 set (C:=(R*W2*L)%nat) in *.
 assert (CPos:(0<C)%nat) by (unfold C;nia).
 set (k:=(i/C)%nat);set (q:=(i mod C)%nat);set (p:=(q/L)%nat);set (l:=(q mod L)%nat).
 set (r:=(p/W2)%nat);set (c:=(p mod W2)%nat).
 pose proof (Nat.div_mod i C ltac:(lia)) as I;pose proof (Nat.mod_upper_bound i C ltac:(lia)) as Q.
 pose proof (Nat.div_mod q L ltac:(lia)) as QL;pose proof (Nat.mod_upper_bound q L ltac:(lia)) as LL.
 pose proof (Nat.div_mod p W2 ltac:(lia)) as PW;pose proof (Nat.mod_upper_bound p W2 ltac:(lia)) as WW.
 fold k q in I;fold q in Q;fold p l in QL;fold l in LL;fold r c in PW;fold c in WW.
 assert (KT:(k<T)%nat) by (unfold k;apply Nat.Div0.div_lt_upper_bound;nia).
 assert (PR:(p<R*W2)%nat) by (unfold p;apply Nat.Div0.div_lt_upper_bound;fold q;unfold C in Q;nia).
 assert (RR:(r<R)%nat) by (unfold r;apply Nat.Div0.div_lt_upper_bound;nia).
 exists k,r,c,l;split;[exact KT|split;[exact RR|split;[exact WW|split;[exact LL|]]]].

 rewrite I at 1;rewrite QL at 1;rewrite PW at 1;nia.
Qed.

(** ** Stages 2 and 3: the exact row maximum *)
Theorem softmax_maximum_exact : forall T' L' R' W2' x,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 softmax_row_finite (softmax_width T L R W2) x ->
 softmax_high L T'<=2 -> softmax_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 policy_finite (softmax_maximum T L R W2 x) /\
 (forall p,(p<R*W2)%nat->policy_finite (softmax_pm T L R W2 x p) /\
   fp32_word_real (softmax_pm T L R W2 x p)<=fp32_word_real (softmax_maximum T L R W2 x)) /\
 (forall i,(i<softmax_width T L R W2)%nat->fp32_word_real (x i)<=fp32_word_real (softmax_maximum T L R W2 x)) /\
 (exists i,(i<softmax_width T L R W2)%nat /\ fp32_word_real (x i)=fp32_word_real (softmax_maximum T L R W2 x)).
Proof.
 intros T' L' R' W2' x T L R W2 Finite High Absolute Count Grow.
 set (C:=softmax_columns L R W2).
 assert (Packet:forall p,(p<R*W2)%nat->
  policy_finite (softmax_pm T L R W2 x p) /\
  (forall k l,(k<T)%nat->(l<L)%nat->fp32_word_real (x (k*C+p*L+l)%nat)<=fp32_word_real (softmax_pm T L R W2 x p)) /\
  exists k l,(k<T)%nat /\ (l<L)%nat /\ fp32_word_real (x (k*C+p*L+l)%nat)=fp32_word_real (softmax_pm T L R W2 x p)).
 { intros p P;unfold softmax_pm;fold C.
   destruct (softmax_partial_invariant T L C x p T' ltac:(unfold L;lia) ltac:(unfold T;lia)
    ltac:(intros j l J Lane;apply Finite;apply softmax_index_bound;unfold T in *;lia) High Absolute Count Grow)
    as [F [Below [[j [l [J [Lane Value]]]] _]]].
   split;[exact F|split].
   - intros k l' K Lane';apply Below;[unfold T in K;lia|exact Lane'].
   - exists j,l;split;[unfold T;lia|split;assumption]. }
 assert (Rows:forall c,(c<W2)%nat->
  policy_finite (softmax_q T L R W2 x c) /\
  (forall r,(r<R)%nat->fp32_word_real (softmax_pm T L R W2 x (r*W2+c)%nat)<=fp32_word_real (softmax_q T L R W2 x c)) /\
  exists r,(r<R)%nat /\ fp32_word_real (softmax_q T L R W2 x c)=fp32_word_real (softmax_pm T L R W2 x (r*W2+c)%nat)).
 { intros c Cc;unfold softmax_q.
   apply policy_max_fold_negative_infinity;[unfold R;lia|].
   intros r Rr;apply (Packet (r*W2+c)%nat);nia. }
 destruct (policy_max_fold_negative_infinity W2 (softmax_q T L R W2 x) ltac:(unfold W2;lia)
  ltac:(intros c Cc;apply (Rows c Cc))) as [MF [MUpper [c0 [C0 MValue]]]].
 fold (softmax_maximum T L R W2 x) in MF,MUpper,MValue.
 assert (PacketBelow:forall p,(p<R*W2)%nat->
  fp32_word_real (softmax_pm T L R W2 x p)<=fp32_word_real (softmax_maximum T L R W2 x)).
 { intros p P.
   pose proof (Nat.div_mod p W2 ltac:(unfold W2;lia)) as PW.
   pose proof (Nat.mod_upper_bound p W2 ltac:(unfold W2;lia)) as CW.
   assert (RW:(p/W2<R)%nat) by (apply Nat.Div0.div_lt_upper_bound;nia).
   destruct (Rows (p mod W2)%nat CW) as [_ [QUpper _]].
   pose proof (QUpper (p/W2)%nat RW) as Q;replace ((p/W2)*W2+p mod W2)%nat with p in Q by nia.
   pose proof (MUpper (p mod W2)%nat CW);lra. }
 split;[exact MF|split;[|split]].
 - intros p P;split;[apply Packet;exact P|apply PacketBelow;exact P].
 - intros i Range.
   destruct (softmax_index_decompose T L R W2 i ltac:(unfold L;lia) ltac:(unfold W2;lia) ltac:(unfold R;lia) Range)
    as [k [r [c [l [K [Rr [Cc [Lane Index]]]]]]]].
   destruct (Packet (r*W2+c)%nat ltac:(nia)) as [_ [Below _]].
   pose proof (Below k l K Lane) as B;fold C in Index;rewrite <-Index in B.
   pose proof (PacketBelow (r*W2+c)%nat ltac:(nia));lra.
 - destruct (Rows c0 C0) as [_ [_ [r0 [R0 QValue]]]].
   destruct (Packet (r0*W2+c0)%nat ltac:(nia)) as [_ [_ [k [l [K [Lane Value]]]]]].
   exists (k*C+(r0*W2+c0)*L+l)%nat;split;[apply softmax_index_bound;[exact K|nia|exact Lane]|].
   rewrite Value,<-QValue;symmetry;exact MValue.
Qed.

(** ** Reindexing the packet sums as the row sum *)
Lemma softmax_reindex : forall (w:nat->R) T L R W2,
 policy_sum W2 (fun c=>policy_sum R (fun r=>softmax_packet w L (softmax_columns L R W2) (r*W2+c)%nat T))=
 policy_sum (softmax_width T L R W2) w.
Proof.
 intros w T L R W2;unfold softmax_width,softmax_columns,softmax_packet.
 set (C:=(R*W2*L)%nat).
 rewrite policy_sum_split.
 transitivity (policy_sum T (fun k=>policy_sum R (fun r=>policy_sum W2 (fun c=>
  policy_sum L (fun l=>w (k*C+(r*W2+c)*L+l)%nat))))).
 - set (g:=fun k r c=>policy_sum L (fun l=>w (k*C+(r*W2+c)*L+l)%nat)).
   transitivity (policy_sum W2 (fun c=>policy_sum T (fun k=>policy_sum R (fun r=>g k r c)))).
   + apply policy_sum_ext;intros c _;exact (policy_sum_swap R T (fun r k=>g k r c)).
   + transitivity (policy_sum T (fun k=>policy_sum W2 (fun c=>policy_sum R (fun r=>g k r c)))).
     * exact (policy_sum_swap W2 T (fun c k=>policy_sum R (fun r=>g k r c))).
     * apply policy_sum_ext;intros k _;exact (policy_sum_swap W2 R (fun c r=>g k r c)).
 - apply policy_sum_ext;intros k _.
   unfold C;rewrite (policy_sum_split (R*W2) L),(policy_sum_split R W2).
   apply policy_sum_ext;intros r _;apply policy_sum_ext;intros c _;apply policy_sum_ext;intros l _.
   f_equal;nia.
Qed.

(** ** Stages 4 and 5: the row sum *)
Definition softmax_term_absolute L T k :=
 (1+fp32_u)*(softmax_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+policy_exp_floor*(2*INR (L*T)))+
 policy_tiny.
Definition softmax_scaled_low L k := (1-fp32_u)*((1-policy_exp_relative)*softmax_low L k).
Definition softmax_scaled_high L k := (1+fp32_u)*((1+policy_exp_relative)*softmax_high L k).
Definition softmax_sum_low L R W2 k :=
 (1-fp32_u)^(Nat.pred W2)*((1-fp32_u)^(Nat.pred R)*softmax_scaled_low L k).
Definition softmax_sum_high L R W2 k :=
 (1+fp32_u)^(Nat.pred W2)*((1+fp32_u)^(Nat.pred R)*softmax_scaled_high L k).
Definition softmax_sum_absolute L R W2 T :=
 (1+fp32_u)^(Nat.pred W2)*(INR W2*((1+fp32_u)^(Nat.pred R)*(INR R*softmax_term_absolute L T (Nat.pred T)))).

Lemma softmax_term_absolute_range : forall L T k,softmax_absolute L T k<=1 -> INR (L*T)<=1048576 ->
 0<=softmax_term_absolute L T k<=4.
Proof.
 intros L T k Absolute Count;unfold softmax_term_absolute.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 pose proof (softmax_absolute_nonneg L T k);pose proof (pos_INR (L*T)).
 assert (0<=policy_exp_floor*(2*INR (L*T))<=1) by (rewrite policy_exp_floor_value;split;[apply Rmult_le_pos;lra|lra]).
 assert (0<=softmax_absolute L T k*(1+policy_exp_relative+policy_exp_floor)<=2) by (split;nra).
 split;nra.
Qed.
Theorem softmax_scaled_word : forall T' L' R' W2' x p,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 softmax_row_finite (softmax_width T L R W2) x ->
 softmax_high L T'<=2 -> softmax_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (p<R*W2)%nat ->
 policy_word (softmax_scaled T L R W2 x p)
  (softmax_scaled_low L T'*softmax_packet (softmax_lower_weight x (fp32_word_real (softmax_maximum T L R W2 x)))
    L (softmax_columns L R W2) p T)
  (softmax_scaled_high L T'*softmax_packet (softmax_upper_weight x (fp32_word_real (softmax_maximum T L R W2 x)))
    L (softmax_columns L R W2) p T)
  (softmax_term_absolute L T T').
Proof.
 intros T' L' R' W2' x p T L R W2 Finite High Absolute Count Grow P.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 set (C:=softmax_columns L R W2).
 destruct (softmax_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [Packets _]].
 fold T L R W2 in MF,Packets.
 destruct (Packets p P) as [PF Below].
 destruct (softmax_partial_invariant T L C x p T' ltac:(unfold L;lia) ltac:(unfold T;lia)
  ltac:(intros j l J Lane;apply Finite;apply softmax_index_bound;unfold T in *;lia) High Absolute Count Grow)
  as [_ [Lanes [_ Partial]]].
 fold T in Partial,Lanes.
 change (fst (softmax_partial L C x p T)) with (softmax_pm T L R W2 x p) in Partial,Lanes.
 change (snd (softmax_partial L C x p T)) with (softmax_ps T L R W2 x p) in Partial.
 set (mu:=fp32_word_real (softmax_pm T L R W2 x p)) in *.
 set (M:=fp32_word_real (softmax_maximum T L R W2 x)) in *.
 destruct (policy_subtract_exp _ _ PF MF Below) as [FF [FP [FLo FHi]]].
 fold mu M in FLo,FHi.
 pose proof (exp_pos ((1+fp32_u)*(mu-M))) as EL.
 pose proof (exp_pos ((1-fp32_u)*(mu-M))) as EH.
 assert (FactorOrder:exp ((1+fp32_u)*(mu-M))<=exp ((1-fp32_u)*(mu-M))) by (apply policy_exp_monotone;nra).
 assert (FactorOne:exp ((1-fp32_u)*(mu-M))<=1) by (apply softmax_exp_le_one;nra).
 assert (Factor:policy_word (policy_exp (policy_subtract (softmax_pm T L R W2 x p) (softmax_maximum T L R W2 x)))
   ((1-policy_exp_relative)*exp ((1+fp32_u)*(mu-M))) ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M)))
   policy_exp_floor) by (split;[exact FF|repeat split;nra]).
 assert (BelowMu:forall j l,(j<T)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu)
  by (intros j l J Lane;apply Lanes;[unfold T in J;lia|exact Lane]).
 pose proof (softmax_packet_bounded x mu L C p T BelowMu) as Mass.
 pose proof (softmax_count_bound L T T ltac:(lia)) as MassCount.
 pose proof (softmax_high_ge_one L T') as HighPos.
 pose proof (softmax_absolute_nonneg L T T') as AbsPos.
 assert (UpperPos:0<=softmax_packet (softmax_upper_weight x mu) L C p T)
  by (apply softmax_packet_nonneg;intros;left;apply exp_pos).
 assert (HiS:softmax_high L T'*softmax_packet (softmax_upper_weight x mu) L C p T<=2*1048576)
  by (apply Rmult_le_compat;lra).
 assert (ProductBound:(softmax_high L T'*softmax_packet (softmax_upper_weight x mu) L C p T+
   softmax_absolute L T T')*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor)<=policy_overflow).
 { assert (0<=softmax_high L T'*softmax_packet (softmax_upper_weight x mu) L C p T+softmax_absolute L T T') by nra.
   assert ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor<=2) by nra.
   assert ((softmax_high L T'*softmax_packet (softmax_upper_weight x mu) L C p T+softmax_absolute L T T')*
    ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor)<=(2*1048576+1)*2)
    by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 pose proof (policy_word_multiply _ _ _ _ _ _ _ _ Partial Factor ProductBound) as Product.
 unfold softmax_scaled,softmax_scaled_low,softmax_scaled_high.
 rewrite <-(softmax_lower_shift x mu M),<-(softmax_upper_shift x mu M).
 pose proof (softmax_low_range L T').
 eapply policy_word_weaken;[exact Product| | |].
 - split.
   + apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|].
     apply Rmult_le_pos;[apply softmax_packet_nonneg;intros;left;apply exp_pos|lra].
   + right;ring.
 - right;ring.
 - unfold softmax_term_absolute.
   assert (softmax_absolute L T T'*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M)))<=
    softmax_absolute L T T'*(1+policy_exp_relative)) by (apply Rmult_le_compat_l;nra).
   assert (policy_exp_floor*(softmax_high L T'*softmax_packet (softmax_upper_weight x mu) L C p T)<=
    policy_exp_floor*(2*INR (L*T))).
   { apply Rmult_le_compat_l;[lra|].
     apply Rle_trans with (2*(INR T*INR L));[apply Rmult_le_compat;lra|lra]. }
   nra.
Qed.

Lemma softmax_scaled_factors : forall L k,softmax_high L k<=2 ->
 0<=softmax_scaled_low L k<=1 /\ 1<=softmax_scaled_high L k<=3.
Proof.
 intros L k High;pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 pose proof (softmax_low_range L k);pose proof (softmax_high_ge_one L k).
 destruct (softmax_front (softmax_high L k) ltac:(lra)) as [[F0 F1] F2].
 unfold softmax_scaled_low,softmax_scaled_high.
 assert (0<=(1-fp32_u)*(1-policy_exp_relative)<=1) by (split;nra).
 replace ((1-fp32_u)*((1-policy_exp_relative)*softmax_low L k)) with
  ((1-fp32_u)*(1-policy_exp_relative)*softmax_low L k) by ring.
 split;[split;[apply Rmult_le_pos;lra|]|split;lra].
 rewrite <-(Rmult_1_r 1);apply Rmult_le_compat;lra.
Qed.

Theorem softmax_total_word : forall T' L' R' W2' x,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 softmax_row_finite (softmax_width T L R W2) x ->
 softmax_high L T'<=2 -> softmax_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (1+fp32_u)^R<=2 -> (1+fp32_u)^W2<=2 -> INR (R*W2)<=1048576 ->
 policy_word (softmax_total T L R W2 x)
  (softmax_sum_low L R W2 T'*policy_sum (softmax_width T L R W2)
    (softmax_lower_weight x (fp32_word_real (softmax_maximum T L R W2 x))))
  (softmax_sum_high L R W2 T'*policy_sum (softmax_width T L R W2)
    (softmax_upper_weight x (fp32_word_real (softmax_maximum T L R W2 x))))
  (softmax_sum_absolute L R W2 T).
Proof.
 intros T' L' R' W2' x T L R W2 Finite High Absolute Count Grow GrowR GrowW Combine.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 set (C:=softmax_columns L R W2).
 set (M:=fp32_word_real (softmax_maximum T L R W2 x)).
 destruct (softmax_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [Packets [Below _]]].
 fold T L R W2 in MF,Packets,Below.
 fold M in Packets,Below.
 destruct (softmax_scaled_factors L T' High) as [[SL0 SL1] [SH0 SH1]].
 destruct (softmax_term_absolute_range L T T' Absolute Count) as [A0 A1].
 set (A4:=softmax_term_absolute L T T') in *.
 set (DP:=fun p=>softmax_packet (softmax_lower_weight x M) L C p T).
 set (UP:=fun p=>softmax_packet (softmax_upper_weight x M) L C p T).
 assert (DPos:forall p,0<=DP p) by (intros;apply softmax_packet_nonneg;intros;left;apply exp_pos).
 assert (UBound:forall p,(p<R*W2)%nat->DP p<=UP p /\ UP p<=1048576).
 { intros p P;assert (BelowM:forall j l,(j<T)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=M).
   { intros j l J Lane;apply Below;apply softmax_index_bound;assumption. }
   split;[apply softmax_packet_lower_le_upper;exact BelowM|].
   pose proof (softmax_packet_bounded x M L C p T BelowM);pose proof (softmax_count_bound L T T ltac:(lia));
   unfold UP;lra. }
 pose proof (policy_pow_ge_one fp32_u R' ltac:(lra)) as GR1.
 assert (GR:(1+fp32_u)^R'<=2) by (pose proof (policy_pow_monotone fp32_u R' R ltac:(lra) ltac:(unfold R;lia));lra).
 pose proof (policy_pow_ge_one fp32_u W2' ltac:(lra)) as GW1.
 assert (GW:(1+fp32_u)^W2'<=2) by (pose proof (policy_pow_monotone fp32_u W2' W2 ltac:(lra) ltac:(unfold W2;lia));lra).
 pose proof (policy_pow_lower_range fp32_u R' ltac:(lra)) as QR.
 pose proof (policy_pow_lower_range fp32_u W2' ltac:(lra)) as QW.
 assert (RCount:INR R<=1048576) by (pose proof (le_INR R (R*W2) ltac:(unfold W2;nia));lra).
 assert (WCount:INR W2<=1048576) by (pose proof (le_INR W2 (R*W2) ltac:(unfold R;nia));lra).
 pose proof (pos_INR R);pose proof (pos_INR W2).
 (* stage 4: one column *)
 assert (Column:forall c,(c<W2)%nat->policy_word (softmax_t T L R W2 x c)
   ((1-fp32_u)^R'*(softmax_scaled_low L T'*policy_sum R (fun r=>DP (r*W2+c)%nat)))
   ((1+fp32_u)^R'*(softmax_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)))
   ((1+fp32_u)^R'*(INR R*A4)) /\
   policy_sum R (fun r=>DP (r*W2+c)%nat)<=policy_sum R (fun r=>UP (r*W2+c)%nat) /\
   policy_sum R (fun r=>UP (r*W2+c)%nat)<=INR R*1048576).
 { intros c Cc.
   assert (Index:forall r,(r<R)%nat->(r*W2+c<R*W2)%nat) by (intros;nia).
   assert (Terms:forall r,(r<S R')%nat->policy_word (softmax_scaled T L R W2 x (r*W2+c)%nat)
     (softmax_scaled_low L T'*DP (r*W2+c)%nat) (softmax_scaled_high L T'*UP (r*W2+c)%nat) A4).
   { intros r Rr;exact (softmax_scaled_word T' L' R' W2' x (r*W2+c)%nat Finite High Absolute Count Grow (Index r Rr)). }
   assert (SumU:policy_sum R (fun r=>UP (r*W2+c)%nat)<=INR R*1048576)
    by (apply policy_sum_bounded;intros r Rr;apply UBound;apply Index;exact Rr).
   assert (SumDU:policy_sum R (fun r=>DP (r*W2+c)%nat)<=policy_sum R (fun r=>UP (r*W2+c)%nat))
    by (apply policy_sum_le;intros r Rr;apply UBound;apply Index;exact Rr).
   split;[|split;assumption].
   pose proof (policy_fold_add_zero_word R' (fun r=>softmax_scaled T L R W2 x (r*W2+c)%nat)
    (fun r=>softmax_scaled_low L T'*DP (r*W2+c)%nat) (fun r=>softmax_scaled_high L T'*UP (r*W2+c)%nat)
    (fun _=>A4) Terms) as Fold.
   fold R in Fold;rewrite !policy_sum_scale,policy_sum_const in Fold.
   unfold softmax_t;apply Fold.
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const.
   assert (softmax_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)<=3*(INR R*1048576)).
   { apply Rmult_le_compat;[lra|apply policy_sum_nonneg;intros r Rr;pose proof (DPos (r*W2+c)%nat);
      pose proof (UBound _ (Index r Rr));lra|lra|lra]. }
   assert (0<=softmax_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)).
   { apply Rmult_le_pos;[lra|apply policy_sum_nonneg;intros r Rr;pose proof (DPos (r*W2+c)%nat);
      pose proof (UBound _ (Index r Rr));lra]. }
   assert ((1+fp32_u)^R'*(softmax_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)+INR R*A4)<=
    2*(3*(1048576*1048576)+1048576*4)) by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 (* stage 5 *)
 set (SD:=fun c=>policy_sum R (fun r=>DP (r*W2+c)%nat)).
 set (SU:=fun c=>policy_sum R (fun r=>UP (r*W2+c)%nat)).
 set (KL:=(1-fp32_u)^R'*softmax_scaled_low L T').
 set (KH:=(1+fp32_u)^R'*softmax_scaled_high L T').
 set (AT:=(1+fp32_u)^R'*(INR R*A4)).
 assert (Terms:forall c,(c<S W2')%nat->policy_word (softmax_t T L R W2 x c) (KL*SD c) (KH*SU c) AT).
 { intros c Cc;destruct (Column c Cc) as [Word _].
   eapply policy_word_weaken;[exact Word| | |].
   - unfold KL,SD;split;[|right;ring].
     apply Rmult_le_pos;[apply Rmult_le_pos;lra|apply policy_sum_nonneg;intros;apply DPos].
   - unfold KH,SU;right;ring.
   - unfold AT;lra. }
 assert (Overflow:(1+fp32_u)^W2'*policy_sum (S W2') (fun c=>KH*SU c+AT)<=policy_overflow).
 { assert (KHRange:0<=KH<=6) by (unfold KH;split;[apply Rmult_le_pos;lra|apply Rle_trans with (2*3);[apply Rmult_le_compat;lra|lra]]).
   assert (ATRange:0<=AT<=2*(INR R*4)) by (unfold AT;assert (0<=INR R*A4<=INR R*4) by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat_l;lra]);split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]).
   assert (Each:forall c,(c<S W2')%nat->KH*SU c+AT<=INR R*(6*1048576+8)).
   { intros c Cc;unfold SU;destruct (Column c Cc) as [_ [_ Mass]].
     assert (0<=policy_sum R (fun r=>UP (r*W2+c)%nat)) by (apply policy_sum_nonneg;intros r Rr;
      pose proof (DPos (r*W2+c)%nat);pose proof (UBound (r*W2+c)%nat ltac:(nia));lra).
     assert (KH*policy_sum R (fun r=>UP (r*W2+c)%nat)<=6*(INR R*1048576)) by (apply Rmult_le_compat;lra).
     nra. }
   pose proof (policy_sum_bounded (S W2') (fun c=>KH*SU c+AT) _ Each) as Total.
   fold W2 in Total|-*.
   assert (INR W2*(INR R*(6*1048576+8))<=1048576*(6*1048576+8)).
   { rewrite <-Rmult_assoc,<-mult_INR,Nat.mul_comm;apply Rmult_le_compat_r;lra. }
   assert (0<=policy_sum W2 (fun c=>KH*SU c+AT)) by (apply policy_sum_nonneg;intros c Cc;
    destruct (Column c Cc) as [_ [_ _]];unfold SU;
    assert (0<=policy_sum R (fun r=>UP (r*W2+c)%nat)) by (apply policy_sum_nonneg;intros r Rr;
     pose proof (DPos (r*W2+c)%nat);pose proof (UBound (r*W2+c)%nat ltac:(nia));lra);nra).
   assert ((1+fp32_u)^W2'*policy_sum W2 (fun c=>KH*SU c+AT)<=2*(1048576*(6*1048576+8)))
    by (apply Rmult_le_compat;lra).
   unfold policy_overflow;lra. }
 pose proof (policy_fold_add_zero_word W2' (softmax_t T L R W2 x) (fun c=>KL*SD c) (fun c=>KH*SU c) (fun _=>AT)
  Terms Overflow) as Fold.
 fold W2 in Fold;rewrite !policy_sum_scale,policy_sum_const in Fold.
 assert (Rows:forall w,policy_sum W2 (fun c=>policy_sum R (fun r=>softmax_packet w L C (r*W2+c)%nat T))=
  policy_sum (softmax_width T L R W2) w) by (intros w;unfold C;apply softmax_reindex).
 unfold SD,SU,DP,UP in Fold;rewrite !Rows in Fold.
 unfold softmax_total,softmax_sum_low,softmax_sum_high,softmax_sum_absolute.
 change (Nat.pred W2) with W2';change (Nat.pred R) with R';change (Nat.pred T) with T';fold A4.
 eapply policy_word_weaken;[exact Fold| | |].
 - unfold KL;split;[|right;ring].
   apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|].
   apply policy_sum_nonneg;intros;left;apply exp_pos.
 - unfold KH;right;ring.
 - unfold AT;right;ring.
Qed.

(** ** Stage 6 and the source bound *)
Definition softmax_output_absolute sl :=
 (1+fp32_u)*(policy_exp_floor*((1+fp32_u)/sl)+policy_tiny*(1+policy_exp_relative)+policy_exp_floor*policy_tiny)+
 policy_tiny.

(** The final product against the exact softmax [exp d / Z], from the
    envelopes of the output exponential and of the reciprocal. *)
Theorem softmax_output_real : forall Z d Y sl sh aY relative absolute,
 1<=Z -> d<=0 -> 0<sl -> 0<sh -> 0<=aY ->
 Y<=(1+fp32_u)*((1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))+aY ->
 (1-fp32_u)*((1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))-aY<=Y ->
 (1+fp32_u)^2*(1+policy_exp_relative)/sl-1<=relative ->
 1-(1-fp32_u)^2*(1-policy_exp_relative)/sh<=relative ->
 (1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))+aY<=absolute ->
 (1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)+aY<=absolute ->
 Rabs (Y-exp d/Z)<=relative*(exp d/Z)+absolute.
Proof.
 intros Z d Y sl sh aY relative absolute Mass Negative SL SH AY Upper Lower R1 R2 A1 A2.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 set (K:=(1+fp32_u)^2*(1+policy_exp_relative)/sl) in *.
 set (K':=(1-fp32_u)^2*(1-policy_exp_relative)/sh) in *.
 set (y:=exp d/Z).
 assert (KPos:0<=K) by (unfold K;apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 assert (K'Pos:0<=K') by (unfold K';apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 assert (YPos:0<=y) by (unfold y;apply Rmult_le_pos;[left;apply exp_pos|left;apply Rinv_0_lt_compat;lra]).
 pose proof (exp_pos 1) as EPos.
 set (delta:=fp32_u/((1-fp32_u)*exp 1)) in *.
 assert (DeltaPos:0<=delta) by (unfold delta;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 pose proof (policy_weight_upper_excess fp32_u d ltac:(lra) Negative) as Excess;fold delta in Excess.
 pose proof (policy_weight_lower_deficit fp32_u d ltac:(lra) Negative) as Deficit.
 assert (UpperForm:(1+fp32_u)*((1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))=
  K*(exp ((1-fp32_u)*d)/Z)) by (unfold K;field;lra).
 assert (LowerForm:(1-fp32_u)*((1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))=
  K'*(exp ((1+fp32_u)*d)/Z)) by (unfold K';field;lra).
 rewrite UpperForm in Upper;rewrite LowerForm in Lower.
 assert (Over:exp ((1-fp32_u)*d)/Z<=y+delta).
 { unfold y;apply Rle_trans with ((exp d+delta)/Z).
   - apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|lra].
   - unfold Rdiv;rewrite Rmult_plus_distr_r;apply Rplus_le_compat_l.
     rewrite <-(Rmult_1_r delta) at 2;apply Rmult_le_compat_l;[lra|].
     rewrite <-Rinv_1;apply Rinv_le_contravar;lra. }
 assert (Under:y-fp32_u/exp 1<=exp ((1+fp32_u)*d)/Z).
 { unfold y;apply Rle_trans with ((exp d-fp32_u/exp 1)/Z).
   - unfold Rdiv;rewrite Rmult_minus_distr_r;apply Rplus_le_compat_l,Ropp_le_contravar.
     rewrite <-(Rmult_1_r (fp32_u*/exp 1)) at 2;apply Rmult_le_compat_l.
     + apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra].
     + rewrite <-Rinv_1;apply Rinv_le_contravar;lra.
   - apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|lra]. }
 assert (KOver:K*(exp ((1-fp32_u)*d)/Z)<=K*y+K*delta) by (rewrite <-Rmult_plus_distr_l;apply Rmult_le_compat_l;lra).
 assert (KUnder:K'*y-K'*(fp32_u/exp 1)<=K'*(exp ((1+fp32_u)*d)/Z))
  by (rewrite <-Rmult_minus_distr_l;apply Rmult_le_compat_l;lra).
 assert (Rel1:K*y-y<=relative*y) by (replace (K*y-y) with ((K-1)*y) by ring;apply Rmult_le_compat_r;lra).
 assert (Rel2:y-K'*y<=relative*y) by (replace (y-K'*y) with ((1-K')*y) by ring;apply Rmult_le_compat_r;lra).
 apply Rabs_le;split;lra.
Qed.

Lemma softmax_exact_shift : forall W (x:nat->Z) i mu,0<policy_sum W (fun j=>exp (fp32_word_real (x j))) ->
 softmax_exact W x i=exp (fp32_word_real (x i)-mu)/policy_sum W (fun j=>exp (fp32_word_real (x j)-mu)).
Proof.
 intros W x i mu Positive;unfold softmax_exact.
 assert (Shift:policy_sum W (fun j=>exp (fp32_word_real (x j)-mu))=
  exp (-mu)*policy_sum W (fun j=>exp (fp32_word_real (x j)))).
 { rewrite <-policy_sum_scale;apply policy_sum_ext;intros j _;unfold Rminus;rewrite exp_plus;ring. }
 rewrite Shift;unfold Rminus;rewrite exp_plus;pose proof (exp_pos (-mu));field;lra.
Qed.

Theorem softmax_generic_bound : forall T' L' R' W2' kappa relative absolute x i,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 let sl:=softmax_sum_low L R W2 T'*exp (-(fp32_u*kappa))-softmax_sum_absolute L R W2 T in
 let sh:=softmax_sum_high L R W2 T'*exp (fp32_u*kappa)+softmax_sum_absolute L R W2 T in
 softmax_high L T'<=2 -> softmax_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (1+fp32_u)^R<=2 -> (1+fp32_u)^W2<=2 -> INR (R*W2)<=1048576 ->
 INR (softmax_width T L R W2)<=exp kappa -> 1/2<=sl -> sh<=2 ->
 (1+fp32_u)^2*(1+policy_exp_relative)/sl-1<=relative ->
 1-(1-fp32_u)^2*(1-policy_exp_relative)/sh<=relative ->
 (1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))+softmax_output_absolute sl<=absolute ->
 (1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)+softmax_output_absolute sl<=absolute ->
 softmax_row_finite (softmax_width T L R W2) x -> (i<softmax_width T L R W2)%nat ->
 policy_finite (softmax_output T L R W2 x i) /\
 Rabs (fp32_word_real (softmax_output T L R W2 x i)-softmax_exact (softmax_width T L R W2) x i)<=
  relative*softmax_exact (softmax_width T L R W2) x i+absolute.
Proof.
 intros T' L' R' W2' kappa relative absolute x i T L R W2 sl sh High Absolute Count Grow GrowR GrowW Combine
  Width SL SH R1 R2 A1 A2 Finite I.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 set (W:=softmax_width T L R W2) in *.
 destruct (softmax_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [_ [Below [k [K Attained]]]]].
 fold T L R W2 W in MF,Below,K,Attained.
 set (Mword:=softmax_maximum T L R W2 x) in *.
 set (M:=fp32_word_real Mword) in *.
 set (Z:=policy_sum W (fun j=>exp (fp32_word_real (x j)-M))).
 assert (ZPos:forall j,(j<W)%nat->0<=exp (fp32_word_real (x j)-M)) by (intros;left;apply exp_pos).
 assert (Mass:1<=Z).
 { unfold Z;pose proof (policy_sum_term W (fun j=>exp (fp32_word_real (x j)-M)) k K ZPos) as Term.
   cbn beta in Term;rewrite Attained,Rminus_diag,exp_0 in Term;exact Term. }
 pose proof (softmax_total_word T' L' R' W2' x Finite High Absolute Count Grow GrowR GrowW Combine) as Total.
 fold T L R W2 W Mword M in Total.
 set (D:=policy_sum W (softmax_lower_weight x M)) in Total.
 set (U:=policy_sum W (softmax_upper_weight x M)) in Total.
 assert (UBound:U<=exp (fp32_u*kappa)*Z).
 { exact (policy_upper_average W (fun j=>fp32_word_real (x j)-M) fp32_u kappa ltac:(lra) Width Mass). }
 assert (DBound:exp (-(fp32_u*kappa))*Z<=D).
 { exact (policy_lower_average W (fun j=>fp32_word_real (x j)-M) fp32_u kappa ltac:(lra) Width Mass). }
 set (LoS:=softmax_sum_low L R W2 T') in *.
 set (HiS:=softmax_sum_high L R W2 T') in *.
 set (AS:=softmax_sum_absolute L R W2 T) in *.
 pose proof (policy_word_nonneg _ _ _ _ Total) as [SPos [[LoPos LoHi] AsPos]].
 assert (LoSPos:0<=LoS).
 { destruct (Rle_lt_dec 0 LoS) as [P|N];[exact P|exfalso].
   assert (0<=D) by (unfold D;apply policy_sum_nonneg;intros;left;apply exp_pos).
   pose proof (exp_pos (-(fp32_u*kappa)));unfold sl in SL;nra. }
 assert (HiSPos:0<=HiS).
 { assert (0<=U) by (unfold U;apply policy_sum_nonneg;intros;left;apply exp_pos).
   destruct (Rle_lt_dec 0 HiS) as [P|N];[exact P|exfalso].
   assert (0<D) by (pose proof (exp_pos (-(fp32_u*kappa)));nra).
   assert (D<=U) by (unfold D,U;apply policy_sum_le;intros j J;apply softmax_lower_le_upper;apply Below;exact J).
   nra. }
 assert (Away:Z*sl<=LoS*D-AS).
 { unfold sl;assert (AS<=AS*Z) by nra.
   assert (LoS*(exp (-(fp32_u*kappa))*Z)<=LoS*D) by (apply Rmult_le_compat_l;lra).
   nra. }
 assert (Near:HiS*U+AS<=Z*sh).
 { unfold sh;assert (AS<=AS*Z) by nra.
   assert (HiS*U<=HiS*(exp (fp32_u*kappa)*Z)) by (apply Rmult_le_compat_l;lra).
   nra. }
 assert (SPosAway:0<LoS*D-AS) by nra.
 assert (InvBound:/(LoS*D-AS)<=policy_overflow).
 { apply Rle_trans with 2;[|unfold policy_overflow;lra].
   rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;[lra|nra]. }
 pose proof (policy_word_reciprocal _ _ _ _ Total SPosAway InvBound) as Inverse.
 fold (softmax_inverse T L R W2 x) in Inverse.
 destruct (policy_subtract_exp (x i) Mword (Finite i I) MF (Below i I)) as [EF [EP [ELo EHi]]].
 fold M in ELo,EHi.
 set (d:=fp32_word_real (x i)-M) in *.
 assert (DNeg:d<=0) by (unfold d;pose proof (Below i I);lra).
 pose proof (exp_pos ((1+fp32_u)*d)) as EL;pose proof (exp_pos ((1-fp32_u)*d)) as EH.
 assert (EOrder:exp ((1+fp32_u)*d)<=exp ((1-fp32_u)*d)) by (apply policy_exp_monotone;nra).
 assert (EOne:exp ((1-fp32_u)*d)<=1) by (apply softmax_exp_le_one;nra).
 assert (Exponential:policy_word (policy_exp (policy_subtract (x i) Mword))
   ((1-policy_exp_relative)*exp ((1+fp32_u)*d)) ((1+policy_exp_relative)*exp ((1-fp32_u)*d)) policy_exp_floor)
  by (split;[exact EF|repeat split;nra]).
 assert (ZSL:1/2<=Z*sl) by nra.
 assert (InvHigh:(1+fp32_u)/(LoS*D-AS)<=(1+fp32_u)/(Z*sl)).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;lra]. }
 assert (InvHighSl:(1+fp32_u)/(Z*sl)<=(1+fp32_u)/sl).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;nra]. }
 assert (InvLow:(1-fp32_u)/(Z*sh)<=(1-fp32_u)/(HiS*U+AS)).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;[|lra]].
   assert (0<D) by (pose proof (exp_pos (-(fp32_u*kappa)));nra).
   assert (D<=U) by (unfold D,U;apply policy_sum_le;intros j J;apply softmax_lower_le_upper;apply Below;exact J).
   nra. }
 assert (InvSize:(1+fp32_u)/(LoS*D-AS)+policy_tiny<=3).
 { assert ((1+fp32_u)/sl<=2*(1+fp32_u)) by (unfold Rdiv;rewrite Rmult_comm;apply Rmult_le_compat_r;[lra|
    rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra]).
   lra. }
 assert (ProductBound:((1+policy_exp_relative)*exp ((1-fp32_u)*d)+policy_exp_floor)*
   ((1+fp32_u)/(LoS*D-AS)+policy_tiny)<=policy_overflow).
 { assert (0<=(1+fp32_u)/(LoS*D-AS)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (((1+policy_exp_relative)*exp ((1-fp32_u)*d)+policy_exp_floor)*((1+fp32_u)/(LoS*D-AS)+policy_tiny)<=2*3)
    by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 pose proof (policy_word_multiply _ _ _ _ _ _ _ _ Exponential Inverse ProductBound) as Output.
 fold (softmax_output T L R W2 x i) in Output.
 destruct Output as [OF [_ [OA [ORange _]]]].
 change (softmax_output T L R W2 x i) with
  (policy_multiply (policy_exp (policy_subtract (x i) Mword)) (softmax_inverse T L R W2 x)).
 split;[exact OF|].
 assert (WPos:0<policy_sum W (fun j=>exp (fp32_word_real (x j)))).
 { apply Rlt_le_trans with (exp (fp32_word_real (x k)));[apply exp_pos|].
   apply (policy_sum_term W (fun j=>exp (fp32_word_real (x j))) k K);intros;left;apply exp_pos. }
 rewrite (softmax_exact_shift W x i M WPos);fold Z;fold d.
 set (aY:=(1+fp32_u)*(policy_exp_floor*((1+fp32_u)/(LoS*D-AS))+policy_tiny*((1+policy_exp_relative)*exp ((1-fp32_u)*d))+
   policy_exp_floor*policy_tiny)+policy_tiny) in ORange.
 assert (AYBound:0<=aY<=softmax_output_absolute sl).
 { unfold aY,softmax_output_absolute.
   assert (0<=(1+fp32_u)/(LoS*D-AS)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (policy_exp_floor*((1+fp32_u)/(LoS*D-AS))<=policy_exp_floor*((1+fp32_u)/sl))
    by (apply Rmult_le_compat_l;lra).
   assert (policy_tiny*((1+policy_exp_relative)*exp ((1-fp32_u)*d))<=policy_tiny*(1+policy_exp_relative))
    by (apply Rmult_le_compat_l;nra).
   assert (0<=policy_exp_floor*((1+fp32_u)/(LoS*D-AS))) by (apply Rmult_le_pos;lra).
   assert (0<=policy_tiny*((1+policy_exp_relative)*exp ((1-fp32_u)*d))) by (apply Rmult_le_pos;nra).
   assert (0<=policy_exp_floor*policy_tiny) by nra.
   split;nra. }
 apply (softmax_output_real Z d _ sl sh (softmax_output_absolute sl) relative absolute Mass DNeg
  ltac:(lra) ltac:(nra) ltac:(lra)).
 - destruct ORange as [_ Hi].
   assert ((1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(LoS*D-AS))<=
    (1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl))) by (apply Rmult_le_compat_l;nra).
   assert ((1+fp32_u)*((1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(LoS*D-AS)))<=
    (1+fp32_u)*((1+policy_exp_relative)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))) by (apply Rmult_le_compat_l;lra).
   lra.
 - destruct ORange as [Lo _].
   assert (0<=(1-fp32_u)/(Z*sh)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
   assert ((1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh))<=
    (1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(HiS*U+AS))) by (apply Rmult_le_compat_l;nra).
   assert ((1-fp32_u)*((1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))<=
    (1-fp32_u)*((1-policy_exp_relative)*exp ((1+fp32_u)*d)*((1-fp32_u)/(HiS*U+AS)))) by (apply Rmult_le_compat_l;lra).
   lra.
 - exact R1.
 - exact R2.
 - exact A1.
 - exact A2.
Qed.

(** ** The original tree [(16, 16, 24, 64)] *)
Lemma softmax_factor_upper : forall a b m n,0<=a -> 0<=b -> INR m*a+INR n*b<1 ->
 (1+a)^m*(1+b)^n<=/(1-(INR m*a+INR n*b)).
Proof.
 intros a b m n A B Small.
 pose proof (policy_pow_upper a m A);pose proof (policy_pow_upper b n B).
 pose proof (policy_pow_ge_one a m A);pose proof (policy_pow_ge_one b n B).
 apply Rle_trans with (exp (INR m*a)*exp (INR n*b));[apply Rmult_le_compat;lra|].
 rewrite <-exp_plus;apply policy_exp_small_upper;pose proof (pos_INR m);pose proof (pos_INR n);nra.
Qed.
Lemma softmax_factor_lower : forall a b m n,0<=a<=1 -> 0<=b<=1 ->
 1-(INR m*a+INR n*b)<=(1-a)^m*(1-b)^n.
Proof.
 intros a b m n A B.
 pose proof (policy_pow_lower a m A);pose proof (policy_pow_lower b n B).
 pose proof (policy_pow_lower_range a m A);pose proof (policy_pow_lower_range b n B).
 pose proof (pos_INR m);pose proof (pos_INR n).
 assert (0<=INR m*a) by nra;assert (0<=INR n*b) by nra.
 destruct (Rle_lt_dec (INR m*a) 1);destruct (Rle_lt_dec (INR n*b) 1).
 - apply Rle_trans with ((1-INR m*a)*(1-INR n*b));[nra|apply Rmult_le_compat;lra].
 - assert (0<=(1-a)^m*(1-b)^n) by nra;lra.
 - assert (0<=(1-a)^m*(1-b)^n) by nra;lra.
 - assert (0<=(1-a)^m*(1-b)^n) by nra;lra.
Qed.
Lemma softmax_div_le : forall a b c,0<b -> a<=c*b -> a/b<=c.
Proof. intros a b c B Order;unfold Rdiv;apply Rmult_le_reg_r with b;[lra|];rewrite Rmult_assoc,Rinv_l;lra. Qed.
Lemma softmax_le_div : forall a b c,0<b -> c*b<=a -> c<=a/b.
Proof. intros a b c B Order;unfold Rdiv;apply Rmult_le_reg_r with b;[lra|];rewrite Rmult_assoc,Rinv_l;lra. Qed.
Lemma softmax_exp_one_lower : 27182/10000<=exp 1.
Proof.
 pose proof (exp_polynomial_lower 1 8 ltac:(lra)) as Lower.
 eapply Rle_trans;[|exact Lower].
 unfold exp_polynomial,exp_term;cbn [sum_f_R0 pow].
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma softmax_inr : forall n,INR n=IZR (Z.of_nat n).
Proof. exact INR_IZR_INZ. Qed.
Lemma softmax_original_width : INR (softmax_width 16 16 24 64)=393216.
Proof. unfold softmax_width,softmax_columns;rewrite !mult_INR,!softmax_inr;cbn;ring. Qed.
Lemma softmax_original_count : INR (softmax_width 16 16 24 64)<=exp 13.
Proof.
 rewrite softmax_original_width;replace 13 with (INR 13*1) by (rewrite softmax_inr;cbn;ring).
 rewrite exp_natural_multiple;pose proof softmax_exp_one_lower.
 apply Rle_trans with ((27182/10000)^13);[cbn;lra|].
 apply pow_incr;lra.
Qed.
Lemma softmax_absolute_closed : forall L T k,
 softmax_absolute L T k<=INR (S k)*softmax_input L T*softmax_gain L^k.
Proof.
 intros L T k;pose proof (softmax_gain_ge_one L) as G;pose proof (softmax_input_nonneg L T) as I.
 induction k as [|k IH];cbn [softmax_absolute].
 - cbn;lra.
 - pose proof (policy_pow_ge_one (softmax_gain L-1) k ltac:(lra)) as P.
   replace (1+(softmax_gain L-1)) with (softmax_gain L) in P by ring.
   rewrite S_INR;cbn [pow].
   assert (softmax_gain L*softmax_absolute L T k<=softmax_gain L*(INR (S k)*softmax_input L T*softmax_gain L^k))
    by (apply Rmult_le_compat_l;lra).
   assert (softmax_input L T<=softmax_input L T*(softmax_gain L*softmax_gain L^k)).
   { rewrite <-(Rmult_1_r (softmax_input L T)) at 1;apply Rmult_le_compat_l;[lra|nra]. }
   rewrite S_INR in *;nra.
Qed.
Lemma softmax_inr_value : forall n z,Z.of_nat n=z -> INR n=IZR z.
Proof. intros n z Value;rewrite softmax_inr,Value;reflexivity. Qed.
Lemma softmax_original_pow : forall n,(n<=400)%nat->(1+fp32_u)^n<=2.
Proof.
 intros n N;pose proof softmax_constants as [[U0 U1] _].
 pose proof (policy_pow_upper fp32_u n ltac:(lra)) as P.
 pose proof (le_INR n 400 N) as NI;rewrite (softmax_inr_value 400 400 eq_refl) in NI.
 pose proof (pos_INR n).
 assert (Small:0<=INR n*fp32_u<=400*fp32_u) by (split;nra).
 rewrite fp32_u_value in *.
 pose proof (policy_exp_small_upper (INR n*/16777216) ltac:(lra)) as E.
 apply Rle_trans with (/(1-INR n*/16777216));[lra|].
 rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra.
Qed.
Lemma softmax_original_high : softmax_high 16 15<=2.
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_high.
 pose proof (softmax_factor_upper policy_exp_relative fp32_u 16 (15+16*16) ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value 16 16 eq_refl),(softmax_inr_value (15+16*16) 271 eq_refl) in F.
 unfold policy_exp_relative in *;rewrite fp32_u_value in *.
 specialize (F ltac:(lra)).
 eapply Rle_trans;[exact F|].
 rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra.
Qed.
Lemma softmax_original_gain : softmax_gain 16^15<=2.
Proof.
 unfold softmax_gain;rewrite Rpow_mult_distr,<-pow_mult.
 pose proof softmax_constants as [[U0 U1] [_ [[B0 B1] [E0 E1]]]].
 pose proof (softmax_factor_upper fp32_u (policy_exp_relative+policy_exp_floor) (17*15) 15 ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value (17*15) 255 eq_refl),(softmax_inr_value 15 15 eq_refl) in F.
 replace (1+(policy_exp_relative+policy_exp_floor)) with (1+policy_exp_relative+policy_exp_floor) in F by ring.
 unfold policy_exp_relative in *;rewrite fp32_u_value,policy_exp_floor_value in *.
 specialize (F ltac:(lra)).
 eapply Rle_trans;[exact F|].
 rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra.
Qed.
Lemma softmax_original_input : softmax_input 16 16<=2*(1100*policy_exp_floor).
Proof.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 unfold softmax_input;rewrite (softmax_inr_value (16*16) 256 eq_refl),(softmax_inr_value 16 16 eq_refl).
 pose proof (softmax_original_pow 16 ltac:(lia)) as P;pose proof (policy_pow_ge_one fp32_u 16 ltac:(lra)).
 assert (Tiny:policy_tiny<=policy_exp_floor) by (rewrite policy_tiny_value,policy_exp_floor_value;lra).
 apply Rmult_le_compat;[lra| |lra|].
 - assert (0<=policy_exp_floor*(2*256)) by nra;assert (0<=(1+fp32_u)*(policy_exp_floor*(2*256))) by nra;lra.
 - assert ((1+fp32_u)*(policy_exp_floor*(2*256))<=2*(policy_exp_floor*(2*256))) by nra;lra.
Qed.
Lemma softmax_original_absolute : softmax_absolute 16 16 15<=1/1000000000000000000000000000000.
Proof.
 eapply Rle_trans;[apply softmax_absolute_closed|].
 rewrite (softmax_inr_value 16 16 eq_refl).
 pose proof softmax_original_gain;pose proof softmax_original_input;pose proof (softmax_input_nonneg 16 16).
 pose proof (policy_pow_ge_one (softmax_gain 16-1) 15 ltac:(pose proof (softmax_gain_ge_one 16);lra)) as G.
 replace (1+(softmax_gain 16-1)) with (softmax_gain 16) in G by ring.
 apply Rle_trans with (16*(2*(1100*policy_exp_floor))*2).
 - apply Rmult_le_compat;[nra|lra|apply Rmult_le_compat_l;lra|lra].
 - rewrite policy_exp_floor_value;lra.
Qed.
Lemma softmax_original_sum_absolute : softmax_sum_absolute 16 24 64 16<=1/10000000000000000000000000.
Proof.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 unfold softmax_sum_absolute;cbn [Nat.pred].
 rewrite (softmax_inr_value 64 64 eq_refl),(softmax_inr_value 24 24 eq_refl).
 pose proof (softmax_original_pow 63 ltac:(lia));pose proof (softmax_original_pow 23 ltac:(lia)).
 pose proof (policy_pow_ge_one fp32_u 63 ltac:(lra));pose proof (policy_pow_ge_one fp32_u 23 ltac:(lra)).
 assert (Term:0<=softmax_term_absolute 16 16 15<=1/100000000000000000000000000000).
 { unfold softmax_term_absolute;rewrite (softmax_inr_value (16*16) 256 eq_refl).
   pose proof softmax_original_absolute;pose proof (softmax_absolute_nonneg 16 16 15).
   assert (0<=softmax_absolute 16 16 15*(1+policy_exp_relative+policy_exp_floor)<=
    1/1000000000000000000000000000000*2)
    by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]).
   rewrite policy_exp_floor_value,policy_tiny_value,fp32_u_value in *;split;lra. }
 assert (Inner:0<=(1+fp32_u)^23*(24*softmax_term_absolute 16 16 15)<=2*(24/100000000000000000000000000000))
  by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]).
 assert (0<=64*((1+fp32_u)^23*(24*softmax_term_absolute 16 16 15))) by lra.
 apply Rle_trans with (2*(64*(2*(24/100000000000000000000000000000))));[apply Rmult_le_compat;lra|lra].
Qed.
Lemma softmax_output_factors : 0<=(1-fp32_u)^2*(1-policy_exp_relative)<=1 /\ 0<=(1+fp32_u)^2*(1+policy_exp_relative).
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 cbn [pow];rewrite !Rmult_1_r;split;[split|];nra.
Qed.
Lemma softmax_factor_shape : forall a b:R,b^63*(b^23*(b*(a*(a^16*b^271))))=a^17*b^358.
Proof. intros a b;ring. Qed.
Lemma softmax_original_sum_low : 1-(17*policy_exp_relative+358*fp32_u)<=softmax_sum_low 16 24 64 15.
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_sum_low,softmax_scaled_low,softmax_low;cbn [Nat.pred].
 replace (15+16*S 15)%nat with 271%nat by reflexivity.
 set (a:=1-policy_exp_relative);set (b:=1-fp32_u).
 rewrite (softmax_factor_shape a b).
 unfold a,b;pose proof (softmax_factor_lower policy_exp_relative fp32_u 17 358 ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value 17 17 eq_refl),(softmax_inr_value 358 358 eq_refl) in F;exact F.
Qed.
Lemma softmax_original_sum_high : softmax_sum_high 16 24 64 15*(1-(17*policy_exp_relative+358*fp32_u))<=1.
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_sum_high,softmax_scaled_high,softmax_high;cbn [Nat.pred].
 replace (15+16*S 15)%nat with 271%nat by reflexivity.
 set (a:=1+policy_exp_relative);set (b:=1+fp32_u).
 rewrite (softmax_factor_shape a b).
 unfold a,b;pose proof (softmax_factor_upper policy_exp_relative fp32_u 17 358 ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value 17 17 eq_refl),(softmax_inr_value 358 358 eq_refl) in F.
 unfold policy_exp_relative in *;rewrite fp32_u_value in *.
 specialize (F ltac:(lra)).
 assert (Positive:0<1-(17*/1048576+358*/16777216)) by lra.
 apply Rmult_le_compat_r with (r:=1-(17*/1048576+358*/16777216)) in F;[|lra].
 rewrite Rinv_l in F by lra;exact F.
Qed.
Lemma softmax_original_kappa : exp (fp32_u*13)*(1-fp32_u*13)<=1 /\ 1-fp32_u*13<=exp (-(fp32_u*13)).
Proof.
 pose proof softmax_constants as [[U0 U1] _].
 split;[|apply policy_exp_lower_linear].
 pose proof (policy_exp_small_upper (fp32_u*13) ltac:(lra)) as E.
 apply Rmult_le_compat_r with (r:=1-fp32_u*13) in E;[|lra].
 rewrite Rinv_l in E by lra;exact E.
Qed.

(** The written policy, proved: every output of a finite row of the original
    tree is within [3.95e-5 * y_i + 2.2e-8] of the exact softmax. *)
Theorem softmax_online_bound : forall x i,
 softmax_row_finite (softmax_width 16 16 24 64) x -> (i<softmax_width 16 16 24 64)%nat ->
 policy_finite (softmax_output 16 16 24 64 x i) /\
 Rabs (fp32_word_real (softmax_output 16 16 24 64 x i)-softmax_exact (softmax_width 16 16 24 64) x i)<=
  395/10000000*softmax_exact (softmax_width 16 16 24 64) x i+22/1000000000.
Proof.
 intros x i Finite I.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 pose proof softmax_original_sum_low as SLow;pose proof softmax_original_sum_high as SHigh.
 pose proof softmax_original_sum_absolute as SAbs.
 destruct softmax_original_kappa as [KUp KLow].
 set (LoS:=softmax_sum_low 16 24 64 15) in *;set (HiS:=softmax_sum_high 16 24 64 15) in *.
 set (AS:=softmax_sum_absolute 16 24 64 16) in *.
 assert (ASPos:0<=AS).
 { unfold AS,softmax_sum_absolute;cbn [Nat.pred];destruct (softmax_term_absolute_range 16 16 15
    ltac:(pose proof softmax_original_absolute;lra) ltac:(rewrite (softmax_inr_value (16*16) 256 eq_refl);lra))
    as [TA0 TA1].
   pose proof (policy_pow_ge_one fp32_u 63 ltac:(lra));pose proof (policy_pow_ge_one fp32_u 23 ltac:(lra)).
   pose proof (pos_INR 64);pose proof (pos_INR 24).
   apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]]]. }
 set (a:=17*policy_exp_relative+358*fp32_u) in *.
 assert (AValue:a=17*/1048576+358*/16777216) by (unfold a,policy_exp_relative;rewrite fp32_u_value;ring).
 set (sl:=LoS*exp (-(fp32_u*13))-AS).
 set (sh:=HiS*exp (fp32_u*13)+AS).
 assert (SL:(1-a)*(1-fp32_u*13)-1/10000000000000000000000000<=sl).
 { unfold sl;assert ((1-a)*(1-fp32_u*13)<=LoS*exp (-(fp32_u*13))).
   { apply Rmult_le_compat;[rewrite AValue;lra|rewrite fp32_u_value;lra|exact SLow|exact KLow]. }
   lra. }
 assert (SH:sh*((1-a)*(1-fp32_u*13))<=1+1/10000000000000000000000000).
 { unfold sh.
   assert (HiS*exp (fp32_u*13)*((1-a)*(1-fp32_u*13))=(HiS*(1-a))*(exp (fp32_u*13)*(1-fp32_u*13))) by ring.
   assert (0<=HiS*(1-a)) by (pose proof (exp_pos (fp32_u*13));
    assert (0<=HiS) by (unfold HiS,softmax_sum_high,softmax_scaled_high;
      pose proof (softmax_high_ge_one 16 15);pose proof (policy_pow_ge_one fp32_u (Nat.pred 64) ltac:(lra));
      pose proof (policy_pow_ge_one fp32_u (Nat.pred 24) ltac:(lra));
      apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]]]);
    apply Rmult_le_pos;[lra|rewrite AValue;lra]).
   assert ((HiS*(1-a))*(exp (fp32_u*13)*(1-fp32_u*13))<=1*1) by
    (apply Rmult_le_compat;[lra|pose proof (exp_pos (fp32_u*13));apply Rmult_le_pos;[lra|rewrite fp32_u_value;lra]|
     exact SHigh|exact KUp]).
   assert (AS*((1-a)*(1-fp32_u*13))<=AS*1) by (apply Rmult_le_compat_l;[lra|rewrite AValue,fp32_u_value;lra]).
   rewrite Rmult_plus_distr_r;lra. }
 assert (Mid:0<(1-a)*(1-fp32_u*13)) by (rewrite AValue,fp32_u_value;lra).
 assert (SLHalf:1/2<=sl) by (rewrite AValue,fp32_u_value in SL;lra).
 assert (SHOne:1<=sh).
 { unfold sh.
   assert (1<=HiS) by (unfold HiS,softmax_sum_high,softmax_scaled_high;cbn [Nat.pred];
     pose proof (softmax_high_ge_one 16 15);pose proof (policy_pow_ge_one fp32_u 63 ltac:(lra));
     pose proof (policy_pow_ge_one fp32_u 23 ltac:(lra));destruct (softmax_front (softmax_high 16 15)
      ltac:(pose proof softmax_original_high;pose proof (softmax_high_ge_one 16 15);lra)) as [_ F];
     apply Rle_trans with (1*(1*1));[lra|apply Rmult_le_compat;[lra|lra|lra|apply Rmult_le_compat;nra]]).
   assert (1<=exp (fp32_u*13)) by (rewrite <-exp_0;apply policy_exp_monotone;nra).
   assert (1*1<=HiS*exp (fp32_u*13)) by (apply Rmult_le_compat;lra).
   lra. }
 assert (SH2:sh<=2).
 { apply Rmult_le_reg_r with ((1-a)*(1-fp32_u*13));[exact Mid|].
   rewrite AValue,fp32_u_value in *;lra. }
 pose proof softmax_exp_one_lower as EOne.
 pose proof (exp_pos 1) as EPos.
 assert (Rel1:(1+fp32_u)^2*(1+policy_exp_relative)/sl-1<=395/10000000).
 { assert ((1+fp32_u)^2*(1+policy_exp_relative)/sl<=1+395/10000000);[|lra].
   apply softmax_div_le;[lra|].
   apply Rle_trans with ((1+395/10000000)*((1-a)*(1-fp32_u*13)-1/10000000000000000000000000)).
   - cbn [pow];rewrite AValue;unfold policy_exp_relative;rewrite fp32_u_value;lra.
   - apply Rmult_le_compat_l;lra. }
 assert (Rel2:1-(1-fp32_u)^2*(1-policy_exp_relative)/sh<=395/10000000).
 { assert (1-395/10000000<=(1-fp32_u)^2*(1-policy_exp_relative)/sh);[|lra].
   apply softmax_le_div;[lra|].
   apply Rmult_le_reg_r with ((1-a)*(1-fp32_u*13));[exact Mid|].
   apply Rle_trans with ((1-395/10000000)*(1+1/10000000000000000000000000)).
   - rewrite Rmult_assoc;apply Rmult_le_compat_l;lra.
   - cbn [pow];rewrite AValue;unfold policy_exp_relative;rewrite fp32_u_value;lra. }
 assert (Delta:fp32_u/((1-fp32_u)*exp 1)*((1-fp32_u)*(27182/10000))<=fp32_u).
 { replace (fp32_u/((1-fp32_u)*exp 1)*((1-fp32_u)*(27182/10000))) with (fp32_u*((27182/10000)/exp 1)) by (field;split;lra).
   apply Rle_trans with (fp32_u*1);[apply Rmult_le_compat_l;[lra|apply softmax_div_le;lra]|lra]. }
 assert (DeltaPos:0<=fp32_u/((1-fp32_u)*exp 1)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 assert (Out:softmax_output_absolute sl<=1/1000000000000000000000000000000).
 { unfold softmax_output_absolute.
   assert ((1+fp32_u)/sl<=2*(1+fp32_u)) by (apply softmax_div_le;[lra|apply Rle_trans with (2*(1+fp32_u)*(1/2));[lra|apply Rmult_le_compat_l;lra]]).
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (policy_exp_floor*((1+fp32_u)/sl)<=policy_exp_floor*(2*(1+fp32_u))) by (apply Rmult_le_compat_l;lra).
   rewrite policy_exp_floor_value,policy_tiny_value,fp32_u_value in *;unfold policy_exp_relative;lra. }
 assert (OutPos:0<=softmax_output_absolute sl).
 { unfold softmax_output_absolute.
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (0<=policy_exp_floor*((1+fp32_u)/sl)) by (apply Rmult_le_pos;lra).
   assert (0<=policy_exp_floor*policy_tiny) by (apply Rmult_le_pos;lra).
   assert (0<=policy_tiny*(1+policy_exp_relative)) by (apply Rmult_le_pos;lra).
   assert (Sum0:0<=policy_exp_floor*((1+fp32_u)/sl)+policy_tiny*(1+policy_exp_relative)+policy_exp_floor*policy_tiny) by lra.
   pose proof (Rmult_le_pos (1+fp32_u) _ ltac:(lra) Sum0);lra. }
 assert (KBound:0<=(1+fp32_u)^2*(1+policy_exp_relative)/sl<=1+395/10000000)
  by (split;[unfold Rdiv;apply Rmult_le_pos;[exact (proj2 softmax_output_factors)|left;apply Rinv_0_lt_compat;lra]|lra]).
 assert (Abs1:(1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))+softmax_output_absolute sl<=
  22/1000000000).
 { assert ((1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))<=
    (1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))) by (apply Rmult_le_compat_r;lra).
   assert ((1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))*((1-fp32_u)*(27182/10000))<=(1+395/10000000)*fp32_u)
    by (rewrite Rmult_assoc;apply Rmult_le_compat_l;lra).
   assert ((1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))<=21929/1000000000000) by
    (apply Rmult_le_reg_r with ((1-fp32_u)*(27182/10000));[rewrite fp32_u_value;lra|
     rewrite fp32_u_value in *;lra]).
   lra. }
 assert (Abs2:(1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)+softmax_output_absolute sl<=22/1000000000).
 { assert (K':0<=(1-fp32_u)^2*(1-policy_exp_relative)/sh<=1).
   { split;[unfold Rdiv;apply Rmult_le_pos;[exact (proj1 (proj1 softmax_output_factors))|left;apply Rinv_0_lt_compat;lra]|].
     apply softmax_div_le;[lra|pose proof (proj2 (proj1 softmax_output_factors));lra]. }
   assert (0<=fp32_u/exp 1) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert ((1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)<=1*(fp32_u/exp 1)) by (apply Rmult_le_compat_r;lra).
   assert (fp32_u/exp 1*(27182/10000)<=fp32_u).
   { replace (fp32_u/exp 1*(27182/10000)) with (fp32_u*((27182/10000)/exp 1)) by (field;lra).
     apply Rle_trans with (fp32_u*1);[apply Rmult_le_compat_l;[lra|apply softmax_div_le;lra]|lra]. }
   assert (fp32_u/exp 1<=21929/1000000000000) by
    (apply Rmult_le_reg_r with (27182/10000);[lra|rewrite fp32_u_value in *;lra]).
   lra. }
 exact (softmax_generic_bound 15 15 23 63 13 (395/10000000) (22/1000000000) x i softmax_original_high
  ltac:(pose proof softmax_original_absolute;lra) ltac:(rewrite (softmax_inr_value (16*16) 256 eq_refl);lra)
  (softmax_original_pow 17 ltac:(lia)) (softmax_original_pow 24 ltac:(lia)) (softmax_original_pow 64 ltac:(lia))
  ltac:(rewrite (softmax_inr_value (24*64) 1536 eq_refl);lra) softmax_original_count SLHalf SH2 Rel1 Rel2 Abs1 Abs2
  Finite I).
Qed.


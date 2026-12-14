(** * The online-partials row softmax [online-partials-approx/v1] for every tree (#1061, generalizing #418).
    [online_output T L R W2 x i] is the six-stage source of [bench/problems/kernelbench_softmax/online]
    on one row, operation by operation, for the tree [(steps, lanes, rows2, width2) = (T, L, R, W2)]:
    a row has [T * C] words, [C = R * W2 * L]. The definitions are the ones of the #418 model
    ([Kcert.Policies.kernelbench_softmax.online.NumericalPolicy.softmax_output], equal by
    [reflexivity] in that package's [PassBridge.v]), renamed [online_*] and placed in the numerics layer
    so the [loop.online_softmax] pass (numerics/registry) can state its refinement.

    The proof is the #418 proof: the stage-1 packet invariant ([online_partial_invariant]), whose
    inductive step is the reusable [rescaled_step] of RescaledSum.v; the exact attained maximum
    ([online_maximum_exact]); the stage-4/5 row sum bracket ([online_total_word]); then the normalize
    stage of RowTail.v. [online_softmax_bound] closes the conditions for every tree whose load
    [online_load = K eps + A u + u kappa + 2^-50] is at most [1/4], where [K = T + 1] exponentials and
    [A = (W2 - 1) + (R - 1) + 1 + (T - 1) + L T] roundings lie on a term's path to the row sum. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingExpApproximation FloatingApproxRounding PolicySums PolicyOperations
 PolicySelection PolicyBracket PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail.
Import ListNotations.
Open Scope R_scope.

(** ** The six source stages on one row *)
(** Stage 1, one step of one packet: [m' = max(m, x_0..x_{L-1})],
    [f = (m' <= m) ? 1 : exp(m - m')], [s' = ((s*f) + t_0) + ... + t_{L-1}] with
    [t_l = (x_l <= -inf) ? +0 : exp(x_l - m')]. *)
Definition online_term (v next:Z) :=
 if policy_compare FloatOrderedLessEqual v policy_negative_infinity then 0%Z
 else policy_exp (policy_subtract v next).
Definition online_rescale (m next:Z) :=
 if policy_compare FloatOrderedLessEqual next m then policy_one else policy_exp (policy_subtract m next).
Definition online_step L (lane:nat->Z) (state:Z*Z) :=
 let next:=policy_max_fold (fst state) L lane in
 (next,policy_fold_add (policy_multiply (snd state) (online_rescale (fst state) next)) L
   (fun l=>online_term (lane l) next)).
Fixpoint online_partial L C (x:nat->Z) p k :=
 match k with O=>(policy_negative_infinity,0%Z)
 | S j=>online_step L (fun l=>x (j*C+p*L+l)%nat) (online_partial L C x p j) end.
Definition online_columns L R W2 := (R*W2*L)%nat.
Definition online_width T L R W2 := (T*online_columns L R W2)%nat.
Definition online_pm T L R W2 x p := fst (online_partial L (online_columns L R W2) x p T).
Definition online_ps T L R W2 x p := snd (online_partial L (online_columns L R W2) x p T).
(** Stages 2 and 3: ordered maxima of the [[rows2, width2]] view of the packet maxima. *)
Definition online_q T L R W2 x c :=
 policy_max_fold policy_negative_infinity R (fun r=>online_pm T L R W2 x (r*W2+c)%nat).
Definition online_maximum T L R W2 x := policy_max_fold policy_negative_infinity W2 (online_q T L R W2 x).
(** Stages 4 and 5: [acc + ps_j * exp(pm_j - M)] over rows from [+0], the row
    fold from [+0], and the strict division [1 / S]. *)
Definition online_scaled T L R W2 x j :=
 policy_multiply (online_ps T L R W2 x j)
  (policy_exp (policy_subtract (online_pm T L R W2 x j) (online_maximum T L R W2 x))).
Definition online_t T L R W2 x c := policy_fold_add 0%Z R (fun r=>online_scaled T L R W2 x (r*W2+c)%nat).
Definition online_total T L R W2 x := policy_fold_add 0%Z W2 (online_t T L R W2 x).
Definition online_inverse T L R W2 x := policy_divide policy_one (online_total T L R W2 x).
(** Stage 6: [y_i = exp(x_i - M) * inverse]. *)
Definition online_output T L R W2 x i :=
 policy_multiply (policy_exp (policy_subtract (x i) (online_maximum T L R W2 x))) (online_inverse T L R W2 x).
(** The exact real softmax of the row. *)

(** ** Envelopes of the packet partial sums *)
Definition online_upper_weight (x:nat->Z) mu i := exp ((1-fp32_u)*(fp32_word_real (x i)-mu)).
Definition online_lower_weight (x:nat->Z) mu i := exp ((1+fp32_u)*(fp32_word_real (x i)-mu)).
Definition online_packet (w:nat->R) L C p k := policy_sum k (fun j=>policy_sum L (fun l=>w (j*C+p*L+l)%nat)).
(** Factors after [S k] steps: [S k] exponentials, [k] rescale products and
    [L * S k] additions on every path. *)
Definition online_high L k := (1+policy_exp_relative)^(S k)*(1+fp32_u)^(k+L*S k).
Definition online_low L k := (1-policy_exp_relative)^(S k)*(1-fp32_u)^(k+L*S k).
Definition online_gain L := (1+fp32_u)^(S L)*(1+policy_exp_relative+policy_exp_floor).
Definition online_input L T :=
 (1+fp32_u)^L*((1+fp32_u)*(policy_exp_floor*(2*INR (L*T)))+policy_tiny+INR L*policy_exp_floor).
Fixpoint online_absolute L T k :=
 match k with O=>online_input L T | S j=>online_gain L*online_absolute L T j+online_input L T end.

Lemma online_constants : 0<fp32_u<1/1000 /\ 0<policy_tiny<1/1000 /\ 0<policy_exp_floor<1/1000 /\
 0<policy_exp_relative<1/1000.
Proof.
 rewrite fp32_u_value,policy_tiny_value,policy_exp_floor_value;unfold policy_exp_relative;lra.
Qed.
Lemma online_exp_le_one : forall y,y<=0 -> exp y<=1.
Proof. intros y Negative;rewrite <-exp_0;apply policy_exp_monotone;exact Negative. Qed.
Lemma online_front : forall h,0<=h<=2 ->
 0<=(1+fp32_u)*((1+policy_exp_relative)*h)<=3 /\ h<=(1+fp32_u)*((1+policy_exp_relative)*h).
Proof.
 intros h Range;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 assert (1<=(1+fp32_u)*(1+policy_exp_relative)<=3/2) by (split;nra).
 replace ((1+fp32_u)*((1+policy_exp_relative)*h)) with ((1+fp32_u)*(1+policy_exp_relative)*h) by ring.
 split;[split;nra|nra].
Qed.
Lemma online_packet_shift : forall c (x:nat->Z) mu nu L C p k,
 online_packet (fun i=>exp (c*(fp32_word_real (x i)-mu))) L C p k*exp (c*(mu-nu))=
 online_packet (fun i=>exp (c*(fp32_word_real (x i)-nu))) L C p k.
Proof.
 intros c x mu nu L C p k;unfold online_packet;rewrite Rmult_comm,<-policy_sum_scale.
 apply policy_sum_ext;intros j _;rewrite <-policy_sum_scale;apply policy_sum_ext;intros l _.
 rewrite Rmult_comm,policy_weight_telescope;reflexivity.
Qed.
Lemma online_lower_shift : forall (x:nat->Z) mu nu L C p k,
 online_packet (online_lower_weight x mu) L C p k*exp ((1+fp32_u)*(mu-nu))=
 online_packet (online_lower_weight x nu) L C p k.
Proof. intros;unfold online_lower_weight;apply online_packet_shift. Qed.
Lemma online_upper_shift : forall (x:nat->Z) mu nu L C p k,
 online_packet (online_upper_weight x mu) L C p k*exp ((1-fp32_u)*(mu-nu))=
 online_packet (online_upper_weight x nu) L C p k.
Proof. intros;unfold online_upper_weight;apply online_packet_shift. Qed.
Lemma online_packet_nonneg : forall w L C p k,(forall i,0<=w i) -> 0<=online_packet w L C p k.
Proof.
 intros w L C p k Positive;unfold online_packet;apply policy_sum_nonneg;intros;apply policy_sum_nonneg;intros;apply Positive.
Qed.
Lemma online_packet_bounded : forall (x:nat->Z) mu L C p k,
 (forall j l,(j<k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu) ->
 online_packet (online_upper_weight x mu) L C p k<=INR k*INR L.
Proof.
 intros x mu L C p k Below;unfold online_packet.
 apply policy_sum_bounded;intros j Range.
 rewrite <-(Rmult_1_r (INR L));apply policy_sum_bounded;intros l Lane.
 unfold online_upper_weight;apply online_exp_le_one.
 pose proof (Below j l Range Lane);destruct online_constants as [[U0 U1] _];nra.
Qed.
Lemma online_lower_le_upper : forall (x:nat->Z) mu i,fp32_word_real (x i)<=mu ->
 online_lower_weight x mu i<=online_upper_weight x mu i.
Proof.
 intros x mu i Below;unfold online_lower_weight,online_upper_weight;apply policy_exp_monotone.
 destruct online_constants as [[U0 U1] _];nra.
Qed.
Lemma online_packet_lower_le_upper : forall (x:nat->Z) mu L C p k,
 (forall j l,(j<k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu) ->
 online_packet (online_lower_weight x mu) L C p k<=online_packet (online_upper_weight x mu) L C p k.
Proof.
 intros x mu L C p k Below;unfold online_packet;apply policy_sum_le;intros j Range;apply policy_sum_le;intros l Lane.
 apply online_lower_le_upper;apply Below;assumption.
Qed.

Lemma online_low_range : forall L k,0<=online_low L k<=1.
Proof.
 intros L k;unfold online_low;pose proof online_constants as [U [_ [_ E]]].
 pose proof (policy_pow_lower_range policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_lower_range fp32_u (k+L*S k) ltac:(lra));nra.
Qed.
Lemma online_high_ge_one : forall L k,1<=online_high L k.
Proof.
 intros L k;unfold online_high;pose proof online_constants as [U [_ [_ E]]].
 pose proof (policy_pow_ge_one policy_exp_relative (S k) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (k+L*S k) ltac:(lra));nra.
Qed.
Lemma online_high_monotone : forall L j k,(j<=k)%nat -> online_high L j<=online_high L k.
Proof.
 intros L j k Order;unfold online_high;pose proof online_constants as [U [_ [_ E]]].
 pose proof (policy_pow_monotone policy_exp_relative (S j) (S k) ltac:(lra) ltac:(lia)).
 pose proof (policy_pow_monotone fp32_u (j+L*S j) (k+L*S k) ltac:(lra) ltac:(nia)).
 pose proof (policy_pow_ge_one policy_exp_relative (S j) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (j+L*S j) ltac:(lra)).
 apply Rmult_le_compat;lra.
Qed.
Lemma online_gain_ge_one : forall L,1<=online_gain L.
Proof.
 intros L;unfold online_gain;pose proof online_constants as [U [_ [B E]]].
 pose proof (policy_pow_ge_one fp32_u (S L) ltac:(lra));nra.
Qed.
Lemma online_input_nonneg : forall L T,0<=online_input L T.
Proof.
 intros L T;unfold online_input;pose proof online_constants as [U [V [B E]]].
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra));pose proof (pos_INR (L*T));pose proof (pos_INR L).
 apply Rmult_le_pos;[lra|].
 assert (0<=policy_exp_floor*(2*INR (L*T))) by nra;assert (0<=INR L*policy_exp_floor) by nra;nra.
Qed.
Lemma online_absolute_nonneg : forall L T k,0<=online_absolute L T k.
Proof.
 intros L T k;induction k as [|k IH];cbn [online_absolute];pose proof (online_input_nonneg L T);
  [lra|pose proof (online_gain_ge_one L);nra].
Qed.
Lemma online_absolute_monotone : forall L T j k,(j<=k)%nat -> online_absolute L T j<=online_absolute L T k.
Proof.
 intros L T j k Order;induction Order as [|k Order IH];[lra|cbn [online_absolute]].
 pose proof (online_gain_ge_one L);pose proof (online_input_nonneg L T);pose proof (online_absolute_nonneg L T k);nra.
Qed.

(** The lane terms of one step against the new maximum [next]. *)
Lemma online_term_finite : forall v next,policy_finite v -> policy_finite next ->
 online_term v next=policy_exp (policy_subtract v next).
Proof.
 intros v next V N;unfold online_term;rewrite policy_compare_above_negative_infinity by exact V;reflexivity.
Qed.
Lemma online_lanes : forall L (lane:nat->Z) next r lo hi a,
 policy_finite next -> (forall l,(l<L)%nat->policy_finite (lane l) /\ fp32_word_real (lane l)<=fp32_word_real next) ->
 policy_word r lo hi a -> (1+fp32_u)^L*(hi+a+INR L*3)<=policy_overflow ->
 policy_word (policy_fold_add r L (fun l=>online_term (lane l) next))
  ((1-fp32_u)^L*(lo+(1-policy_exp_relative)*
    policy_sum L (fun l=>exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))))
  ((1+fp32_u)^L*(hi+(1+policy_exp_relative)*
    policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))))
  ((1+fp32_u)^L*(a+INR L*policy_exp_floor)).
Proof.
 intros L lane next r lo hi a N Lanes Acc Bound.
 pose proof online_constants as [U [V [B E]]].
 assert (Terms:forall l,(l<L)%nat->policy_word (online_term (lane l) next)
  ((1-policy_exp_relative)*exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))
  ((1+policy_exp_relative)*exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))) policy_exp_floor).
 { intros l Range;destruct (Lanes l Range) as [F Below].
   rewrite online_term_finite by assumption.
   destruct (policy_subtract_exp _ _ F N Below) as [G [P [Lo Hi]]].
   pose proof (exp_pos ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))).
   assert (exp ((1+fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))<=
    exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next))) by (apply policy_exp_monotone;nra).
   split;[exact G|repeat split;nra]. }
 assert (Sum:forall c d,policy_sum L (fun l=>c*exp (d*(fp32_word_real (lane l)-fp32_word_real next)))=
  c*policy_sum L (fun l=>exp (d*(fp32_word_real (lane l)-fp32_word_real next)))) by (intros;apply policy_sum_scale).
 pose proof (policy_fold_add_word L r lo hi a (fun l=>online_term (lane l) next) _ _ (fun _=>policy_exp_floor)
  Acc Terms) as Fold.
 rewrite !Sum,policy_sum_const in Fold;apply Fold.
 rewrite policy_sum_plus,Sum,policy_sum_const.
 assert (Weights:policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))<=INR L*1).
 { apply policy_sum_bounded;intros l Range;apply online_exp_le_one.
   destruct (Lanes l Range);nra. }
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra));pose proof (pos_INR L).
 assert (hi+a+((1+policy_exp_relative)*policy_sum L (fun l=>exp ((1-fp32_u)*(fp32_word_real (lane l)-fp32_word_real next)))
  +INR L*policy_exp_floor)<=hi+a+INR L*3) by nra.
 eapply Rle_trans;[|exact Bound];apply Rmult_le_compat_l;lra.
Qed.

(** ** Stage 1: the online maximum and rescaled sum of one packet *)
Lemma online_multiply_zero : policy_multiply 0%Z 0%Z=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma online_packet_succ : forall w L C p k,
 online_packet w L C p (S k)=online_packet w L C p k+policy_sum L (fun l=>w (k*C+p*L+l)%nat).
Proof. reflexivity. Qed.
Lemma online_low_succ : forall L k,
 online_low L (S k)=(1-fp32_u)^L*((1-fp32_u)*((1-policy_exp_relative)*online_low L k)) /\
 online_low L (S k)<=(1-fp32_u)^L*(1-policy_exp_relative).
Proof.
 intros L k;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold online_low;replace (S k+L*S (S k))%nat with (L+S (k+L*S k))%nat by lia.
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
Lemma online_high_succ : forall L k,
 online_high L (S k)=(1+fp32_u)^L*((1+fp32_u)*((1+policy_exp_relative)*online_high L k)) /\
 (1+fp32_u)^L*(1+policy_exp_relative)<=online_high L (S k).
Proof.
 intros L k;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold online_high;replace (S k+L*S (S k))%nat with (L+S (k+L*S k))%nat by lia.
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
Lemma online_count_bound : forall L T k,(k<=T)%nat -> INR k*INR L<=INR (L*T).
Proof. intros L T k Order;rewrite <-mult_INR;apply le_INR;nia. Qed.

Theorem online_partial_invariant : forall T L C x p k,
 (0<L)%nat -> (k<T)%nat ->
 (forall j l,(j<=k)%nat->(l<L)%nat->policy_finite (x (j*C+p*L+l)%nat)) ->
 online_high L (Nat.pred T)<=2 -> online_absolute L T (Nat.pred T)<=1 -> INR (L*T)<=1048576 ->
 (1+fp32_u)^(S L)<=2 ->
 policy_finite (fst (online_partial L C x p (S k))) /\
 (forall j l,(j<=k)%nat->(l<L)%nat->
   fp32_word_real (x (j*C+p*L+l)%nat)<=fp32_word_real (fst (online_partial L C x p (S k)))) /\
 (exists j l,(j<=k)%nat /\ (l<L)%nat /\
   fp32_word_real (x (j*C+p*L+l)%nat)=fp32_word_real (fst (online_partial L C x p (S k)))) /\
 policy_word (snd (online_partial L C x p (S k)))
  (online_low L k*online_packet (online_lower_weight x (fp32_word_real (fst (online_partial L C x p (S k)))))
    L C p (S k))
  (online_high L k*online_packet (online_upper_weight x (fp32_word_real (fst (online_partial L C x p (S k)))))
    L C p (S k))
  (online_absolute L T k).
Proof.
 intros T L C x p k Lanes Steps Finite High Absolute Count Grow.
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 assert (GrowL:(1+fp32_u)^L<=2).
 { pose proof (policy_pow_monotone fp32_u L (S L) ltac:(lra) ltac:(lia));lra. }
 pose proof (policy_pow_ge_one fp32_u L ltac:(lra)) as GrowL1.
 assert (LCount:INR L<=INR (L*T)) by (apply le_INR;nia).
 pose proof (pos_INR L) as LPos.
 assert (Overflow:2*(2*1048576+2+1048576*3)<=policy_overflow) by (unfold policy_overflow;lra).
 revert Steps Finite;induction k as [|k IH];intros Steps Finite.
 - cbn [online_partial];unfold online_step;cbn [fst snd].
   set (lane:=fun l=>x (0*C+p*L+l)%nat).
   assert (LaneFinite:forall l,(l<L)%nat->policy_finite (lane l)) by (intros l R;apply Finite;lia).
   destruct (policy_max_fold_negative_infinity L lane Lanes LaneFinite) as [NF [Upper [l0 [L0 Attained]]]].
   set (next:=policy_max_fold policy_negative_infinity L lane) in *.
   assert (Rescale:online_rescale policy_negative_infinity next=0%Z).
   { unfold online_rescale;rewrite policy_compare_above_negative_infinity by exact NF;cbn.
     rewrite policy_subtract_from_negative_infinity by exact NF;apply policy_exp_negative_infinity. }
   rewrite Rescale,online_multiply_zero.
   destruct policy_zero_finite as [Z0 ZV].
   pose proof (policy_word_exact 0%Z Z0 ltac:(rewrite ZV;lra)) as Zero;rewrite ZV in Zero.
   pose proof (online_lanes L lane next 0%Z 0 0 0 NF
    ltac:(intros l R;split;[apply LaneFinite;exact R|apply Upper;exact R]) Zero ltac:(nra)) as Sum.
   split;[exact NF|split;[|split]].
   + intros j l J R;replace j with 0%nat by lia;apply Upper;exact R.
   + exists 0%nat,l0;split;[lia|split;[exact L0|symmetry;exact Attained]].
   + eapply policy_word_weaken;[exact Sum| | |].
     * unfold online_low,online_packet,online_lower_weight;cbn [policy_sum].
       replace (0+L*1)%nat with L by lia;rewrite pow_1.
       set (Sigma:=policy_sum L (fun l=>exp ((1+fp32_u)*(fp32_word_real (x (0*C+p*L+l)%nat)-fp32_word_real next)))).
       assert (0<=Sigma) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
       pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
       split;[apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra]|right;unfold lane,Sigma;ring].
     * unfold online_high,online_packet,online_upper_weight;cbn [policy_sum].
       replace (0+L*1)%nat with L by lia;rewrite pow_1;unfold lane;cbn beta;lra.
     * cbn [online_absolute];unfold online_input.
       assert (0<=(1+fp32_u)*(policy_exp_floor*(2*INR (L*T)))+policy_tiny) by (pose proof (pos_INR (L*T));assert (0<=policy_exp_floor*(2*INR (L*T))) by (apply Rmult_le_pos;lra);pose proof (Rmult_le_pos (1+fp32_u) _ ltac:(lra) H0);lra).
       apply Rmult_le_compat_l;lra.
 - change (online_partial L C x p (S (S k))) with
    (online_step L (fun l=>x (S k*C+p*L+l)%nat) (online_partial L C x p (S k))).
   destruct (IH ltac:(lia) ltac:(intros j l J R;apply Finite;[lia|exact R])) as [MF [Below [Seen Partial]]].
   set (state:=online_partial L C x p (S k)) in *.
   set (mu:=fp32_word_real (fst state)) in *.
   unfold online_step;cbn [fst snd].
   set (lane:=fun l=>x (S k*C+p*L+l)%nat).
   assert (LaneFinite:forall l,(l<L)%nat->policy_finite (lane l)) by (intros l R;apply Finite;lia).
   destruct (policy_max_fold_finite L (fst state) lane MF LaneFinite) as [NF [Grows [Upper Attained]]].
   set (next:=policy_max_fold (fst state) L lane) in *.
   set (nu:=fp32_word_real next) in *;fold mu in Grows.
   assert (HighK:online_high L k<=2) by (pose proof (online_high_monotone L k (Nat.pred T) ltac:(lia));lra).
   assert (AbsK:online_absolute L T k<=1) by (pose proof (online_absolute_monotone L T k (Nat.pred T) ltac:(lia));lra).
   pose proof (online_absolute_nonneg L T k) as AbsPos.
   pose proof (online_high_ge_one L k) as HighPos.
   pose proof (online_low_range L k) as LowRange.
   assert (BelowMu:forall j l,(j<S k)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu)
    by (intros j l J R;apply Below;[lia|exact R]).
   pose proof (online_packet_bounded x mu L C p (S k) BelowMu) as Mass.
   pose proof (online_count_bound L T (S k) ltac:(lia)) as MassCount.
   set (D:=online_packet (online_lower_weight x mu) L C p (S k)) in *.
   set (U:=online_packet (online_upper_weight x mu) L C p (S k)) in *.
   assert (UPos:0<=U) by (apply online_packet_nonneg;intros;left;apply exp_pos).
   assert (DPos:0<=D) by (apply online_packet_nonneg;intros;left;apply exp_pos).
   assert (HiS:online_high L k*U<=2*1048576) by (apply Rmult_le_compat;lra).
   pose proof (pos_INR (L*T)) as CountPos.
   assert (FloorCount:0<=policy_exp_floor*(2*INR (L*T))<=1).
   { rewrite policy_exp_floor_value;split;[apply Rmult_le_pos;lra|lra]. }
   (* the reusable step of RescaledSum.v *)
   assert (Factor:rescaled_exp_word (online_rescale (fst state) next) (mu-nu) policy_exp_relative).
   { unfold online_rescale;destruct (policy_compare FloatOrderedLessEqual next (fst state)) eqn:Same.
     - apply (proj1 (policy_less_equal_real _ _ NF MF)) in Same.
       replace (mu-nu) with 0 by (unfold nu,mu in *;lra).
       apply rescaled_one_word;lra.
     - exact (rescaled_exp_contract policy_exp policy_exp_relative (fst state) next approx_exp_contract MF NF Grows). }
   assert (Terms:forall l,(l<L)%nat->fp32_word_real (lane l)<=nu /\
     rescaled_exp_word (online_term (lane l) next) (fp32_word_real (lane l)-nu) policy_exp_relative).
   { intros l R;split;[apply Upper;exact R|].
     rewrite online_term_finite by (exact (LaneFinite l R)||exact NF).
     exact (rescaled_exp_contract policy_exp policy_exp_relative (lane l) next approx_exp_contract (LaneFinite l R) NF
      (Upper l R)). }
   assert (MuNu:mu-nu<=0) by lra.
   destruct (rescaled_weight_order (mu-nu) MuNu) as [[FL FO] F1].
   assert (FactorSize:(1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor<=2) by nra.
   assert (ProductRoom:(online_high L k*U+online_absolute L T k)*
     ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor)<=policy_overflow).
   { assert ((online_high L k*U+online_absolute L T k)*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))+policy_exp_floor)<=
      (2*1048576+1)*2) by (apply Rmult_le_compat;nra).
     unfold policy_overflow;lra. }
   set (aP:=rescaled_product_absolute (online_absolute L T k) (online_high L k*U) policy_exp_relative mu nu).
   assert (aPBound:0<=aP<=(1+fp32_u)*(online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+
     policy_exp_floor*(2*INR (L*T)))+policy_tiny).
   { unfold aP,rescaled_product_absolute.
     assert (online_absolute L T k*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))<=
      online_absolute L T k*(1+policy_exp_relative)) by (apply Rmult_le_compat_l;nra).
     assert (0<=online_absolute L T k*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))) by (apply Rmult_le_pos;nra).
     assert (policy_exp_floor*(online_high L k*U)<=policy_exp_floor*(2*INR (L*T))).
     { apply Rmult_le_compat_l;[lra|].
       apply Rle_trans with (2*(INR (S k)*INR L));[apply Rmult_le_compat;lra|lra]. }
     assert (0<=policy_exp_floor*(online_high L k*U)) by (apply Rmult_le_pos;nra).
     assert (0<=online_absolute L T k*policy_exp_floor) by (apply Rmult_le_pos;lra).
     set (inner:=online_absolute L T k*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))+
       policy_exp_floor*(online_high L k*U)+online_absolute L T k*policy_exp_floor).
     assert (Inner:0<=inner<=online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+
       policy_exp_floor*(2*INR (L*T))) by (unfold inner;split;nra).
     assert ((1+fp32_u)*inner<=(1+fp32_u)*(online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+
       policy_exp_floor*(2*INR (L*T)))) by (apply Rmult_le_compat_l;lra).
     assert (0<=(1+fp32_u)*inner) by (apply Rmult_le_pos;lra).
     split;lra. }
   assert (Terms0:policy_sum L (fun l=>(1+policy_exp_relative)*rescaled_upper (fp32_word_real (lane l)) nu+policy_exp_floor)<=
     INR L*3).
   { apply policy_sum_bounded;intros l R;unfold rescaled_upper.
     destruct (rescaled_weight_order (fp32_word_real (lane l)-nu) ltac:(pose proof (Upper l R);lra)) as [_ W1].
     nra. }
   assert (Terms0':0<=policy_sum L (fun l=>(1+policy_exp_relative)*rescaled_upper (fp32_word_real (lane l)) nu+
     policy_exp_floor)).
   { apply policy_sum_nonneg;intros l R;unfold rescaled_upper;pose proof (exp_pos ((1-fp32_u)*(fp32_word_real (lane l)-nu)));nra. }
   assert (FoldRoom:(1+fp32_u)^L*((1+fp32_u)*(online_high L k*U*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu))))+aP+
     policy_sum L (fun l=>(1+policy_exp_relative)*rescaled_upper (fp32_word_real (lane l)) nu+policy_exp_floor))<=
     policy_overflow).
   { set (Y:=online_high L k*U*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-nu)))).
     set (Sg:=policy_sum L (fun l=>(1+policy_exp_relative)*rescaled_upper (fp32_word_real (lane l)) nu+policy_exp_floor)) in *.
     assert (Y0:0<=Y) by (unfold Y;apply Rmult_le_pos;nra).
     assert (Y1:Y<=2*1048576*2) by (unfold Y;apply Rmult_le_compat;nra).
     assert (online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)<=1*2) by (apply Rmult_le_compat;lra).
     assert ((1+fp32_u)*(online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+policy_exp_floor*(2*INR (L*T)))<=
      2*(2+1)) by (apply Rmult_le_compat;[lra|nra|lra|lra]).
     assert (aP<=7) by (rewrite policy_tiny_value in *;lra).
     assert (INR L*3<=1048576*3) by lra.
     assert (UY0:0<=(1+fp32_u)*Y) by (apply Rmult_le_pos;lra).
     assert (UY1:(1+fp32_u)*Y<=2*(2*1048576*2)) by (apply Rmult_le_compat;lra).
     assert (Inner0:0<=(1+fp32_u)*Y+aP+Sg) by lra.
     assert (Inner1:(1+fp32_u)*Y+aP+Sg<=2*(2*1048576*2)+7+1048576*3) by lra.
     assert ((1+fp32_u)^L*((1+fp32_u)*Y+aP+Sg)<=2*(2*(2*1048576*2)+7+1048576*3)) by (apply Rmult_le_compat;lra).
     unfold policy_overflow;lra. }
   pose proof (rescaled_step _ _ L (fun l=>online_term (lane l) next) (fun l=>fp32_word_real (lane l)) mu nu
    policy_exp_relative (online_low L k) (online_high L k) (online_absolute L T k) D U ltac:(lra) Grows
    (proj1 LowRange) DPos Partial Factor Terms ProductRoom FoldRoom) as Sum.
   fold aP in Sum.
   change (policy_fold_add (policy_multiply (snd state) (online_rescale (fst state) next)) L
     (fun l=>online_term (lane l) next)) with
    (policy_fold_add (policy_multiply (snd state) (online_rescale (fst state) next)) L
     (fun l=>online_term (lane l) next)).
   unfold D,U in Sum;rewrite online_lower_shift,online_upper_shift in Sum.
   split;[exact NF|split;[|split]].
   + intros j l J R;destruct (Nat.eq_dec j (S k)) as [->|Other];[apply Upper;exact R|].
     pose proof (Below j l ltac:(lia) R);lra.
   + destruct Attained as [Same|[l [R Same]]].
     * destruct Seen as [j [l [J [R Value]]]];exists j,l;split;[lia|split;[exact R|]].
       fold nu;rewrite Same;exact Value.
     * exists (S k),l;split;[lia|split;[exact R|symmetry;exact Same]].
   + destruct (online_low_succ L k) as [LowStep LowBound].
     destruct (online_high_succ L k) as [HighStep HighBound].
     rewrite (online_packet_succ (online_lower_weight x nu) L C p (S k)),(online_packet_succ (online_upper_weight x nu) L C p (S k)).
     set (PD:=online_packet (online_lower_weight x nu) L C p (S k)) in *.
     set (PU:=online_packet (online_upper_weight x nu) L C p (S k)) in *.
     assert (PD0:0<=PD) by (apply online_packet_nonneg;intros;left;apply exp_pos).
     assert (PU0:0<=PU) by (apply online_packet_nonneg;intros;left;apply exp_pos).
     set (SigmaD:=policy_sum L (fun l=>online_lower_weight x nu (S k*C+p*L+l)%nat)).
     set (SigmaU:=policy_sum L (fun l=>online_upper_weight x nu (S k*C+p*L+l)%nat)).
     change (policy_sum L (fun l=>rescaled_lower (fp32_word_real (lane l)) nu)) with SigmaD in Sum.
     change (policy_sum L (fun l=>rescaled_upper (fp32_word_real (lane l)) nu)) with SigmaU in Sum.
     assert (0<=SigmaD) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
     assert (0<=SigmaU) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
     pose proof (online_low_range L (S k)).
     eapply policy_word_weaken;[exact Sum| | |].
     * split;[apply Rmult_le_pos;lra|].
       pose proof (policy_pow_lower_range fp32_u L ltac:(lra)).
       replace ((1-fp32_u)^L*((1-fp32_u)*(online_low L k*(1-policy_exp_relative))*PD+(1-policy_exp_relative)*SigmaD))
        with (online_low L (S k)*PD+(1-fp32_u)^L*(1-policy_exp_relative)*SigmaD) by (rewrite LowStep;ring).
       rewrite Rmult_plus_distr_l;apply Rplus_le_compat_l;apply Rmult_le_compat_r;lra.
     * apply Rle_trans with (online_high L (S k)*PU+(1+fp32_u)^L*(1+policy_exp_relative)*SigmaU).
       -- right;rewrite HighStep;ring.
       -- rewrite (Rmult_plus_distr_l (online_high L (S k)));apply Rplus_le_compat_l;apply Rmult_le_compat_r;lra.
     * cbn [online_absolute];unfold online_gain,online_input.
       change ((1+fp32_u)^S L) with ((1+fp32_u)*(1+fp32_u)^L).
       apply Rle_trans with ((1+fp32_u)^L*((1+fp32_u)*(online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+
        policy_exp_floor*(2*INR (L*T)))+policy_tiny+INR L*policy_exp_floor)).
       -- apply Rmult_le_compat_l;[lra|lra].
       -- right;ring.
Qed.

(** ** Row layout: element [k*C + (r*W2+c)*L + l] is lane [l] of packet
    [r*W2+c] at step [k]. *)
Definition online_row_finite W (x:nat->Z) := forall i,(i<W)%nat->policy_finite (x i).
Lemma online_index_bound : forall T L R W2 k p l,(k<T)%nat -> (p<R*W2)%nat -> (l<L)%nat ->
 (k*online_columns L R W2+p*L+l<online_width T L R W2)%nat.
Proof.
 intros T L R W2 k p l K P Lane;unfold online_width,online_columns.
 assert (p*L+l<R*W2*L)%nat by nia;assert (k*(R*W2*L)+R*W2*L<=T*(R*W2*L))%nat by nia;lia.
Qed.
Lemma online_index_decompose : forall T L R W2 i,(0<L)%nat -> (0<W2)%nat -> (0<R)%nat ->
 (i<online_width T L R W2)%nat ->
 exists k r c l,(k<T)%nat /\ (r<R)%nat /\ (c<W2)%nat /\ (l<L)%nat /\
  i=(k*online_columns L R W2+(r*W2+c)*L+l)%nat.
Proof.
 intros T L R W2 i Lanes Width Rows Range;unfold online_width,online_columns in *.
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
Theorem online_maximum_exact : forall T' L' R' W2' x,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 online_row_finite (online_width T L R W2) x ->
 online_high L T'<=2 -> online_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 policy_finite (online_maximum T L R W2 x) /\
 (forall p,(p<R*W2)%nat->policy_finite (online_pm T L R W2 x p) /\
   fp32_word_real (online_pm T L R W2 x p)<=fp32_word_real (online_maximum T L R W2 x)) /\
 (forall i,(i<online_width T L R W2)%nat->fp32_word_real (x i)<=fp32_word_real (online_maximum T L R W2 x)) /\
 (exists i,(i<online_width T L R W2)%nat /\ fp32_word_real (x i)=fp32_word_real (online_maximum T L R W2 x)).
Proof.
 intros T' L' R' W2' x T L R W2 Finite High Absolute Count Grow.
 set (C:=online_columns L R W2).
 assert (Packet:forall p,(p<R*W2)%nat->
  policy_finite (online_pm T L R W2 x p) /\
  (forall k l,(k<T)%nat->(l<L)%nat->fp32_word_real (x (k*C+p*L+l)%nat)<=fp32_word_real (online_pm T L R W2 x p)) /\
  exists k l,(k<T)%nat /\ (l<L)%nat /\ fp32_word_real (x (k*C+p*L+l)%nat)=fp32_word_real (online_pm T L R W2 x p)).
 { intros p P;unfold online_pm;fold C.
   destruct (online_partial_invariant T L C x p T' ltac:(unfold L;lia) ltac:(unfold T;lia)
    ltac:(intros j l J Lane;apply Finite;apply online_index_bound;unfold T in *;lia) High Absolute Count Grow)
    as [F [Below [[j [l [J [Lane Value]]]] _]]].
   split;[exact F|split].
   - intros k l' K Lane';apply Below;[unfold T in K;lia|exact Lane'].
   - exists j,l;split;[unfold T;lia|split;assumption]. }
 assert (Rows:forall c,(c<W2)%nat->
  policy_finite (online_q T L R W2 x c) /\
  (forall r,(r<R)%nat->fp32_word_real (online_pm T L R W2 x (r*W2+c)%nat)<=fp32_word_real (online_q T L R W2 x c)) /\
  exists r,(r<R)%nat /\ fp32_word_real (online_q T L R W2 x c)=fp32_word_real (online_pm T L R W2 x (r*W2+c)%nat)).
 { intros c Cc;unfold online_q.
   apply policy_max_fold_negative_infinity;[unfold R;lia|].
   intros r Rr;apply (Packet (r*W2+c)%nat);nia. }
 destruct (policy_max_fold_negative_infinity W2 (online_q T L R W2 x) ltac:(unfold W2;lia)
  ltac:(intros c Cc;apply (Rows c Cc))) as [MF [MUpper [c0 [C0 MValue]]]].
 fold (online_maximum T L R W2 x) in MF,MUpper,MValue.
 assert (PacketBelow:forall p,(p<R*W2)%nat->
  fp32_word_real (online_pm T L R W2 x p)<=fp32_word_real (online_maximum T L R W2 x)).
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
   destruct (online_index_decompose T L R W2 i ltac:(unfold L;lia) ltac:(unfold W2;lia) ltac:(unfold R;lia) Range)
    as [k [r [c [l [K [Rr [Cc [Lane Index]]]]]]]].
   destruct (Packet (r*W2+c)%nat ltac:(nia)) as [_ [Below _]].
   pose proof (Below k l K Lane) as B;fold C in Index;rewrite <-Index in B.
   pose proof (PacketBelow (r*W2+c)%nat ltac:(nia));lra.
 - destruct (Rows c0 C0) as [_ [_ [r0 [R0 QValue]]]].
   destruct (Packet (r0*W2+c0)%nat ltac:(nia)) as [_ [_ [k [l [K [Lane Value]]]]]].
   exists (k*C+(r0*W2+c0)*L+l)%nat;split;[apply online_index_bound;[exact K|nia|exact Lane]|].
   rewrite Value,<-QValue;symmetry;exact MValue.
Qed.

(** ** Reindexing the packet sums as the row sum *)
Lemma online_reindex : forall (w:nat->R) T L R W2,
 policy_sum W2 (fun c=>policy_sum R (fun r=>online_packet w L (online_columns L R W2) (r*W2+c)%nat T))=
 policy_sum (online_width T L R W2) w.
Proof.
 intros w T L R W2;unfold online_width,online_columns,online_packet.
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
Definition online_term_absolute L T k :=
 (1+fp32_u)*(online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)+policy_exp_floor*(2*INR (L*T)))+
 policy_tiny.
Definition online_scaled_low L k := (1-fp32_u)*((1-policy_exp_relative)*online_low L k).
Definition online_scaled_high L k := (1+fp32_u)*((1+policy_exp_relative)*online_high L k).
Definition online_sum_low L R W2 k :=
 (1-fp32_u)^(Nat.pred W2)*((1-fp32_u)^(Nat.pred R)*online_scaled_low L k).
Definition online_sum_high L R W2 k :=
 (1+fp32_u)^(Nat.pred W2)*((1+fp32_u)^(Nat.pred R)*online_scaled_high L k).
Definition online_sum_absolute L R W2 T :=
 (1+fp32_u)^(Nat.pred W2)*(INR W2*((1+fp32_u)^(Nat.pred R)*(INR R*online_term_absolute L T (Nat.pred T)))).

Lemma online_term_absolute_range : forall L T k,online_absolute L T k<=1 -> INR (L*T)<=1048576 ->
 0<=online_term_absolute L T k<=4.
Proof.
 intros L T k Absolute Count;unfold online_term_absolute.
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 pose proof (online_absolute_nonneg L T k);pose proof (pos_INR (L*T)).
 assert (0<=policy_exp_floor*(2*INR (L*T))<=1) by (rewrite policy_exp_floor_value;split;[apply Rmult_le_pos;lra|lra]).
 assert (0<=online_absolute L T k*(1+policy_exp_relative+policy_exp_floor)<=2) by (split;nra).
 split;nra.
Qed.
(** The product of a packet mass and its rescale exponential against any finite word [Mword] at or above
    the packet maximum; a schedule that selects the row maximum in another order uses its own word. *)
Theorem online_scaled_word_at : forall T' L' R' W2' x p Mword,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 online_row_finite (online_width T L R W2) x ->
 online_high L T'<=2 -> online_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (p<R*W2)%nat -> policy_finite Mword -> fp32_word_real (online_pm T L R W2 x p)<=fp32_word_real Mword ->
 policy_word (policy_multiply (online_ps T L R W2 x p) (policy_exp (policy_subtract (online_pm T L R W2 x p) Mword)))
  (online_scaled_low L T'*online_packet (online_lower_weight x (fp32_word_real Mword))
    L (online_columns L R W2) p T)
  (online_scaled_high L T'*online_packet (online_upper_weight x (fp32_word_real Mword))
    L (online_columns L R W2) p T)
  (online_term_absolute L T T').
Proof.
 intros T' L' R' W2' x p Mword T L R W2 Finite High Absolute Count Grow P MF Below.
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 set (C:=online_columns L R W2).
 destruct (online_partial_invariant T L C x p T' ltac:(unfold L;lia) ltac:(unfold T;lia)
  ltac:(intros j l J Lane;apply Finite;apply online_index_bound;unfold T in *;lia) High Absolute Count Grow)
  as [PF [Lanes [_ Partial]]].
 fold T in PF,Partial,Lanes.
 change (fst (online_partial L C x p T)) with (online_pm T L R W2 x p) in PF.
 change (fst (online_partial L C x p T)) with (online_pm T L R W2 x p) in Partial,Lanes.
 change (snd (online_partial L C x p T)) with (online_ps T L R W2 x p) in Partial.
 set (mu:=fp32_word_real (online_pm T L R W2 x p)) in *.
 set (M:=fp32_word_real Mword) in *.
 destruct (policy_subtract_exp _ _ PF MF Below) as [FF [FP [FLo FHi]]].
 fold mu M in FLo,FHi.
 pose proof (exp_pos ((1+fp32_u)*(mu-M))) as EL.
 pose proof (exp_pos ((1-fp32_u)*(mu-M))) as EH.
 assert (FactorOrder:exp ((1+fp32_u)*(mu-M))<=exp ((1-fp32_u)*(mu-M))) by (apply policy_exp_monotone;nra).
 assert (FactorOne:exp ((1-fp32_u)*(mu-M))<=1) by (apply online_exp_le_one;nra).
 assert (Factor:policy_word (policy_exp (policy_subtract (online_pm T L R W2 x p) Mword))
   ((1-policy_exp_relative)*exp ((1+fp32_u)*(mu-M))) ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M)))
   policy_exp_floor) by (split;[exact FF|repeat split;nra]).
 assert (BelowMu:forall j l,(j<T)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu)
  by (intros j l J Lane;apply Lanes;[unfold T in J;lia|exact Lane]).
 pose proof (online_packet_bounded x mu L C p T BelowMu) as Mass.
 pose proof (online_count_bound L T T ltac:(lia)) as MassCount.
 pose proof (online_high_ge_one L T') as HighPos.
 pose proof (online_absolute_nonneg L T T') as AbsPos.
 assert (UpperPos:0<=online_packet (online_upper_weight x mu) L C p T)
  by (apply online_packet_nonneg;intros;left;apply exp_pos).
 assert (HiS:online_high L T'*online_packet (online_upper_weight x mu) L C p T<=2*1048576)
  by (apply Rmult_le_compat;lra).
 assert (ProductBound:(online_high L T'*online_packet (online_upper_weight x mu) L C p T+
   online_absolute L T T')*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor)<=policy_overflow).
 { assert (0<=online_high L T'*online_packet (online_upper_weight x mu) L C p T+online_absolute L T T') by nra.
   assert ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor<=2) by nra.
   assert ((online_high L T'*online_packet (online_upper_weight x mu) L C p T+online_absolute L T T')*
    ((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M))+policy_exp_floor)<=(2*1048576+1)*2)
    by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 pose proof (policy_word_multiply _ _ _ _ _ _ _ _ Partial Factor ProductBound) as Product.
 unfold online_scaled_low,online_scaled_high.
 rewrite <-(online_lower_shift x mu M),<-(online_upper_shift x mu M).
 pose proof (online_low_range L T').
 eapply policy_word_weaken;[exact Product| | |].
 - split.
   + apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|].
     apply Rmult_le_pos;[apply online_packet_nonneg;intros;left;apply exp_pos|lra].
   + right;ring.
 - right;ring.
 - unfold online_term_absolute.
   assert (online_absolute L T T'*((1+policy_exp_relative)*exp ((1-fp32_u)*(mu-M)))<=
    online_absolute L T T'*(1+policy_exp_relative)) by (apply Rmult_le_compat_l;nra).
   assert (policy_exp_floor*(online_high L T'*online_packet (online_upper_weight x mu) L C p T)<=
    policy_exp_floor*(2*INR (L*T))).
   { apply Rmult_le_compat_l;[lra|].
     apply Rle_trans with (2*(INR T*INR L));[apply Rmult_le_compat;lra|lra]. }
   nra.
Qed.

Theorem online_scaled_word : forall T' L' R' W2' x p,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 online_row_finite (online_width T L R W2) x ->
 online_high L T'<=2 -> online_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (p<R*W2)%nat ->
 policy_word (online_scaled T L R W2 x p)
  (online_scaled_low L T'*online_packet (online_lower_weight x (fp32_word_real (online_maximum T L R W2 x)))
    L (online_columns L R W2) p T)
  (online_scaled_high L T'*online_packet (online_upper_weight x (fp32_word_real (online_maximum T L R W2 x)))
    L (online_columns L R W2) p T)
  (online_term_absolute L T T').
Proof.
 intros T' L' R' W2' x p T L R W2 Finite High Absolute Count Grow P.
 destruct (online_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [Packets _]].
 destruct (Packets p P) as [_ Below].
 exact (online_scaled_word_at T' L' R' W2' x p _ Finite High Absolute Count Grow P MF Below).
Qed.

Lemma online_scaled_factors : forall L k,online_high L k<=2 ->
 0<=online_scaled_low L k<=1 /\ 1<=online_scaled_high L k<=3.
Proof.
 intros L k High;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 pose proof (online_low_range L k);pose proof (online_high_ge_one L k).
 destruct (online_front (online_high L k) ltac:(lra)) as [[F0 F1] F2].
 unfold online_scaled_low,online_scaled_high.
 assert (0<=(1-fp32_u)*(1-policy_exp_relative)<=1) by (split;nra).
 replace ((1-fp32_u)*((1-policy_exp_relative)*online_low L k)) with
  ((1-fp32_u)*(1-policy_exp_relative)*online_low L k) by ring.
 split;[split;[apply Rmult_le_pos;lra|]|split;lra].
 rewrite <-(Rmult_1_r 1);apply Rmult_le_compat;lra.
Qed.

Theorem online_total_word : forall T' L' R' W2' x,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 online_row_finite (online_width T L R W2) x ->
 online_high L T'<=2 -> online_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 (1+fp32_u)^R<=2 -> (1+fp32_u)^W2<=2 -> INR (R*W2)<=1048576 ->
 policy_word (online_total T L R W2 x)
  (online_sum_low L R W2 T'*policy_sum (online_width T L R W2)
    (online_lower_weight x (fp32_word_real (online_maximum T L R W2 x))))
  (online_sum_high L R W2 T'*policy_sum (online_width T L R W2)
    (online_upper_weight x (fp32_word_real (online_maximum T L R W2 x))))
  (online_sum_absolute L R W2 T).
Proof.
 intros T' L' R' W2' x T L R W2 Finite High Absolute Count Grow GrowR GrowW Combine.
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 set (C:=online_columns L R W2).
 set (M:=fp32_word_real (online_maximum T L R W2 x)).
 destruct (online_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [Packets [Below _]]].
 fold T L R W2 in MF,Packets,Below.
 fold M in Packets,Below.
 destruct (online_scaled_factors L T' High) as [[SL0 SL1] [SH0 SH1]].
 destruct (online_term_absolute_range L T T' Absolute Count) as [A0 A1].
 set (A4:=online_term_absolute L T T') in *.
 set (DP:=fun p=>online_packet (online_lower_weight x M) L C p T).
 set (UP:=fun p=>online_packet (online_upper_weight x M) L C p T).
 assert (DPos:forall p,0<=DP p) by (intros;apply online_packet_nonneg;intros;left;apply exp_pos).
 assert (UBound:forall p,(p<R*W2)%nat->DP p<=UP p /\ UP p<=1048576).
 { intros p P;assert (BelowM:forall j l,(j<T)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=M).
   { intros j l J Lane;apply Below;apply online_index_bound;assumption. }
   split;[apply online_packet_lower_le_upper;exact BelowM|].
   pose proof (online_packet_bounded x M L C p T BelowM);pose proof (online_count_bound L T T ltac:(lia));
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
 assert (Column:forall c,(c<W2)%nat->policy_word (online_t T L R W2 x c)
   ((1-fp32_u)^R'*(online_scaled_low L T'*policy_sum R (fun r=>DP (r*W2+c)%nat)))
   ((1+fp32_u)^R'*(online_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)))
   ((1+fp32_u)^R'*(INR R*A4)) /\
   policy_sum R (fun r=>DP (r*W2+c)%nat)<=policy_sum R (fun r=>UP (r*W2+c)%nat) /\
   policy_sum R (fun r=>UP (r*W2+c)%nat)<=INR R*1048576).
 { intros c Cc.
   assert (Index:forall r,(r<R)%nat->(r*W2+c<R*W2)%nat) by (intros;nia).
   assert (Terms:forall r,(r<S R')%nat->policy_word (online_scaled T L R W2 x (r*W2+c)%nat)
     (online_scaled_low L T'*DP (r*W2+c)%nat) (online_scaled_high L T'*UP (r*W2+c)%nat) A4).
   { intros r Rr;exact (online_scaled_word T' L' R' W2' x (r*W2+c)%nat Finite High Absolute Count Grow (Index r Rr)). }
   assert (SumU:policy_sum R (fun r=>UP (r*W2+c)%nat)<=INR R*1048576)
    by (apply policy_sum_bounded;intros r Rr;apply UBound;apply Index;exact Rr).
   assert (SumDU:policy_sum R (fun r=>DP (r*W2+c)%nat)<=policy_sum R (fun r=>UP (r*W2+c)%nat))
    by (apply policy_sum_le;intros r Rr;apply UBound;apply Index;exact Rr).
   split;[|split;assumption].
   pose proof (policy_fold_add_zero_word R' (fun r=>online_scaled T L R W2 x (r*W2+c)%nat)
    (fun r=>online_scaled_low L T'*DP (r*W2+c)%nat) (fun r=>online_scaled_high L T'*UP (r*W2+c)%nat)
    (fun _=>A4) Terms) as Fold.
   fold R in Fold;rewrite !policy_sum_scale,policy_sum_const in Fold.
   unfold online_t;apply Fold.
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const.
   assert (online_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)<=3*(INR R*1048576)).
   { apply Rmult_le_compat;[lra|apply policy_sum_nonneg;intros r Rr;pose proof (DPos (r*W2+c)%nat);
      pose proof (UBound _ (Index r Rr));lra|lra|lra]. }
   assert (0<=online_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)).
   { apply Rmult_le_pos;[lra|apply policy_sum_nonneg;intros r Rr;pose proof (DPos (r*W2+c)%nat);
      pose proof (UBound _ (Index r Rr));lra]. }
   assert ((1+fp32_u)^R'*(online_scaled_high L T'*policy_sum R (fun r=>UP (r*W2+c)%nat)+INR R*A4)<=
    2*(3*(1048576*1048576)+1048576*4)) by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 (* stage 5 *)
 set (SD:=fun c=>policy_sum R (fun r=>DP (r*W2+c)%nat)).
 set (SU:=fun c=>policy_sum R (fun r=>UP (r*W2+c)%nat)).
 set (KL:=(1-fp32_u)^R'*online_scaled_low L T').
 set (KH:=(1+fp32_u)^R'*online_scaled_high L T').
 set (AT:=(1+fp32_u)^R'*(INR R*A4)).
 assert (Terms:forall c,(c<S W2')%nat->policy_word (online_t T L R W2 x c) (KL*SD c) (KH*SU c) AT).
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
 pose proof (policy_fold_add_zero_word W2' (online_t T L R W2 x) (fun c=>KL*SD c) (fun c=>KH*SU c) (fun _=>AT)
  Terms Overflow) as Fold.
 fold W2 in Fold;rewrite !policy_sum_scale,policy_sum_const in Fold.
 assert (Rows:forall w,policy_sum W2 (fun c=>policy_sum R (fun r=>online_packet w L C (r*W2+c)%nat T))=
  policy_sum (online_width T L R W2) w) by (intros w;unfold C;apply online_reindex).
 unfold SD,SU,DP,UP in Fold;rewrite !Rows in Fold.
 unfold online_total,online_sum_low,online_sum_high,online_sum_absolute.
 change (Nat.pred W2) with W2';change (Nat.pred R) with R';change (Nat.pred T) with T';fold A4.
 eapply policy_word_weaken;[exact Fold| | |].
 - unfold KL;split;[|right;ring].
   apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]|].
   apply policy_sum_nonneg;intros;left;apply exp_pos.
 - unfold KH;right;ring.
 - unfold AT;right;ring.
Qed.


(** ** Generic helpers of the closed form *)
Lemma online_factor_upper : forall a b m n,0<=a -> 0<=b -> INR m*a+INR n*b<1 ->
 (1+a)^m*(1+b)^n<=/(1-(INR m*a+INR n*b)).
Proof.
 intros a b m n A B Small.
 pose proof (policy_pow_upper a m A);pose proof (policy_pow_upper b n B).
 pose proof (policy_pow_ge_one a m A);pose proof (policy_pow_ge_one b n B).
 apply Rle_trans with (exp (INR m*a)*exp (INR n*b));[apply Rmult_le_compat;lra|].
 rewrite <-exp_plus;apply policy_exp_small_upper;pose proof (pos_INR m);pose proof (pos_INR n);nra.
Qed.
Lemma online_factor_lower : forall a b m n,0<=a<=1 -> 0<=b<=1 ->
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
Lemma online_inr : forall n,INR n=IZR (Z.of_nat n).
Proof. exact INR_IZR_INZ. Qed.
Lemma online_absolute_closed : forall L T k,
 online_absolute L T k<=INR (S k)*online_input L T*online_gain L^k.
Proof.
 intros L T k;pose proof (online_gain_ge_one L) as G;pose proof (online_input_nonneg L T) as I.
 induction k as [|k IH];cbn [online_absolute].
 - cbn;lra.
 - pose proof (policy_pow_ge_one (online_gain L-1) k ltac:(lra)) as P.
   replace (1+(online_gain L-1)) with (online_gain L) in P by ring.
   rewrite S_INR;cbn [pow].
   assert (online_gain L*online_absolute L T k<=online_gain L*(INR (S k)*online_input L T*online_gain L^k))
    by (apply Rmult_le_compat_l;lra).
   assert (online_input L T<=online_input L T*(online_gain L*online_gain L^k)).
   { rewrite <-(Rmult_1_r (online_input L T)) at 1;apply Rmult_le_compat_l;[lra|nra]. }
   rewrite S_INR in *;nra.
Qed.
Lemma online_inr_value : forall n z,Z.of_nat n=z -> INR n=IZR z.
Proof. intros n z Value;rewrite online_inr,Value;reflexivity. Qed.
Lemma online_output_factors : 0<=(1-fp32_u)^2*(1-policy_exp_relative)<=1 /\ 0<=(1+fp32_u)^2*(1+policy_exp_relative).
Proof.
 pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 cbn [pow];rewrite !Rmult_1_r;split;[split|];nra.
Qed.

(** ** Every tree: the closed form *)
Definition online_exponentials (T:nat) := S T.
Definition online_roundings T L R W2 := (Nat.pred W2+Nat.pred R+1+(Nat.pred T+L*T))%nat.
Definition online_load T L R W2 kappa :=
 INR (online_exponentials T)*policy_exp_relative+INR (online_roundings T L R W2)*fp32_u+fp32_u*INR kappa+row_sum_tiny.

Lemma online_pow_two : forall n,INR n*fp32_u<=1/2 -> (1+fp32_u)^n<=2.
Proof.
 intros n N;pose proof online_constants as [[U0 U1] _].
 pose proof (policy_pow_upper fp32_u n ltac:(lra)) as P.
 pose proof (pos_INR n).
 pose proof (policy_exp_small_upper (INR n*fp32_u) ltac:(split;[nra|lra])) as E.
 apply Rle_trans with (/(1-INR n*fp32_u));[lra|].
 rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra.
Qed.
Lemma online_factor_shape : forall a b T' L R W2,
 b^(Nat.pred W2)*(b^(Nat.pred R)*(b*(a*(a^(S T')*b^(T'+L*S T')))))=
 a^(online_exponentials (S T'))*b^(online_roundings (S T') L R W2).
Proof.
 intros a b T' L R W2;unfold online_exponentials,online_roundings;cbn [Nat.pred].
 rewrite !pow_add;cbn [pow];ring.
Qed.
Lemma online_sum_low_closed : forall T' L R W2,
 1-(INR (online_exponentials (S T'))*policy_exp_relative+INR (online_roundings (S T') L R W2)*fp32_u)<=
 online_sum_low L R W2 T'.
Proof.
 intros T' L R W2;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold online_sum_low,online_scaled_low,online_low.
 rewrite (online_factor_shape (1-policy_exp_relative) (1-fp32_u)).
 apply online_factor_lower;lra.
Qed.
Lemma online_sum_high_closed : forall T' L R W2,
 INR (online_exponentials (S T'))*policy_exp_relative+INR (online_roundings (S T') L R W2)*fp32_u<1 ->
 online_sum_high L R W2 T'*(1-(INR (online_exponentials (S T'))*policy_exp_relative+
  INR (online_roundings (S T') L R W2)*fp32_u))<=1 /\ 1<=online_sum_high L R W2 T'.
Proof.
 intros T' L R W2 Small;pose proof online_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold online_sum_high,online_scaled_high,online_high.
 rewrite (online_factor_shape (1+policy_exp_relative) (1+fp32_u)).
 pose proof (online_factor_upper policy_exp_relative fp32_u (online_exponentials (S T')) (online_roundings (S T') L R W2)
  ltac:(lra) ltac:(lra) Small) as F.
 pose proof (policy_pow_ge_one policy_exp_relative (online_exponentials (S T')) ltac:(lra)).
 pose proof (policy_pow_ge_one fp32_u (online_roundings (S T') L R W2) ltac:(lra)).
 split;[|nra].
 apply Rmult_le_compat_r with (r:=1-(INR (online_exponentials (S T'))*policy_exp_relative+
  INR (online_roundings (S T') L R W2)*fp32_u)) in F;[|lra].
 rewrite Rinv_l in F by lra;exact F.
Qed.

(** The side conditions of the packet invariant and of the row sum, and the closed factors, for every tree within
    the load bound. *)
Definition online_budget_facts T' L' R' W2' kappa : Prop :=
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=S W2' in
 let a:=INR (online_exponentials T)*policy_exp_relative+INR (online_roundings T L R W2)*fp32_u in
 online_load T L R W2 kappa=a+fp32_u*INR kappa+row_sum_tiny /\ 0<=a /\
 online_high L T'<=2 /\ online_absolute L T T'<=1 /\ INR (L*T)<=1048576 /\ INR (R*W2)<=1048576 /\
 (1+fp32_u)^(S L)<=2 /\ (1+fp32_u)^R<=2 /\ (1+fp32_u)^W2<=2 /\
 1-a<=online_sum_low L R W2 T' /\ 1<=online_sum_high L R W2 T' /\ online_sum_high L R W2 T'*(1-a)<=1 /\
 online_sum_absolute L R W2 T<=row_sum_tiny.
Theorem online_budget_facts_hold : forall T' L' R' W2' kappa,
 (Z.of_nat (S L'*S T')<=1048576)%Z -> (Z.of_nat (S R'*S W2')<=1048576)%Z ->
 online_load (S T') (S L') (S R') (S W2') kappa<=1/4 -> online_budget_facts T' L' R' W2' kappa.
Proof.
 intros T' L' R' W2' kappa LT RW Load.
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 assert (Tiny:0<row_sum_tiny<1/1000000) by (unfold row_sum_tiny;lra).
 set (K:=online_exponentials (S T')) in *;set (A:=online_roundings (S T') (S L') (S R') (S W2')) in *.
 set (a:=INR K*policy_exp_relative+INR A*fp32_u).
 pose proof (pos_INR K) as K0';pose proof (pos_INR A) as A0';pose proof (pos_INR kappa) as Kp.
 assert (Split:online_load (S T') (S L') (S R') (S W2') kappa=a+fp32_u*INR kappa+row_sum_tiny) by reflexivity.
 rewrite Split in Load.
 assert (A0:0<=a) by (unfold a;nra).
 assert (UKap:0<=fp32_u*INR kappa) by nra.
 assert (A14:a<=1/4) by lra.
 assert (Ua:INR A*fp32_u<=a) by (unfold a;nra).
 assert (Ea:INR K*policy_exp_relative<=a) by (unfold a;nra).
 assert (Count:INR (S L'*S T')<=1048576) by (rewrite online_inr;apply IZR_le in LT;exact LT).
 assert (Combine:INR (S R'*S W2')<=1048576) by (rewrite online_inr;apply IZR_le in RW;exact RW).
 assert (Small:forall n,(n<=A)%nat -> INR n*fp32_u<=1/4).
 { intros n N;apply le_INR in N;assert (INR n*fp32_u<=INR A*fp32_u) by nra;lra. }
 assert (Grow:(1+fp32_u)^(S (S L'))<=2).
 { apply online_pow_two;assert (INR (S (S L'))*fp32_u<=1/4) by (apply Small;unfold A,online_roundings;nia);lra. }
 assert (GrowR:(1+fp32_u)^(S R')<=2).
 { apply online_pow_two;assert (INR (S R')*fp32_u<=1/4) by (apply Small;unfold A,online_roundings;cbn [Nat.pred];lia);lra. }
 assert (GrowW:(1+fp32_u)^(S W2')<=2).
 { apply online_pow_two;assert (INR (S W2')*fp32_u<=1/4) by (apply Small;unfold A,online_roundings;cbn [Nat.pred];lia);lra. }
 assert (GrowL:(1+fp32_u)^(S L')<=2).
 { apply online_pow_two;assert (INR (S L')*fp32_u<=1/4) by (apply Small;unfold A,online_roundings;nia);lra. }
 assert (High:online_high (S L') T'<=2).
 { unfold online_high.
   assert (N:INR (S T')*policy_exp_relative+INR (T'+S L'*S T')*fp32_u<=a).
   { assert (INR (S T')<=INR K) by (apply le_INR;unfold K,online_exponentials;lia).
     assert (INR (T'+S L'*S T')<=INR A) by (apply le_INR;unfold A,online_roundings;cbn [Nat.pred];lia).
     unfold a;nra. }
   pose proof (online_factor_upper policy_exp_relative fp32_u (S T') (T'+S L'*S T') ltac:(lra) ltac:(lra)
    ltac:(lra)) as F.
   eapply Rle_trans;[exact F|].
   rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra. }
 assert (Gain:online_gain (S L')^T'<=2).
 { unfold online_gain;rewrite Rpow_mult_distr,<-pow_mult.
   assert (N:INR (S (S L')*T')*fp32_u+INR T'*(policy_exp_relative+policy_exp_floor)<=a+1/1000000).
   { assert (INR (S (S L')*T')<=INR A) by (apply le_INR;unfold A,online_roundings;cbn [Nat.pred];nia).
     assert (INR T'<=INR K) by (apply le_INR;unfold K,online_exponentials;lia).
     assert (INR T'<=1048576).
     { apply Rle_trans with (INR (S L'*S T'));[apply le_INR;nia|exact Count]. }
     assert (INR T'*policy_exp_floor<=1048576*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
     rewrite policy_exp_floor_value in *;unfold a;nra. }
   pose proof (online_factor_upper fp32_u (policy_exp_relative+policy_exp_floor) (S (S L')*T') T' ltac:(lra) ltac:(lra)
    ltac:(lra)) as F.
   replace (1+(policy_exp_relative+policy_exp_floor)) with (1+policy_exp_relative+policy_exp_floor) in F by ring.
   eapply Rle_trans;[exact F|].
   rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra. }
 assert (InputBound:online_input (S L') (S T')<=16777216*policy_exp_floor).
 { unfold online_input.
   assert (INR (S L')<=1048576) by (apply Rle_trans with (INR (S L'*S T'));[apply le_INR;nia|exact Count]).
   pose proof (pos_INR (S L'*S T'));pose proof (pos_INR (S L')).
   assert (Tiny':policy_tiny<=policy_exp_floor) by (rewrite policy_tiny_value,policy_exp_floor_value;lra).
   assert (Inner:0<=(1+fp32_u)*(policy_exp_floor*(2*INR (S L'*S T')))+policy_tiny+INR (S L')*policy_exp_floor<=
    (2*(policy_exp_floor*(2*1048576))+policy_exp_floor+1048576*policy_exp_floor)).
   { split;[assert (0<=policy_exp_floor*(2*INR (S L'*S T'))) by (apply Rmult_le_pos;lra);
       assert (0<=INR (S L')*policy_exp_floor) by (apply Rmult_le_pos;lra);nra|].
     assert (policy_exp_floor*(2*INR (S L'*S T'))<=policy_exp_floor*(2*1048576)) by (apply Rmult_le_compat_l;lra).
     assert (INR (S L')*policy_exp_floor<=1048576*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
     assert ((1+fp32_u)*(policy_exp_floor*(2*INR (S L'*S T')))<=2*(policy_exp_floor*(2*1048576))).
     { apply Rmult_le_compat;[lra|apply Rmult_le_pos;lra|lra|lra]. }
     lra. }
   pose proof (policy_pow_ge_one fp32_u (S L') ltac:(lra)).
   apply Rle_trans with (2*(2*(policy_exp_floor*(2*1048576))+policy_exp_floor+1048576*policy_exp_floor));
    [apply Rmult_le_compat;lra|lra]. }
 assert (AbsoluteBound:online_absolute (S L') (S T') T'<=/1208925819614629174706176).
 { eapply Rle_trans;[apply online_absolute_closed|].
   pose proof (online_input_nonneg (S L') (S T')).
   pose proof (policy_pow_ge_one (online_gain (S L')-1) T' ltac:(pose proof (online_gain_ge_one (S L'));lra)) as G.
   replace (1+(online_gain (S L')-1)) with (online_gain (S L')) in G by ring.
   assert (INR (S T')<=1048576) by (apply Rle_trans with (INR (S L'*S T'));[apply le_INR;nia|exact Count]).
   pose proof (pos_INR (S T')).
   apply Rle_trans with (1048576*(16777216*policy_exp_floor)*2).
   - apply Rmult_le_compat;[apply Rmult_le_pos;lra|lra|apply Rmult_le_compat;lra|lra].
   - rewrite policy_exp_floor_value;lra. }
 assert (Absolute:online_absolute (S L') (S T') T'<=1) by lra.
 assert (SumAbs:online_sum_absolute (S L') (S R') (S W2') (S T')<=row_sum_tiny).
 { unfold online_sum_absolute;cbn [Nat.pred].
   destruct (online_term_absolute_range (S L') (S T') T' Absolute Count) as [TA0 _].
   assert (TA:online_term_absolute (S L') (S T') T'<=/151115727451828646838272).
   { unfold online_term_absolute.
     pose proof (online_absolute_nonneg (S L') (S T') T').
     assert (online_absolute (S L') (S T') T'*(1+policy_exp_relative+policy_exp_floor)<=/1208925819614629174706176*2)
      by (apply Rmult_le_compat;lra).
     assert (policy_exp_floor*(2*INR (S L'*S T'))<=policy_exp_floor*(2*1048576)) by (apply Rmult_le_compat_l;lra).
     rewrite policy_exp_floor_value,policy_tiny_value in *;nra. }
   assert (RW1:INR (S R')*INR (S W2')<=1048576) by (rewrite <-mult_INR;exact Combine).
   pose proof (pos_INR (S R'));pose proof (pos_INR (S W2')).
   assert (PR:(1+fp32_u)^R'<=2) by (pose proof (policy_pow_monotone fp32_u R' (S R') ltac:(lra) ltac:(lia));lra).
   assert (PW:(1+fp32_u)^W2'<=2) by (pose proof (policy_pow_monotone fp32_u W2' (S W2') ltac:(lra) ltac:(lia));lra).
   pose proof (policy_pow_ge_one fp32_u R' ltac:(lra));pose proof (policy_pow_ge_one fp32_u W2' ltac:(lra)).
   assert (Inner:(1+fp32_u)^R'*(INR (S R')*online_term_absolute (S L') (S T') T')<=
    2*(INR (S R')*/151115727451828646838272)).
   { apply Rmult_le_compat;[lra|apply Rmult_le_pos;lra|lra|apply Rmult_le_compat_l;lra]. }
   assert (Inner0:0<=(1+fp32_u)^R'*(INR (S R')*online_term_absolute (S L') (S T') T')) by
    (apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]).
   apply Rle_trans with (2*(INR (S W2')*(2*(INR (S R')*/151115727451828646838272)))).
   - apply Rmult_le_compat;[lra|apply Rmult_le_pos;lra|lra|apply Rmult_le_compat_l;lra].
   - unfold row_sum_tiny;nra. }
 assert (Mid:1-a<=online_sum_low (S L') (S R') (S W2') T') by apply online_sum_low_closed.
 destruct (online_sum_high_closed T' (S L') (S R') (S W2') ltac:(fold K A a;lra)) as [HiA HiOne].
 fold K A a in HiA.
 exact (conj Split (conj A0 (conj High (conj Absolute (conj Count (conj Combine (conj Grow (conj GrowR
  (conj GrowW (conj Mid (conj HiOne (conj HiA SumAbs)))))))))))).
Qed.

Theorem online_sum_budget : forall T L R W2 kappa x,
 (0<T)%nat -> (0<L)%nat -> (0<R)%nat -> (0<W2)%nat -> (Z.of_nat (L*T)<=1048576)%Z -> (Z.of_nat (R*W2)<=1048576)%Z ->
 INR (online_width T L R W2)<=exp (INR kappa) -> online_load T L R W2 kappa<=1/4 ->
 row_finite (online_width T L R W2) x ->
 row_sum_budget (online_width T L R W2) x (online_maximum T L R W2 x) (online_total T L R W2 x) (INR kappa) (online_load T L R W2 kappa).
Proof.
 intros T L R W2 kappa x T0 L0 R0 W0 LT RW Width Load Finite.
 destruct T as [|T'];[lia|];destruct L as [|L'];[lia|];destruct R as [|R'];[lia|];destruct W2 as [|W2'];[lia|].
 destruct (online_budget_facts_hold T' L' R' W2' kappa LT RW Load) as [Split [A0 [High [Absolute [Count [Combine
  [Grow [GrowR [GrowW [Mid [HiOne [HiA SumAbs]]]]]]]]]]]].
 destruct (online_maximum_exact T' L' R' W2' x Finite High Absolute Count Grow) as [MF [_ [Below Attained]]].
 pose proof (online_total_word T' L' R' W2' x Finite High Absolute Count Grow GrowR GrowW Combine) as Total.
 split;[exact (conj MF (conj Below Attained))|].
 split;[exact Width|split;[apply pos_INR|split;[exact Load|]]].
 exists (INR (online_exponentials (S T'))*policy_exp_relative+INR (online_roundings (S T') (S L') (S R') (S W2'))*fp32_u), (online_sum_low (S L') (S R') (S W2') T'),
  (online_sum_high (S L') (S R') (S W2') T'), (online_sum_absolute (S L') (S R') (S W2') (S T')).
 exact (conj Split (conj A0 (conj Mid (conj HiOne (conj HiA (conj SumAbs Total)))))).
Qed.

Theorem online_softmax_bound : forall T L R W2 kappa x i,
 (0<T)%nat -> (0<L)%nat -> (0<R)%nat -> (0<W2)%nat -> (Z.of_nat (L*T)<=1048576)%Z -> (Z.of_nat (R*W2)<=1048576)%Z ->
 INR (online_width T L R W2)<=exp (INR kappa) -> online_load T L R W2 kappa<=1/4 ->
 row_finite (online_width T L R W2) x -> (i<online_width T L R W2)%nat ->
 policy_finite (online_output T L R W2 x i) /\
 Rabs (fp32_word_real (online_output T L R W2 x i)-row_exact (online_width T L R W2) x i)<=
  row_relative policy_exp_relative (online_load T L R W2 kappa)*row_exact (online_width T L R W2) x i+
  row_absolute policy_exp_relative (online_load T L R W2 kappa).
Proof.
 intros T L R W2 kappa x i T0 L0 R0 W0 LT RW Width Load Finite I.
 eapply (row_sum_budget_softmax policy_exp policy_exp_relative);[apply approx_exp_contract|exact Finite|exact I|].
 eapply online_sum_budget;eassumption.
Qed.

(** * The three-pass row softmax [three-pass-softmax/v1] (#1061).
    [three_output E W x i] is the plain three-stage reference on one row of [W] words, operation by
    operation, under a declared exponential [E] ([fp32-exp-approx/v1] or [fp32-exp-software/v2]):
    1. [rowmax]: [M = max(...max(max(-inf, x_0), x_1)..., x_(W-1))], the ordered NaN-propagating max fold
       of the online source ([policy_max_fold]);
    2. [rowsum]: [S = ((+0 + E (x_0 - M)) + E (x_1 - M)) + ...], then [inverse = 1 / S];
    3. [normalize]: [y_i = E (x_i - M) * inverse].
    Every addition, subtraction, product and division is one strict nearest-even FP32 operation.
    [three_exp_source] and [three_software_exp_source] are the declared exponentials as source
    operations; the other operations are those of the online model ([softmax_binary_source],
    [softmax_compare_source] and [softmax_select_source] of the #418 package).

    [three_softmax_bound] is the reference's source-to-math bound for every finite row: the sum has one
    exponential and [W - 1] roundings on every term's path, so with the load
    [three_load eps W kappa = eps + (W-1) u + u kappa + 2^-50 <= 1/4] every output satisfies
    [|y_i - softmax_i| <= row_relative eps load * softmax_i + row_absolute eps load]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingValue FloatingResult FloatingCompute FloatingSoftware FloatingOps FloatingExpGuarded.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicySums PolicyOperations PolicySelection
 PolicyBracket PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail OnlineSoftmax.
Import ListNotations.
Open Scope R_scope.

Definition three_maximum W (x:nat->Z) := policy_max_fold policy_negative_infinity W x.
Definition three_term (E:Z->Z) (x:nat->Z) M j := E (policy_subtract (x j) M).
Definition three_total E W x := policy_fold_add 0%Z W (three_term E x (three_maximum W x)).
Definition three_inverse E W x := policy_divide policy_one (three_total E W x).
Definition three_output E W x i :=
 policy_multiply (E (policy_subtract (x i) (three_maximum W x))) (three_inverse E W x).
Definition three_load eps W kappa := eps+INR (Nat.pred W)*fp32_u+fp32_u*INR kappa+row_sum_tiny.

Lemma three_output_row : forall E W x i,
 three_output E W x i=row_output E x (three_maximum W x) (three_total E W x) i.
Proof. reflexivity. Qed.

(** ** The declared exponentials as source operations *)
Definition three_word w := FloatingBinding (FloatBits Binary32 w).
Lemma three_word_check : forall iw w,floating_raw_valid Binary32 w ->
 runtime_binding_check iw (FloatingType Binary32) (three_word w)=true.
Proof. intros iw w Valid;cbn;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity. Qed.
Lemma software_exp_some : forall x,floating_raw_valid Binary32 x -> fp32_exp_guarded x=Some (software_exp x).
Proof.
 intros x Valid;destruct (floating_software_defined SoftwareFP32ExpV2 x Valid) as [r [Computed _]].
 cbn [floating_software_compute] in Computed;unfold software_exp;rewrite Computed;reflexivity.
Qed.
Theorem three_software_exp_source : forall iw x,floating_raw_valid Binary32 x ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ExpV2) [three_word x]=Returned (three_word (software_exp x)).
Proof.
 intros iw x X;unfold eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite three_word_check by assumption;cbn [andb].
 cbn [eval_floating_payload three_word floating_software_compute].
 rewrite (software_exp_some x X);cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (three_word (software_exp x));rewrite three_word_check
  by (eapply (floating_software_valid SoftwareFP32ExpV2);exact (software_exp_some x X)).
 reflexivity.
Qed.
Theorem three_exp_source : forall iw x,floating_raw_valid Binary32 x ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [three_word x]=Returned (three_word (policy_exp x)).
Proof.
 intros iw x X;unfold eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite three_word_check by assumption;cbn [andb].
 cbn [eval_floating_payload three_word floating_software_compute].
 rewrite (policy_exp_some x X);cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (three_word (policy_exp x));rewrite three_word_check
  by (eapply (floating_software_valid SoftwareFP32ExpApproxV1);exact (policy_exp_some x X)).
 reflexivity.
Qed.

(** ** The reference bound *)
Theorem three_maximum_exact : forall W x,(0<W)%nat -> row_finite W x -> row_maximum W x (three_maximum W x).
Proof.
 intros W x W0 Finite;destruct (policy_max_fold_negative_infinity W x W0 Finite) as [F [Upper [k [K Same]]]].
 split;[exact F|split;[exact Upper|exists k;split;[exact K|symmetry;exact Same]]].
Qed.

(** The ordered sum against any word [M] that is the row maximum: a source that selects the maximum with
    another comparison or seed uses its own word. *)
Definition three_total_at (E:Z->Z) W x M := policy_fold_add 0%Z W (three_term E x M).
Theorem three_total_word_at : forall E eps W x M,softmax_exp_contract E eps -> (0<W)%nat -> row_finite W x ->
 row_maximum W x M -> INR (Nat.pred W)*fp32_u<=1/4 ->
 policy_word (three_total_at E W x M)
  ((1-fp32_u)^(Nat.pred W)*(1-eps)*policy_sum W (row_lower x (fp32_word_real M)))
  ((1+fp32_u)^(Nat.pred W)*(1+eps)*policy_sum W (row_upper x (fp32_word_real M)))
  ((1+fp32_u)^(Nat.pred W)*(INR W*policy_exp_floor)).
Proof.
 intros E eps W x M Contract W0 Finite [MF [Below _]] Small.
 pose proof rescaled_constants as [[U0 U1] [[V0 V1] [B0 B1]]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 set (mu:=fp32_word_real M) in *.
 destruct W as [|n];[lia|];cbn [Nat.pred] in *.
 assert (Terms:forall j,(j<S n)%nat->policy_word (three_term E x M j) ((1-eps)*row_lower x mu j)
   ((1+eps)*row_upper x mu j) policy_exp_floor).
 { intros j J;exact (rescaled_exp_contract E eps (x j) M Contract (Finite j J) MF (Below j J)). }
 assert (Grow:(1+fp32_u)^n<=2) by (apply online_pow_two;lra).
 assert (Count:INR (S n)<=4194305).
 { rewrite S_INR;rewrite fp32_u_value in Small;lra. }
 assert (Room:(1+fp32_u)^n*policy_sum (S n) (fun j=>(1+eps)*row_upper x mu j+policy_exp_floor)<=policy_overflow).
 { assert (Sum:policy_sum (S n) (fun j=>(1+eps)*row_upper x mu j+policy_exp_floor)<=INR (S n)*3).
   { apply policy_sum_bounded;intros j J;unfold row_upper,rescaled_upper.
     destruct (rescaled_weight_order (fp32_word_real (x j)-mu) ltac:(pose proof (Below j J);fold mu in H;lra))
      as [_ W1].
     nra. }
   assert (0<=policy_sum (S n) (fun j=>(1+eps)*row_upper x mu j+policy_exp_floor)).
   { apply policy_sum_nonneg;intros j J;unfold row_upper,rescaled_upper;
     pose proof (exp_pos ((1-fp32_u)*(fp32_word_real (x j)-mu)));nra. }
   pose proof (policy_pow_ge_one fp32_u n ltac:(lra)).
   assert ((1+fp32_u)^n*policy_sum (S n) (fun j=>(1+eps)*row_upper x mu j+policy_exp_floor)<=2*(4194305*3))
    by (apply Rmult_le_compat;lra).
   unfold policy_overflow;lra. }
 pose proof (policy_fold_add_zero_word n (three_term E x M) _ _ (fun _=>policy_exp_floor) Terms Room) as Fold.
 rewrite !policy_sum_scale,policy_sum_const in Fold.
 unfold three_total_at;fold mu.
 eapply policy_word_weaken;[exact Fold|split;[|right;ring]|right;ring|right;ring].
 pose proof (policy_pow_lower_range fp32_u n ltac:(lra)).
 assert (0<=policy_sum (S n) (row_lower x mu)) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra].
Qed.

Theorem three_total_word : forall E eps W x,softmax_exp_contract E eps -> (0<W)%nat -> row_finite W x ->
 INR (Nat.pred W)*fp32_u<=1/4 ->
 policy_word (three_total E W x)
  ((1-fp32_u)^(Nat.pred W)*(1-eps)*policy_sum W (row_lower x (fp32_word_real (three_maximum W x))))
  ((1+fp32_u)^(Nat.pred W)*(1+eps)*policy_sum W (row_upper x (fp32_word_real (three_maximum W x))))
  ((1+fp32_u)^(Nat.pred W)*(INR W*policy_exp_floor)).
Proof.
 intros E eps W x Contract W0 Finite Small.
 exact (three_total_word_at E eps W x _ Contract W0 Finite (three_maximum_exact W x W0 Finite) Small).
Qed.

Theorem three_sum_budget_at : forall E eps W kappa x M,softmax_exp_contract E eps ->
 (0<W)%nat -> INR W<=exp (INR kappa) -> three_load eps W kappa<=1/4 ->
 row_finite W x -> row_maximum W x M ->
 row_sum_budget W x M (three_total_at E W x M) (INR kappa) (three_load eps W kappa).
Proof.
 intros E eps W kappa x M Contract W0 Width Load Finite Max.
 pose proof rescaled_constants as [[U0 U1] [[V0 V1] [B0 B1]]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 assert (Tiny:0<row_sum_tiny<1/1000000) by (unfold row_sum_tiny;lra).
 pose proof (pos_INR (Nat.pred W));pose proof (pos_INR kappa).
 set (a:=eps+INR (Nat.pred W)*fp32_u).
 assert (A0:0<=a) by (unfold a;nra).
 assert (Split:three_load eps W kappa=a+fp32_u*INR kappa+row_sum_tiny) by reflexivity.
 rewrite Split in Load|-*.
 assert (UK0:0<=fp32_u*INR kappa) by nra.
 assert (A14:a<=1/4) by lra.
 assert (Small:INR (Nat.pred W)*fp32_u<=1/4) by (unfold a in A14;lra).
 pose proof (three_total_word_at E eps W x M Contract W0 Finite Max Small) as Total.
 assert (Low:1-a<=(1-fp32_u)^(Nat.pred W)*(1-eps)).
 { pose proof (online_factor_lower eps fp32_u 1 (Nat.pred W) ltac:(lra) ltac:(lra)) as F.
   rewrite pow_1 in F;replace (INR 1) with 1 in F by reflexivity.
   unfold a;rewrite Rmult_comm;lra. }
 assert (HighOne:1<=(1+fp32_u)^(Nat.pred W)*(1+eps)).
 { pose proof (policy_pow_ge_one fp32_u (Nat.pred W) ltac:(lra));nra. }
 assert (High:(1+fp32_u)^(Nat.pred W)*(1+eps)*(1-a)<=1).
 { pose proof (online_factor_upper eps fp32_u 1 (Nat.pred W) ltac:(lra) ltac:(lra)
    ltac:(replace (INR 1) with 1 by reflexivity;unfold a in Load;nra)) as F.
   rewrite pow_1 in F;replace (INR 1) with 1 in F by reflexivity.
   replace (1*eps+INR (Nat.pred W)*fp32_u) with a in F by (unfold a;ring).
   apply Rmult_le_compat_r with (r:=1-a) in F;[|lra].
   rewrite Rinv_l in F by lra;lra. }
 assert (Abs:(1+fp32_u)^(Nat.pred W)*(INR W*policy_exp_floor)<=row_sum_tiny).
 { assert (Grow:(1+fp32_u)^(Nat.pred W)<=2) by (apply online_pow_two;lra).
   assert (Count:INR W<=4194305).
   { destruct W as [|n];[lia|];cbn [Nat.pred] in *;rewrite S_INR;rewrite fp32_u_value in Small;lra. }
   pose proof (pos_INR W);pose proof (policy_pow_ge_one fp32_u (Nat.pred W) ltac:(lra)).
   assert (INR W*policy_exp_floor<=4194305*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
   assert (0<=INR W*policy_exp_floor) by (apply Rmult_le_pos;lra).
   apply Rle_trans with (2*(4194305*policy_exp_floor));[apply Rmult_le_compat;lra|].
   unfold row_sum_tiny;rewrite policy_exp_floor_value;lra. }
 split;[exact Max|split;[exact Width|split;[apply pos_INR|split;[exact Load|]]]].
 exists a, ((1-fp32_u)^(Nat.pred W)*(1-eps)), ((1+fp32_u)^(Nat.pred W)*(1+eps)),
  ((1+fp32_u)^(Nat.pred W)*(INR W*policy_exp_floor)).
 exact (conj eq_refl (conj A0 (conj Low (conj HighOne (conj High (conj Abs Total)))))).
Qed.
Theorem three_sum_budget : forall E eps W kappa x,softmax_exp_contract E eps ->
 (0<W)%nat -> INR W<=exp (INR kappa) -> three_load eps W kappa<=1/4 ->
 row_finite W x ->
 row_sum_budget W x (three_maximum W x) (three_total E W x) (INR kappa) (three_load eps W kappa).
Proof.
 intros E eps W kappa x Contract W0 Width Load Finite.
 exact (three_sum_budget_at E eps W kappa x _ Contract W0 Width Load Finite (three_maximum_exact W x W0 Finite)).
Qed.

Theorem three_softmax_bound : forall E eps W kappa x i,softmax_exp_contract E eps ->
 (0<W)%nat -> INR W<=exp (INR kappa) -> three_load eps W kappa<=1/4 ->
 row_finite W x -> (i<W)%nat ->
 policy_finite (three_output E W x i) /\
 Rabs (fp32_word_real (three_output E W x i)-row_exact W x i)<=
  row_relative eps (three_load eps W kappa)*row_exact W x i+row_absolute eps (three_load eps W kappa).
Proof.
 intros E eps W kappa x i Contract W0 Width Load Finite I.
 rewrite three_output_row;eapply row_sum_budget_softmax;[exact Contract|exact Finite|exact I|].
 eapply three_sum_budget;eassumption.
Qed.

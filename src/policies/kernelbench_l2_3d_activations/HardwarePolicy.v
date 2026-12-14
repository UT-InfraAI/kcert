(** Real error bounds for the hardware exp/div words of the direct #47 tail. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.problem Require Import HardwareArithmeticContract SoftwareArithmeticContract.
From Kcert.Spec.target Require Import HardwareArithmetic HardwareArithmeticBound.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound FloatingSoftwareContract
  PolicyOperations PolicySums PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_activation_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_25_87 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import ChainPolicy.

Open Scope R_scope.

Definition l47_exp_error x := fp32_exp_hw_rho x*exp x+bpow radix2 (-125).
Definition l47_div_error x := /2097152*Rabs x+bpow radix2 (-149).

Lemma l47_exp_accuracy : forall hw x y,
  fp32_hardware_documented hw -> policy_finite x ->
  floating_hardware_compute hw HardwareFP32ExpV1 x=Some y ->
  exp (fp32_word_real x)*(1+fp32_exp_hw_rho (fp32_word_real x))<bpow radix2 128 ->
  policy_finite y /\ Rabs (fp32_word_real y-exp (fp32_word_real x))<=l47_exp_error (fp32_word_real x).
Proof.
 intros hw x y Doc [Valid Fin] Computed Room.
 pose proof (floating_hardware_compute_permitted hw Doc _ _ _ Valid Computed) as Permitted.
 pose proof (floating_hardware_unary_permitted_valid _ _ _ Permitted) as YValid.
 pose proof (declared_hardware_scalar_contract_computed hw Doc x y Valid Computed Fin) as Result.
 unfold l47_exp_error.
 rewrite hw_scalar_contract_rho in Result.
 cbn [declared_hardware_scalar_contract hardware_scalar_absolute_power hardware_scalar_overflow_power] in Result.
 destruct Result as [[YFin Error]|[_ Overflow]].
 - exact (conj (conj YValid YFin) Error).
 - lra.
Qed.

Lemma l47_div_accuracy : forall hw n d q,
  fp32_hardware_documented hw -> policy_finite n -> policy_finite d ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 n d=Some q ->
  bpow radix2 (-126)<=Rabs (fp32_word_real d)<bpow radix2 126 ->
  Rabs (fp32_word_real n/fp32_word_real d)<bpow radix2 128*(2097151/2097152) ->
  policy_finite q /\ Rabs (fp32_word_real q-fp32_word_real n/fp32_word_real d)<=
  l47_div_error (fp32_word_real n/fp32_word_real d).
Proof.
 intros hw n d q Doc [NV NF] [DV DF] Computed Range Room.
 pose proof (floating_hardware_binary_compute_permitted hw Doc _ _ _ _ Computed) as Permitted.
 pose proof (floating_hardware_binary_permitted_valid _ _ _ _ Permitted) as QV.
 pose proof (declared_hardware_binary_contract_computed hw Doc _ _ _ _ NV DV Computed NF DF Range) as Result.
 unfold l47_div_error.
 unfold software_binary_overflow_factor_real,software_error_factor_real in Result.
 cbn [declared_hardware_binary_contract software_binary_relative_numerator software_binary_relative_denominator
      software_binary_absolute_power software_binary_overflow_power software_binary_overflow_factors
      software_factor_numerator software_factor_denominator software_factor_power map fold_right] in Result.
 replace (IZR 1/IZR 2097152) with (/2097152) in Result by (cbn;field).
 replace ((IZR 2097151/IZR 2097152)^1*1) with (2097151/2097152) in Result by (cbn;field).
 destruct Result as [[QF Error]|[_ Overflow]].
 - exact (conj (conj QV QF) Error).
 - lra.
Qed.

Lemma l47_ratio_transport : forall n d n0 d0 q en ed er,
  0<d -> 0<d0 -> Rabs n0<=d0 -> Rabs (n-n0)<=en -> Rabs (d-d0)<=ed ->
  Rabs (q-n/d)<=er -> Rabs (q-n0/d0)<=(en+ed)/d+er.
Proof.
 intros n d n0 d0 q en ed er D D0 N0 N E Q.
 assert (R0:Rabs (n0/d0)<=1).
 { unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/d0)) by (left;apply Rinv_0_lt_compat;lra).
   apply Rmult_le_reg_r with d0;[lra|rewrite Rmult_assoc,Rinv_l by lra;lra]. }
 assert (RR:Rabs ((n-n0)+(n0/d0)*(d0-d))<=en+ed).
 { pose proof (Rabs_triang (n-n0) ((n0/d0)*(d0-d))) as T.
   replace (d0-d) with (-(d-d0)) in T |- * by ring;rewrite Rabs_mult,Rabs_Ropp in T.
   pose proof (Rabs_pos (d-d0));pose proof (Rabs_pos (n0/d0));nra. }
 assert (RD:Rabs (n/d-n0/d0)<=(en+ed)/d).
 { replace (n/d-n0/d0) with (((n-n0)+(n0/d0)*(d0-d))/d) by (field;lra).
   unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/d)) by (left;apply Rinv_0_lt_compat;lra).
   apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact RR]. }
 pose proof (Rabs_triang (q-n/d) (n/d-n0/d0)) as T.
 replace (q-n/d+(n/d-n0/d0)) with (q-n0/d0) in T by ring;lra.
Qed.

Definition l47_square e := policy_multiply e e.
Definition l47_double e := policy_multiply e l2_two.
Definition l47_mish_num e := policy_add (l47_square e) (l47_double e).
Definition l47_mish_den e := policy_add (l47_mish_num e) l2_two.
Definition l47_mish_poly_error v e :=
 let z:=fp32_word_real e in let de:=l47_exp_error (fp32_word_real v) in
 2*Rabs z*de+de*de+fp32_u*Rabs (z*z)+policy_tiny+
 2*de+fp32_u*Rabs (z*2)+policy_tiny+
 fp32_u*Rabs (fp32_word_real (l47_square e)+fp32_word_real (l47_double e)).
Definition l47_mish_own v e q :=
 let n:=fp32_word_real (l47_mish_num e) in
 let d:=fp32_word_real (l47_mish_den e) in
 let en:=l47_mish_poly_error v e in
 let ed:=en+fp32_u*Rabs (n+2) in
 Rabs (fp32_word_real v)*((en+ed)/d+l47_div_error (n/d))+
 fp32_u*Rabs (fp32_word_real v*fp32_word_real q)+policy_tiny.

Definition l47_mish_room v e q :=
 let z:=fp32_word_real e in
 let n:=fp32_word_real (l47_mish_num e) in
 let d:=fp32_word_real (l47_mish_den e) in
 Rabs (z*z)<=policy_overflow /\ Rabs (z*2)<=policy_overflow /\
 Rabs (fp32_word_real (l47_square e)+fp32_word_real (l47_double e))<=policy_overflow /\
 Rabs (n+2)<=policy_overflow /\
 bpow radix2 (-126)<=d<bpow radix2 126 /\
 Rabs (n/d)<bpow radix2 128*(2097151/2097152) /\
 Rabs (fp32_word_real v*fp32_word_real q)<=policy_overflow.

Lemma l47_mish_local : forall hw v e q,
 fp32_hardware_documented hw -> policy_finite v -> Rabs (fp32_word_real v)<=20 ->
 floating_hardware_compute hw HardwareFP32ExpV1 v=Some e ->
 exp (fp32_word_real v)*(1+fp32_exp_hw_rho (fp32_word_real v))<bpow radix2 128 ->
 floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_mish_num e) (l47_mish_den e)=Some q ->
 l47_mish_room v e q ->
 policy_finite (policy_multiply v q) /\
 Rabs (fp32_word_real (policy_multiply v q)-policy_mish (fp32_word_real v))<=l47_mish_own v e q.
Proof.
 intros hw v e q Doc VF Range Ex ExRoom Div [SqRoom [TwRoom [NumRoom [DenRoom [DRange [DivRoom MulRoom]]]]]].
 destruct (l47_exp_accuracy _ _ _ Doc VF Ex ExRoom) as [EF EB].
 destruct l2_two_value as [TwoF TwoV].
 set (x:=exp (fp32_word_real v)).
 set (de:=l47_exp_error (fp32_word_real v)).
 change (Rabs (fp32_word_real e-x)<=de) in EB.
 destruct (policy_transport_multiply _ _ _ _ _ _ EF EF SqRoom EB EB) as [SqF Sq].
 destruct (policy_transport_scale _ _ _ _ EF TwoF ltac:(rewrite TwoV;exact TwRoom) EB) as [TwF Tw].
 rewrite TwoV,(Rabs_pos_eq 2) in Tw by lra.
 fold (l47_square e) in SqF,Sq.
 fold (l47_double e) in TwF,Tw.
 destruct (policy_transport_add _ _ _ _ _ _ SqF TwF NumRoom Sq Tw) as [NF NB].
 fold (l47_mish_num e) in NF,NB.
 set (s:=x*x+2*x).
 assert (N:Rabs (fp32_word_real (l47_mish_num e)-s)<=l47_mish_poly_error v e).
 { unfold l47_mish_poly_error,s;fold x de.
   replace (x*x+2*x) with (x*x+x*2) by ring;lra. }
 destruct (policy_transport_add_word _ _ _ _ NF TwoF ltac:(rewrite TwoV;exact DenRoom) N) as [DF D].
 rewrite TwoV in D;fold (l47_mish_den e) in DF,D.
 set (n:=fp32_word_real (l47_mish_num e)) in *.
 set (d:=fp32_word_real (l47_mish_den e)) in *.
 set (en:=l47_mish_poly_error v e) in *.
 set (ed:=en+fp32_u*Rabs (n+2)) in *.
 assert (DPos:0<d) by (pose proof (bpow_gt_0 radix2 (-126));lra).
 assert (DAbs:bpow radix2 (-126)<=Rabs d<bpow radix2 126) by (rewrite Rabs_pos_eq;lra).
 destruct (l47_div_accuracy _ _ _ _ Doc NF DF Div DAbs DivRoom) as [QF QE].
 fold n d in QE.
 pose proof (exp_pos (fp32_word_real v)) as XP;fold x in XP.
 assert (SN:0<=s) by (unfold s;nra).
 assert (SAbs:Rabs s<=s+2) by (rewrite Rabs_pos_eq;lra).
 pose proof (l47_ratio_transport n d s (s+2) (fp32_word_real q) en ed
   (l47_div_error (n/d)) DPos ltac:(lra) SAbs N D QE) as QB.
 destruct (policy_transport_multiply v q (fp32_word_real v) (s/(s+2)) 0
   ((en+ed)/d+l47_div_error (n/d)) VF QF MulRoom
   ltac:(rewrite Rminus_diag,Rabs_R0;lra) QB) as [MF MB].
 split;[exact MF|].
 unfold policy_mish;rewrite policy_tanh_softplus.
 unfold policy_mish_ratio;fold x s.
 unfold l47_mish_own;fold n d en ed.
 repeat rewrite Rmult_0_r in MB.
 repeat rewrite Rmult_0_l in MB.
 repeat rewrite Rplus_0_r in MB.
 exact MB.
Qed.

Definition l47_tanh_num e := policy_subtract policy_one e.
Definition l47_tanh_den e := policy_add policy_one e.
Definition l47_tanh_core_own t e :=
 let n:=fp32_word_real (l47_tanh_num e) in
 let d:=fp32_word_real (l47_tanh_den e) in
 let z:=fp32_word_real e in
 (2*l47_exp_error (fp32_word_real t)+fp32_u*Rabs (1-z)+fp32_u*Rabs (1+z))/d+
 l47_div_error (n/d).

Definition l47_tanh_core_room t e :=
 let n:=fp32_word_real (l47_tanh_num e) in
 let d:=fp32_word_real (l47_tanh_den e) in
 let z:=fp32_word_real e in
 exp (fp32_word_real t)*(1+fp32_exp_hw_rho (fp32_word_real t))<bpow radix2 128 /\
 Rabs (1-z)<=policy_overflow /\ Rabs (1+z)<=policy_overflow /\
 bpow radix2 (-126)<=d<bpow radix2 126 /\
 Rabs (n/d)<bpow radix2 128*(2097151/2097152).

Lemma l47_tanh_core : forall hw t e q,
 fp32_hardware_documented hw -> policy_finite t ->
 floating_hardware_compute hw HardwareFP32ExpV1 t=Some e ->
 floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_tanh_num e) (l47_tanh_den e)=Some q ->
 l47_tanh_core_room t e ->
 policy_finite q /\
 Rabs (fp32_word_real q-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))<=l47_tanh_core_own t e.
Proof.
 intros hw t e q Doc TF Ex Div [ExRoom [NRoom [DRoom [DRange DivRoom]]]].
 destruct (l47_exp_accuracy _ _ _ Doc TF Ex ExRoom) as [EF EB].
 destruct policy_one_finite as [OF OV].
 destruct (l2_subtract_relative policy_one e OF EF ltac:(rewrite OV;exact NRoom)) as [NF NE].
 destruct (policy_add_relative policy_one e OF EF ltac:(rewrite OV;exact DRoom)) as [DF [_ DE]].
 fold (l47_tanh_num e) in NF,NE;fold (l47_tanh_den e) in DF,DE.
 rewrite OV in NE,DE.
 set (n:=fp32_word_real (l47_tanh_num e)) in *.
 set (d:=fp32_word_real (l47_tanh_den e)) in *.
 set (z:=fp32_word_real e) in *.
 set (et:=exp (fp32_word_real t)) in *.
 set (er:=l47_exp_error (fp32_word_real t)) in *.
 assert (ET:0<et) by (unfold et;apply exp_pos).
 assert (DP:0<d) by (pose proof (bpow_gt_0 radix2 (-126));lra).
 assert (DAbs:bpow radix2 (-126)<=Rabs d<bpow radix2 126) by (rewrite Rabs_pos_eq;lra).
 destruct (l47_div_accuracy _ _ _ _ Doc NF DF Div DAbs DivRoom) as [QF QE].
 fold n d in QE.
 assert (N0:Rabs (1-et)<=1+et) by (apply Rabs_le;lra).
 assert (NC:Rabs (n-(1-et))<=er+fp32_u*Rabs (1-z)).
 { pose proof (Rabs_triang (n-(1-z)) (-(z-et))) as T.
   replace (n-(1-z)+ -(z-et)) with (n-(1-et)) in T by ring.
   rewrite Rabs_Ropp in T;lra. }
 assert (DC:Rabs (d-(1+et))<=er+fp32_u*Rabs (1+z)).
 { pose proof (Rabs_triang (d-(1+z)) (z-et)) as T.
   replace (d-(1+z)+(z-et)) with (d-(1+et)) in T by ring;lra. }
 pose proof (l47_ratio_transport n d (1-et) (1+et) (fp32_word_real q) _ _ _
   DP ltac:(lra) N0 NC DC QE) as Bound.
 split;[exact QF|unfold l47_tanh_core_own;fold n d z er].
 replace (2*er+fp32_u*Rabs (1-z)+fp32_u*Rabs (1+z)) with
  ((er+fp32_u*Rabs (1-z))+(er+fp32_u*Rabs (1+z))) by ring.
 exact Bound.
Qed.

Definition l47_tanh_arg x :=
 if Rlt_dec (fp32_word_real x) 0 then policy_multiply x l2_two else policy_multiply x l2_mtwo.
Definition l47_tanh_result x q :=
 if Rlt_dec (fp32_word_real x) 0 then policy_multiply q l2_minus_one else q.
Definition l47_tanh_own x e :=
 l47_tanh_core_own (l47_tanh_arg x) e+fp32_u*Rabs (fp32_word_real x)+policy_tiny.

Lemma l47_tanh_local : forall hw x e q,
 fp32_hardware_documented hw -> policy_finite x ->
 2*Rabs (fp32_word_real x)<=policy_overflow ->
 floating_hardware_compute hw HardwareFP32ExpV1 (l47_tanh_arg x)=Some e ->
 floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_tanh_num e) (l47_tanh_den e)=Some q ->
 l47_tanh_core_room (l47_tanh_arg x) e -> Rabs (fp32_word_real q)<=policy_overflow ->
 policy_finite (l47_tanh_result x q) /\
 Rabs (fp32_word_real (l47_tanh_result x q)-tanh (fp32_word_real x))<=l47_tanh_own x e.
Proof.
 intros hw x e q Doc XF Room Exp Div Core QRoom.
 unfold l47_tanh_own in *.
 unfold l47_tanh_arg,l47_tanh_result in *.
 destruct (Rlt_dec (fp32_word_real x) 0) as [Neg|Pos].
 - destruct l2_two_value as [SF SV].
   assert (R:Rabs (fp32_word_real x*fp32_word_real l2_two)<=policy_overflow)
     by (rewrite SV,Rabs_mult,(Rabs_pos_eq 2) by lra;lra).
   destruct (policy_multiply_error x l2_two XF SF R) as [TF [_ TE]].
   rewrite SV,Rabs_mult,(Rabs_pos_eq 2) in TE by lra.
   set (t:=policy_multiply x l2_two) in *.
   destruct (l47_tanh_core _ _ _ _ Doc TF Exp Div Core) as [QF QE].
   destruct (l2_negate_exact q QF QRoom) as [F Value].
   split;[exact F|rewrite Value].
   pose proof (l2_tanh_shift (fp32_word_real t) (fp32_word_real x*2)) as Shift.
   replace ((1-exp (fp32_word_real x*2))/(1+exp (fp32_word_real x*2))) with
    (-tanh (fp32_word_real x)) in Shift.
   2:{ rewrite l2_tanh_exp;replace (-2*fp32_word_real x) with (-(fp32_word_real x*2)) by ring.
       rewrite exp_Ropp;pose proof (exp_pos (fp32_word_real x*2));field;repeat split;lra. }
   pose proof (Rabs_triang
    (fp32_word_real q-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))
    ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))- -tanh (fp32_word_real x))) as T.
   replace (fp32_word_real q-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))+
    ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))- -tanh (fp32_word_real x))) with
    (-(-fp32_word_real q-tanh (fp32_word_real x))) in T by ring.
   rewrite Rabs_Ropp in T.
   pose proof (bpow_gt_0 radix2 (-150));unfold policy_tiny in *;lra.
 - destruct l2_mtwo_value as [SF SV].
   assert (R:Rabs (fp32_word_real x*fp32_word_real l2_mtwo)<=policy_overflow)
     by (rewrite SV,Rabs_mult,(Rabs_left (-2)) by lra;lra).
   destruct (policy_multiply_error x l2_mtwo XF SF R) as [TF [_ TE]].
   rewrite SV,Rabs_mult,(Rabs_left (-2)) in TE by lra.
   set (t:=policy_multiply x l2_mtwo) in *.
   destruct (l47_tanh_core _ _ _ _ Doc TF Exp Div Core) as [QF QE].
   split;[exact QF|].
   pose proof (l2_tanh_shift (fp32_word_real t) (fp32_word_real x* -2)) as Shift.
   replace ((1-exp (fp32_word_real x* -2))/(1+exp (fp32_word_real x* -2))) with
    (tanh (fp32_word_real x)) in Shift by (rewrite l2_tanh_exp;f_equal;f_equal;f_equal;ring).
   pose proof (Rabs_triang
    (fp32_word_real q-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))
    ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))-tanh (fp32_word_real x))) as T.
   replace (fp32_word_real q-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))+
    ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))-tanh (fp32_word_real x))) with
    (fp32_word_real q-tanh (fp32_word_real x)) in T by ring.
   pose proof (bpow_gt_0 radix2 (-150));unfold policy_tiny in *;lra.
Qed.

Definition l47_mish_word c bias q := policy_multiply (policy_add c bias) q.
Definition l47_volume_word c bias q1 q2 := l47_tanh_result (l47_mish_word c bias q1) q2.
Definition l47_volume_bound c bias e1 q1 e2 E :=
 8/5*l2a_biased_bound c bias E+l47_mish_own (policy_add c bias) e1 q1+
 l47_tanh_own (l47_mish_word c bias q1) e2.

Record l47_volume_hardware_room hw c bias e1 q1 e2 q2 : Prop := {
 l47_bias_valid : policy_finite bias;
 l47_bias_headroom : Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow;
 l47_mish_range : Rabs (fp32_word_real (policy_add c bias))<=20;
 l47_mish_exp : floating_hardware_compute hw HardwareFP32ExpV1 (policy_add c bias)=Some e1;
 l47_mish_exp_headroom : let v:=fp32_word_real (policy_add c bias) in
   exp v*(1+fp32_exp_hw_rho v)<bpow radix2 128;
 l47_mish_div : floating_hardware_binary_compute hw HardwareFP32DivV1
   (l47_mish_num e1) (l47_mish_den e1)=Some q1;
 l47_mish_headroom : l47_mish_room (policy_add c bias) e1 q1;
 l47_tanh_headroom : 2*Rabs (fp32_word_real (l47_mish_word c bias q1))<=policy_overflow;
 l47_tanh_exp : floating_hardware_compute hw HardwareFP32ExpV1
   (l47_tanh_arg (l47_mish_word c bias q1))=Some e2;
 l47_tanh_div : floating_hardware_binary_compute hw HardwareFP32DivV1
   (l47_tanh_num e2) (l47_tanh_den e2)=Some q2;
 l47_tanh_core_headroom : l47_tanh_core_room (l47_tanh_arg (l47_mish_word c bias q1)) e2;
 l47_tanh_div_headroom : Rabs (fp32_word_real q2)<=policy_overflow
}.

Lemma l47_volume_tail : forall hw c bias e1 q1 e2 q2 X E,
 fp32_hardware_documented hw -> policy_finite c ->
 l47_volume_hardware_room hw c bias e1 q1 e2 q2 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l47_volume_word c bias q1 q2) /\
 Rabs (fp32_word_real (l47_volume_word c bias q1 q2)-l2v47_real X bias)<=
 l47_volume_bound c bias e1 q1 e2 E.
Proof.
 intros hw c bias e1 q1 e2 q2 X E Doc CF
   [BF BR VR ME MER MD MR TR TE TD TC TDR] Close.
 destruct (policy_transport_add_word _ _ _ _ CF BF BR Close) as [VF VE].
 destruct (l47_mish_local _ _ _ _ Doc VF VR ME MER MD MR) as [MF M].
 fold (l47_mish_word c bias q1) in MF,M.
 pose proof (policy_activation_transport policy_mish (8/5) _ (X+fp32_word_real bias)
   (fp32_word_real (policy_add c bias)) _ _ ltac:(lra) policy_mish_lipschitz VE M) as Mish.
 destruct (l47_tanh_local _ _ _ _ Doc MF TR TE TD TC TDR) as [OF O].
 split;[exact OF|].
 unfold l47_volume_word,l2v47_real,l47_volume_bound,l2a_biased_bound.
 pose proof (policy_activation_transport tanh 1 _ (policy_mish (X+fp32_word_real bias))
   (fp32_word_real (l47_mish_word c bias q1)) _ _ ltac:(lra) policy_tanh_lipschitz Mish O) as Out.
 lra.
Qed.

Theorem l47_volume_original : forall hw s w x b oc p c bias e1 q1 e2 q2 X,
 fp32_hardware_documented hw ->
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l47_volume_hardware_room hw c bias e1 q1 e2 q2 ->
 policy_finite (l47_volume_word c bias q1 q2) /\
 Rabs (fp32_word_real (l47_volume_word c bias q1 q2)-l2v47_real X bias)<=
 l47_volume_bound c bias e1 q1 e2 (l2v_conv_bound s w x b oc p).
Proof.
 intros hw s w x b oc p c bias e1 q1 e2 q2 X Doc K WV XV WS XS Rel <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l47_volume_tail _ _ _ _ _ _ _ _ _ Doc F Room E).
Qed.

(** The NDHWC input and KRSC weights flatten only the width and channel
    coordinates. These equalities apply to signed products and absolute mass. *)
Theorem l47_volume_products : forall I KD KH KW (term:nat->nat->nat->nat->R), (0<I)%nat ->
 policy_sum KD (fun d=>policy_sum KH (fun h=>policy_sum (KW*I)
   (fun q=>term (q mod I)%nat d h (q/I)%nat))) =
 policy_sum I (fun i=>policy_sum KD (fun d=>policy_sum KH (fun h=>policy_sum KW (term i d h)))).
Proof.
 intros I KD KH KW term Positive.
 rewrite (policy_sum_swap I KD).
 apply policy_sum_ext;intros d _.
 rewrite (policy_sum_swap I KH).
 apply policy_sum_ext;intros h _.
 exact (l2ac_term_exchange I KW (fun i w=>term i d h w) Positive).
Qed.

Theorem l47_volume_input_address : forall b D H W I od oh ow kd kh kw c,
 (((b*D+od+kd)*H+oh+kh)*(W*I)+(ow*I+kw*I+c))%nat=
 ((((b*D+(od+kd))*H+(oh+kh))*W+(ow+kw))*I+c)%nat.
Proof. intros;ring. Qed.

Theorem l47_volume_tap_offset : forall q KH row depth,
 (0<KH)%nat -> (KH*row<=depth)%nat ->
 ((q/KH)*depth+(q mod KH)*row=q*row+(q/KH)*(depth-KH*row))%nat.
Proof.
 intros q KH row depth Pos Fits.
 pose proof (Nat.div_mod q KH ltac:(lia)).
 nia.
Qed.

Lemma l47_volume_tap_fits_u32 : forall q,
 (q<9)%nat -> (Z.of_nat q mod 4294967296=Z.of_nat q)%Z.
Proof. intros q Q;apply Z.mod_small;lia. Qed.

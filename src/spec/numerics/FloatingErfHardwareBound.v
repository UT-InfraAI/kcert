(** All-input accuracy for the permitted results of fp32-erf-hw/v1. *)
From Stdlib Require Import ZArith.ZArith QArith.QArith Reals.Reals Reals.Qreals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingErfSoftware FloatingErfHardware FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput
 FloatingApproxRounding FloatingExpApproxBound FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate
 FloatingErfApproximation FloatingErfBound FloatingErfAccuracy FloatingErfHardwareApproximation FloatingHardwareBound
 FloatingLogBound PolicyOperations PolicyChains.
Import ListNotations.
From Kcert.Spec.problem Require Import HardwareArithmeticContract.
Open Scope R_scope.

Local Ltac word_finite :=
 split;[apply fp32_constant_valid;lia|apply logk_constant_finite;lia].

(** An FMA in Horner's method. M and E bound the exact accumulator and its
    accumulated error. The last two hypotheses are rational checks. *)
Local Lemma erh_step : forall a v c A M E C B D,
 policy_finite a -> policy_finite v -> policy_finite c ->
 Rabs (fp32_word_real v)<=3 -> Rabs A<=M ->
 Rabs (fp32_word_real a-A)<=E -> Rabs (fp32_word_real c)<=C ->
 3*M+C<=B -> B+3*E<=32 ->
 (B+3*E)*fp32_u+policy_tiny+3*E<=D ->
 policy_finite (policy_fma a v c) /\
 Rabs (A*fp32_word_real v+fp32_word_real c)<=B /\
 Rabs (fp32_word_real (policy_fma a v c)-(A*fp32_word_real v+fp32_word_real c))<=D.
Proof.
 intros a v c A M E C B D AF VF CF V AM AE CC Mag Room Budget.
 set (w:=fp32_word_real v) in *. set (z:=fp32_word_real c) in *.
 set (p:=fp32_word_real a) in *.
 assert (Exact:Rabs (A*w+z)<=B).
 { pose proof (Rabs_triang (A*w) z). rewrite Rabs_mult in H.
   assert (Rabs A*Rabs w<=M*3) by (apply Rmult_le_compat;try apply Rabs_pos;assumption). lra. }
 assert (Acc:Rabs ((p-A)*w)<=3*E).
 { rewrite Rabs_mult,Rmult_comm. apply Rmult_le_compat;try apply Rabs_pos;assumption. }
 assert (Pre:Rabs (p*w+z)<=B+3*E).
 { replace (p*w+z) with ((p-A)*w+(A*w+z)) by ring.
   eapply Rle_trans;[apply Rabs_triang|lra]. }
 destruct (policy_fma_error a v c AF VF CF ltac:(fold p w z;unfold policy_overflow;lra))
   as [Fin [_ Round]]. fold p w z in Round.
 split;[exact Fin|split;[exact Exact|]].
 set (r:=fp32_word_real (policy_fma a v c)) in *.
 replace (r-(A*w+z)) with ((r-(p*w+z))+(p-A)*w) by ring.
 eapply Rle_trans;[apply Rabs_triang|].
 pose proof (Rmult_le_compat_l fp32_u _ _ ltac:(rewrite fp32_u_value;lra) Pre).
 lra.
Qed.

Local Lemma erh_shift_exact : forall a, (1065353216<=a<1082130432)%Z ->
 fp32_round (fp32_word_real a + -1) = fp32_word_real a + -1.
Proof.
 intros a Range. set (k:=(a/8388608)%Z). set (j:=(a mod 8388608)%Z).
 pose proof (Z.div_mod a 8388608 ltac:(lia)) as Eq;fold k j in Eq.
 pose proof (Z.mod_pos_bound a 8388608 ltac:(lia)) as J;fold j in J.
 destruct (fp32_normal_word_real k j ltac:(lia) J) as [_ V].
 replace (k*8388608+j)%Z with a in V by lia. rewrite V.
 assert (K:k=127%Z \/ k=128%Z) by lia. destruct K as [K|K];rewrite K.
 - replace (IZR (8388608+j)*bpow radix2 (127-150)+ -1) with (IZR j*bpow radix2 (-23)).
   + rewrite fp32_round_exact by lia;reflexivity.
   + rewrite plus_IZR;change (bpow radix2 (127-150)) with (/8388608);change (bpow radix2 (-23)) with (/8388608);field.
 - replace (IZR (8388608+j)*bpow radix2 (128-150)+ -1) with (IZR (4194304+j)*bpow radix2 (-22)).
   + rewrite fp32_round_exact by lia;reflexivity.
   + rewrite !plus_IZR;change (bpow radix2 (128-150)) with (/4194304);change (bpow radix2 (-22)) with (/4194304);field.
Qed.

Local Lemma erh_argument_bound : forall x,
 (1065353216 <= erh_magnitude x < 1082130432)%Z ->
 policy_finite (erh_argument x) /\
 Rabs (fp32_word_real (erh_argument x) -
   qpoly_eval erh_poly (fp32_word_real (erh_magnitude x)-1)) <= 32/10000000.
Proof.
 intros x Range. set (a:=erh_magnitude x) in *.
 assert (AF:policy_finite a) by word_finite.
 assert (T:1<=fp32_word_real a<=4).
 { split;[rewrite <-erfa_one_value|rewrite <-erfa_four_value];apply fp32_positive_real_nondecreasing;lia. }
 assert (Minus:policy_finite 3212836864%Z) by word_finite.
 destruct (fp32_add_round a 3212836864 (policy_add a 3212836864) (proj2 AF) (proj2 Minus)
   ltac:(rewrite erfa_minus_one_value;apply Rabs_le;lra) (policy_binary_some _ _ _ AF Minus)) as [VF VR].
 rewrite erfa_minus_one_value,erh_shift_exact in VR by exact Range.
 set (v:=erh_shift x). change (fp32_word_real v=fp32_word_real a-1) in VR.
 assert (V:policy_finite v) by (split;[apply (policy_binary_valid ComputeAdd a _ AF Minus)|exact VF]).
 assert (R:Rabs (fp32_word_real v)<=3) by (rewrite VR;apply Rabs_le;lra).
 assert (Values:
  fp32_word_real 1004111798%Z=Q2R (7128027#1073741824) /\
  fp32_word_real 3173142397%Z=Q2R (-10637181#268435456) /\
  fp32_word_real 3210210301%Z=Q2R (-14150653#16777216) /\
  fp32_word_real 3223905467%Z=Q2R (-11068603#4194304)).
 { repeat split;erf_word_value. }
 destruct Values as [K4 [K3 [K2 K1]]].
 assert (K0:fp32_word_real 0%Z=0) by (vm_compute;reflexivity).
 set (r3:=policy_fma 1004111798%Z v 3173142397%Z).
 destruct (erh_step 1004111798%Z v 3173142397%Z (fp32_word_real 1004111798%Z) (7/1000) (0) (4/100) (61/1000) (4/1000000000)
   ltac:(word_finite) V ltac:(word_finite) R ltac:(rewrite K4;unfold Q2R;cbn;apply Rabs_le;lra) ltac:(rewrite Rminus_diag,Rabs_R0;lra)
   ltac:(rewrite K3;unfold Q2R;cbn;apply Rabs_le;lra) ltac:(lra) ltac:(lra)
   ltac:(rewrite fp32_u_value,policy_tiny_value;lra)) as [F3 [B3 E3]]. fold r3 in F3,E3.
 set (r2:=policy_fma r3 v 3210210301%Z).
 destruct (erh_step r3 v 3210210301%Z _ (61/1000) (4/1000000000) (844/1000) (103/100) (8/100000000)
   F3 V ltac:(word_finite) R B3 E3
   ltac:(rewrite K2;unfold Q2R;cbn;apply Rabs_le;lra) ltac:(lra) ltac:(lra)
   ltac:(rewrite fp32_u_value,policy_tiny_value;lra)) as [F2 [B2 E2]]. fold r2 in F2,E2.
 set (r1:=policy_fma r2 v 3223905467%Z).
 destruct (erh_step r2 v 3223905467%Z _ (103/100) (8/100000000) (264/100) (6) (61/100000000)
   F2 V ltac:(word_finite) R B2 E2
   ltac:(rewrite K1;unfold Q2R;cbn;apply Rabs_le;lra) ltac:(lra) ltac:(lra)
   ltac:(rewrite fp32_u_value,policy_tiny_value;lra)) as [F1 [B1 E1]]. fold r1 in F1,E1.
 set (r0:=policy_fma r1 v 0%Z).
 destruct (erh_step r1 v 0%Z _ (6) (61/100000000) (0) (18) (32/10000000)
   F1 V ltac:(word_finite) R B1 E1
   ltac:(rewrite K0;unfold Q2R;cbn;apply Rabs_le;lra) ltac:(lra) ltac:(lra)
   ltac:(rewrite fp32_u_value,policy_tiny_value;lra)) as [F0 [B0 E0]]. fold r0 in F0,E0.
 split;[exact F0|].
 change (Rabs (fp32_word_real r0-qpoly_eval erh_poly (fp32_word_real a-1))<=32/10000000).
 rewrite <-VR. unfold erh_poly;cbn [qpoly_eval]. rewrite Q2R_zero.
 rewrite K0,K1,K2,K3,K4 in E0.
 eapply Rle_trans;[|exact E0]. right. f_equal. ring.
Qed.


Local Lemma erh_exponential_lipschitz : forall a b, a<=1 -> b<=1 ->
 Rabs (exp a-exp b)<=3*Rabs (a-b).
Proof.
 intros a b A B. destruct (MVT_abs exp exp b a) as [c [Eq Between]].
 { intros;apply derivable_pt_lim_exp. }
 assert (c<=1) by (destruct (Rle_dec b a);unfold Rmin,Rmax in Between;destruct (Rle_dec b a);lra).
 pose proof (exp_two_c_bound c H). rewrite Eq,(Rabs_pos_eq (exp c)) by (left;apply exp_pos).
 apply Rmult_le_compat_r;[apply Rabs_pos|assumption].
Qed.

Local Lemma erh_exp_enclosure : forall w e p,
 policy_finite w -> fp32_exp_hw_permitted w e ->
 -18 <= p <= 1/2 -> Rabs (fp32_word_real w-p)<=32/10000000 ->
 policy_finite e /\ Rabs (fp32_word_real e-exp p)<=21/1000000.
Proof.
 intros w e p [WV WF] Permitted P Close.
 set (r:=fp32_word_real w) in *.
 pose proof Close as Range;apply Rabs_le_inv in Range.
 assert (R:Rabs r<=19) by (apply Rabs_le;lra).
 pose proof (exp_two_c_bound r ltac:(lra)) as Exp.
 pose proof (erh_exponential_lipschitz r p ltac:(lra) ltac:(lra)) as L.
 pose proof (declared_hardware_scalar_contract_sound w e WV Permitted WF) as Bound.
 fold r in Bound. rewrite hw_scalar_contract_rho in Bound.
 unfold fp32_exp_hw_rho in Bound.
 change (bpow radix2 _) with (bpow radix2 (-125)) in Bound at 1.
 assert (Small: (/1048576+/8388608*Rabs r)*exp r <= 10/1000000).
 { assert (H:(/1048576+/8388608*Rabs r)*exp r <= (/1048576+/8388608*19)*3).
   { apply Rmult_le_compat;[pose proof (Rabs_pos r);lra|left;apply exp_pos|lra|exact Exp]. } lra. }
 destruct Bound as [[EF Bound]|[_ Overflow]].
 - split;[split;[exact (floating_hardware_unary_permitted_valid HardwareFP32ExpV1 w e Permitted)|exact EF]|].
   change (bpow radix2 (-125)) with (/42535295865117307932921825928971026432) in Bound.
   replace (fp32_word_real e-exp p) with ((fp32_word_real e-exp r)+(exp r-exp p)) by ring.
   eapply Rle_trans;[apply Rabs_triang|lra].
 - change (bpow radix2 _) with 340282366920938463463374607431768211456 in Overflow. nra.
Qed.

Local Lemma erh_poly_range : forall v, 0<=v<=3 -> -18<=qpoly_eval erh_poly v<=1/2.
Proof.
 intros v V.
 assert (A:qpoly_nonnegb 8 (qpoly_add [18%Q] erh_poly) 1 3 3=true) by (vm_compute;reflexivity).
 assert (B:qpoly_nonnegb 8 (qpoly_add [(1#2)%Q] (qpoly_scale (-1) erh_poly)) 1 3 3=true) by (vm_compute;reflexivity).
 apply (qpoly_nonnegb_sound _ _ _ _ _ v) in A,B;try (cbn;lra).
 rewrite qpoly_eval_add in A,B. rewrite qpoly_eval_scale in B.
 cbn [qpoly_eval] in A,B. unfold Q2R in A,B;cbn [Qnum Qden] in A,B. lra.
Qed.

Local Lemma erh_unsigned_accuracy : forall x e,
 (1065353216<=erh_magnitude x<1082130432)%Z -> fp32_exp_hw_permitted (erh_argument x) e ->
 policy_finite (erh_unsigned e) /\ 0 < fp32_word_real (erh_unsigned e) /\
 Rabs (fp32_word_real (erh_unsigned e)-erf (fp32_word_real (erh_magnitude x)))<=5/1000000.
Proof.
 intros x e Range Permitted.
 set (t:=fp32_word_real (erh_magnitude x)).
 assert (T:1<=t<=4).
 { unfold t;split;[rewrite <-erfa_one_value|rewrite <-erfa_four_value];apply fp32_positive_real_nondecreasing;lia. }
 set (p:=qpoly_eval erh_poly (t-1)).
 destruct (erh_argument_bound x Range) as [WF W]. fold t p in W.
 pose proof (erh_poly_range (t-1) ltac:(lra)) as P;fold p in P.
 destruct (erh_exp_enclosure _ _ p WF Permitted P W) as [EF E].
 pose proof (exp_two_c_bound p ltac:(lra)). pose proof (exp_pos p).
 pose proof (erh_real_approximation t T) as Approx. fold p in Approx.
 assert (Scale:fp32_word_real 3189838603%Z = - Q2R erh_c) by (unfold erh_c;erf_word_value).
 assert (C:Q2R erh_c=10556171/67108864) by (unfold erh_c,Q2R;cbn;field).
 apply Rabs_le_inv in E,Approx.
 assert (Room:Rabs (fp32_word_real 3189838603%Z*fp32_word_real e+fp32_word_real 1065353216%Z)<=2)
  by (rewrite Scale,C,erfa_one_value;apply Rabs_le;lra).
 destruct (policy_fma_error 3189838603 e 1065353216 ltac:(word_finite) EF ltac:(word_finite)
   ltac:(unfold policy_overflow;lra)) as [UF [_ Round]].
 change (policy_finite (erh_unsigned e)) in UF. split;[exact UF|].
 change (policy_fma 3189838603 e 1065353216) with (erh_unsigned e) in Round.
 assert (Err:fp32_u*Rabs (fp32_word_real 3189838603%Z*fp32_word_real e+fp32_word_real 1065353216%Z)+policy_tiny
    <=13/100000000) by (rewrite fp32_u_value,policy_tiny_value;lra).
 apply Rle_trans with (r3:=13/100000000) in Round;[|exact Err].
 rewrite Scale,C,erfa_one_value in Round. rewrite C in Approx. apply Rabs_le_inv in Round.
 split;[lra|apply Rabs_le;lra].
Qed.

Theorem fp32_erf_hw_permitted_finite_accuracy : forall x y,
 policy_finite x -> fp32_erf_hw_permitted x y -> policy_finite y /\
 Rabs (fp32_word_real y-erf (fp32_word_real x))<=
   /IZR hardware_erf_relative_denominator*Rabs (erf (fp32_word_real x))+bpow radix2 hardware_erf_additive_power.
Proof.
 intros x y [XV XF]. unfold hardware_erf_relative_denominator,hardware_erf_additive_power.
 unfold fp32_erf_hw_permitted. destruct (erh_middle x) eqn:Middle.
 - intros [_ [e [Perm ->]]]. unfold erh_middle in Middle;apply andb_prop in Middle as [Lo Hi].
   apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
   destruct (erh_unsigned_accuracy x e ltac:(lia) Perm) as [[UV UF] [Pos Close]].
   set (a:=erh_magnitude x) in *. set (u:=erh_unsigned e) in *.
   destruct (erfa_input x XV ltac:(change (a<2139095040)%Z;lia)) as [_ [_ [Abs [Sign Real]]]].
   fold (erh_magnitude x) in Abs,Sign,Real;fold a in Abs,Sign,Real.
   pose proof (erfa_positive_word u UV UF Pos) as U.
   assert (T:1<=fp32_word_real a) by (rewrite <-erfa_one_value;apply fp32_positive_real_nondecreasing;lia).
   pose proof (erf_nondecreasing 1 _ T).
   pose proof (erf_small_approximation 1 ltac:(lra)) as [_ ErfOne].
   pose proof (bpow_gt_0 radix2 (-150)).
   unfold erh_signed;fold a u. rewrite Sign. destruct (2147483648 <=? x)%Z.
   + rewrite erfa_wrap_small by lia.
     destruct (erfa_negative_word u U) as [F V]. split;[split;[apply fp32_constant_valid;lia|exact F]|].
     rewrite V,Real,erf_odd,Rabs_Ropp. replace (-fp32_word_real u- -erf (fp32_word_real a)) with
       (-(fp32_word_real u-erf (fp32_word_real a))) by ring. rewrite Rabs_Ropp.
     rewrite (Rabs_pos_eq (erf (fp32_word_real a))) by lra. lra.
   + rewrite Z.add_0_r,erfa_wrap_small by lia. split;[split;assumption|].
     rewrite Real,(Rabs_pos_eq (erf (fp32_word_real a))) by lra. lra.
 - intros Computed. destruct (fp32_erf_approx_finite_accuracy x y XV XF Computed) as [F B].
   split;[split;[eapply fp32_erf_approx_valid;exact Computed|exact F]|].
   pose proof (Rabs_pos (erf (fp32_word_real x)));lra.
Qed.

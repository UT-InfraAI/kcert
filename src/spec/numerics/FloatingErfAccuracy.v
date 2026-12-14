(** * Proved accuracy of the declared FP32 error function.
    [fp32_erf_approx_finite_accuracy]: for every finite input [x], the result
    of [fp32-erf-approx/v1] is finite and
    [|y - erf x| <= 2^-22 |erf x| + 2^-150]. The additive term is the
    subnormal rounding of the final operation near zero. Every per-site
    arithmetic choice gives the reference result. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals QArith.QArith Reals.Qreals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingErfSoftware FloatingPositiveBits FloatingExpExpansionTrace.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingExpApproxBound FloatingLogBound
 FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate FloatingErfApproximation FloatingErfBound.
Import ListNotations.
Open Scope R_scope.
Local Notation fp32_finite w := (reference_finite Binary32 (reference_from_bits Binary32 w)=true).

(** ** The magnitude of the input. *)
Lemma erfa_one_value : fp32_word_real 1065353216%Z=1.
Proof. fp32_constant_value 8388608 8388608. Qed.
Lemma erfa_four_value : fp32_word_real 1082130432%Z=4.
Proof. fp32_constant_value 8388608 2097152. Qed.
Lemma erfa_minus_one_value : fp32_word_real 3212836864%Z= -1.
Proof. fp32_constant_value 8388608 8388608. Qed.
Lemma erfa_shift_value : fp32_word_real 3223322624%Z= -(5/2).
Proof. fp32_constant_value 10485760 4194304. Qed.
Lemma erfa_input : forall raw,floating_raw_valid Binary32 raw -> (raw mod 2147483648<2139095040)%Z ->
 fp32_finite raw /\ fp32_finite (raw mod 2147483648)%Z /\
 fp32_word_real (raw mod 2147483648)%Z=Rabs (fp32_word_real raw) /\
 (raw-raw mod 2147483648=if (2147483648 <=? raw)%Z then 2147483648 else 0)%Z /\
 fp32_word_real raw=(if (2147483648 <=? raw)%Z then -fp32_word_real (raw mod 2147483648) else fp32_word_real (raw mod 2147483648)).
Proof.
 intros raw Valid Finite.
 pose proof (fp32_finite_magnitude_reference raw Valid Finite) as RF.
 destruct (fp32_signed_magnitude_reference raw Valid RF) as [Magnitude [MF [Real Absolute]]].
 split;[exact RF|split;[exact MF|split;[exact Absolute|split;[|exact Real]]]].
 unfold floating_raw_valid in Valid;cbn in Valid.
 destruct (Z.leb_spec 2147483648 raw) as [Negative|Positive].
 - rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;lia).
   rewrite Q;lia.
 - rewrite Z.mod_small by lia;lia.
Qed.
(** [erf x] for [x = +-t] with [t >= 0]. *)
Lemma erfa_odd_abs : forall x,Rabs (erf x)=erf (Rabs x).
Proof.
 intros x;destruct (Rle_or_lt 0 x) as [Nonneg|Negative].
 - rewrite (Rabs_pos_eq x) by exact Nonneg;apply Rabs_pos_eq,erf_nonnegative,Nonneg.
 - rewrite (Rabs_left x) by exact Negative.
   replace x with (-(-x)) at 1 by ring;rewrite erf_odd,Rabs_Ropp.
   apply Rabs_pos_eq,erf_nonnegative;lra.
Qed.

(** ** The small path, [|x| < 1]. *)
Theorem fp32_erf_small_core : forall raw,floating_raw_valid Binary32 raw -> (raw mod 2147483648<1065353216)%Z ->
 exists y,(forall choices,fp32_erf_small_graph choices raw=y) /\ floating_raw_valid Binary32 y /\ fp32_finite y /\
 Rabs (fp32_word_real y-erf (fp32_word_real raw))<=4*fp32_u*Rabs (erf (fp32_word_real raw))+bpow radix2 (-150)%Z.
Proof.
 intros raw Valid Small.
 destruct (erfa_input raw Valid ltac:(lia)) as [RF [MF [Absolute _]]].
 set (x:=fp32_word_real raw) in *.
 assert (MagnitudeValid:(0<=raw mod 2147483648)%Z) by (apply Z.mod_pos_bound;lia).
 assert (XLess:Rabs x<1).
 { rewrite <-Absolute,<-erfa_one_value;apply fp32_positive_real_increasing;lia. }
 pose proof fp32_u_value as U;pose proof fp32_tiny_value as Tiny.
 (* the square *)
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply raw raw Valid Valid) as [square SC].
 assert (XX:Rabs (x*x)<1) by (rewrite Rabs_mult;pose proof (Rabs_pos x);nra).
 destruct (fp32_multiply_round raw raw square RF RF ltac:(fold x;lra) SC) as [SF SR];fold x in SR.
 assert (SV:floating_raw_valid Binary32 square) by (eapply floating_compute_binary_valid;exact SC).
 pose proof (fp32_round_error (x*x)) as SE;rewrite <-SR in SE.
 set (s:=fp32_word_real square) in *.
 assert (SAbs:Rabs s<=8388609/8388608).
 { pose proof (Rabs_triang (s-x*x) (x*x)) as T;replace (s-x*x+x*x) with s in T by ring.
   assert (fp32_u*Rabs (x*x)<=fp32_u) by (rewrite U;lra).
   rewrite U,Tiny in *;lra. }
 (* the polynomial *)
 destruct (erf_small_horner square SV SF SAbs) as [polynomial [PSame [PV [PF PE]]]];fold s in PE.
 set (q:=fp32_word_real polynomial) in *.
 assert (PMag:Rabs (qpoly_eval erf_small_coefficients s)<=1).
 { eapply Rle_trans;[apply (qpoly_qmagnitude_bound erf_small_coefficients (8388609#8388608) s);
    unfold Q2R;cbn [Qnum Qden];lra|].
   assert (M:Qle_bool (qpoly_qmagnitude erf_small_coefficients (8388609#8388608)) 1=true) by (vm_compute;reflexivity).
   apply Qle_bool_imp_le,Qle_Rle in M;replace (Q2R 1) with 1 in M by (unfold Q2R;cbn;field);exact M. }
 assert (QAbs:Rabs q<=2).
 { apply Rabs_le.
   apply Rabs_le_inv in PE.
   apply Rabs_le_inv in PMag.
   rewrite U in PE.
   split;lra. }
 (* the final FMA *)
 destruct (floating_compute_fma_total Binary32 NearestEven polynomial raw raw PV Valid Valid) as [y YC].
 assert (VBound:Rabs (q*x+x)<=170141183460469231731687303715884105728).
 { pose proof (Rabs_triang (q*x) x) as T;rewrite Rabs_mult in T.
   assert (Rabs q*Rabs x<=2*1) by (apply Rmult_le_compat;try apply Rabs_pos;lra);lra. }
 destruct (fp32_fma_round polynomial raw raw y PF RF RF VBound YC) as [YF YR];fold q x in YR.
 assert (YV:floating_raw_valid Binary32 y) by (eapply floating_compute_fma_valid;exact YC).
 exists y;split.
 { intros choices;unfold fp32_erf_small_graph;cbv zeta.
   rewrite (fp32_choice_binary_non_nan_exact choices 7 ComputeMultiply raw raw square Valid Valid SC
    ltac:(apply expa_finite_not_nan;assumption)).
   rewrite (PSame choices).
   apply (fp32_choice_fma_non_nan_exact choices 21 polynomial raw raw y PV Valid Valid YC);
    apply expa_finite_not_nan;assumption. }
 split;[exact YV|split;[exact YF|]].
 (* accuracy *)
 rewrite YR.
 set (P:=qpoly_eval erf_small_coefficients) in *.
 set (X:=Rabs x) in *.
 assert (XPos:0<=X) by apply Rabs_pos.
 destruct (erf_small_approximation X ltac:(lra)) as [Approx Lower].
 assert (XSquare:X*X=x*x) by (unfold X;rewrite <-Rabs_mult;apply Rabs_pos_eq;nra).
 rewrite XSquare in Approx.
 assert (ErfAbs:Rabs (erf x)=erf X) by apply erfa_odd_abs.
 assert (Odd:Rabs (x+x*P (x*x)-erf x)<=373/100000000000*X).
 { destruct (Rle_or_lt 0 x) as [Nonneg|Negative].
   - unfold X in *;rewrite (Rabs_pos_eq x) in Approx|-* by exact Nonneg;exact Approx.
   - assert (Xx:x= -X) by (unfold X;rewrite Rabs_left by exact Negative;ring).
     replace (x+x*P (x*x)-erf x) with (-(X+X*P (x*x)-erf X)).
     + rewrite Rabs_Ropp;exact Approx.
     + rewrite Xx,erf_odd;ring. }
 (* Lipschitz step from [s] to [x*x] *)
 assert (Lip:Rabs (P s-P (x*x))<=7076/10000*Rabs (s-x*x)).
 { destruct erf_horner_constants as [_ [_ [M _]]].
   apply Qle_bool_imp_le,Qle_Rle in M;replace (Q2R (7076#10000)) with (7076/10000) in M by (unfold Q2R;cbn;field).
   eapply Rle_trans;[apply (erf_qpoly_lipschitz erf_small_coefficients erf_small_rho s (x*x));
     unfold erf_small_rho,Q2R;cbn [Qnum Qden];lra|].
   apply Rmult_le_compat_r;[apply Rabs_pos|exact M]. }
 assert (SClose:Rabs (s-x*x)<=fp32_u+bpow radix2 (-150)%Z).
 { assert (fp32_u*Rabs (x*x)<=fp32_u) by (rewrite U;lra);lra. }
 set (v:=q*x+x).
 assert (VClose:Rabs (v-(x+x*P (x*x)))<=X*(1358/1000*fp32_u+7076/10000*(fp32_u+bpow radix2 (-150)%Z))).
 { unfold v;replace (q*x+x-(x+x*P (x*x))) with (x*((q-P s)+(P s-P (x*x)))) by ring.
   rewrite Rabs_mult;fold X;apply Rmult_le_compat_l;[exact XPos|].
   eapply Rle_trans;[apply Rabs_triang|].
   assert (7076/10000*Rabs (s-x*x)<=7076/10000*(fp32_u+bpow radix2 (-150)%Z)) by (apply Rmult_le_compat_l;lra).
   lra. }
 set (E:=erf x) in *.
 assert (VE:Rabs (v-E)<=X*(1358/1000*fp32_u+7076/10000*(fp32_u+bpow radix2 (-150)%Z)+373/100000000000)).
 { pose proof (Rabs_triang (v-(x+x*P (x*x))) (x+x*P (x*x)-E)) as T.
   replace (v-(x+x*P (x*x))+(x+x*P (x*x)-E)) with (v-E) in T by ring;lra. }
 pose proof (fp32_round_error v) as Round.
 assert (VAbs:Rabs v<=Rabs E+Rabs (v-E)).
 { pose proof (Rabs_triang (v-E) E) as T;replace (v-E+E) with v in T by ring;lra. }
 assert (XE:8417/10000*X<=Rabs E) by (rewrite ErfAbs;exact Lower).
 pose proof (Rabs_triang (fp32_round v-v) (v-E)) as T;replace (fp32_round v-v+(v-E)) with (fp32_round v-E) in T by ring.
 rewrite U,Tiny in *;nra.
Qed.

(** ** The large path, [|x| >= 1]. *)
Lemma erfa_wrap_small : forall value,(0<=value<4294967296)%Z -> fp32_word_wrap value=value.
Proof. intros;unfold fp32_word_wrap;apply Z.mod_small;assumption. Qed.
Lemma erfa_shift_exact : forall magnitude,(1065353216<=magnitude<=1082130431)%Z ->
 fp32_round (fp32_word_real magnitude+ -(5/2))=fp32_word_real magnitude+ -(5/2).
Proof.
 intros magnitude Range.
 set (field:=(magnitude/8388608)%Z);set (fraction:=(magnitude mod 8388608)%Z).
 pose proof (Z.div_mod magnitude 8388608 ltac:(lia)) as Fields;fold field fraction in Fields.
 pose proof (Z.mod_pos_bound magnitude 8388608 ltac:(lia)) as FR;fold fraction in FR.
 assert (Field:(field=127 \/ field=128)%Z) by lia.
 destruct (fp32_normal_word_real field fraction ltac:(lia) FR) as [_ Value].
 replace (field*8388608+fraction)%Z with magnitude in Value by lia.
 rewrite Value.
 destruct Field as [F|F];rewrite F.
 - replace (IZR (8388608+fraction)*bpow radix2 (127-150)+ -(5/2)) with (IZR (fraction-12582912)*bpow radix2 (-23)).
   + rewrite fp32_round_exact by lia;reflexivity.
   + rewrite minus_IZR,plus_IZR;change (bpow radix2 (127-150)) with (/8388608);change (bpow radix2 (-23)) with (/8388608).
     field.
 - replace (IZR (8388608+fraction)*bpow radix2 (128-150)+ -(5/2)) with (IZR (2*fraction-4194304)*bpow radix2 (-23)).
   + rewrite fp32_round_exact by lia;reflexivity.
   + rewrite minus_IZR,mult_IZR,plus_IZR;change (bpow radix2 (128-150)) with (/4194304);change (bpow radix2 (-23)) with (/8388608).
     field.
Qed.
Lemma erfa_negative_word : forall word,(0<=word<2139095040)%Z ->
 fp32_finite (word+2147483648)%Z /\ fp32_word_real (word+2147483648)%Z= -fp32_word_real word.
Proof.
 intros word Range.
 assert (V:floating_raw_valid Binary32 (word+2147483648)%Z) by (apply fp32_constant_valid;lia).
 assert (M:((word+2147483648) mod 2147483648=word)%Z).
 { rewrite Z.mod_eq by lia;assert (Q:((word+2147483648)/2147483648=1)%Z) by (symmetry;apply Z.div_unique with word;lia).
   rewrite Q;lia. }
 destruct (erfa_input (word+2147483648)%Z V ltac:(lia)) as [F [_ [_ [_ Real]]]].
 rewrite M,(proj2 (Z.leb_le 2147483648 (word+2147483648)) ltac:(lia)) in Real;split;assumption.
Qed.
Lemma erfa_positive_word : forall word,floating_raw_valid Binary32 word -> fp32_finite word -> 0<fp32_word_real word ->
 (0<=word<2139095040)%Z.
Proof.
 intros word Valid Finite Positive.
 destruct (fp32_signed_magnitude_reference word Valid Finite) as [Magnitude [_ [Real _]]].
 destruct (Z_lt_le_dec word 2147483648) as [Small|Large].
 - rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;cbn in Valid;lia);lia.
 - exfalso;rewrite (proj2 (Z.leb_le 2147483648 word) Large) in Real.
   pose proof (fp32_positive_real_nonnegative (word mod 2147483648) ltac:(lia));lra.
Qed.
Theorem fp32_erf_large_core : forall raw,floating_raw_valid Binary32 raw ->
 (1065353216<=raw mod 2147483648<2139095040)%Z ->
 exists y,(forall choices,fp32_erf_large_graph choices raw=y) /\ floating_raw_valid Binary32 y /\ fp32_finite y /\
 Rabs (fp32_word_real y-erf (fp32_word_real raw))<=4*fp32_u*Rabs (erf (fp32_word_real raw))+bpow radix2 (-150)%Z.
Proof.
 intros raw Valid Range.
 destruct (erfa_input raw Valid ltac:(lia)) as [RF [MF [Absolute [Sign Real]]]].
 set (a:=(raw mod 2147483648)%Z) in *.
 set (t:=fp32_word_real a) in *.
 assert (TOne:1<=t) by (unfold t;rewrite <-erfa_one_value;apply fp32_positive_real_nondecreasing;lia).
 assert (ErfAbs:Rabs (erf (fp32_word_real raw))=erf t) by (rewrite erfa_odd_abs,<-Absolute;reflexivity).
 assert (ErfOne:8417/10000<=erf t).
 { destruct (erf_small_approximation 1 ltac:(lra)) as [_ L].
   pose proof (erf_nondecreasing 1 t TOne);lra. }
 (* the signed result from an unsigned positive word *)
 assert (Signed:forall unsigned,(0<=unsigned<2139095040)%Z ->
  fp32_finite (fp32_word_wrap (unsigned+(raw-a)))%Z /\ floating_raw_valid Binary32 (fp32_word_wrap (unsigned+(raw-a)))%Z /\
  Rabs (fp32_word_real (fp32_word_wrap (unsigned+(raw-a)))%Z-erf (fp32_word_real raw))=Rabs (fp32_word_real unsigned-erf t)).
 { intros unsigned URange.
   split;[|split;[apply fp32_word_wrap_valid|]];rewrite Sign;
    destruct (2147483648 <=? raw)%Z eqn:Negative.
   - rewrite erfa_wrap_small by lia;exact (proj1 (erfa_negative_word unsigned URange)).
   - rewrite Z.add_0_r,erfa_wrap_small by lia;apply logk_constant_finite;lia.
   - rewrite erfa_wrap_small by lia;rewrite (proj2 (erfa_negative_word unsigned URange)),Real.
     replace (-fp32_word_real unsigned-erf (-t)) with (-(fp32_word_real unsigned-erf t))
      by (rewrite erf_odd;ring).
     apply Rabs_Ropp.
   - rewrite Z.add_0_r,erfa_wrap_small by lia;rewrite Real;reflexivity. }
 pose proof fp32_u_value as U;pose proof fp32_tiny_value as Tiny.
 destruct (Z_le_gt_dec a 1082130431) as [Polynomial|Saturated].
 - (* [1 <= t < 4] *)
   assert (TFour:t<4) by (unfold t;rewrite <-erfa_four_value;apply fp32_positive_real_increasing;lia).
   destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd a 3223322624 ltac:(apply fp32_constant_valid;lia)
    ltac:(apply fp32_constant_valid;lia)) as [shifted SC].
   destruct (fp32_add_round a 3223322624 shifted MF ltac:(apply logk_constant_finite;lia)
    ltac:(rewrite erfa_shift_value;fold t;apply Rabs_le;lra) SC) as [SF SR].
   rewrite erfa_shift_value,erfa_shift_exact in SR by lia;fold t in SR.
   assert (SV:floating_raw_valid Binary32 shifted) by (eapply floating_compute_binary_valid;exact SC).
   destruct (erf_large_horner shifted SV SF ltac:(rewrite SR;apply Rabs_le;lra)) as [polynomial [PSame [PV [PF PE]]]].
   rewrite SR in PE.
   set (N:=qpoly_eval erf_large_negated (t+ -(5/2))) in *.
   pose proof (erf_large_approximation t ltac:(lra)) as Approx.
   replace (t-5/2) with (t+ -(5/2)) in Approx by ring;fold N in Approx.
   set (n:=fp32_word_real polynomial) in *.
   destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd polynomial 1065353216 PV
    ltac:(apply fp32_constant_valid;lia)) as [unsigned UC].
   assert (NAbs:Rabs n<=1).
   { assert (Rabs (1+N-erf t)<=1/100) by lra.
     assert (erf t<=1+1/100) by (pose proof (erf_tail_approximation 4 ltac:(lra));pose proof (erf_nondecreasing t 4 ltac:(lra));
       apply Rabs_le_inv in H0;lra).
     apply Rabs_le_inv in Approx,PE;apply Rabs_le;rewrite U in PE;lra. }
   destruct (fp32_add_round polynomial 1065353216 unsigned PF ltac:(apply logk_constant_finite;lia)
    ltac:(rewrite erfa_one_value;fold n;pose proof (Rabs_triang n 1);rewrite Rabs_R1 in *;lra) UC) as [UF UR].
   rewrite erfa_one_value in UR;fold n in UR.
   assert (UV:floating_raw_valid Binary32 unsigned) by (eapply floating_compute_binary_valid;exact UC).
   pose proof (fp32_round_error (n+1)) as Round;rewrite <-UR in Round.
   assert (UClose:Rabs (fp32_word_real unsigned-erf t)<=4*fp32_u*erf t+bpow radix2 (-150)%Z).
   { pose proof (Rabs_triang (fp32_word_real unsigned-(n+1)) ((n+1)-erf t)) as T.
     replace (fp32_word_real unsigned-(n+1)+((n+1)-erf t)) with (fp32_word_real unsigned-erf t) in T by ring.
     assert (NE:Rabs (n+1-erf t)<=1218/1000*fp32_u+1025/68719476736).
     { pose proof (Rabs_triang (n-N) (1+N-erf t)) as T';replace (n-N+(1+N-erf t)) with (n+1-erf t) in T' by ring;lra. }
     assert (NA:Rabs (n+1)<=erf t+Rabs (n+1-erf t)).
     { pose proof (Rabs_triang (n+1-erf t) (erf t)) as T';replace (n+1-erf t+erf t) with (n+1) in T' by ring.
       rewrite (Rabs_pos_eq (erf t)) in T' by lra;lra. }
     rewrite U,Tiny in *;nra. }
   assert (UPos:0<fp32_word_real unsigned) by (apply Rabs_le_inv in UClose;rewrite U,Tiny in UClose;nra).
   pose proof (erfa_positive_word unsigned UV UF UPos) as URange.
   destruct (Signed unsigned URange) as [YF [YV YClose]].
   exists (fp32_word_wrap (unsigned+(raw-a)))%Z;split.
   { intros choices;unfold fp32_erf_large_graph;cbv zeta;fold a.
     rewrite (fp32_choice_binary_non_nan_exact choices 24 ComputeAdd a 3223322624 shifted
      ltac:(apply fp32_constant_valid;lia) ltac:(apply fp32_constant_valid;lia) SC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite (PSame choices).
     rewrite (fp32_choice_binary_non_nan_exact choices 55 ComputeAdd polynomial 1065353216 unsigned
      PV ltac:(apply fp32_constant_valid;lia) UC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite (proj2 (Z.ltb_ge 1082130431 a) Polynomial),(proj2 (Z.ltb_ge 2139095040 a) ltac:(lia));reflexivity. }
   split;[exact YV|split;[exact YF|]].
   rewrite YClose,ErfAbs;exact UClose.
 - (* [t >= 4]: the signed 1 *)
   assert (TFour:4<=t) by (unfold t;rewrite <-erfa_four_value;apply fp32_positive_real_nondecreasing;lia).
   destruct (Signed 1065353216%Z ltac:(lia)) as [YF [YV YClose]].
   exists (fp32_word_wrap (1065353216+(raw-a)))%Z;split.
   { intros choices;unfold fp32_erf_large_graph;cbv zeta;fold a.
     rewrite (proj2 (Z.ltb_lt 1082130431 a) ltac:(lia)),(proj2 (Z.ltb_ge 2139095040 a) ltac:(lia));reflexivity. }
   split;[exact YV|split;[exact YF|]].
   rewrite YClose,ErfAbs,erfa_one_value.
   pose proof (erf_tail_approximation t TFour) as Tail.
   assert (0<=bpow radix2 (-150)%Z) by (apply bpow_ge_0).
   rewrite U in *;lra.
Qed.

(** ** Choice exactness and the stated scalar outcome. *)
Theorem fp32_erf_small_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw -> (raw mod 2147483648<1065353216)%Z ->
 fp32_erf_small_graph choices raw=fp32_erf_small_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid Small;destruct (fp32_erf_small_core raw Valid Small) as [y [Same _]];rewrite !Same;reflexivity.
Qed.
Theorem fp32_erf_large_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw -> (1065353216<=raw mod 2147483648)%Z ->
 fp32_erf_large_graph choices raw=fp32_erf_large_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid Large.
 destruct (Z_lt_le_dec (raw mod 2147483648) 2139095040) as [Finite|Special].
 - destruct (fp32_erf_large_core raw Valid ltac:(lia)) as [y [Same _]];rewrite !Same;reflexivity.
 - unfold fp32_erf_large_graph;cbv zeta.
   rewrite (proj2 (Z.ltb_lt 1082130431 (raw mod 2147483648)) ltac:(lia));reflexivity.
Qed.
Theorem fp32_erf_approx_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw ->
 fp32_erf_approx_graph choices raw=fp32_erf_approx_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid;unfold fp32_erf_approx_graph.
 destruct (raw mod 2147483648 <? 1065353216)%Z eqn:Small.
 - apply fp32_erf_small_choice_exact;[exact Valid|apply Z.ltb_lt;exact Small].
 - apply fp32_erf_large_choice_exact;[exact Valid|apply Z.ltb_ge;exact Small].
Qed.
Theorem fp32_erf_approx_finite_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> fp32_finite raw ->
 fp32_erf_approx raw=Some result ->
 fp32_finite result /\
 Rabs (fp32_word_real result-erf (fp32_word_real raw))<=/4194304*Rabs (erf (fp32_word_real raw))+bpow radix2 (-150)%Z.
Proof.
 intros raw result Valid Finite Computed.
 unfold fp32_erf_approx in Computed;rewrite (proj2 (floating_raw_validb_spec _ _) Valid) in Computed.
 injection Computed as <-.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude _].
 assert (Four:4*fp32_u=/4194304) by (rewrite fp32_u_value;field).
 unfold fp32_erf_approx_graph.
 destruct (raw mod 2147483648 <? 1065353216)%Z eqn:Small.
 - apply Z.ltb_lt in Small;destruct (fp32_erf_small_core raw Valid Small) as [y [Same [_ [YF Bound]]]].
   rewrite Same;split;[exact YF|rewrite <-Four;exact Bound].
 - apply Z.ltb_ge in Small;destruct (fp32_erf_large_core raw Valid ltac:(lia)) as [y [Same [_ [YF Bound]]]].
   rewrite Same;split;[exact YF|rewrite <-Four;exact Bound].
Qed.

(** * Proved error bound of the declared approximate division.
    For a finite numerator [a] and a finite divisor [b] with
    [2^-126 <= |b| < 2^125], the result is finite with
    [|q-a/b| <= 2^-21*|a/b|+2^-149], or it is an infinity and
    [|a/b| >= 2^128*(1-2^-21)]. NaN divisors give the canonical NaN; zero or
    subnormal divisors give the strict product [a*(+/-inf)]; larger or
    infinite divisors give the strict product [a*(+/-0)]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingPositiveBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingApproxRounding FloatingExpApproxBound.
Open Scope R_scope.

Lemma diva_bpow_product : forall A B e1 e2,
 A*bpow radix2 e1*(B*bpow radix2 e2)=A*B*bpow radix2 (e1+e2).
Proof. intros;rewrite bpow_plus;ring. Qed.
(** The integer reciprocal seed [0x7ef311c3-m] for a positive normal magnitude [m]. *)
Lemma diva_seed_fields : forall magnitude,(8388608<=magnitude<2113929216)%Z ->
 (8388608<=2129859011-magnitude<2139095040)%Z /\
 7070/10000<fp32_word_real magnitude*fp32_word_real (2129859011-magnitude)<=10506/10000 /\
 Rabs (1-fp32_word_real magnitude*fp32_word_real (2129859011-magnitude))<=50512/1000000.
Proof.
 intros magnitude Range.
 set (exponent:=(magnitude/8388608)%Z);set (fraction:=(magnitude mod 8388608)%Z).
 pose proof (Z.div_mod magnitude 8388608 ltac:(lia)) as Split;fold exponent fraction in Split.
 pose proof (Z.mod_pos_bound magnitude 8388608 ltac:(lia)) as FractionRange;fold fraction in FractionRange.
 assert (ExponentRange:(1<=exponent<=251)%Z) by lia.
 destruct (fp32_normal_word_real exponent fraction ltac:(lia) ltac:(lia)) as [_ Value].
 replace (exponent*8388608+fraction)%Z with magnitude in Value by lia.
 split;[lia|].
 destruct (Z_le_gt_dec fraction 7541187) as [Low|High].
 - destruct (fp32_normal_word_real (253-exponent) (7541187-fraction) ltac:(lia) ltac:(lia)) as [_ Seed].
   replace ((253-exponent)*8388608+(7541187-fraction))%Z with (2129859011-magnitude)%Z in Seed by lia.
   rewrite Value,Seed.
   rewrite diva_bpow_product;replace (exponent-150+(253-exponent-150))%Z with (-47)%Z by lia.
   change (bpow radix2 (-47)) with (/140737488355328).
   rewrite !plus_IZR,minus_IZR.
   assert (F:0<=IZR fraction<=7541187) by (split;[apply IZR_le|apply IZR_le];lia).
   set (f:=IZR fraction) in *.
   assert (Low1:0<=f*(7541187-f)) by (apply Rmult_le_pos;lra).
   assert (Square:0<=(f-7541187/2)*(f-7541187/2)) by apply Rle_0_sqr.
   assert (Q:(8388608+f)*(8388608+(7541187-f))=8388608*15929795+f*(7541187-f)) by ring.
   assert (Q':(8388608+f)*(8388608+(7541187-f))=(24318403/2)*(24318403/2)-(f-7541187/2)*(f-7541187/2)) by field.
   split;[split|apply Rabs_le;split];lra.
 - destruct (fp32_normal_word_real (252-exponent) (15929795-fraction) ltac:(lia) ltac:(lia)) as [_ Seed].
   replace ((252-exponent)*8388608+(15929795-fraction))%Z with (2129859011-magnitude)%Z in Seed by lia.
   rewrite Value,Seed.
   rewrite diva_bpow_product;replace (exponent-150+(252-exponent-150))%Z with (-48)%Z by lia.
   change (bpow radix2 (-48)) with (/281474976710656).
   rewrite !plus_IZR,minus_IZR.
   assert (F:7541188<=IZR fraction<=8388607) by (split;[apply IZR_le|apply IZR_le];lia).
   set (f:=IZR fraction) in *.
   assert (Low1:0<=(f-7541188)*(8388607-f)) by (apply Rmult_le_pos;lra).
   assert (Square:0<=(f-15929795/2)*(f-15929795/2)) by apply Rle_0_sqr.
   assert (Q:(8388608+f)*(8388608+(15929795-f))=15929796*16777215+(f-7541188)*(8388607-f)) by ring.
   assert (Q':(8388608+f)*(8388608+(15929795-f))=(32707011/2)*(32707011/2)-(f-15929795/2)*(f-15929795/2)) by field.
   split;[split|apply Rabs_le;split];lra.
Qed.

(** In-range divisors and the signed seed. *)
Definition diva_in_range divisor := (8388608<=divisor mod 2147483648<2113929216)%Z.
Lemma diva_sign_split : forall raw,floating_raw_valid Binary32 raw ->
 (raw<2147483648 /\ raw mod 2147483648=raw)%Z \/ (2147483648<=raw /\ raw mod 2147483648=raw-2147483648)%Z.
Proof.
 intros raw Valid;unfold floating_raw_valid in Valid;cbn in Valid.
 destruct (Z_lt_le_dec raw 2147483648) as [Low|High].
 - left;split;[exact Low|apply Z.mod_small;lia].
 - right;split;[exact High|].
   rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;lia).
   rewrite Q;lia.
Qed.
Lemma diva_magnitude_real : forall raw,floating_raw_valid Binary32 raw -> (raw mod 2147483648<2139095040)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\
 fp32_word_real raw=(if Z.leb 2147483648 raw then -fp32_word_real (raw mod 2147483648)
                     else fp32_word_real (raw mod 2147483648)).
Proof.
 intros raw Valid Range.
 pose proof (fp32_finite_magnitude_reference raw Valid Range) as Finite.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [_ [_ [Real _]]].
 split;assumption.
Qed.
Theorem diva_seed : forall divisor,floating_raw_valid Binary32 divisor -> diva_in_range divisor ->
 reference_finite Binary32 (reference_from_bits Binary32 divisor)=true /\
 floating_raw_valid Binary32 (fp32_word_wrap (2129859011-divisor)) /\
 reference_finite Binary32 (reference_from_bits Binary32 (fp32_word_wrap (2129859011-divisor)))=true /\
 7070/10000<fp32_word_real divisor*fp32_word_real (fp32_word_wrap (2129859011-divisor))<=10506/10000 /\
 Rabs (1-fp32_word_real divisor*fp32_word_real (fp32_word_wrap (2129859011-divisor)))<=50512/1000000 /\
 bpow radix2 (-126)<=Rabs (fp32_word_real divisor)<bpow radix2 125.
Proof.
 intros divisor Valid Range;unfold diva_in_range in Range.
 set (m:=(divisor mod 2147483648)%Z) in *.
 destruct (diva_seed_fields m Range) as [SeedRange [Product Error]].
 destruct (diva_magnitude_real divisor Valid ltac:(lia)) as [Finite Real];fold m in Real.
 assert (SeedValid:=fp32_word_wrap_valid (2129859011-divisor)).
 assert (Magnitude:bpow radix2 (-126)<=fp32_word_real m<bpow radix2 125).
 { destruct (fp32_normal_word_real 1 0 ltac:(lia) ltac:(lia)) as [_ Low].
   destruct (fp32_normal_word_real 252 0 ltac:(lia) ltac:(lia)) as [_ High].
   pose proof (fp32_positive_real_nondecreasing (1*8388608+0) m ltac:(lia)) as L.
   pose proof (fp32_positive_real_increasing m (252*8388608+0) ltac:(lia)) as H.
   rewrite Low in L;rewrite High in H.
   change (IZR (8388608+0)*bpow radix2 (1-150)) with (bpow radix2 23*bpow radix2 (1-150)) in L.
   change (IZR (8388608+0)*bpow radix2 (252-150)) with (bpow radix2 23*bpow radix2 (252-150)) in H.
   rewrite <-bpow_plus in L,H;split;[exact L|exact H]. }
 pose proof (fp32_positive_real_nonnegative m ltac:(lia)) as MPositive.
 destruct (diva_sign_split divisor Valid) as [[Sign Mod]|[Sign Mod]].
 - assert (Seed:fp32_word_wrap (2129859011-divisor)=(2129859011-m)%Z).
   { fold m in Mod;rewrite Mod;unfold fp32_word_wrap;apply Z.mod_small;lia. }
   rewrite Seed;rewrite (proj2 (Z.leb_gt 2147483648 divisor) Sign) in Real.
   rewrite Real;split;[exact Finite|split;[rewrite <-Seed;exact SeedValid|]].
   split;[apply expa_constant_finite;lia|split;[exact Product|split;[exact Error|]]].
   rewrite Rabs_pos_eq by lra;exact Magnitude.
 - assert (Seed:fp32_word_wrap (2129859011-divisor)=(2147483648+(2129859011-m))%Z).
   { unfold fp32_word_wrap;fold m in Mod.
     replace (2129859011-divisor)%Z with ((2147483648+(2129859011-m))+(-1)*4294967296)%Z by lia.
     rewrite Z_mod_plus_full;apply Z.mod_small;lia. }
   rewrite Seed;rewrite (proj2 (Z.leb_le 2147483648 divisor) Sign) in Real.
   assert (SeedFields:=diva_magnitude_real (2147483648+(2129859011-m)) ltac:(rewrite <-Seed;exact SeedValid)
     ltac:(rewrite Z.mod_eq by lia;assert (Q:((2147483648+(2129859011-m))/2147483648=1)%Z)
       by (symmetry;apply Z.div_unique with (2129859011-m)%Z;lia);rewrite Q;lia)).
   destruct SeedFields as [SeedFinite SeedReal].
   rewrite (proj2 (Z.leb_le 2147483648 (2147483648+(2129859011-m))) ltac:(lia)) in SeedReal.
   replace ((2147483648+(2129859011-m)) mod 2147483648)%Z with (2129859011-m)%Z in SeedReal
    by (rewrite Z.mod_eq by lia;assert (Q:((2147483648+(2129859011-m))/2147483648=1)%Z)
       by (symmetry;apply Z.div_unique with (2129859011-m)%Z;lia);rewrite Q;lia).
   rewrite Real,SeedReal;split;[exact Finite|split;[rewrite <-Seed;exact SeedValid|]].
   split;[exact SeedFinite|split;[lra|split;[replace (-fp32_word_real m*-fp32_word_real (2129859011-m))
    with (fp32_word_real m*fp32_word_real (2129859011-m)) by ring;exact Error|]]].
   rewrite Rabs_Ropp,Rabs_pos_eq by lra;exact Magnitude.
Qed.

Lemma diva_abs_mult : forall a b A B,Rabs a<=A -> Rabs b<=B -> Rabs (a*b)<=A*B.
Proof. intros a b A B HA HB;rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;assumption. Qed.
Lemma diva_abs_add : forall a b A B,Rabs a<=A -> Rabs b<=B -> Rabs (a+b)<=A+B.
Proof. intros a b A B HA HB;eapply Rle_trans;[apply Rabs_triang|lra]. Qed.
Lemma diva_abs_sub : forall a b A B,Rabs a<=A -> Rabs b<=B -> Rabs (a-b)<=A+B.
Proof. intros a b A B HA HB;eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra]. Qed.
Lemma diva_abs_near : forall a b E,Rabs (a-b)<=E -> Rabs a<=Rabs b+E.
Proof. intros a b E H;pose proof (Rabs_triang (a-b) b) as T;replace (a-b+b) with a in T by ring;lra. Qed.
Lemma diva_abs_far : forall a b E,Rabs (a-b)<=E -> Rabs b-E<=Rabs a.
Proof. intros a b E H;pose proof (Rabs_triang (b-a) a) as T;replace (b-a+a) with b in T by ring;
 rewrite Rabs_minus_sym in T;lra. Qed.
Lemma diva_round_opposite : forall raw,fp32_round (-fp32_word_real raw)= -fp32_word_real raw.
Proof.
 intros raw;unfold fp32_round,reference_round,fp32_word_real,reference_real.
 apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|apply generic_format_opp;apply Binary.generic_format_B2R].
Qed.
Lemma diva_minus_one_value : fp32_word_real 3212836864%Z= -1.
Proof. fp32_constant_value 8388608 8388608. Qed.

Theorem diva_newton : forall divisor,floating_raw_valid Binary32 divisor -> diva_in_range divisor ->
 exists negated e0 r1 e1 t1 r2,
 floating_compute_binary Binary32 NearestEven ComputeMultiply divisor 3212836864=Some negated /\
 reference_finite Binary32 (reference_from_bits Binary32 negated)=true /\
 floating_compute_fma Binary32 NearestEven negated (fp32_word_wrap (2129859011-divisor)) 1065353216=Some e0 /\
 reference_finite Binary32 (reference_from_bits Binary32 e0)=true /\
 floating_compute_fma Binary32 NearestEven (fp32_word_wrap (2129859011-divisor)) e0
  (fp32_word_wrap (2129859011-divisor))=Some r1 /\
 reference_finite Binary32 (reference_from_bits Binary32 r1)=true /\
 floating_compute_fma Binary32 NearestEven negated r1 1065353216=Some e1 /\
 reference_finite Binary32 (reference_from_bits Binary32 e1)=true /\
 floating_compute_fma Binary32 NearestEven e1 e1 e1=Some t1 /\
 reference_finite Binary32 (reference_from_bits Binary32 t1)=true /\
 floating_compute_fma Binary32 NearestEven r1 t1 r1=Some r2 /\
 floating_raw_valid Binary32 r2 /\ reference_finite Binary32 (reference_from_bits Binary32 r2)=true /\
 Rabs (1-fp32_word_real divisor*fp32_word_real r2)<=78/1000000000.
Proof.
 intros divisor Valid Range.
 destruct (diva_seed divisor Valid Range) as [Finite [SeedValid [SeedFinite [Product [Error Magnitude]]]]].
 set (seed:=fp32_word_wrap (2129859011-divisor)) in *.
 set (B:=fp32_word_real divisor) in *;set (s:=fp32_word_real seed) in *.
 pose proof fp32_u_value as U.
 assert (Tiny:bpow radix2 (-150)%Z<=1/10000000000000000) by (rewrite fp32_tiny_value;lra).
 assert (Normal:bpow radix2 (-126)%Z=/85070591730234615865843651857942052864) by apply fp32_normal_value.
 change (bpow radix2 125) with 42535295865117307932921825928971026432 in Magnitude.
 rewrite Normal in Magnitude.
 assert (BS:Rabs B*Rabs s=B*s) by (rewrite <-Rabs_mult;apply Rabs_pos_eq;lra).
 assert (SPositive:0<Rabs s) by (destruct (Req_dec s 0) as [Zero|];[rewrite Zero in Product;lra|apply Rabs_pos_lt;auto]).
 assert (SLower:/60165657976500 *1/1000000000000000000000000<=Rabs s) by nra.
 assert (SUpper:Rabs s<=10506/10000*85070591730234615865843651857942052864) by nra.
 assert (MinusOneValid:floating_raw_valid Binary32 3212836864) by (apply expa_constant_valid;lia).
 assert (OneValid:floating_raw_valid Binary32 1065353216) by (apply expa_constant_valid;lia).
 assert (MinusOneFinite:=expa_negative_constant_finite 3212836864 ltac:(lia)).
 assert (OneFinite:=expa_constant_finite 1065353216 ltac:(lia)).
 (* negation *)
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply divisor 3212836864 Valid MinusOneValid)
  as [negated CN].
 destruct (fp32_multiply_round divisor 3212836864 negated Finite MinusOneFinite
   ltac:(rewrite diva_minus_one_value;fold B;replace (B* -1) with (-B) by ring;rewrite Rabs_Ropp;lra) CN)
  as [FN RN].
 rewrite diva_minus_one_value in RN;fold B in RN.
 replace (B* -1) with (-B) in RN by ring;unfold B in RN;rewrite diva_round_opposite in RN;fold B in RN.
 (* e0 *)
 destruct (floating_compute_fma_total Binary32 NearestEven negated seed 1065353216
   (floating_compute_binary_valid _ _ _ _ _ _ CN) SeedValid OneValid) as [e0 C0].
 assert (X0:fp32_word_real negated*s+fp32_word_real 1065353216=1-B*s) by (rewrite RN,expa_one_value;ring).
 destruct (fp32_fma_round negated seed 1065353216 e0 FN SeedFinite OneFinite ltac:(fold s;rewrite X0;lra) C0)
  as [F0 R0].
 fold s in R0;rewrite X0 in R0.
 set (eps0:=1-B*s) in *.
 pose proof (fp32_round_error eps0) as Round0;rewrite <-R0,U in Round0.
 set (E0:=fp32_word_real e0) in *.
 assert (D0:Rabs (E0-eps0)<=31/10000000000) by lra.
 (* r1 *)
 destruct (floating_compute_fma_total Binary32 NearestEven seed e0 seed SeedValid
   (floating_compute_fma_valid _ _ _ _ _ _ C0) SeedValid) as [r1 C1].
 assert (E0Range:Rabs (1+E0)<=10506/10000) by (apply Rabs_le;apply Rabs_le_inv in D0,Error;lra).
 assert (E0Low:9494/10000<=Rabs (1+E0)) by (rewrite Rabs_pos_eq;apply Rabs_le_inv in D0,Error;lra).
 assert (X1Value:s*E0+s=s*(1+E0)) by ring.
 assert (X1Size:Rabs (s*(1+E0))<=10506/10000*85070591730234615865843651857942052864*(10506/10000))
  by (apply diva_abs_mult;assumption).
 destruct (fp32_fma_round seed e0 seed r1 SeedFinite F0 SeedFinite ltac:(fold s E0;rewrite X1Value;lra) C1)
  as [F1 R1].
 fold s E0 in R1;rewrite X1Value in R1.
 assert (Normal1:bpow radix2 (-126)%Z<=Rabs (s*(1+E0))).
 { rewrite Normal,Rabs_mult.
   apply Rle_trans with (/60165657976500 *1/1000000000000000000000000*(9494/10000));[lra|].
   apply Rmult_le_compat;try lra. }
 pose proof (fp32_round_normal_error (s*(1+E0)) Normal1) as Round1;rewrite <-R1,U in Round1.
 set (R1v:=fp32_word_real r1) in *.
 (* the first residual *)
 assert (Res1:Rabs (B*R1v-B*s*(1+E0))<=/16777216*(10506/10000*(10506/10000))).
 { replace (B*R1v-B*s*(1+E0)) with (B*(R1v-s*(1+E0))) by ring.
   rewrite Rabs_mult.
   apply Rle_trans with (Rabs B*(/16777216*Rabs (s*(1+E0))));[apply Rmult_le_compat_l;[apply Rabs_pos|exact Round1]|].
   rewrite Rabs_mult;replace (Rabs B*(/16777216*(Rabs s*Rabs (1+E0)))) with (/16777216*((Rabs B*Rabs s)*Rabs (1+E0)))
    by ring.
   rewrite BS;apply Rmult_le_compat_l;[lra|apply Rmult_le_compat;try lra;apply Rabs_pos]. }
 assert (Core1:1-B*s*(1+E0)=eps0*eps0-(1-eps0)*(E0-eps0)) by (unfold eps0;ring).
 assert (Eps0Square:Rabs (eps0*eps0)<=50512/1000000*(50512/1000000)) by (apply diva_abs_mult;assumption).
 assert (Shift0:Rabs ((1-eps0)*(E0-eps0))<=(1+50512/1000000)*(31/10000000000)).
 { apply diva_abs_mult;[|exact D0].
   apply Rabs_le;apply Rabs_le_inv in Error;lra. }
 set (eps1:=1-B*R1v).
 assert (Eps1:Rabs eps1<=2552/1000000).
 { unfold eps1;replace (1-B*R1v) with ((1-B*s*(1+E0))-(B*R1v-B*s*(1+E0))) by ring.
   rewrite Core1.
   pose proof (diva_abs_sub _ _ _ _ Eps0Square Shift0) as First.
   pose proof (diva_abs_sub _ _ _ _ First Res1) as Whole;lra. }
 (* e1 *)
 destruct (floating_compute_fma_total Binary32 NearestEven negated r1 1065353216
   (floating_compute_binary_valid _ _ _ _ _ _ CN) (floating_compute_fma_valid _ _ _ _ _ _ C1) OneValid) as [e1 C2].
 assert (X2:fp32_word_real negated*R1v+fp32_word_real 1065353216=eps1) by (rewrite RN,expa_one_value;unfold eps1;ring).
 destruct (fp32_fma_round negated r1 1065353216 e1 FN F1 OneFinite ltac:(fold R1v;rewrite X2;lra) C2) as [F2 R2].
 fold R1v in R2;rewrite X2 in R2.
 pose proof (fp32_round_error eps1) as Round2;rewrite <-R2,U in Round2.
 set (E1:=fp32_word_real e1) in *.
 assert (D1:Rabs (E1-eps1)<=16/100000000000) by lra.
 assert (E1Size:Rabs E1<=2553/1000000) by (pose proof (diva_abs_near _ _ _ D1);lra).
 (* t1 *)
 destruct (floating_compute_fma_total Binary32 NearestEven e1 e1 e1 (floating_compute_fma_valid _ _ _ _ _ _ C2)
   (floating_compute_fma_valid _ _ _ _ _ _ C2) (floating_compute_fma_valid _ _ _ _ _ _ C2)) as [t1 C3].
 assert (X3Size:Rabs (E1*E1+E1)<=2553/1000000*(2553/1000000)+2553/1000000)
  by (apply diva_abs_add;[apply diva_abs_mult|];assumption).
 destruct (fp32_fma_round e1 e1 e1 t1 F2 F2 F2 ltac:(fold E1;lra) C3) as [F3 R3].
 fold E1 in R3.
 pose proof (fp32_round_error (E1*E1+E1)) as Round3;rewrite <-R3,U in Round3.
 set (T1:=fp32_word_real t1) in *.
 assert (D3:Rabs (T1-(E1*E1+E1))<=16/100000000000) by lra.
 assert (T1Size:Rabs T1<=2560/1000000) by (pose proof (diva_abs_near _ _ _ D3);lra).
 (* r2 *)
 destruct (floating_compute_fma_total Binary32 NearestEven r1 t1 r1 (floating_compute_fma_valid _ _ _ _ _ _ C1)
   (floating_compute_fma_valid _ _ _ _ _ _ C3) (floating_compute_fma_valid _ _ _ _ _ _ C1)) as [r2 C4].
 assert (BR1:Rabs (B*R1v)<=1+2552/1000000) by (unfold eps1 in Eps1;apply Rabs_le;apply Rabs_le_inv in Eps1;lra).
 assert (BR1Low:1-2552/1000000<=Rabs (B*R1v)) by (unfold eps1 in Eps1;rewrite Rabs_pos_eq;apply Rabs_le_inv in Eps1;lra).
 assert (R1Upper:Rabs R1v<=(1+2552/1000000)*85070591730234615865843651857942052864).
 { rewrite Rabs_mult in BR1.
   apply Rmult_le_reg_l with (Rabs B);[lra|].
   apply Rle_trans with (1+2552/1000000);[exact BR1|].
   apply Rle_trans with (/85070591730234615865843651857942052864*((1+2552/1000000)*85070591730234615865843651857942052864));
    [lra|apply Rmult_le_compat_r;lra]. }
 assert (R1Lower:(1-2552/1000000)/42535295865117307932921825928971026432<=Rabs R1v).
 { rewrite Rabs_mult in BR1Low.
   apply Rmult_le_reg_l with (Rabs B);[lra|].
   apply Rle_trans with (1-2552/1000000);[|exact BR1Low].
   apply Rle_trans with (42535295865117307932921825928971026432*((1-2552/1000000)/42535295865117307932921825928971026432));
    [apply Rmult_le_compat_r;[apply fp32_div_nonneg;lra|lra]|right;field]. }
 assert (OneT1:9974/10000<=Rabs (1+T1)<=10026/10000) by (rewrite Rabs_pos_eq;apply Rabs_le_inv in T1Size;lra).
 assert (X4Value:R1v*T1+R1v=R1v*(1+T1)) by ring.
 destruct (fp32_fma_round r1 t1 r1 r2 F1 F3 F1 ltac:(fold R1v T1;rewrite X4Value;rewrite Rabs_mult;
   apply Rle_trans with (((1+2552/1000000)*85070591730234615865843651857942052864)*(10026/10000));
   [apply Rmult_le_compat;try apply Rabs_pos;lra|lra]) C4) as [F4 R4].
 fold R1v T1 in R4;rewrite X4Value in R4.
 assert (Normal4:bpow radix2 (-126)%Z<=Rabs (R1v*(1+T1))).
 { rewrite Normal,Rabs_mult.
   apply Rle_trans with ((1-2552/1000000)/42535295865117307932921825928971026432*(9974/10000));[lra|].
   apply Rmult_le_compat;try lra;apply fp32_div_nonneg;lra. }
 pose proof (fp32_round_normal_error (R1v*(1+T1)) Normal4) as Round4;rewrite <-R4,U in Round4.
 set (R2v:=fp32_word_real r2) in *.
 exists negated,e0,r1,e1,t1,r2.
 do 11 (split;[assumption|]).
 split;[eapply floating_compute_fma_valid;exact C4|split;[exact F4|]].
 (* final residual *)
 assert (Res2:Rabs (B*R2v-B*R1v*(1+T1))<=/16777216*((1+2552/1000000)*(10026/10000))).
 { replace (B*R2v-B*R1v*(1+T1)) with (B*(R2v-R1v*(1+T1))) by ring.
   rewrite Rabs_mult.
   apply Rle_trans with (Rabs B*(/16777216*Rabs (R1v*(1+T1))));[apply Rmult_le_compat_l;[apply Rabs_pos|exact Round4]|].
   rewrite Rabs_mult;replace (Rabs B*(/16777216*(Rabs R1v*Rabs (1+T1)))) with (/16777216*((Rabs B*Rabs R1v)*Rabs (1+T1)))
    by ring.
   rewrite <-Rabs_mult;apply Rmult_le_compat_l;[lra|apply Rmult_le_compat;try lra;apply Rabs_pos]. }
 assert (Core2:1-B*R1v*(1+T1)=eps1*eps1*eps1-(1-eps1)*((E1-eps1)*(1+2*eps1+(E1-eps1))+(T1-(E1*E1+E1)))).
 { unfold eps1;ring. }
 assert (Cube:Rabs (eps1*eps1*eps1)<=2552/1000000*(2552/1000000)*(2552/1000000))
  by (apply diva_abs_mult;[apply diva_abs_mult|];assumption).
 assert (Inner:Rabs ((E1-eps1)*(1+2*eps1+(E1-eps1)))<=16/100000000000*(1+2*(2552/1000000)+16/100000000000)).
 { apply diva_abs_mult;[exact D1|].
   apply Rabs_le;apply Rabs_le_inv in Eps1,D1;lra. }
 assert (Shift2:Rabs ((1-eps1)*((E1-eps1)*(1+2*eps1+(E1-eps1))+(T1-(E1*E1+E1))))<=
   (1+2552/1000000)*(16/100000000000*(1+2*(2552/1000000)+16/100000000000)+16/100000000000)).
 { apply diva_abs_mult;[apply Rabs_le;apply Rabs_le_inv in Eps1;lra|apply diva_abs_add;assumption]. }
 fold R2v;replace (1-B*R2v) with ((1-B*R1v*(1+T1))-(B*R2v-B*R1v*(1+T1))) by ring.
 rewrite Core2.
 pose proof (diva_abs_sub _ _ _ _ Cube Shift2) as First.
 pose proof (diva_abs_sub _ _ _ _ First Res2) as Whole;lra.
Qed.

(** Graph-level consequences. *)
Theorem diva_refined_exact : forall divisor,floating_raw_valid Binary32 divisor -> diva_in_range divisor ->
 exists refined,(forall choices,fp32_div_approx_refined choices divisor=refined) /\
 floating_raw_valid Binary32 refined /\ reference_finite Binary32 (reference_from_bits Binary32 refined)=true /\
 Rabs (1-fp32_word_real divisor*fp32_word_real refined)<=78/1000000000.
Proof.
 intros divisor Valid Range.
 destruct (diva_newton divisor Valid Range) as [negated [e0 [r1 [e1 [t1 [r2
  [CN [FN [C0 [F0 [C1 [F1 [C2 [F2 [C3 [F3 [C4 [V4 [F4 Residual]]]]]]]]]]]]]]]]]]].
 destruct (diva_seed divisor Valid Range) as [Finite [SeedValid [SeedFinite _]]].
 exists r2;split;[|split;[exact V4|split;assumption]].
 intros choices;unfold fp32_div_approx_refined;cbv zeta.
 expa_choice_rewrite choices CN;expa_choice_rewrite choices C0;expa_choice_rewrite choices C1.
 expa_choice_rewrite choices C2;expa_choice_rewrite choices C3;expa_choice_rewrite choices C4.
 reflexivity.
Qed.
Lemma diva_in_range_class : forall divisor refined,diva_in_range divisor ->
 fp32_div_approx_reciprocal_class divisor refined=refined.
Proof.
 intros divisor refined Range;unfold diva_in_range in Range;unfold fp32_div_approx_reciprocal_class;cbv zeta.
 rewrite (proj2 (Z.ltb_ge (divisor mod 2147483648) 8388608) ltac:(lia)).
 rewrite (proj2 (Z.leb_gt 2113929216 (divisor mod 2147483648)) ltac:(lia));reflexivity.
Qed.
Theorem fp32_div_approx_choice_equiv : forall choices numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 floating_result_equiv Binary32 (fp32_div_approx_graph fp32_reference_choices numerator divisor)
  (fp32_div_approx_graph choices numerator divisor).
Proof.
 intros choices numerator divisor Numerator Divisor.
 unfold fp32_div_approx_graph;cbv zeta.
 destruct (2139095040 <? divisor mod 2147483648)%Z eqn:NaN;
  [apply floating_result_equiv_refl;apply expa_constant_valid;lia|].
 assert (Class:fp32_div_approx_reciprocal_class divisor (fp32_div_approx_refined choices divisor)=
   fp32_div_approx_reciprocal_class divisor (fp32_div_approx_refined fp32_reference_choices divisor)).
 { destruct (Z_lt_le_dec (divisor mod 2147483648) 8388608) as [Small|Normal].
   - unfold fp32_div_approx_reciprocal_class;cbv zeta;rewrite (proj2 (Z.ltb_lt _ _) Small);reflexivity.
   - destruct (Z_le_gt_dec 2113929216 (divisor mod 2147483648)) as [Big|Middle].
     + unfold fp32_div_approx_reciprocal_class;cbv zeta.
       rewrite (proj2 (Z.ltb_ge _ _) Normal),(proj2 (Z.leb_le _ _) Big);reflexivity.
     + destruct (diva_refined_exact divisor Divisor ltac:(unfold diva_in_range;lia)) as [refined [Same _]].
       rewrite !Same;reflexivity. }
 rewrite Class.
 set (reciprocal:=fp32_div_approx_reciprocal_class divisor (fp32_div_approx_refined fp32_reference_choices divisor)).
 assert (ReciprocalValid:floating_raw_valid Binary32 reciprocal).
 { apply fp32_div_approx_class_valid;[exact Divisor|apply fp32_div_approx_refined_valid;exact Divisor]. }
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply numerator reciprocal Numerator ReciprocalValid)
  as [quotient Computed].
 replace (fp32_choice_binary fp32_reference_choices 29 ComputeMultiply numerator reciprocal) with quotient
  by (cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary;rewrite Computed;reflexivity).
 exact (fp32_choice_binary_coupled choices 29 ComputeMultiply numerator reciprocal quotient Numerator ReciprocalValid Computed).
Qed.

(** Exact outcomes for the exceptional divisor classes. *)
Theorem fp32_div_approx_small_divisor : forall numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 (divisor mod 2147483648<8388608)%Z ->
 fp32_div_approx numerator divisor=floating_compute_binary Binary32 NearestEven ComputeMultiply numerator
  (divisor-divisor mod 2147483648+2139095040).
Proof.
 intros numerator divisor Numerator Divisor Small;unfold fp32_div_approx.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor);cbn [andb].
 unfold fp32_div_approx_graph;cbv zeta.
 rewrite (proj2 (Z.ltb_ge 2139095040 (divisor mod 2147483648)) ltac:(lia)).
 unfold fp32_div_approx_reciprocal_class;cbv zeta;rewrite (proj2 (Z.ltb_lt _ _) Small).
 assert (Valid:floating_raw_valid Binary32 (divisor-divisor mod 2147483648+2139095040)).
 { destruct (diva_sign_split divisor Divisor) as [[_ Mod]|[_ Mod]];rewrite Mod;apply expa_constant_valid;lia. }
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply numerator _ Numerator Valid) as [q Q].
 rewrite Q;cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary;rewrite Q;reflexivity.
Qed.
Theorem fp32_div_approx_large_divisor : forall numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 (2113929216<=divisor mod 2147483648<=2139095040)%Z ->
 fp32_div_approx numerator divisor=floating_compute_binary Binary32 NearestEven ComputeMultiply numerator
  (divisor-divisor mod 2147483648).
Proof.
 intros numerator divisor Numerator Divisor Large;unfold fp32_div_approx.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor);cbn [andb].
 unfold fp32_div_approx_graph;cbv zeta.
 rewrite (proj2 (Z.ltb_ge 2139095040 (divisor mod 2147483648)) ltac:(lia)).
 unfold fp32_div_approx_reciprocal_class;cbv zeta.
 rewrite (proj2 (Z.ltb_ge (divisor mod 2147483648) 8388608) ltac:(lia)),
  (proj2 (Z.leb_le 2113929216 (divisor mod 2147483648)) ltac:(lia)).
 assert (Valid:floating_raw_valid Binary32 (divisor-divisor mod 2147483648)).
 { destruct (diva_sign_split divisor Divisor) as [[_ Mod]|[_ Mod]];rewrite Mod;apply expa_constant_valid;lia. }
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply numerator _ Numerator Valid) as [q Q].
 rewrite Q;cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary;rewrite Q;reflexivity.
Qed.

(** Accuracy for finite numerators and in-range divisors. *)
Definition fp32_div_scalar_bound numerator divisor result : Prop :=
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-fp32_word_real numerator/fp32_word_real divisor)<=
   /2097152*Rabs (fp32_word_real numerator/fp32_word_real divisor)+bpow radix2 (-149)%Z) \/
 ((result=2139095040%Z \/ result=4286578688%Z) /\
  340282366920938463463374607431768211456*(2097151/2097152)<=
   Rabs (fp32_word_real numerator/fp32_word_real divisor)).
Theorem fp32_div_approx_finite_accuracy : forall numerator divisor result,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 reference_finite Binary32 (reference_from_bits Binary32 numerator)=true -> diva_in_range divisor ->
 fp32_div_approx numerator divisor=Some result -> fp32_div_scalar_bound numerator divisor result.
Proof.
 intros numerator divisor result Numerator Divisor NumeratorFinite Range Computed.
 unfold fp32_div_scalar_bound.
 destruct (diva_refined_exact divisor Divisor Range) as [refined [Same [RefinedValid [RefinedFinite Residual]]]].
 destruct (diva_seed divisor Divisor Range) as [DivisorFinite [_ [_ [_ [_ Magnitude]]]]].
 unfold fp32_div_approx in Computed.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor) in Computed.
 injection Computed as <-.
 unfold fp32_div_approx_graph;cbv zeta.
 unfold diva_in_range in Range.
 rewrite (proj2 (Z.ltb_ge 2139095040 (divisor mod 2147483648)) ltac:(lia)).
 rewrite Same,diva_in_range_class by (unfold diva_in_range;lia).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply numerator refined Numerator RefinedValid)
  as [quotient Quotient].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Quotient) as QuotientValid.
 replace (fp32_choice_binary fp32_reference_choices 29 ComputeMultiply numerator refined) with quotient
  by (cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary;rewrite Quotient;reflexivity).
 set (A:=fp32_word_real numerator);set (B:=fp32_word_real divisor) in *;set (r:=fp32_word_real refined) in *.
 assert (BNonzero:B<>0).
 { intros Zero;rewrite Zero,Rabs_R0 in Magnitude;pose proof (bpow_gt_0 radix2 (-126));lra. }
 assert (Product:A*r=A/B*(B*r)) by (field;exact BNonzero).
 assert (BR:Rabs (B*r)<=1+78/1000000000 /\ 1-78/1000000000<=Rabs (B*r)).
 { apply Rabs_le_inv in Residual;split;[apply Rabs_le|rewrite Rabs_pos_eq];lra. }
 pose proof fp32_u_value as U.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Quotient.
 apply floating_binary_decoded in Quotient.
 destruct (reference_below_overflow Binary32 NearestEven (A*r)) eqn:Headroom.
 - left;destruct (reference_multiply_finite Binary32 NearestEven _ _ NumeratorFinite RefinedFinite Headroom)
    as [Value Finite].
   rewrite <-Quotient in Value,Finite;split;[exact Finite|].
   change (fp32_word_real quotient=fp32_round (A*r)) in Value.
   rewrite Value.
   pose proof (fp32_round_error (A*r)) as Round;rewrite U in Round.
   assert (Tiny:bpow radix2 (-150)%Z<=bpow radix2 (-149)%Z) by (apply bpow_le;lia).
   replace (fp32_round (A*r)-A/B) with ((fp32_round (A*r)-A*r)+(A/B)*(B*r-1)) by (field;exact BNonzero).
   eapply Rle_trans;[apply Rabs_triang|].
   rewrite (Rabs_mult (A/B)).
   assert (Residual':Rabs (B*r-1)<=78/1000000000) by (rewrite Rabs_minus_sym;exact Residual).
   assert (AR:Rabs (A*r)=Rabs (A/B)*Rabs (B*r)) by (rewrite Product,Rabs_mult;reflexivity).
   rewrite AR in Round.
   pose proof (Rabs_pos (A/B)) as Positive.
   assert (Mul1:Rabs (A/B)*Rabs (B*r)<=Rabs (A/B)*(1+78/1000000000))
    by (apply Rmult_le_compat_l;[exact Positive|apply BR]).
   assert (Mul2:Rabs (A/B)*Rabs (B*r-1)<=Rabs (A/B)*(78/1000000000))
    by (apply Rmult_le_compat_l;[exact Positive|exact Residual']).
   lra.
 - right;pose proof (reference_multiply_overflow Binary32 NearestEven _ _ NumeratorFinite RefinedFinite Headroom)
    as Overflow.
   rewrite <-Quotient in Overflow.
   split.
   + destruct (xorb (Binary.Bsign _ _ (reference_from_bits Binary32 numerator))
       (Binary.Bsign _ _ (reference_from_bits Binary32 refined)));
      change (Binary.B2FF _ _ (reference_from_bits Binary32 quotient)=Binary.F754_infinity true) in Overflow||
      change (Binary.B2FF _ _ (reference_from_bits Binary32 quotient)=Binary.F754_infinity false) in Overflow.
     * right;assert (Bits:reference_from_bits Binary32 quotient=Binary.B754_infinity _ _ true)
        by (apply Binary.B2FF_inj;exact Overflow).
       pose proof (reference_bits_roundtrip _ _ QuotientValid) as Roundtrip.
       rewrite Bits in Roundtrip;symmetry;exact Roundtrip.
     * left;assert (Bits:reference_from_bits Binary32 quotient=Binary.B754_infinity _ _ false)
        by (apply Binary.B2FF_inj;exact Overflow).
       pose proof (reference_bits_roundtrip _ _ QuotientValid) as Roundtrip.
       rewrite Bits in Roundtrip;symmetry;exact Roundtrip.
   + unfold reference_below_overflow in Headroom.
     assert (Limit:bpow radix2 (reference_emax Binary32)<=Rabs (reference_round Binary32 NearestEven (A*r)))
      by (apply Rnot_lt_le;intro Less;apply Rlt_bool_true in Less;fold A r in Less;congruence).
     rewrite fp32_overflow_value in Limit;fold (fp32_round (A*r)) in Limit.
     pose proof (fp32_round_error (A*r)) as Round;rewrite U in Round.
     pose proof (diva_abs_near _ _ _ Round) as Near.
     assert (Big:340282366920938463463374607431768211456-bpow radix2 (-150)%Z<=Rabs (A*r)*(1+/16777216)) by lra.
     rewrite Product,Rabs_mult in Big.
     assert (TinyValue:=fp32_tiny_value).
     pose proof (Rabs_pos (A/B)) as Positive.
     assert (Mul:Rabs (A/B)*Rabs (B*r)*(1+/16777216)<=Rabs (A/B)*((1+78/1000000000)*(1+/16777216))).
     { rewrite Rmult_assoc;apply Rmult_le_compat_l;[exact Positive|].
       apply Rmult_le_compat_r;[lra|apply BR]. }
     rewrite TinyValue in Big;lra.
Qed.

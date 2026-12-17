(** * Sound total admission for checked [arith.fptosi] and [arith.fptoui].
    Tracks finite floating-point constants and ordered clamp bounds through
    straight-line and structured regions without modifying [SequenceAdmission].
    Every accepted [FloatToInteger] is proved non-poison (defined integer bits). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Flocq.Core Require Import Zaux.
From Flocq.Calc Require Import Operations.
From Flocq.IEEE754 Require Import BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory RuntimeStructured FloatingBits FloatingMode FloatingCompute FloatingConversions FloatingOps
  FloatingTransportTotality StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Constructive monotonicity of [floating_truncate_value] on canonical floats *)

Definition sf_finite_canonical (prec emin : Z) (v : spec_float) : Prop :=
  match v with
  | S754_zero _ => True
  | S754_finite _ m e =>
      0 < Z.pos m < 2 ^ prec /\
      emin <= e /\
      (e = emin \/ 2 ^ (prec - 1) <= Z.pos m)
  | _ => False
  end.

Lemma floating_ieee_format_canonical : forall f raw,
  (f = Binary16 \/ f = Binary32) ->
  floating_raw_valid f raw ->
  match floating_compute_decode f raw with
  | S754_zero _ | S754_finite _ _ _ =>
      sf_finite_canonical (floating_compute_precision f) (floating_compute_emin f)
        (floating_compute_decode f raw)
  | _ => True
  end.
Proof.
  intros f raw Hf Hvalid.
  assert (Hieee : floating_ieee f) by (destruct Hf as [->| ->]; constructor).
  rewrite <- (floating_compute_decode_desc_tagged f raw).
  destruct Hf as [->| ->];
    [ pose proof (floating_unpack_valid_desc (floating_format_desc Binary16) raw (floating_format_desc_valid Binary16)) as [Hexp Hfrac];
      unfold floating_compute_decode_desc;
      remember (floating_unpack_desc (floating_format_desc Binary16) raw) as v eqn:Ev
    | pose proof (floating_unpack_valid_desc (floating_format_desc Binary32) raw (floating_format_desc_valid Binary32)) as [Hexp Hfrac];
      unfold floating_compute_decode_desc;
      remember (floating_unpack_desc (floating_format_desc Binary32) raw) as v eqn:Ev ];
    clear Ev;
    cbn [floating_format_desc floating_exponent_capacity_desc floating_fraction_capacity_desc
         ff_exponent_bits ff_fraction_bits] in Hexp, Hfrac; cbn in Hexp, Hfrac;
    destruct (floating_classify_desc (floating_format_desc _) v) eqn:Hcls; cbn; try exact I;
      unfold floating_classify_desc in Hcls; cbn [floating_format_desc ff_special_encoding] in Hcls.
  - destruct (floating_exponent v =? 0) eqn:Ez in Hcls;
      [destruct (floating_fraction v =? 0) eqn:Ef in Hcls; [discriminate|]
      |destruct (floating_exponent v =? _) in Hcls; [destruct (floating_fraction v =? 0) in Hcls|]; discriminate].
    apply Z.eqb_neq in Ef.
    destruct (floating_fraction v) as [|p|p] eqn:Ep; unfold sf_finite_canonical, floating_compute_precision,
      floating_compute_emin, SpecFloat.emin, floating_compute_emax, floating_compute_fraction,
      floating_compute_exponent, floating_compute_emin_desc in *; cbn in *; try exact I;
      change (2 ^ 11) with 2048 in *; change (2 ^ (11 - 1)) with 1024 in *; try lia;
      repeat split; try lia; left; reflexivity.
  - destruct (floating_exponent v =? 0) eqn:Ez in Hcls;
      [destruct (floating_fraction v =? 0) in Hcls; discriminate | apply Z.eqb_neq in Ez].
    destruct (floating_fraction v + 1024) as [|p|p] eqn:Ep;
      unfold sf_finite_canonical, floating_compute_precision,
      floating_compute_emin, SpecFloat.emin, floating_compute_emax, floating_compute_fraction,
      floating_compute_exponent, floating_compute_emin_desc in *; cbn in *; try exact I;
      change (2 ^ 11) with 2048 in *; change (2 ^ (11 - 1)) with 1024 in *; try lia;
      repeat split; try lia; right; lia.
  - destruct (floating_exponent v =? 0) eqn:Ez in Hcls;
      [destruct (floating_fraction v =? 0) eqn:Ef in Hcls; [discriminate|]
      |destruct (floating_exponent v =? _) in Hcls; [destruct (floating_fraction v =? 0) in Hcls|]; discriminate].
    apply Z.eqb_neq in Ef.
    destruct (floating_fraction v) as [|p|p] eqn:Ep; unfold sf_finite_canonical, floating_compute_precision,
      floating_compute_emin, SpecFloat.emin, floating_compute_emax, floating_compute_fraction,
      floating_compute_exponent, floating_compute_emin_desc in *; cbn in *; try exact I;
      change (2 ^ 24) with 16777216 in *; change (2 ^ (24 - 1)) with 8388608 in *; try lia;
      repeat split; try lia; left; reflexivity.
  - destruct (floating_exponent v =? 0) eqn:Ez in Hcls;
      [destruct (floating_fraction v =? 0) in Hcls; discriminate | apply Z.eqb_neq in Ez].
    destruct (floating_fraction v + 8388608) as [|p|p] eqn:Ep;
      unfold sf_finite_canonical, floating_compute_precision,
      floating_compute_emin, SpecFloat.emin, floating_compute_emax, floating_compute_fraction,
      floating_compute_exponent, floating_compute_emin_desc in *; cbn in *; try exact I;
      change (2 ^ 24) with 16777216 in *; change (2 ^ (24 - 1)) with 8388608 in *; try lia;
      repeat split; try lia; right; lia.
Qed.

Lemma shr_1_m_nonneg : forall m r s,
  0 <= m -> shr_m (shr_1 {| shr_m := m; shr_r := r; shr_s := s |}) = m / 2.
Proof.
  intros [|p|p] r s Hm; try lia.
  - reflexivity.
  - destruct p; cbn;
    [ apply Z.div_unique with (r := 1); lia
    | apply Z.div_unique with (r := 0); lia
    | reflexivity ].
Qed.

Lemma iter_nat_shr_1_m : forall n mrs,
  0 <= shr_m mrs ->
  shr_m (iter_nat shr_1 n mrs) = shr_m mrs / 2 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros [m r s] Hm; cbn [iter_nat shr_m] in *.
  - change (2 ^ Z.of_nat 0) with 1; rewrite Z.div_1_r. reflexivity.
  - assert (Hm' : 0 <= shr_m (shr_1 {| shr_m := m; shr_r := r; shr_s := s |})).
    { rewrite shr_1_m_nonneg by exact Hm. apply Z.div_pos; lia. }
    rewrite IH by exact Hm'.
    rewrite shr_1_m_nonneg by exact Hm.
    rewrite Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma iter_pos_shr_1_m : forall p mrs,
  0 <= shr_m mrs ->
  shr_m (iter_pos shr_1 p mrs) = shr_m mrs / 2 ^ Z.pos p.
Proof.
  intros p mrs Hm.
  rewrite iter_pos_nat, iter_nat_shr_1_m by exact Hm.
  rewrite positive_nat_Z. reflexivity.
Qed.

Definition sf_mag_trunc (m : positive) (e : Z) : Z :=
  if 0 <=? e then Z.pos m * 2 ^ e else Z.pos m / 2 ^ (- e).

Lemma SFnearbyint_binary_aux_ZR_eq : forall prec sx mx ex,
  0 < prec ->
  Z.pos mx < 2 ^ prec ->
  SFnearbyint_binary_aux prec mode_ZR sx mx ex = sf_mag_trunc mx ex.
Proof.
  intros prec sx mx ex Hprec Hmx.
  unfold SFnearbyint_binary_aux, sf_mag_trunc.
  destruct (0 <=? ex) eqn:Ege; [reflexivity|].
  apply Z.leb_gt in Ege.
  cbn [choice_mode].
  destruct (ex <? - prec) eqn:Elt.
  - apply Z.ltb_lt in Elt. cbn [shr_m].
    symmetry. apply Z.div_small. split; [lia|].
    assert (Hpow : 2 ^ prec <= 2 ^ (- ex)) by (apply Z.pow_le_mono_r; lia).
    lia.
  - destruct (- ex) as [|p|p] eqn:Eneg; [lia | | lia].
    cbn [shr fst].
    rewrite iter_pos_shr_1_m by (cbn; lia).
    cbn [shr_m]. reflexivity.
Qed.

Lemma sf_mag_trunc_nonneg : forall m e, 0 <= sf_mag_trunc m e.
Proof.
  intros m e. unfold sf_mag_trunc.
  destruct (0 <=? e) eqn:E.
  - apply Z.leb_le in E. apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia].
  - apply Z.leb_gt in E. apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
Qed.

Lemma sf_mag_trunc_mono : forall prec emin m1 e1 m2 e2,
  1 <= prec ->
  0 < Z.pos m1 < 2 ^ prec ->
  emin <= e1 ->
  0 < Z.pos m2 < 2 ^ prec ->
  emin <= e2 ->
  (e2 = emin \/ 2 ^ (prec - 1) <= Z.pos m2) ->
  (e1 < e2 \/ (e1 = e2 /\ Z.pos m1 <= Z.pos m2)) ->
  sf_mag_trunc m1 e1 <= sf_mag_trunc m2 e2.
Proof.
  intros prec emin m1 e1 m2 e2 Hprec Hm1 He1 Hm2 He2 Hnorm2 Hcmp.
  destruct Hcmp as [Hlt | [-> Hle]].
  - (* e1 < e2, so e2 > emin, hence m2 is normal *)
    assert (Hm2_lo : 2 ^ (prec - 1) <= Z.pos m2) by lia.
    unfold sf_mag_trunc.
    destruct (0 <=? e1) eqn:E1; destruct (0 <=? e2) eqn:E2.
    + apply Z.leb_le in E1, E2.
      assert (Hpow : 2 ^ prec = 2 * 2 ^ (prec - 1)).
      { replace prec with (Z.succ (prec - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (Hstep : 2 * 2 ^ e1 <= 2 ^ e2).
      { replace (2 * 2 ^ e1) with (2 ^ (e1 + 1)) by (rewrite Z.pow_add_r by lia; change (2 ^ 1) with 2; ring).
        apply Z.pow_le_mono_r; lia. }
      assert (Hpos1 : 0 < 2 ^ e1) by (apply Z.pow_pos_nonneg; lia).
      nia.
    + apply Z.leb_le in E1; apply Z.leb_gt in E2; lia.
    + apply Z.leb_gt in E1; apply Z.leb_le in E2.
      assert (Hd : 2 <= 2 ^ (- e1)).
      { change 2 with (2 ^ 1). apply Z.pow_le_mono_r; lia. }
      assert (Hpow : 2 ^ prec = 2 * 2 ^ (prec - 1)).
      { replace prec with (Z.succ (prec - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (Hdiv : Z.pos m1 / 2 ^ (- e1) <= 2 ^ (prec - 1)).
      { apply Z.div_le_upper_bound; [lia|].
        assert (Hposp : 0 < 2 ^ (prec - 1)) by (apply Z.pow_pos_nonneg; lia). nia. }
      assert (Hpos2 : 1 <= 2 ^ e2) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
      nia.
    + apply Z.leb_gt in E1, E2.
      set (d1 := - e1). set (d2 := - e2).
      assert (Hd : 0 < d2 /\ d2 < d1) by lia.
      assert (Hpow_split : 2 ^ d1 = 2 ^ d2 * 2 ^ (d1 - d2)).
      { rewrite <- Z.pow_add_r by lia. f_equal; lia. }
      assert (Hpos_d2 : 0 < 2 ^ d2) by (apply Z.pow_pos_nonneg; lia).
      assert (Hpos_diff : 2 <= 2 ^ (d1 - d2)).
      { change 2 with (2 ^ 1). apply Z.pow_le_mono_r; lia. }
      assert (Hpow : 2 ^ prec = 2 * 2 ^ (prec - 1)).
      { replace prec with (Z.succ (prec - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (Hposp : 0 < 2 ^ (prec - 1)) by (apply Z.pow_pos_nonneg; lia).
      assert (Hnum : Z.pos m1 <= Z.pos m2 * 2 ^ (d1 - d2)) by nia.
      transitivity ((Z.pos m2 * 2 ^ (d1 - d2)) / 2 ^ d1).
      * apply Z.div_le_mono; [apply Z.pow_pos_nonneg; lia | exact Hnum].
      * rewrite Hpow_split, Z.div_mul_cancel_r by lia.
        apply Z.le_refl.
  - (* e1 = e2 /\ m1 <= m2 *)
    unfold sf_mag_trunc.
    destruct (0 <=? e2) eqn:E2.
    + apply Z.leb_le in E2. apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact Hle].
    + apply Z.leb_gt in E2. apply Z.div_le_mono; [apply Z.pow_pos_nonneg; lia | exact Hle].
Qed.

Definition sf_le (a b : spec_float) : Prop :=
  match SFcompare a b with
  | Some Lt | Some Eq => True
  | _ => False
  end.

Lemma sf_le_finite_between : forall lo x hi,
  match lo with S754_zero _ | S754_finite _ _ _ => True | _ => False end ->
  match hi with S754_zero _ | S754_finite _ _ _ => True | _ => False end ->
  sf_le lo x ->
  sf_le x hi ->
  match x with S754_zero _ | S754_finite _ _ _ => True | _ => False end.
Proof.
  intros lo x hi Hlo Hhi H1 H2.
  destruct lo, x, hi; cbn in *; try contradiction; try exact I;
    repeat match goal with b : bool |- _ => destruct b end; contradiction.
Qed.

Lemma sf_le_trunc_mono : forall f lo x hi zlo zhi,
  (f = Binary16 \/ f = Binary32) ->
  floating_raw_valid f lo ->
  floating_raw_valid f x ->
  floating_raw_valid f hi ->
  floating_truncate_value f (floating_compute_decode f lo) = Some zlo ->
  floating_truncate_value f (floating_compute_decode f hi) = Some zhi ->
  sf_le (floating_compute_decode f lo) (floating_compute_decode f x) ->
  sf_le (floating_compute_decode f x) (floating_compute_decode f hi) ->
  exists zx,
    floating_truncate_value f (floating_compute_decode f x) = Some zx /\
    zlo <= zx <= zhi.
Proof.
  intros f lo x hi zlo zhi Hf Vlo Vx Vhi Tlo Thi Hlx Hxh.
  pose proof (floating_ieee_format_canonical f lo Hf Vlo) as Clo.
  pose proof (floating_ieee_format_canonical f x Hf Vx) as Cx.
  pose proof (floating_ieee_format_canonical f hi Hf Vhi) as Chi.
  assert (Hprec : 1 <= floating_compute_precision f) by (destruct Hf as [->| ->]; cbn; lia).
  set (dlo := floating_compute_decode f lo) in *.
  set (dx := floating_compute_decode f x) in *.
  set (dhi := floating_compute_decode f hi) in *.
  assert (Hfin_lo : match dlo with S754_zero _ | S754_finite _ _ _ => True | _ => False end)
    by (destruct dlo; cbn in Tlo; try discriminate; exact I).
  assert (Hfin_hi : match dhi with S754_zero _ | S754_finite _ _ _ => True | _ => False end)
    by (destruct dhi; cbn in Thi; try discriminate; exact I).
  pose proof (sf_le_finite_between dlo dx dhi Hfin_lo Hfin_hi Hlx Hxh) as Hfin_x.
  assert (Hpair : forall a b za zb,
    sf_finite_canonical (floating_compute_precision f) (floating_compute_emin f) a ->
    sf_finite_canonical (floating_compute_precision f) (floating_compute_emin f) b ->
    floating_truncate_value f a = Some za ->
    floating_truncate_value f b = Some zb ->
    sf_le a b -> za <= zb).
  { intros a b za zb Ca Cb Ta Tb Hab.
    destruct a as [sa|sa| |sa ma ea]; destruct b as [sb|sb| |sb mb eb];
      cbn in Ca, Cb, Ta, Tb, Hab; try contradiction; try discriminate.
    - inversion Ta; inversion Tb; lia.
    - inversion Ta; inversion Tb; subst.
      destruct sb; [contradiction|].
      destruct Cb as [Hmb _].
      rewrite SFnearbyint_binary_aux_ZR_eq by lia.
      cbn [cond_Zopp]. apply sf_mag_trunc_nonneg.
    - inversion Ta; inversion Tb; subst.
      destruct sa; [|contradiction].
      destruct Ca as [Hma _].
      rewrite SFnearbyint_binary_aux_ZR_eq by lia.
      cbn [cond_Zopp]. pose proof (sf_mag_trunc_nonneg ma ea). lia.
    - inversion Ta; inversion Tb; subst.
      destruct Ca as [Hma [Hea Hnorma]].
      destruct Cb as [Hmb [Heb Hnormb]].
      rewrite !SFnearbyint_binary_aux_ZR_eq by lia.
      pose proof (sf_mag_trunc_nonneg ma ea).
      pose proof (sf_mag_trunc_nonneg mb eb).
      destruct sa, sb; cbn [cond_Zopp] in *.
      + (* both negative *)
        assert (Hrev : eb < ea \/ (eb = ea /\ Z.pos mb <= Z.pos ma)).
        { destruct (ea ?= eb) eqn:Ec.
          - apply Z.compare_eq in Ec. right; split; [lia|].
            destruct (Pos.compare_cont Eq ma mb) eqn:Ep; try contradiction.
            + apply Pos.compare_eq in Ep; subst; lia.
            + change (Pos.compare ma mb = Gt) in Ep. apply Pos.compare_gt_iff in Ep. lia.
          - contradiction.
          - apply Z.compare_gt_iff in Ec. left; lia. }
        pose proof (sf_mag_trunc_mono _ _ mb eb ma ea Hprec Hmb Heb Hma Hea Hnorma Hrev). lia.
      + (* neg <= pos *) lia.
      + (* pos <= neg impossible *) contradiction.
      + (* both positive *)
        assert (Hfwd : ea < eb \/ (ea = eb /\ Z.pos ma <= Z.pos mb)).
        { destruct (ea ?= eb) eqn:Ec.
          - apply Z.compare_eq in Ec. right; split; [exact Ec|].
            destruct (Pos.compare_cont Eq ma mb) eqn:Ep; try contradiction.
            + apply Pos.compare_eq in Ep; subst; lia.
            + change (Z.compare (Z.pos ma) (Z.pos mb) = Lt) in Ep. apply Z.compare_lt_iff in Ep. apply Z.lt_le_incl; exact Ep.
          - apply Z.compare_lt_iff in Ec. left; exact Ec.
          - contradiction. }
        apply (sf_mag_trunc_mono _ _ ma ea mb eb Hprec Hma Hea Hmb Heb Hnormb Hfwd). }
  assert (Clo' : sf_finite_canonical (floating_compute_precision f) (floating_compute_emin f) dlo)
    by (destruct dlo; cbn in Hfin_lo, Clo; try contradiction; exact Clo).
  assert (Chi' : sf_finite_canonical (floating_compute_precision f) (floating_compute_emin f) dhi)
    by (destruct dhi; cbn in Hfin_hi, Chi; try contradiction; exact Chi).
  destruct dx as [sx|sx| |sx mx ex]; cbn in Hfin_x; try contradiction.
  - exists 0; split; [reflexivity|].
    split; [exact (Hpair dlo (S754_zero sx) zlo 0 Clo' Cx Tlo eq_refl Hlx)
           |exact (Hpair (S754_zero sx) dhi 0 zhi Cx Chi' eq_refl Thi Hxh)].
  - eexists; split; [reflexivity|].
    split; [exact (Hpair dlo (S754_finite sx mx ex) zlo _ Clo' Cx Tlo eq_refl Hlx)
           |exact (Hpair (S754_finite sx mx ex) dhi _ zhi Cx Chi' eq_refl Thi Hxh)].
Qed.

(** ** 2. Floating-point constant and clamp bound facts *)

Definition sf_finite_rawb (format : floating_format) (raw : Z) : bool :=
  floating_raw_validb format raw &&
  match floating_compute_decode format raw with
  | S754_zero _ | S754_finite _ _ _ => true
  | _ => false
  end.

Definition sf_leb (format : floating_format) (a b : Z) : bool :=
  match SFcompare (floating_compute_decode format a) (floating_compute_decode format b) with
  | Some Lt | Some Eq => true
  | _ => false
  end.

Lemma sf_leb_spec : forall format a b,
  sf_leb format a b = true <->
  sf_le (floating_compute_decode format a) (floating_compute_decode format b).
Proof.
  intros format a b. unfold sf_leb, sf_le.
  destruct (SFcompare _ _) as [[| |]|]; split; auto; discriminate.
Qed.

Lemma sf_finite_rawb_sound : forall format raw,
  sf_finite_rawb format raw = true ->
  floating_raw_valid format raw /\
  exists z, floating_truncate_value format (floating_compute_decode format raw) = Some z.
Proof.
  intros format raw H. unfold sf_finite_rawb in H.
  apply Bool.andb_true_iff in H as [Hv Hfin].
  split; [apply floating_raw_validb_spec; exact Hv|].
  destruct (floating_compute_decode format raw); try discriminate; eexists; reflexivity.
Qed.

Inductive float_fact :=
  | FloatConstFact (format : floating_format) (raw : Z)
  | FloatLowerFact (format : floating_format) (lo : Z)
  | FloatUpperFact (format : floating_format) (hi : Z)
  | FloatRangeFact (format : floating_format) (lo hi : Z)
  | FloatCmpGeConst (format : floating_format) (x_id : nat) (c : Z)
  | FloatCmpLeConst (format : floating_format) (x_id : nat) (c : Z).

Definition float_facts := list (nat * float_fact).

Fixpoint float_lookup (ffacts : float_facts) (id : nat) : option float_fact :=
  match ffacts with
  | [] => None
  | (k, f) :: rest => if Nat.eqb id k then Some f else float_lookup rest id
  end.

Definition float_fact_models (env : runtime_environment) (fact : float_fact) (binding : runtime_binding) : Prop :=
  match fact with
  | FloatConstFact fmt raw =>
      binding = FloatingBinding (FloatBits fmt raw) /\ floating_raw_valid fmt raw
  | FloatLowerFact fmt lo =>
      sf_finite_rawb fmt lo = true /\
      exists raw,
        binding = FloatingBinding (FloatBits fmt raw) /\
        floating_raw_valid fmt raw /\
        sf_le (floating_compute_decode fmt lo) (floating_compute_decode fmt raw)
  | FloatUpperFact fmt hi =>
      sf_finite_rawb fmt hi = true /\
      exists raw,
        binding = FloatingBinding (FloatBits fmt raw) /\
        floating_raw_valid fmt raw /\
        sf_le (floating_compute_decode fmt raw) (floating_compute_decode fmt hi)
  | FloatRangeFact fmt lo hi =>
      sf_finite_rawb fmt lo = true /\ sf_finite_rawb fmt hi = true /\
      exists raw,
        binding = FloatingBinding (FloatBits fmt raw) /\
        floating_raw_valid fmt raw /\
        sf_le (floating_compute_decode fmt lo) (floating_compute_decode fmt raw) /\
        sf_le (floating_compute_decode fmt raw) (floating_compute_decode fmt hi)
  | FloatCmpGeConst fmt x_id c =>
      sf_finite_rawb fmt c = true /\
      exists b,
        binding = ScalarBinding (Bits (Integer W1) b) /\
        (b <> 0 ->
          exists rx,
            env x_id = Some (FloatingBinding (FloatBits fmt rx)) /\
            floating_raw_valid fmt rx /\
            sf_le (floating_compute_decode fmt c) (floating_compute_decode fmt rx))
  | FloatCmpLeConst fmt x_id c =>
      sf_finite_rawb fmt c = true /\
      exists b,
        binding = ScalarBinding (Bits (Integer W1) b) /\
        (b <> 0 ->
          exists rx,
            env x_id = Some (FloatingBinding (FloatBits fmt rx)) /\
            floating_raw_valid fmt rx /\
            sf_le (floating_compute_decode fmt rx) (floating_compute_decode fmt c))
  end.

Definition float_env_models (env : runtime_environment) (ffacts : float_facts) : Prop :=
  forall id fact,
    float_lookup ffacts id = Some fact ->
    exists binding, env id = Some binding /\ float_fact_models env fact binding.

Lemma float_env_models_nil : forall env, float_env_models env [].
Proof. intros env id fact H; discriminate. Qed.

Definition env_extends (env local : runtime_environment) : Prop :=
  forall id v, env id = Some v -> local id = Some v.

Lemma env_extends_refl : forall env, env_extends env env.
Proof. intros env id v H; exact H. Qed.

Lemma env_extends_trans : forall e1 e2 e3,
  env_extends e1 e2 -> env_extends e2 e3 -> env_extends e1 e3.
Proof. intros e1 e2 e3 H1 H2 id v Hv; auto. Qed.

Lemma bind_fresh_extends : forall env id v local,
  bind_fresh env id v = Returned local -> env_extends env local.
Proof.
  intros env id v local H k val Hk.
  unfold bind_fresh in H. destruct (env id) eqn:Eid; [discriminate|].
  inversion H; subst local.
  destruct (Nat.eqb k id) eqn:Ek; [apply Nat.eqb_eq in Ek; subst; congruence | exact Hk].
Qed.

Lemma bind_runtime_values_extends : forall ids vals env local,
  bind_runtime_values env ids vals = Returned local -> env_extends env local.
Proof.
  induction ids as [|id rest IH]; intros [|v vs] env local H; cbn in H;
    try discriminate; [inversion H; subst; apply env_extends_refl|].
  destruct (bind_fresh env id v) as [mid| | | |] eqn:E1; cbn in H; try discriminate.
  eapply env_extends_trans; [eapply bind_fresh_extends; exact E1 | eapply IH; exact H].
Qed.

Lemma float_fact_models_mono : forall env local fact binding,
  env_extends env local ->
  float_fact_models env fact binding ->
  float_fact_models local fact binding.
Proof.
  intros env local fact binding Hext Hm.
  destruct fact; cbn in *; try exact Hm.
  - destruct Hm as [Hc [b [Hb Himp]]].
    split; [exact Hc|]. exists b; split; [exact Hb|].
    intros Hnz. destruct (Himp Hnz) as [rx [Hrx [Hv Hle]]].
    exists rx; split; [apply Hext; exact Hrx | split; [exact Hv | exact Hle]].
  - destruct Hm as [Hc [b [Hb Himp]]].
    split; [exact Hc|]. exists b; split; [exact Hb|].
    intros Hnz. destruct (Himp Hnz) as [rx [Hrx [Hv Hle]]].
    exists rx; split; [apply Hext; exact Hrx | split; [exact Hv | exact Hle]].
Qed.

Lemma float_env_models_extends : forall env local ffacts,
  env_extends env local ->
  float_env_models env ffacts ->
  float_env_models local ffacts.
Proof.
  intros env local ffacts Hext Henv id fact Hlu.
  destruct (Henv id fact Hlu) as [b [Hb Hm]].
  exists b; split; [apply Hext; exact Hb | eapply float_fact_models_mono; eassumption].
Qed.

Lemma float_env_models_cons : forall env ffacts id fact binding,
  env id = Some binding ->
  float_fact_models env fact binding ->
  float_env_models env ffacts ->
  float_env_models env ((id, fact) :: ffacts).
Proof.
  intros env ffacts id fact binding Hbind Hm Henv k f Hlu.
  cbn [float_lookup] in Hlu.
  destruct (Nat.eqb k id) eqn:Ek.
  - apply Nat.eqb_eq in Ek; subst k; inversion Hlu; subst f.
    exists binding; split; assumption.
  - apply Henv; exact Hlu.
Qed.

(** ** 3. Updating [float_facts] across instructions *)

Definition float_compare_fact (ffacts : float_facts) (fmt : floating_format)
    (pred : floating_predicate) (a b : nat) : option float_fact :=
  match pred with
  | FloatOrderedGreater | FloatOrderedGreaterEqual =>
      match float_lookup ffacts b with
      | Some (FloatConstFact f c) =>
          if floating_format_eqb f fmt && sf_finite_rawb fmt c
          then Some (FloatCmpGeConst fmt a c) else None
      | _ =>
          match float_lookup ffacts a with
          | Some (FloatConstFact f c) =>
              if floating_format_eqb f fmt && sf_finite_rawb fmt c
              then Some (FloatCmpLeConst fmt b c) else None
          | _ => None
          end
      end
  | FloatOrderedLess | FloatOrderedLessEqual =>
      match float_lookup ffacts b with
      | Some (FloatConstFact f c) =>
          if floating_format_eqb f fmt && sf_finite_rawb fmt c
          then Some (FloatCmpLeConst fmt a c) else None
      | _ =>
          match float_lookup ffacts a with
          | Some (FloatConstFact f c) =>
              if floating_format_eqb f fmt && sf_finite_rawb fmt c
              then Some (FloatCmpGeConst fmt b c) else None
          | _ => None
          end
      end
  | _ => None
  end.

Definition float_select_fact (ffacts : float_facts) (fmt : floating_format)
    (cond yes no : nat) : option float_fact :=
  match float_lookup ffacts cond, float_lookup ffacts no with
  | Some (FloatCmpGeConst fc x_id c), Some (FloatConstFact fn cn) =>
      if floating_format_eqb fc fmt && floating_format_eqb fn fmt &&
         Nat.eqb yes x_id && (c =? cn) && sf_finite_rawb fmt c then
        match float_lookup ffacts x_id with
        | Some (FloatUpperFact fu hi) =>
            if floating_format_eqb fu fmt && sf_finite_rawb fmt hi && sf_leb fmt c hi
            then Some (FloatRangeFact fmt c hi)
            else Some (FloatLowerFact fmt c)
        | Some (FloatRangeFact fr _ hi) =>
            if floating_format_eqb fr fmt && sf_finite_rawb fmt hi && sf_leb fmt c hi
            then Some (FloatRangeFact fmt c hi)
            else Some (FloatLowerFact fmt c)
        | _ => Some (FloatLowerFact fmt c)
        end
      else None
  | Some (FloatCmpLeConst fc x_id c), Some (FloatConstFact fn cn) =>
      if floating_format_eqb fc fmt && floating_format_eqb fn fmt &&
         Nat.eqb yes x_id && (c =? cn) && sf_finite_rawb fmt c then
        match float_lookup ffacts x_id with
        | Some (FloatLowerFact fl lo) =>
            if floating_format_eqb fl fmt && sf_finite_rawb fmt lo && sf_leb fmt lo c
            then Some (FloatRangeFact fmt lo c)
            else Some (FloatUpperFact fmt c)
        | Some (FloatRangeFact fr lo _) =>
            if floating_format_eqb fr fmt && sf_finite_rawb fmt lo && sf_leb fmt lo c
            then Some (FloatRangeFact fmt lo c)
            else Some (FloatUpperFact fmt c)
        | _ => Some (FloatUpperFact fmt c)
        end
      else None
  | _, _ => None
  end.

Definition update_float_facts (ffacts : float_facts) (instruction : structured_instruction) : float_facts :=
  match instruction with
  | FloatingInstruction id (FloatConstant fmt raw) [] =>
      if floating_raw_validb fmt raw then (id, FloatConstFact fmt raw) :: ffacts else ffacts
  | FloatingInstruction id (FloatCompare fmt pred) [a; b] =>
      match float_compare_fact ffacts fmt pred a b with
      | Some fact => (id, fact) :: ffacts
      | None => ffacts
      end
  | FloatingInstruction id (FloatSelect fmt) [cond; yes; no] =>
      match float_select_fact ffacts fmt cond yes no with
      | Some fact => (id, fact) :: ffacts
      | None => ffacts
      end
  | _ => ffacts
  end.

Lemma sf_compare_sym : forall a b,
  SFcompare b a = option_map CompOpp (SFcompare a b).
Proof.
  intros [sa|sa| |sa ma ea] [sb|sb| |sb mb eb]; cbn;
    repeat match goal with b : bool |- _ => destruct b end; try reflexivity;
    rewrite Z.compare_antisym; destruct (ea ?= eb); cbn; try reflexivity;
    change (Pos.compare_cont Eq mb ma) with (Pos.compare mb ma);
    change (Pos.compare_cont Eq ma mb) with (Pos.compare ma mb);
    rewrite Pos.compare_antisym; destruct (Pos.compare ma mb); reflexivity.
Qed.

Lemma sf_le_refl_finite : forall v,
  match v with S754_zero _ | S754_finite _ _ _ => True | _ => False end ->
  sf_le v v.
Proof.
  intros [s|s| |s m e] Hv; cbn in *; try contradiction; try exact I.
  rewrite Z.compare_refl, Pos.compare_refl. destruct s; exact I.
Qed.

Lemma sf_le_from_compare : forall a b pred,
  (pred = FloatOrderedGreater \/ pred = FloatOrderedGreaterEqual) ->
  floating_compare_result pred (SFcompare a b) = true ->
  sf_le b a.
Proof.
  intros a b pred [->| ->] H; cbn in H; unfold sf_le; rewrite sf_compare_sym;
    destruct (SFcompare a b) as [[| |]|]; cbn in *; try discriminate; exact I.
Qed.

Lemma sf_le_from_compare_lt : forall a b pred,
  (pred = FloatOrderedLess \/ pred = FloatOrderedLessEqual) ->
  floating_compare_result pred (SFcompare a b) = true ->
  sf_le a b.
Proof.
  intros a b pred [->| ->] H; cbn in H; unfold sf_le;
    destruct (SFcompare a b) as [[| |]|]; cbn in *; try discriminate; exact I.
Qed.

Lemma eval_instruction_extends : forall iw cfg context fuel run instruction env memory local final,
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  env_extends env local.
Proof.
  intros iw cfg context fuel run instruction env memory local final Heval.
  unfold eval_instruction_in_context in Heval.
  destruct (check_execution_context iw context) as [[]| | | |]; cbn in Heval; try discriminate.
  destruct instruction; cbn in Heval; try discriminate.
  - destruct (lookup_scalars _ _); cbn in Heval; try discriminate.
    destruct (eval_scalar _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - destruct (lookup_runtime_view _ _); cbn in Heval; try discriminate.
    destruct (lookup_scalars _ _); cbn in Heval; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - destruct (lookup_runtime_view _ _); cbn in Heval; try discriminate.
    destruct (lookup_binding _ _); cbn in Heval; try discriminate.
    destruct (lookup_scalars _ _); cbn in Heval; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn in Heval; try discriminate.
    inversion Heval; subst; apply env_extends_refl.
  - destruct (lookup_runtime_view _ _); cbn in Heval; try discriminate.
    destruct (lookup_scalar _ _); cbn in Heval; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - unfold bind_binding_result in Heval.
    destruct (eval_runtime_view_cast _ _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - unfold bind_binding_result in Heval.
    destruct (eval_runtime_view_subview _ _ _ _ _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - destruct context; try discriminate.
    destruct (lookup_scalars _ _); cbn in Heval; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
  - destruct (lookup_scalar _ _); cbn in Heval; try discriminate.
    unfold bind_instruction_results in Heval.
    destruct (eval_runtime_if _ _ _ _ _ _) as [[vals mem]| | | |]; cbn in Heval; try discriminate.
    destruct (bind_runtime_values env results vals) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_runtime_values_extends; exact Eb.
  - destruct (lookup_scalar env lower); cbn in Heval; try discriminate.
    destruct (lookup_scalar env upper); cbn in Heval; try discriminate.
    destruct (lookup_scalar env step); cbn in Heval; try discriminate.
    destruct (lookup_bindings env initial); cbn in Heval; try discriminate.
    destruct (_ && _); try discriminate.
    unfold bind_instruction_results in Heval.
    destruct (eval_runtime_for _ _ _ _ _ _ _ _ _) as [[vals mem]| | | |]; cbn in Heval; try discriminate.
    destruct (bind_runtime_values env results vals) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_runtime_values_extends; exact Eb.
  - destruct (lookup_bindings _ _); cbn in Heval; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn in Heval; try discriminate.
    destruct (bind_fresh env result _) eqn:Eb; cbn in Heval; try discriminate.
    inversion Heval; subst; eapply bind_fresh_extends; exact Eb.
Qed.

Lemma bind_fresh_self : forall env id v local,
  bind_fresh env id v = Returned local -> local id = Some v.
Proof.
  intros env id v local H. unfold bind_fresh in H.
  destruct (env id); [discriminate|]. inversion H; subst local.
  rewrite Nat.eqb_refl; reflexivity.
Qed.

Definition env_no_poison (env : runtime_environment) : Prop :=
  forall id b, env id = Some b ->
    match b with
    | ScalarBinding (Poison _) | FloatingBinding (FloatPoison _) => False
    | _ => True
    end.

Lemma admission_env_no_poison : forall iw cfg ctx base facts env,
  admission_environment_models iw cfg ctx base facts env ->
  env_no_poison env.
Proof.
  intros iw cfg ctx base facts env Henv id b Hb.
  specialize (Henv id).
  destruct (admission_lookup facts id) as [fact|]; [|congruence].
  destruct Henv as [b' [Hb' Hm]]. rewrite Hb' in Hb; inversion Hb; subst b'.
  destruct fact; cbn in Hm;
    repeat match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    end; subst; exact I.
Qed.

Theorem float_env_models_step : forall iw cfg context fuel run instruction env memory local final ffacts,
  env_no_poison env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  float_env_models env ffacts ->
  float_env_models local (update_float_facts ffacts instruction).
Proof.
  intros iw cfg context fuel run instruction env memory local final ffacts Hnp Heval Hff.
  pose proof (eval_instruction_extends _ _ _ _ _ _ _ _ _ _ Heval) as Hext.
  pose proof (float_env_models_extends _ _ _ Hext Hff) as Hbase.
  destruct instruction as [ | | | | | | | | | |id op operands|]; cbn [update_float_facts]; try exact Hbase.
  destruct op; try exact Hbase.
  - (* FloatConstant *)
    destruct operands; [|exact Hbase].
    destruct (floating_raw_validb format raw) eqn:Hv; [|exact Hbase].
    unfold eval_instruction_in_context in Heval.
    destruct (check_execution_context iw context) as [[]| | | |]; cbn [bind_execution] in Heval; try discriminate.
    cbn [lookup_bindings bind_execution eval_floating_in] in Heval.
    unfold eval_floating in Heval; cbn [floating_operation_check floating_operation_operands runtime_arguments_check] in Heval.
    rewrite Hv in Heval; cbn [andb eval_floating_payload bind_execution
      floating_operation_result runtime_binding_check floating_value_format
      floating_value_validb] in Heval.
    rewrite (proj2 (floating_format_eqb_spec format format) eq_refl), Hv in Heval.
    cbn [andb bind_execution] in Heval.
    destruct (bind_fresh env id _) eqn:Eb; cbn [bind_execution] in Heval; try discriminate.
    inversion Heval; subst local final.
    eapply float_env_models_cons; [eapply bind_fresh_self; exact Eb | | exact Hbase].
    split; [reflexivity | apply floating_raw_validb_spec; exact Hv].
  - (* FloatCompare *)
    destruct operands as [|a [|b [|? ?]]]; try exact Hbase.
    destruct (float_compare_fact ffacts format predicate a b) as [cfact|] eqn:Ecf; [|exact Hbase].
    unfold eval_instruction_in_context in Heval.
    destruct (check_execution_context iw context) as [[]| | | |]; cbn in Heval; try discriminate.
    cbn [lookup_bindings] in Heval.
    destruct (env a) as [va|] eqn:Ea; cbn in Heval; try discriminate.
    destruct (env b) as [vb|] eqn:Eb; cbn in Heval; try discriminate.
    cbn [eval_floating_in] in Heval.
    destruct (eval_floating iw (FloatCompare format predicate) [va; vb]) as [vres| | | |] eqn:Ev;
      cbn in Heval; try discriminate.
    destruct (bind_fresh env id vres) as [loc| | | |] eqn:Ebind; cbn in Heval; try discriminate.
    inversion Heval; subst loc final.
    pose proof (eval_floating_requires_checked_inputs _ _ _ _ Ev) as [_ Hargs].
    unfold eval_floating in Ev.
    destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:Echk; [|discriminate].
    destruct va as [| |[fa ra|fa]|];
      [cbn in Echk; discriminate | cbn in Echk; discriminate | | exfalso; exact (Hnp a _ Ea) | cbn in Echk; discriminate].
    destruct vb as [| |[fb rb|fb]|];
      [cbn in Echk; rewrite ?Bool.andb_false_r in Echk; discriminate
      |cbn in Echk; rewrite ?Bool.andb_false_r in Echk; discriminate
      | | exfalso; exact (Hnp b _ Eb)
      |cbn in Echk; rewrite ?Bool.andb_false_r in Echk; discriminate].
    cbn [eval_floating_payload floating_compute_compare] in Ev.
    apply Bool.andb_true_iff in Echk as [_ Hrc].
    cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
      floating_value_format floating_value_validb] in Hrc.
    repeat rewrite Bool.andb_true_iff in Hrc.
    destruct Hrc as [[Hfa Hra] [[Hfb Hrb] _]].
    apply floating_format_eqb_spec in Hfa, Hfb; subst fa fb.
    cbn [eval_floating_payload] in Ev; unfold floating_compute_compare in Ev.
    rewrite Hra, Hrb in Ev; cbn [andb bind_execution] in Ev.
    cbn [floating_operation_result runtime_binding_check value_type scalar_type_eqb value_wfb] in Ev.
    assert (Evres : vres = ScalarBinding (make_bits iw (Integer W1)
      (if floating_compare_result predicate (SFcompare (floating_compute_decode format ra)
         (floating_compute_decode format rb)) then 1 else 0))).
    { destruct (_ && _); [inversion Ev; reflexivity | discriminate]. }
    subst vres.
    eapply float_env_models_cons; [eapply bind_fresh_self; exact Ebind | | exact Hbase].
    unfold float_compare_fact in Ecf.
    destruct predicate; try discriminate.
    all: try (destruct (float_lookup ffacts b) as [fb|] eqn:Elb;
      [destruct fb; try (destruct (float_lookup ffacts a) as [fa|] eqn:Ela;
         [destruct fa; try discriminate|discriminate])
      |destruct (float_lookup ffacts a) as [fa|] eqn:Ela;
         [destruct fa; try discriminate|discriminate]]).
    all: repeat match goal with
      | H : (if ?c then Some _ else None) = Some _ |- _ =>
          destruct c eqn:?; [inversion H; subst; clear H | discriminate]
      | H : (?p && ?q)%bool = true |- _ => apply Bool.andb_true_iff in H as [? ?]
      | H : floating_format_eqb _ _ = true |- _ => apply floating_format_eqb_spec in H; subst
      end.
    all: cbn [float_fact_models]; split; [assumption|];
      eexists; split; [reflexivity|]; intro Hnz;
      destruct (floating_compare_result _ _) eqn:Eres;
      [| exfalso; apply Hnz; reflexivity].
    all: first
      [ destruct (Hff b _ Elb) as [? [Ebb [-> _]]];
        rewrite Ebb in Eb; inversion Eb; subst;
        exists ra; split; [apply Hext; exact Ea | split; [apply floating_raw_validb_spec; exact Hra
          | first [eapply sf_le_from_compare; [left; reflexivity | exact Eres]
                  |eapply sf_le_from_compare; [right; reflexivity | exact Eres]
                  |eapply sf_le_from_compare_lt; [left; reflexivity | exact Eres]
                  |eapply sf_le_from_compare_lt; [right; reflexivity | exact Eres]]]]
      | destruct (Hff a _ Ela) as [? [Eaa [-> _]]];
        rewrite Eaa in Ea; inversion Ea; subst;
        exists rb; split; [apply Hext; exact Eb | split; [apply floating_raw_validb_spec; exact Hrb
          | first [eapply sf_le_from_compare; [left; reflexivity | exact Eres]
                  |eapply sf_le_from_compare; [right; reflexivity | exact Eres]
                  |eapply sf_le_from_compare_lt; [left; reflexivity | exact Eres]
                  |eapply sf_le_from_compare_lt; [right; reflexivity | exact Eres]]]] ].
  - (* FloatSelect *)
    destruct operands as [|cond [|yes [|no [|? ?]]]]; try exact Hbase.
    destruct (float_select_fact ffacts format cond yes no) as [sfact|] eqn:Esf; [|exact Hbase].
    unfold eval_instruction_in_context in Heval.
    destruct (check_execution_context iw context) as [[]| | | |]; cbn in Heval; try discriminate.
    cbn [lookup_bindings] in Heval.
    destruct (env cond) as [vc|] eqn:Ec; cbn in Heval; try discriminate.
    destruct (env yes) as [vy|] eqn:Ey; cbn in Heval; try discriminate.
    destruct (env no) as [vn|] eqn:En; cbn in Heval; try discriminate.
    cbn [eval_floating_in] in Heval.
    destruct (eval_floating iw (FloatSelect format) [vc; vy; vn]) as [vres| | | |] eqn:Ev;
      cbn in Heval; try discriminate.
    destruct (bind_fresh env id vres) as [loc| | | |] eqn:Ebind; cbn in Heval; try discriminate.
    inversion Heval; subst loc final.
    unfold float_select_fact in Esf.
    destruct (float_lookup ffacts cond) as [fc|] eqn:Elc; [|discriminate].
    destruct (float_lookup ffacts no) as [fn|] eqn:Eln; [|destruct fc; discriminate].
    destruct fc; destruct fn; try discriminate.
    + (* FloatCmpGeConst *)
      destruct (floating_format_eqb format0 format && floating_format_eqb format1 format &&
        Nat.eqb yes x_id && (c =? raw) && sf_finite_rawb format c) eqn:Eguard; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Eguard.
      destruct Eguard as [[[[Hf0 Hf1] Hyes] Hc] Hfin_c].
      apply floating_format_eqb_spec in Hf0, Hf1; apply Nat.eqb_eq in Hyes; apply Z.eqb_eq in Hc.
      subst format0 format1 yes raw.
      destruct (Hff cond _ Elc) as [bc [Ebc [_ [b [-> Himp]]]]].
      rewrite Ebc in Ec; inversion Ec; subst vc.
      destruct (Hff no _ Eln) as [bn [Ebn [-> Hvn]]].
      rewrite Ebn in En; inversion En; subst vn.
      unfold eval_floating in Ev.
      destruct (_ && _); [|discriminate].
      cbn [eval_floating_payload bind_execution] in Ev.
      destruct (runtime_binding_check _ _ _); [|discriminate].
      inversion Ev; subst vres.
      eapply float_env_models_cons; [eapply bind_fresh_self; exact Ebind | | exact Hbase].
      assert (Hfin_dec : match floating_compute_decode format c with
        S754_zero _ | S754_finite _ _ _ => True | _ => False end).
      { unfold sf_finite_rawb in Hfin_c; apply Bool.andb_true_iff in Hfin_c as [_ Hfdec].
        destruct (floating_compute_decode format c); try discriminate; exact I. }
      assert (Hsel_lo : exists r,
        (if b =? 0 then FloatingBinding (FloatBits format c) else vy) =
          FloatingBinding (FloatBits format r) /\
        floating_raw_valid format r /\
        sf_le (floating_compute_decode format c) (floating_compute_decode format r)).
      { destruct (b =? 0) eqn:Eb0.
        - exists c; split; [reflexivity | split; [exact Hvn | apply sf_le_refl_finite; exact Hfin_dec]].
        - apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle]]].
          rewrite Hrx in Ey; inversion Ey; subst vy.
          exists rx; split; [reflexivity | split; assumption]. }
      destruct (float_lookup ffacts x_id) as [fx|] eqn:Elx;
        try (inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_lo]).
      destruct fx; try (inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_lo]).
      * destruct (floating_format_eqb format0 format && sf_finite_rawb format hi && sf_leb format c hi) eqn:Er.
        -- repeat rewrite Bool.andb_true_iff in Er; destruct Er as [[Hf0 Hfin_hi] Hchi].
           apply floating_format_eqb_spec in Hf0; subst format0.
           apply sf_leb_spec in Hchi.
           inversion Esf; subst sfact.
           split; [exact Hfin_c | split; [exact Hfin_hi|]].
           destruct (b =? 0) eqn:Eb0.
           ++ exists c; split; [reflexivity | split; [exact Hvn | split; [apply sf_le_refl_finite; exact Hfin_dec | exact Hchi]]].
           ++ apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle_lo]]].
              destruct (Hff x_id _ Elx) as [bx [Ebx [_ [rx' [-> [_ Hle_hi]]]]]].
              rewrite Ebx in Hrx; inversion Hrx; subst rx'; rewrite Ebx in Ey; inversion Ey; subst vy.
              exists rx; split; [reflexivity | split; [exact Hvrx | split; assumption]].
        -- inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_lo].
      * destruct (floating_format_eqb format0 format && sf_finite_rawb format hi && sf_leb format c hi) eqn:Er.
        -- repeat rewrite Bool.andb_true_iff in Er; destruct Er as [[Hf0 Hfin_hi] Hchi].
           apply floating_format_eqb_spec in Hf0; subst format0.
           apply sf_leb_spec in Hchi.
           inversion Esf; subst sfact.
           split; [exact Hfin_c | split; [exact Hfin_hi|]].
           destruct (b =? 0) eqn:Eb0.
           ++ exists c; split; [reflexivity | split; [exact Hvn | split; [apply sf_le_refl_finite; exact Hfin_dec | exact Hchi]]].
           ++ apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle_lo]]].
              destruct (Hff x_id _ Elx) as [bx [Ebx [_ [_ [rx' [-> [_ [_ Hle_hi]]]]]]]].
              rewrite Ebx in Hrx; inversion Hrx; subst rx'; rewrite Ebx in Ey; inversion Ey; subst vy.
              exists rx; split; [reflexivity | split; [exact Hvrx | split; assumption]].
        -- inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_lo].
    + (* FloatCmpLeConst *)
      destruct (floating_format_eqb format0 format && floating_format_eqb format1 format &&
        Nat.eqb yes x_id && (c =? raw) && sf_finite_rawb format c) eqn:Eguard; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Eguard.
      destruct Eguard as [[[[Hf0 Hf1] Hyes] Hc] Hfin_c].
      apply floating_format_eqb_spec in Hf0, Hf1; apply Nat.eqb_eq in Hyes; apply Z.eqb_eq in Hc.
      subst format0 format1 yes raw.
      destruct (Hff cond _ Elc) as [bc [Ebc [_ [b [-> Himp]]]]].
      rewrite Ebc in Ec; inversion Ec; subst vc.
      destruct (Hff no _ Eln) as [bn [Ebn [-> Hvn]]].
      rewrite Ebn in En; inversion En; subst vn.
      unfold eval_floating in Ev.
      destruct (_ && _); [|discriminate].
      cbn [eval_floating_payload bind_execution] in Ev.
      destruct (runtime_binding_check _ _ _); [|discriminate].
      inversion Ev; subst vres.
      eapply float_env_models_cons; [eapply bind_fresh_self; exact Ebind | | exact Hbase].
      assert (Hfin_dec : match floating_compute_decode format c with
        S754_zero _ | S754_finite _ _ _ => True | _ => False end).
      { unfold sf_finite_rawb in Hfin_c; apply Bool.andb_true_iff in Hfin_c as [_ Hfdec].
        destruct (floating_compute_decode format c); try discriminate; exact I. }
      assert (Hsel_hi : exists r,
        (if b =? 0 then FloatingBinding (FloatBits format c) else vy) =
          FloatingBinding (FloatBits format r) /\
        floating_raw_valid format r /\
        sf_le (floating_compute_decode format r) (floating_compute_decode format c)).
      { destruct (b =? 0) eqn:Eb0.
        - exists c; split; [reflexivity | split; [exact Hvn | apply sf_le_refl_finite; exact Hfin_dec]].
        - apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle]]].
          rewrite Hrx in Ey; inversion Ey; subst vy.
          exists rx; split; [reflexivity | split; assumption]. }
      destruct (float_lookup ffacts x_id) as [fx|] eqn:Elx;
        try (inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_hi]).
      destruct fx; try (inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_hi]).
      * destruct (floating_format_eqb format0 format && sf_finite_rawb format lo && sf_leb format lo c) eqn:Er.
        -- repeat rewrite Bool.andb_true_iff in Er; destruct Er as [[Hf0 Hfin_lo] Hloc].
           apply floating_format_eqb_spec in Hf0; subst format0.
           apply sf_leb_spec in Hloc.
           inversion Esf; subst sfact.
           split; [exact Hfin_lo | split; [exact Hfin_c|]].
           destruct (b =? 0) eqn:Eb0.
           ++ exists c; split; [reflexivity | split; [exact Hvn | split; [exact Hloc | apply sf_le_refl_finite; exact Hfin_dec]]].
           ++ apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle_hi]]].
              destruct (Hff x_id _ Elx) as [bx [Ebx [_ [rx' [-> [_ Hle_lo]]]]]].
              rewrite Ebx in Hrx; inversion Hrx; subst rx'; rewrite Ebx in Ey; inversion Ey; subst vy.
              exists rx; split; [reflexivity | split; [exact Hvrx | split; assumption]].
        -- inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_hi].
      * destruct (floating_format_eqb format0 format && sf_finite_rawb format lo && sf_leb format lo c) eqn:Er.
        -- repeat rewrite Bool.andb_true_iff in Er; destruct Er as [[Hf0 Hfin_lo] Hloc].
           apply floating_format_eqb_spec in Hf0; subst format0.
           apply sf_leb_spec in Hloc.
           inversion Esf; subst sfact.
           split; [exact Hfin_lo | split; [exact Hfin_c|]].
           destruct (b =? 0) eqn:Eb0.
           ++ exists c; split; [reflexivity | split; [exact Hvn | split; [exact Hloc | apply sf_le_refl_finite; exact Hfin_dec]]].
           ++ apply Z.eqb_neq in Eb0. destruct (Himp Eb0) as [rx [Hrx [Hvrx Hle_hi]]].
              destruct (Hff x_id _ Elx) as [bx [Ebx [_ [_ [rx' [-> [_ [Hle_lo _]]]]]]]].
              rewrite Ebx in Hrx; inversion Hrx; subst rx'; rewrite Ebx in Ey; inversion Ey; subst vy.
              exists rx; split; [reflexivity | split; [exact Hvrx | split; assumption]].
        -- inversion Esf; subst sfact; split; [exact Hfin_c | exact Hsel_hi].
Qed.

(** ** 4. Checked [FloatToInteger] admission rule and totality theorem *)

Definition fptoi_format_supportedb (format : floating_format) : bool :=
  match format with
  | Binary16 | Binary32 => true
  | _ => false
  end.

Definition fptoi_width_supportedb (width : integer_width) : bool :=
  negb (integer_width_eqb width W1).

Definition fptoi_operand_in_rangeb (ffacts : float_facts) (format : floating_format)
    (signed : bool) (width : integer_width) (src : nat) : bool :=
  match float_lookup ffacts src with
  | Some (FloatConstFact f raw) =>
      floating_format_eqb f format &&
      floating_to_integer_in_rangeb format signed width raw
  | Some (FloatRangeFact f lo hi) =>
      floating_format_eqb f format &&
      floating_to_integer_in_rangeb format signed width lo &&
      floating_to_integer_in_rangeb format signed width hi
  | _ => false
  end.

Definition check_float_to_integer_instruction (iw : index_width)
    (facts : admission_facts) (ffacts : float_facts)
    (instruction : structured_instruction) : option admission_facts :=
  match instruction with
  | FloatingInstruction result (FloatToInteger format signed width) [src] =>
      if fptoi_format_supportedb format && fptoi_width_supportedb width &&
         admission_runtime_operands_check facts [src] [FloatingType format] &&
         fptoi_operand_in_rangeb ffacts format signed width src
      then admission_bind facts result (AdmissionScalar (Integer width))
      else None
  | _ => None
  end.

Lemma floating_compute_to_integer_in_range_bits : forall iw format signed width raw,
  floating_to_integer_in_range format signed width raw ->
  exists integer,
    eval_floating iw (FloatToInteger format signed width) [FloatingBinding (FloatBits format raw)] =
      Returned (ScalarBinding (make_bits iw (Integer width) integer)) /\
    defined_runtime_value iw (ScalarType (Integer width))
      (ScalarBinding (make_bits iw (Integer width) integer)).
Proof.
  intros iw format signed width raw [Hv [integer [Htrunc Hfits]]].
  assert (Hvb : floating_raw_validb format raw = true) by (apply floating_raw_validb_spec; exact Hv).
  assert (Hfb : floating_integer_fitsb signed width integer = true) by (apply floating_integer_fitsb_spec; exact Hfits).
  assert (Hmake : make_bits Index64 (Integer width) integer = make_bits iw (Integer width) integer).
  { unfold make_bits, normalize_bits, scalar_modulus, scalar_bits; reflexivity. }
  exists integer; split.
  - apply eval_floating_checked_payload.
    + reflexivity.
    + apply defined_runtime_arguments_checked. constructor; [split; [reflexivity | exact Hv] | constructor].
    + cbn [eval_floating_payload]; unfold floating_compute_to_integer; rewrite Hvb, Htrunc, Hfb, Hmake; reflexivity.
    + apply defined_runtime_value_checked. split; [reflexivity | apply make_bits_well_formed].
  - split; [reflexivity | apply make_bits_well_formed].
Qed.

Theorem float_to_integer_instruction_total : forall iw cfg context fuel run facts ffacts instruction next base env memory,
  check_execution_context iw context = Returned tt ->
  check_float_to_integer_instruction iw facts ffacts instruction = Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  float_env_models env ffacts ->
  memory_initialized_extension base memory ->
  exists local final,
    eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    float_env_models local (update_float_facts ffacts instruction) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts ffacts instruction next base env memory
    Hcontext Hcheck Henv Hff Hmemory.
  destruct instruction as [ | | | | | | | | | |result op operands|];
    cbn [check_float_to_integer_instruction] in Hcheck; try discriminate.
  destruct op; try discriminate.
  destruct operands as [|src [|? ?]]; try discriminate.
  destruct (fptoi_format_supportedb format && fptoi_width_supportedb width &&
    admission_runtime_operands_check facts [src] [FloatingType format] &&
    fptoi_operand_in_rangeb ffacts format signed width src) eqn:Eall; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Eall.
  destruct Eall as [[[Hfmt Hw] Hops] Hrng].
  assert (Hf1632 : format = Binary16 \/ format = Binary32)
    by (destruct format; cbn in Hfmt; try discriminate; auto).
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hops Henv) as [args [Eargs Hargs]].
  inversion Hargs as [|? arg ? rest Harg Hrest]; subst; inversion Hrest; subst.
  destruct arg as [| |[actual raw|actual]|]; cbn in Harg; try contradiction.
  destruct Harg as [-> Hraw].
  assert (Esrc : env src = Some (FloatingBinding (FloatBits format raw))).
  { cbn [lookup_bindings] in Eargs; destruct (env src) as [b|]; cbn in Eargs; try discriminate.
    inversion Eargs; reflexivity. }
  assert (Hinrange : floating_to_integer_in_range format signed width raw).
  { unfold fptoi_operand_in_rangeb in Hrng.
    destruct (float_lookup ffacts src) as [ff|] eqn:Elf; try discriminate.
    destruct ff; try discriminate.
    - apply Bool.andb_true_iff in Hrng as [Hf Hrb].
      apply floating_format_eqb_spec in Hf; subst format0.
      destruct (Hff src _ Elf) as [b [Eb [-> _]]].
      rewrite Eb in Esrc; inversion Esrc; subst raw0.
      apply floating_to_integer_in_rangeb_spec; exact Hrb.
    - repeat rewrite Bool.andb_true_iff in Hrng.
      destruct Hrng as [[Hf Hlo] Hhi].
      apply floating_format_eqb_spec in Hf; subst format0.
      apply floating_to_integer_in_rangeb_spec in Hlo, Hhi.
      destruct Hlo as [Vlo [zlo [Tlo Flo]]].
      destruct Hhi as [Vhi [zhi [Thi Fhi]]].
      destruct (Hff src _ Elf) as [b [Eb [_ [_ [rx [-> [_ [Hlx Hxh]]]]]]]].
      rewrite Eb in Esrc; inversion Esrc; subst rx.
      destruct (sf_le_trunc_mono format lo raw hi zlo zhi Hf1632 Vlo Hraw Vhi Tlo Thi Hlx Hxh)
        as [zx [Tx Hbounds]].
      split; [exact Hraw|].
      exists zx; split; [exact Tx|].
      unfold floating_integer_fits in *; destruct signed; lia. }
  destruct (floating_compute_to_integer_in_range_bits iw format signed width raw Hinrange)
    as [integer [Eeval Hdef]].
  pose proof (admission_type_fact_models iw cfg (execution_access_context context) base
    (ScalarType (Integer width)) (ScalarBinding (make_bits iw (Integer width) integer))
    (AdmissionScalar (Integer width)) eq_refl Hdef) as Hmodel.
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hmodel) as [local [Elocal Hlocal]].
  assert (Hstep : eval_instruction_in_context iw cfg context fuel run
    (FloatingInstruction result (FloatToInteger format signed width) [src]) env memory =
    Returned (local, memory)).
  { unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution]; rewrite Eargs;
    cbn [bind_execution]; rewrite (eval_floating_in_reference _ _ _ _ _ Eeval);
    cbn [bind_execution]; rewrite Elocal; reflexivity. }
  exists local, memory; repeat split; try assumption.
  eapply float_env_models_step; [eapply admission_env_no_poison; exact Henv | exact Hstep | exact Hff].
Qed.

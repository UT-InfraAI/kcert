(** * The split-TF32 words of an FP32 word (#433).
    For a raw FP32 word [w] below [2^56] ([tc_smallb]), with [hi = rna(w)]
    ([tf32-rna/v1]) and [lo = rna(w - hi)] (strict FP32 subtraction):

    - [hi] and [lo] are finite TF32 words of at most [2^205] units of
      [2^-149], so they are valid [mma.sync] TF32 operands;
    - the rounding error of [rna] is at most [2^-11] of the magnitude plus
      [2^-137] (the TF32 unit of the subnormal range):
      [2048 * |u - u_hi| <= |u| + 2^23] in units;
    - the difference [w - hi] is an FP32 value (at most 13 significant
      bits), so the strict subtraction is exact: [units(w - hi) = u - u_hi].

    The proofs work on the bit fields: [rna] moves the 31 magnitude bits [m]
    to the nearest multiple [m'] of [8192] (ties away), the value is linear in
    the magnitude bits on the binade of [m], and [m'] stays in that binade or
    is its upper end. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingComputeBridge FloatingExpInput
 FloatingApproxRounding FloatingSubtraction PolicyOperations.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOperands.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
Open Scope Z_scope.

(** ** Units from the magnitude bits *)
Definition sw_magnitude (m:Z) : Z :=
  if m/8388608=?0 then m mod 8388608 else (8388608+m mod 8388608)*2^(m/8388608-1).
Definition sw_units (raw:Z) : Z :=
  if 2147483648<=?raw then -sw_magnitude (raw mod 2147483648) else sw_magnitude (raw mod 2147483648).

Lemma sw_fields : forall raw,0<=raw<4294967296 ->
  floating_exponent (floating_unpack Binary32 raw)=(raw mod 2147483648)/8388608 /\
  floating_fraction (floating_unpack Binary32 raw)=(raw mod 2147483648) mod 8388608 /\
  floating_sign (floating_unpack Binary32 raw)=(2147483648<=?raw).
Proof.
  intros raw Range;cbn [floating_unpack floating_exponent floating_fraction floating_sign].
  change (floating_fraction_capacity Binary32) with 8388608;change (floating_exponent_capacity Binary32) with 256.
  change (floating_sign_place Binary32) with 2147483648.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as D;pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as M.
  assert (Q:0<=raw/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  set (q:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
  assert (E:raw=m+(q*256)*8388608) by lia.
  split;[|split;[|reflexivity]].
  - rewrite E,Z.div_add by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
  - rewrite E,Z.mod_add by lia;reflexivity.
Qed.

Lemma sw_finite_units : forall raw,floating_raw_valid Binary32 raw -> (raw mod 2147483648)/8388608<255 ->
  floating_finite_units Binary32 raw=Some (sw_units raw).
Proof.
  intros raw Valid Exponent.
  assert (Range:0<=raw<4294967296) by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
  destruct (sw_fields raw Range) as [Fe [Ff Fs]].
  rewrite (floating_finite_units_ieee Binary32 eq_refl),(proj2 (floating_raw_validb_spec Binary32 raw) Valid).
  change (floating_exponent_capacity Binary32-1) with 255;change (floating_fraction_capacity Binary32) with 8388608.
  rewrite Fe,Ff,Fs.
  destruct (Z.eqb_spec ((raw mod 2147483648)/8388608) 255);[lia|].
  unfold sw_units,sw_magnitude;reflexivity.
Qed.

(** The exponent of finite units. *)
Lemma sw_units_exponent : forall raw units,floating_finite_units Binary32 raw=Some units ->
  (raw mod 2147483648)/8388608<255 /\ units=sw_units raw.
Proof.
  intros raw units Units.
  pose proof (finite_units_valid _ _ _ Units) as Valid.
  assert (Range:0<=raw<4294967296) by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
  destruct (sw_fields raw Range) as [Fe [Ff Fs]].
  assert (Upper:(raw mod 2147483648)/8388608<256).
  { apply Z.div_lt_upper_bound;[lia|pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia));lia]. }
  assert (Exponent:(raw mod 2147483648)/8388608<255).
  { destruct (Z.eq_dec ((raw mod 2147483648)/8388608) 255) as [E|E];[exfalso|lia].
    rewrite (floating_finite_units_ieee Binary32 eq_refl) in Units;rewrite (proj2 (floating_raw_validb_spec Binary32 raw) Valid) in Units.
    cbv zeta in Units;change (floating_exponent_capacity Binary32-1) with 255 in Units.
    rewrite Fe,E,Z.eqb_refl in Units;discriminate. }
  split;[exact Exponent|].
  rewrite (sw_finite_units raw Valid Exponent) in Units;injection Units as <-;reflexivity.
Qed.

(** The magnitude is linear on a binade: [V m = (m - (e-1)*2^23) * 2^(e-1)] for
    [e >= 1], and [V m = m] for [e = 0]. *)
Definition sw_scale (e:Z) := if e=?0 then 0 else e-1.
Lemma sw_magnitude_linear : forall m e,0<=e -> e*8388608<=m<=(e+1)*8388608 -> m<255*8388608 ->
  sw_magnitude m=(m-(if e=?0 then 0 else (e-1)*8388608))*2^(sw_scale e).
Proof.
  intros m e E0 Bin Top;unfold sw_magnitude,sw_scale.
  destruct (Z.eq_dec m ((e+1)*8388608)) as [Edge|Inside].
  - (* the upper end of the binade: exponent [e+1], fraction 0 *)
    rewrite Edge,Z.div_mul,Z.mod_mul by lia.
    destruct (Z.eqb_spec (e+1) 0);[lia|].
    replace (e+1-1) with e by lia.
    destruct (Z.eqb_spec e 0) as [->|Ne].
    + cbn;reflexivity.
    + replace e with (e-1+1) at 1 by lia.
      rewrite Z.pow_add_r by lia;change (2^1) with 2.
      replace ((e+1)*8388608-(e-1)*8388608) with (2*8388608) by lia;lia.
  - assert (D:m/8388608=e) by (symmetry;apply Z.div_unique with (r:=m-e*8388608);[left|];lia).
    assert (M:m mod 8388608=m-e*8388608) by (symmetry;apply Z.mod_unique with (q:=e);[left|];lia).
    rewrite D,M.
    destruct (Z.eqb_spec e 0) as [->|Ne];[cbn;lia|].
    f_equal;lia.
Qed.

Lemma sw_magnitude_lower : forall m,0<=m<255*8388608 -> 1<=m/8388608 ->
  8388608*2^(m/8388608-1)<=sw_magnitude m.
Proof.
  intros m Range E;unfold sw_magnitude.
  destruct (Z.eqb_spec (m/8388608) 0);[lia|].
  pose proof (Z.mod_pos_bound m 8388608 ltac:(lia));pose proof (Z.pow_pos_nonneg 2 (m/8388608-1) ltac:(lia) ltac:(lia));nia.
Qed.
Lemma sw_magnitude_nonneg : forall m,0<=m -> 0<=sw_magnitude m.
Proof.
  intros m M;unfold sw_magnitude;destruct (_=?_);[apply Z.mod_pos_bound;lia|].
  pose proof (Z.mod_pos_bound m 8388608 ltac:(lia)).
  apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
Qed.
(** A magnitude below [2^205] has exponent below [183]. *)
Lemma sw_magnitude_small : forall m,0<=m<255*8388608 -> sw_magnitude m<2^205 -> m<1535115264.
Proof.
  intros m Range Small;destruct (Z_lt_le_dec m 1535115264) as [L|L];[exact L|exfalso].
  assert (E:183<=m/8388608) by (apply Z.div_le_lower_bound;lia).
  pose proof (sw_magnitude_lower m Range ltac:(lia)) as Lower.
  assert (P:2^182<=2^(m/8388608-1)) by (apply Z.pow_le_mono_r;lia).
  change (2^205) with (8388608*2^182) in Small;nia.
Qed.

(** ** The rounding [rna] in units *)
Theorem sw_rna_units : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  exists p j,floating_finite_units Binary32 raw=Some (sw_units raw) /\
  floating_finite_units Binary32 (tf32_rna_word raw)=Some (sw_units (tf32_rna_word raw)) /\
  sw_units raw-sw_units (tf32_rna_word raw)=j*2^p /\ Z.abs j<=4096 /\ 0<=p<=181 /\
  (p=0 \/ 8388608*2^p<=Z.abs (sw_units raw)) /\ Z.abs (sw_units raw)<2^205 /\
  (201326592<=raw mod 2^31 -> 23<=p).
Proof.
  intros raw Valid Small.
  assert (Range:0<=raw<4294967296) by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
  pose proof (tc_small_not_nan raw Valid Small) as Clear.
  pose proof (tf32_rna_word_non_nan raw Valid Clear) as Rounded.
  unfold tc_smallb in Small;rewrite tf32_land_magnitude in Small;apply Z.ltb_lt in Small;unfold tc_limit in Small.
  change (2^31) with 2147483648 in Small.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as D;pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Mb.
  assert (Q:0<=raw/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  set (q:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
  set (m':=(m+4096)-(m+4096) mod 8192).
  pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)) as Mr.
  assert (Rw:tf32_rna_word raw=q*2147483648+m').
  { rewrite Rounded;unfold m'.
    replace (raw+4096) with ((m+4096)+(q*262144)*8192) by lia.
    rewrite Z.mod_add by lia;lia. }
  assert (M'mod:m' mod 8192=0).
  { unfold m';rewrite Zminus_mod,Z.mod_mod,Z.sub_diag by lia;reflexivity. }
  assert (Mrange:0<=m'<1535115264+4096) by (unfold m';pose proof (Z.mod_le (m+4096) 8192 ltac:(lia) ltac:(lia));lia).
  assert (Rm:tf32_rna_word raw mod 2147483648=m') by (rewrite Rw,Z.add_comm,Z.mod_add,Z.mod_small by lia;reflexivity).
  assert (Rs:(2147483648<=?tf32_rna_word raw)=(2147483648<=?raw)).
  { rewrite Rw;destruct (Z.leb_spec 2147483648 raw),(Z.leb_spec 2147483648 (q*2147483648+m'));lia. }
  set (e:=m/8388608).
  assert (Ebin:e*8388608<=m<(e+1)*8388608) by (unfold e;pose proof (Z.div_mod m 8388608 ltac:(lia));
    pose proof (Z.mod_pos_bound m 8388608 ltac:(lia));lia).
  assert (E0:0<=e<183) by (unfold e;split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  (* [m'] stays in the binade of [m] or is its upper end *)
  assert (M'bin:e*8388608<=m'<=(e+1)*8388608).
  { assert (A:(e*8388608) mod 8192=0) by (replace (e*8388608) with ((e*1024)*8192) by lia;apply Z.mod_mul;lia).
    assert (B:((e+1)*8388608) mod 8192=0) by (replace ((e+1)*8388608) with (((e+1)*1024)*8192) by lia;apply Z.mod_mul;lia).
    pose proof (Z.div_mod m' 8192 ltac:(lia)) as Dm';rewrite M'mod in Dm'.
    split.
    - destruct (Z_lt_le_dec m' (e*8388608)) as [L|L];[|exact L].
      exfalso;assert (m'/8192<e*1024) by lia;assert (m>m'+4095) by lia;unfold m' in *;lia.
    - destruct (Z_le_gt_dec m' ((e+1)*8388608)) as [L|L];[exact L|].
      exfalso;assert (m'/8192>(e+1)*1024) by lia;unfold m' in *;lia. }
  assert (Lm:sw_magnitude m=(m-(if e=?0 then 0 else (e-1)*8388608))*2^(sw_scale e))
    by (apply sw_magnitude_linear;lia).
  assert (Lm':sw_magnitude m'=(m'-(if e=?0 then 0 else (e-1)*8388608))*2^(sw_scale e))
    by (apply sw_magnitude_linear;lia).
  assert (Diff:sw_magnitude m-sw_magnitude m'=(m-m')*2^(sw_scale e)) by (rewrite Lm,Lm';ring).
  assert (Scale:0<=sw_scale e<=181) by (unfold sw_scale;destruct (Z.eqb_spec e 0);lia).
  assert (Close:Z.abs (m-m')<=4096) by (unfold m';apply Z.abs_le;lia).
  pose proof (sw_magnitude_nonneg m ltac:(lia)) as V0.
  exists (sw_scale e),(if 2147483648<=?raw then -(m-m') else m-m').
  split;[apply sw_finite_units;[exact Valid|fold m;apply Z.div_lt_upper_bound;lia]|].
  split;[apply sw_finite_units;[apply tf32_rna_word_valid,Valid|rewrite Rm;apply Z.div_lt_upper_bound;lia]|].
  unfold sw_units;rewrite Rs,Rm;fold m.
  split;[destruct (2147483648<=?raw);lia|].
  split;[destruct (2147483648<=?raw);lia|].
  split;[exact Scale|].
  split.
  - unfold sw_scale;destruct (Z.eqb_spec e 0) as [Z0|Nz];[left;reflexivity|right].
    pose proof (sw_magnitude_lower m ltac:(lia) ltac:(unfold e in Nz;lia)) as Low;fold e in Low.
    destruct (2147483648<=?raw);rewrite ?Z.abs_opp,Z.abs_eq by lia;lia.
  - assert (Vs:sw_magnitude m<2^205).
    { rewrite Lm;unfold sw_scale;destruct (Z.eqb_spec e 0) as [Z0|Nz].
      + change (2^0) with 1;assert (m<8388608) by lia;lia.
      + assert (P:2^(e-1)<=2^181) by (apply Z.pow_le_mono_r;lia).
        assert (0<2^(e-1)) by (apply Z.pow_pos_nonneg;lia).
        change (2^205) with (16777216*2^181);nia. }
    split;[destruct (2147483648<=?raw);rewrite ?Z.abs_opp,Z.abs_eq by lia;lia|].
    change (2^31) with 2147483648;fold m;intros Big.
    assert (24<=e) by (unfold e;apply Z.div_le_lower_bound;lia).
    unfold sw_scale;destruct (Z.eqb_spec e 0);lia.
Qed.

(** The rounding error in units: [2048 * |u - u_hi| <= |u| + 2^23]. *)
Corollary sw_rna_error : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  2048*Z.abs (sw_units raw-sw_units (tf32_rna_word raw))<=Z.abs (sw_units raw)+8388608.
Proof.
  intros raw Valid Small;destruct (sw_rna_units raw Valid Small) as [p [j [_ [_ [Diff [J [P [Low _]]]]]]]].
  rewrite Diff,Z.abs_mul,(Z.abs_eq (2^p)) by (apply Z.pow_nonneg;lia).
  destruct Low as [->|Low];[change (2^0) with 1;lia|].
  assert (0<2^p) by (apply Z.pow_pos_nonneg;lia);nia.
Qed.

(** A finite word of fewer than [2^205] units is below [2^56]. *)
Lemma sw_small_of_units : forall raw units,floating_finite_units Binary32 raw=Some units -> Z.abs units<2^205 ->
  tc_smallb raw=true.
Proof.
  intros raw units Units Bound.
  destruct (sw_units_exponent raw units Units) as [Exponent ->].
  pose proof (finite_units_valid _ _ _ Units) as Valid.
  assert (Range:0<=raw<4294967296) by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
  pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Mb.
  assert (Mag:raw mod 2147483648<255*8388608).
  { pose proof (Z.div_mod (raw mod 2147483648) 8388608 ltac:(lia));
      pose proof (Z.mod_pos_bound (raw mod 2147483648) 8388608 ltac:(lia));lia. }
  pose proof (sw_magnitude_nonneg (raw mod 2147483648) ltac:(lia)) as V0.
  assert (V:sw_magnitude (raw mod 2147483648)<2^205) by (unfold sw_units in Bound;destruct (2147483648<=?raw);
    rewrite ?Z.abs_opp,Z.abs_eq in Bound by lia;lia).
  pose proof (sw_magnitude_small (raw mod 2147483648) ltac:(lia) V) as M.
  unfold tc_smallb;rewrite tf32_land_magnitude;apply Z.ltb_lt;unfold tc_limit;change (2^31) with 2147483648;exact M.
Qed.

(** ** The exact strict difference [w - hi] *)
Lemma sw_format_units : forall j p,Z.abs j<16777216 -> 0<=p ->
  Generic_fmt.generic_format radix2 (FLT.FLT_exp (-149) 24) (IZR (j*2^p)*bpow radix2 (-149)).
Proof.
  intros j p J P.
  replace (IZR (j*2^p)*bpow radix2 (-149))%R with (F2R (Float radix2 j (p-149))).
  - apply FLT.generic_format_FLT;exists (Float radix2 j (p-149));[reflexivity| |];cbn [Fnum Fexp].
    + change (radix2^24)%Z with 16777216;exact J.
    + lia.
  - unfold F2R;cbn [Fnum Fexp].
    rewrite mult_IZR,(IZR_Zpower radix2) by lia.
    replace (p-149)%Z with (p+(-149))%Z by lia;rewrite bpow_plus;ring.
Qed.

Definition sw_difference (raw:Z) : Z := gt_binary_word ComputeSubtract raw (tf32_rna_word raw).

Theorem sw_difference_exact : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  floating_raw_valid Binary32 (sw_difference raw) /\
  floating_finite_units Binary32 (sw_difference raw)=Some (sw_units raw-sw_units (tf32_rna_word raw)) /\
  tc_smallb (sw_difference raw)=true.
Proof.
  intros raw Valid Small.
  destruct (sw_rna_units raw Valid Small) as [p [j [Ux [Uh [Diff [J [P [_ [Bound _]]]]]]]]].
  destruct (fp32_units_real _ _ Ux) as [Fx Rx];destruct (fp32_units_real _ _ Uh) as [Fh Rh].
  pose proof (tf32_rna_word_valid raw Valid) as Vh.
  set (h:=tf32_rna_word raw) in *;set (u:=sw_units raw) in *;set (uh:=sw_units h) in *.
  assert (RealDiff:(fp32_word_real raw-fp32_word_real h=IZR (j*2^p)*bpow radix2 (-149))%R)
    by (rewrite Rx,Rh,<-Diff,minus_IZR;ring).
  assert (Format:Generic_fmt.generic_format radix2 (FLT.FLT_exp (-149) 24) (fp32_word_real raw-fp32_word_real h))
    by (rewrite RealDiff;apply sw_format_units;lia).
  assert (Small':(Rabs (fp32_word_real raw-fp32_word_real h)<=170141183460469231731687303715884105728)%R).
  { rewrite RealDiff,Rabs_mult,(Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
    rewrite <-abs_IZR.
    assert (A:(Z.abs (j*2^p)<=2^194)%Z).
    { rewrite Z.abs_mul,(Z.abs_eq (2^p)) by (apply Z.pow_nonneg;lia).
      assert (2^p<=2^181) by (apply Z.pow_le_mono_r;lia).
      assert (0<=2^p) by (apply Z.pow_nonneg;lia).
      change (2^194) with (8192*2^181);nia. }
    apply IZR_le in A;rewrite (IZR_pow2 194) in A by lia.
    replace 170141183460469231731687303715884105728%R with (bpow radix2 276*bpow radix2 (-149))%R
      by (rewrite <-bpow_plus;reflexivity).
    apply Rmult_le_compat_r;[apply bpow_ge_0|].
    eapply Rle_trans;[exact A|apply bpow_le;lia]. }
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeSubtract raw h Valid Vh) as [d Computed].
  destruct (compute_subtract_finite_rounded Binary32 NearestEven raw h d Fx Fh (fp32_below_overflow _ Small') Computed)
    as [Value [Finite _]].
  assert (Word:sw_difference raw=d) by (unfold sw_difference,gt_binary_word;fold h;rewrite Computed;reflexivity).
  rewrite Word.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Computed) as Vd.
  destruct (finite_units_complete Binary32 d Vd Finite) as [ud Ud].
  destruct (fp32_units_real _ _ Ud) as [_ Rd].
  assert (Exact:fp32_word_real d=(fp32_word_real raw-fp32_word_real h)%R).
  { unfold fp32_word_real;rewrite Value;fold (fp32_word_real raw) (fp32_word_real h).
    apply (policy_round_format _ Format). }
  assert (Same:ud=u-uh).
  { apply eq_IZR;apply (Rmult_eq_reg_r (bpow radix2 (-149)));[|apply Rgt_not_eq,bpow_gt_0].
    rewrite <-Rd,Exact,Rx,Rh,minus_IZR;ring. }
  subst ud.
  split;[exact Vd|split;[exact Ud|]].
  apply (sw_small_of_units d (u-uh) Ud).
  rewrite Diff,Z.abs_mul,(Z.abs_eq (2^p)) by (apply Z.pow_nonneg;lia).
  assert (2^p<=2^181) by (apply Z.pow_le_mono_r;lia).
  assert (0<=2^p) by (apply Z.pow_nonneg;lia).
  change (2^205) with (16777216*2^181);nia.
Qed.

(** ** The split words are TF32 operands
    Under the split-normal input premise ([ValuePremise.split_normal_premise_wordb]: zero or [|w| >= 2^-103])
    both split words are zero or normal: [hi] is the rounding of a word that is not subnormal, and [lo] is
    the rounding of [w - hi], a multiple of the unit [2^-126] of the binade of [w]. *)
Lemma sw_units_not_subnormal : forall d units,floating_finite_units Binary32 d=Some units ->
  (units=0 \/ 8388608<=Z.abs units) -> mma_tf32_not_subnormalb d=true.
Proof.
  intros d units Units Range;destruct (binary32_finite_units_fields _ _ Units) as [Valid [_ Abs]].
  rewrite mma_tf32_not_subnormalb_magnitude,binary32_magnitude_fields.
  pose proof (Z.mod_pos_bound d (2^23) ltac:(lia)) as F;pose proof (Z.mod_pos_bound (d/2^23) (2^8) ltac:(lia)) as E.
  apply Bool.orb_true_iff.
  match type of Abs with context [if ?c then _ else _] => destruct c eqn:Ec end.
  - left;apply Z.eqb_eq in Ec;change ((d/2^23) mod 2^8=0) in Ec;rewrite Ec;apply Z.eqb_eq.
    destruct Range as [R|R];[rewrite R in Abs;cbn in Abs|];change (2^23) with 8388608 in *;lia.
  - right;apply Z.eqb_neq in Ec;change ((d/2^23) mod 2^8<>0) in Ec;apply Z.leb_le.
    change (2^23) with 8388608 in *;change (2^8) with 256 in *;nia.
Qed.
Theorem sw_lo_normal : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  split_normal_premise_wordb raw=true -> mma_tf32_not_subnormalb (gt_split_lo raw)=true.
Proof.
  intros raw Valid Small Split.
  destruct (sw_difference_exact raw Valid Small) as [Vd [Ud _]].
  unfold gt_split_lo;fold (sw_difference raw);apply tc_raw_normal_rounded;[exact Vd|].
  apply (sw_units_not_subnormal _ _ Ud).
  destruct (sw_rna_units raw Valid Small) as [p [j [Ux [Uh [Diff [J [P [_ [_ Scale]]]]]]]]].
  rewrite Diff;unfold split_normal_premise_wordb in Split;apply Bool.orb_true_iff in Split as [Zero|Big].
  - left;apply Z.eqb_eq in Zero.
    assert (Range:0<=raw<4294967296) by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
    assert (R:raw=0 \/ raw=2147483648).
    { pose proof (Z.div_mod raw (2^31) ltac:(lia)) as D;rewrite Zero in D.
      assert (0<=raw/2^31<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
      change (2^31) with 2147483648 in *;lia. }
    rewrite <-Diff;destruct R as [->| ->];vm_compute;reflexivity.
  - apply Z.leb_le in Big;specialize (Scale Big).
    destruct (Z.eq_dec j 0) as [J0|J0];[left;subst;ring|right].
    rewrite Z.abs_mul,(Z.abs_eq (2^p)) by (apply Z.pow_nonneg;lia).
    assert (2^23<=2^p) by (apply Z.pow_le_mono_r;lia).
    change 8388608 with (2^23);nia.
Qed.
Theorem sw_hi_operand : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  split_normal_premise_wordb raw=true ->
  mma_tf32_operandb (gt_split_hi raw)=true /\
  exists units,floating_finite_units Binary32 (gt_split_hi raw)=Some units /\ Z.abs units<=2^205.
Proof.
  intros raw Valid Small Split;exact (tc_small_operand_raw raw Valid Small (split_normal_premise_normal raw Split)).
Qed.
Theorem sw_lo_operand : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  split_normal_premise_wordb raw=true ->
  mma_tf32_operandb (gt_split_lo raw)=true /\
  exists units,floating_finite_units Binary32 (gt_split_lo raw)=Some units /\ Z.abs units<=2^205.
Proof.
  intros raw Valid Small Split;destruct (sw_difference_exact raw Valid Small) as [Vd [_ Sd]].
  exact (tc_small_operand _ Vd Sd (sw_lo_normal raw Valid Small Split)).
Qed.
(** The zero word splits into two zero words. *)
Lemma sw_zero_split : gt_split_hi 0=0 /\ gt_split_lo 0=0.
Proof. split;vm_compute;reflexivity. Qed.

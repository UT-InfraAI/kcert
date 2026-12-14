(** Guarded operands: a word with magnitude below [tc_limit] (2^56) rounds
    to a finite TF32 word of at most [2^205] units (2^56), so every product
    has at most [2^410] units of [2^-298]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain.
Open Scope Z_scope.

Lemma tc_small_not_nan : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true -> tf32_nan_wordb raw=false.
Proof.
  intros raw Valid Small;unfold tc_smallb,tf32_nan_wordb in *;apply Z.ltb_lt in Small;apply Z.ltb_ge.
  unfold tc_limit,tf32_infinity_bits in *;lia.
Qed.
(** The magnitude bits of the rounded word stay at most [183*2^23]. *)
Lemma tc_small_rounded_magnitude : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  (tf32_rna_word raw) mod 2^31<=1535115264.
Proof.
  intros raw Valid Small;pose proof (tc_small_not_nan raw Valid Small) as Clear.
  rewrite tf32_rna_word_non_nan by assumption.
  unfold tc_smallb in Small;rewrite tf32_land_magnitude in Small;apply Z.ltb_lt in Small;unfold tc_limit in Small.
  unfold floating_raw_valid in Valid;cbn in Valid;change (2^31) with 2147483648 in *.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia));pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)).
  assert (raw/2147483648<2) by (apply Z.div_lt_upper_bound;lia).
  assert (0<=raw/2147483648) by (apply Z.div_pos;lia).
  set (sgn:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
  pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)).
  pose proof (Z.div_mod (m+4096) 8192 ltac:(lia)).
  assert (0<=(m+4096)/8192) by (apply Z.div_pos;lia).
  assert ((m+4096)/8192<187393) by (apply Z.div_lt_upper_bound;lia).
  replace (raw+4096) with ((m+4096)+sgn*262144*8192) by lia.
  rewrite Z.mod_add by lia.
  replace (m+4096+sgn*262144*8192-(m+4096) mod 8192) with ((m+4096-(m+4096) mod 8192)+sgn*2147483648) by lia.
  rewrite Z.mod_add,Z.mod_small by lia;lia.
Qed.
(** The rounded word of a guarded word is a finite TF32 word of at most [2^205] units. Whether it is a
    [mma.sync] operand also depends on its class: [tc_small_operand]. *)
Theorem tc_small_finite : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  tf32_wordb (tf32_rna_word raw) && floating_finiteb (tf32_rna_word raw)=true /\
  exists units,floating_finite_units Binary32 (tf32_rna_word raw)=Some units /\ Z.abs units<=2^205.
Proof.
  intros raw Valid Small.
  pose proof (tc_small_rounded_magnitude raw Valid Small) as Magnitude.
  pose proof (tf32_rna_word_valid raw Valid) as RoundedValid.
  set (r:=tf32_rna_word raw) in *.
  pose proof (tf32_magnitude_fields r RoundedValid) as Fields.
  pose proof (floating_unpack_valid Binary32 r) as [Ex Fx].
  change (floating_fraction_capacity Binary32) with 8388608 in Fx.
  change (floating_exponent_capacity Binary32) with 256 in Ex.
  set (e:=floating_exponent (floating_unpack Binary32 r)) in *.
  set (f:=floating_fraction (floating_unpack Binary32 r)) in *.
  assert (Exponent:e<=183) by lia.
  assert (Top:e=183 -> f=0) by lia.
  assert (Finite:floating_finite_units Binary32 r=Some (if floating_sign (floating_unpack Binary32 r)
    then -(if e=?0 then f else (8388608+f)*2^(e-1)) else (if e=?0 then f else (8388608+f)*2^(e-1)))).
  { rewrite (floating_finite_units_ieee Binary32 eq_refl),(proj2 (floating_raw_validb_spec Binary32 r) RoundedValid).
    change (floating_exponent_capacity Binary32-1) with 255;fold e f.
    destruct (Z.eqb_spec e 255);[lia|reflexivity]. }
  split.
  - pose proof (tf32_rna_word_tf32 raw Valid) as W;fold r in W.
    rewrite W;cbn [andb].
    unfold floating_finiteb;rewrite (proj2 (floating_raw_validb_spec Binary32 r) RoundedValid);cbn [andb].
    unfold floating_classify;fold e f;change (floating_exponent_capacity Binary32-1) with 255.
    destruct (Z.eqb_spec e 0);[destruct (Z.eqb_spec f 0);reflexivity|].
    destruct (Z.eqb_spec e 255);[lia|reflexivity].
  - eexists;split;[exact Finite|].
    assert (Mag:0<=(if e=?0 then f else (8388608+f)*2^(e-1))<=2^205).
    { destruct (Z.eqb_spec e 0);[lia|].
      destruct (Z.eq_dec e 183) as [E|E].
      + rewrite E,(Top E);vm_compute;split;congruence.
      + assert (P:2^(e-1)<=2^181) by (apply Z.pow_le_mono_r;lia).
        assert (0<2^(e-1)) by (apply Z.pow_pos_nonneg;lia).
        change (2^205) with (16777216*2^181);nia. }
    destruct (floating_sign (floating_unpack Binary32 r));lia.
Qed.
Corollary tc_small_units : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  exists units,floating_finite_units Binary32 (tf32_rna_word raw)=Some units /\ Z.abs units<=2^205.
Proof. intros raw Valid Small;exact (proj2 (tc_small_finite raw Valid Small)). Qed.
(** A guarded word whose rounding is zero or normal rounds to a [mma.sync] operand. *)
Theorem tc_small_operand : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  mma_tf32_not_subnormalb (tf32_rna_word raw)=true ->
  mma_tf32_operandb (tf32_rna_word raw)=true /\
  exists units,floating_finite_units Binary32 (tf32_rna_word raw)=Some units /\ Z.abs units<=2^205.
Proof.
  intros raw Valid Small Normal;destruct (tc_small_finite raw Valid Small) as [F U].
  split;[unfold mma_tf32_operandb;rewrite F,Normal;reflexivity|exact U].
Qed.
(** A raw word that is not subnormal rounds to a word that is not subnormal. *)
Lemma tc_raw_normal_rounded : forall raw,floating_raw_valid Binary32 raw ->
  mma_tf32_not_subnormalb raw=true -> mma_tf32_not_subnormalb (tf32_rna_word raw)=true.
Proof.
  intros raw Valid RawNormal;rewrite (tf32_rna_not_subnormal_raw raw Valid);rewrite mma_tf32_not_subnormalb_magnitude in RawNormal.
  pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia)).
  apply Bool.orb_true_iff in RawNormal as [N|N];apply Bool.orb_true_iff;
    [left;apply Z.eqb_eq in N;apply Z.ltb_lt;lia|right;apply Z.leb_le in N;apply Z.leb_le;lia].
Qed.
Corollary tc_small_operand_raw : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  mma_tf32_not_subnormalb raw=true ->
  mma_tf32_operandb (tf32_rna_word raw)=true /\
  exists units,floating_finite_units Binary32 (tf32_rna_word raw)=Some units /\ Z.abs units<=2^205.
Proof. intros raw Valid Small N;exact (tc_small_operand raw Valid Small (tc_raw_normal_rounded raw Valid N)). Qed.
Theorem tc_zero_operand : mma_tf32_operandb 0=true /\ floating_finite_units Binary32 0=Some 0.
Proof. split;reflexivity. Qed.

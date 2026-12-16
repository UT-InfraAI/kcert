(** Blockwise-scaled FP8 (E4M3FN / E5M2) contraction cells (#1549, Phase 2B).

    A cell reads [nb] K-blocks; block [b] holds 32 FP8 pairs of format [(fa, fb)]
    in [{Float8E4M3FN, Float8E5M2}^2] and one FP32 scale [s_b]. The source folds
    each block in FP32 from [+0] over the widened products ([p_b]), then updates
    the FP32 accumulator once per block: [acc := fl(acc + fl(p_b * s_b))]. The
    native cell replaces each block partial [p_b] by the scalar result [d_b] of
    one zero-seeded tensor core instruction and runs the same multiply and add
    in the same order.

    The budget is computed from the caller's operand words and scales. All
    intermediate bounds are integers in units of [2^-298], the grid on which
    every product of two FP32 values is exact. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingNumericalBudget
  AccumulationBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingArithmetic FloatingApproxRounding
  FloatingExpInput Fp8Quantize.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import Tf32SourceChain ReassociatedFmaChains.
Import ListNotations.
Open Scope Z_scope.

(** ** FP8 format pair dispatch *)
Definition fp8_is_fp8b (f : floating_format) : bool :=
  match f with
  | Float8E4M3FN | Float8E5M2 => true
  | _ => false
  end.

Definition fp8_pair_spec (fa fb : floating_format) : mma_envelope_spec :=
  match fa, fb with
  | Float8E4M3FN, Float8E4M3FN => e4m3_mma_spec
  | Float8E5M2, Float8E5M2 => e5m2_mma_spec
  | Float8E4M3FN, Float8E5M2 => e4m3_e5m2_mma_spec
  | Float8E5M2, Float8E4M3FN => e5m2_e4m3_mma_spec
  | _, _ => e4m3_mma_spec
  end.

Definition fp8_pair_cap_parameters (fa fb : floating_format) : mma_envelope_parameters :=
  match fa, fb with
  | Float8E5M2, Float8E5M2 => e5m2_mma_cap_parameters
  | _, _ => e4m3_mma_cap_parameters
  end.

Definition fp8_pair_product_scale (fa fb : floating_format) : Z :=
  mma_product_scale (fp8_pair_spec fa fb).

Definition fp8_widen_shift (f : floating_format) : Z :=
  match f with
  | Float8E4M3FN => 140
  | Float8E5M2 => 133
  | _ => 140
  end.

Definition fp8_unit_exp (f : floating_format) : Z :=
  match f with
  | Float8E4M3FN => 9
  | Float8E5M2 => 16
  | _ => 9
  end.

(** ** Words *)
Definition fp8_widen_word_for (f : floating_format) raw :=
  match floating_compute_format_sat f Binary32 NearestEven false raw with
  | Some word => word
  | None => 0
  end.

Definition fp8_widen_word raw := fp8_widen_word_for Float8E4M3FN raw.

Definition fp32_mul_word a b :=
  match floating_compute_binary Binary32 NearestEven ComputeMultiply a b with
  | Some r => r
  | None => 0
  end.

Definition fp8_product_word_for (fa fb : floating_format) a b :=
  fp32_mul_word (fp8_widen_word_for fa a) (fp8_widen_word_for fb b).

Definition fp8_product_word a b := fp8_product_word_for Float8E4M3FN Float8E4M3FN a b.

(** ** Exact products
    Every finite E4M3 value is [m * 2^k * 2^-9] with [|m| < 16], [0 <= k] and
    magnitude at most [448]; every finite E5M2 value is [m * 2^k * 2^-16] with
    [|m| < 16], [0 <= k] and magnitude at most [57344]. Widening either to FP32
    is exact (verified per 8-bit code). The FP32 product of any two FP8 values
    is then [m1 * m2 * 2^(k1+k2-ea-eb)] with [|m1 * m2| < 2^8] and exponent
    [>= -32 >= -149], a representable FP32 value, so the rounded multiply
    returns it unchanged. *)
Definition fp8_widen_shapeb raw :=
  match floating_finite_units Float8E4M3FN raw with
  | Some x =>
      match floating_finite_units Binary32 (fp8_widen_word raw) with
      | Some u => (u =? 2^140 * x) && (Z.abs x <=? 229376) &&
          existsb (fun k => (x mod 2^k =? 0) && (Z.abs (x / 2^k) <? 16))
            [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15]
      | None => false
      end
  | None => true
  end.

Lemma fp8_widen_shape_table : zrange_forallb fp8_widen_shapeb 0 255 = true.
Proof. vm_compute. reflexivity. Qed.

Definition fp8_e5m2_widen_shapeb raw :=
  match floating_finite_units Float8E5M2 raw with
  | Some x =>
      match floating_finite_units Binary32 (fp8_widen_word_for Float8E5M2 raw) with
      | Some u => (u =? 2^133 * x) && (Z.abs x <=? 3758096384) &&
          existsb (fun k => (x mod 2^k =? 0) && (Z.abs (x / 2^k) <? 16))
            [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29]
      | None => false
      end
  | None => true
  end.

Lemma fp8_e5m2_widen_shape_table : zrange_forallb fp8_e5m2_widen_shapeb 0 255 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp8_units_range_for : forall f raw x,
  fp8_is_fp8b f = true ->
  floating_finite_units f raw = Some x -> 0 <= raw <= 255.
Proof.
  intros f raw x Hf H. unfold floating_finite_units, floating_finite_units_desc in H.
  assert (Capacity : floating_capacity_desc (floating_format_desc f) = 256)
    by (destruct f; try discriminate Hf; reflexivity).
  rewrite Capacity in H.
  destruct ((0 <=? raw) && (raw <? 256)) eqn:Range; [|discriminate].
  apply andb_true_iff in Range as [Low High].
  apply Z.leb_le in Low. apply Z.ltb_lt in High. lia.
Qed.

Lemma fp8_units_range : forall raw x,
  floating_finite_units Float8E4M3FN raw = Some x -> 0 <= raw <= 255.
Proof. intros raw x H. exact (fp8_units_range_for Float8E4M3FN raw x eq_refl H). Qed.

Lemma fp8_widen_shape : forall raw x,
  floating_finite_units Float8E4M3FN raw = Some x ->
  floating_finite_units Binary32 (fp8_widen_word raw) = Some (2^140 * x) /\ Z.abs x <= 229376 /\
  exists m k, x = m * 2^k /\ Z.abs m < 16 /\ 0 <= k.
Proof.
  intros raw x H.
  pose proof (zrange_forallb_spec _ _ _ fp8_widen_shape_table raw (fp8_units_range _ _ H)) as Row.
  unfold fp8_widen_shapeb in Row. rewrite H in Row.
  destruct (floating_finite_units Binary32 (fp8_widen_word raw)) as [u|]; [|discriminate].
  apply andb_true_iff in Row as [[U Bound]%andb_true_iff Shape].
  apply Z.eqb_eq in U. apply Z.leb_le in Bound. subst u.
  split; [reflexivity|]. split; [exact Bound|].
  apply existsb_exists in Shape as [k [Member Check]].
  apply andb_true_iff in Check as [Divides Small].
  apply Z.eqb_eq in Divides. apply Z.ltb_lt in Small.
  assert (Range : 0 <= k) by (repeat destruct Member as [<-|Member]; try lia; contradiction).
  exists (x / 2^k), k. split; [|split; [exact Small|exact Range]].
  assert (Nonzero : 2^k <> 0) by (apply Z.pow_nonzero; lia).
  rewrite Z.mul_comm. apply Z.div_exact; [exact Nonzero|exact Divides].
Qed.

Lemma fp8_e5m2_widen_shape : forall raw x,
  floating_finite_units Float8E5M2 raw = Some x ->
  floating_finite_units Binary32 (fp8_widen_word_for Float8E5M2 raw) = Some (2^133 * x) /\
  Z.abs x <= 3758096384 /\
  exists m k, x = m * 2^k /\ Z.abs m < 16 /\ 0 <= k.
Proof.
  intros raw x H.
  pose proof (zrange_forallb_spec _ _ _ fp8_e5m2_widen_shape_table raw
    (fp8_units_range_for Float8E5M2 raw x eq_refl H)) as Row.
  unfold fp8_e5m2_widen_shapeb in Row. rewrite H in Row.
  destruct (floating_finite_units Binary32 (fp8_widen_word_for Float8E5M2 raw)) as [u|]; [|discriminate].
  apply andb_true_iff in Row as [[U Bound]%andb_true_iff Shape].
  apply Z.eqb_eq in U. apply Z.leb_le in Bound. subst u.
  split; [reflexivity|]. split; [exact Bound|].
  apply existsb_exists in Shape as [k [Member Check]].
  apply andb_true_iff in Check as [Divides Small].
  apply Z.eqb_eq in Divides. apply Z.ltb_lt in Small.
  assert (Range : 0 <= k) by (repeat destruct Member as [<-|Member]; try lia; contradiction).
  exists (x / 2^k), k. split; [|split; [exact Small|exact Range]].
  assert (Nonzero : 2^k <> 0) by (apply Z.pow_nonzero; lia).
  rewrite Z.mul_comm. apply Z.div_exact; [exact Nonzero|exact Divides].
Qed.

Lemma fp8_widen_shape_for : forall f raw x,
  fp8_is_fp8b f = true ->
  floating_finite_units f raw = Some x ->
  floating_finite_units Binary32 (fp8_widen_word_for f raw) = Some (2^(fp8_widen_shift f) * x) /\
  Z.abs x <= 3758096384 /\
  exists m k, x = m * 2^k /\ Z.abs m < 16 /\ 0 <= k.
Proof.
  intros f raw x Hf H. destruct f; try discriminate Hf.
  - exact (fp8_e5m2_widen_shape raw x H).
  - destruct (fp8_widen_shape raw x H) as [W [B E]].
    split; [exact W|]. split; [lia|exact E].
Qed.

Theorem fp8_product_exact_for : forall fa fb a b x y,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  floating_finite_units fa a = Some x ->
  floating_finite_units fb b = Some y ->
  floating_finite_units Binary32 (fp8_product_word_for fa fb a b) =
    Some (fp8_pair_product_scale fa fb * (x * y)).
Proof.
  intros fa fb a b x y Hfa Hfb Ha Hb.
  destruct (fp8_widen_shape_for fa a x Hfa Ha) as [Wa [Ba [ma [ka [Xa [Ma Ka]]]]]].
  destruct (fp8_widen_shape_for fb b y Hfb Hb) as [Wb [Bb [mb [kb [Xb [Mb Kb]]]]]].
  destruct (fp32_units_real _ _ Wa) as [Fa Ra]; destruct (fp32_units_real _ _ Wb) as [Fb Rb].
  set (sa := fp8_widen_shift fa) in *. set (sb := fp8_widen_shift fb) in *.
  set (ea := fp8_unit_exp fa) in *. set (eb := fp8_unit_exp fb) in *.
  assert (Hse_a : sa + -149 = - ea) by (unfold sa, ea; destruct fa; try discriminate Hfa; reflexivity).
  assert (Hse_b : sb + -149 = - eb) by (unfold sb, eb; destruct fb; try discriminate Hfb; reflexivity).
  assert (Hsa : 0 <= sa) by (unfold sa; destruct fa; try discriminate Hfa; cbn; lia).
  assert (Hsb : 0 <= sb) by (unfold sb; destruct fb; try discriminate Hfb; cbn; lia).
  assert (Hea : 0 <= ea <= 16) by (unfold ea; destruct fa; try discriminate Hfa; cbn; lia).
  assert (Heb : 0 <= eb <= 16) by (unfold eb; destruct fb; try discriminate Hfb; cbn; lia).
  assert (Hps : fp8_pair_product_scale fa fb = 2^(149 - ea - eb))
    by (unfold ea, eb; destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  assert (Hpe : 0 <= 149 - ea - eb) by lia.
  assert (Value : (fp32_word_real (fp8_widen_word_for fa a) * fp32_word_real (fp8_widen_word_for fb b) =
    IZR (x * y) * bpow radix2 (-(ea + eb)))%R).
  { rewrite Ra, Rb, !mult_IZR, (IZR_pow2 sa), (IZR_pow2 sb) by lia.
    replace (bpow radix2 (-(ea + eb))) with
      ((bpow radix2 sa * bpow radix2 (-149)) * (bpow radix2 sb * bpow radix2 (-149)))%R.
    - ring.
    - rewrite <- !bpow_plus. f_equal. lia. }
  assert (Product : Z.abs (x * y) <= 3758096384 * 3758096384).
  { rewrite Z.abs_mul. apply Z.mul_le_mono_nonneg; lia. }
  assert (Small : (Rabs (fp32_word_real (fp8_widen_word_for fa a) * fp32_word_real (fp8_widen_word_for fb b))
    <= 170141183460469231731687303715884105728)%R).
  { rewrite Value, Rabs_mult, (Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
    rewrite <- abs_IZR. apply IZR_le in Product.
    assert (Hbp : (bpow radix2 (-(ea + eb)) <= 1)%R).
    { replace 1%R with (bpow radix2 0) by reflexivity. apply bpow_le. lia. }
    assert (Hnn : (0 <= IZR (Z.abs (x * y)))%R) by (apply IZR_le; apply Z.abs_nonneg).
    assert (Hmul : (IZR (Z.abs (x * y)) * bpow radix2 (-(ea + eb)) <= IZR (Z.abs (x * y)) * 1)%R)
      by (apply Rmult_le_compat_l; [exact Hnn | exact Hbp]).
    assert (Hbound : (IZR (3758096384 * 3758096384) <= IZR 170141183460469231731687303715884105728)%R)
      by (apply IZR_le; vm_compute; discriminate).
    lra. }
  assert (Va : floating_raw_valid Binary32 (fp8_widen_word_for fa a)) by exact (finite_units_valid _ _ _ Wa).
  assert (Vb : floating_raw_valid Binary32 (fp8_widen_word_for fb b)) by exact (finite_units_valid _ _ _ Wb).
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply _ _ Va Vb) as [result Computed].
  destruct (fp32_multiply_round _ _ result Fa Fb Small Computed) as [Finite Rounded].
  assert (Word : fp8_product_word_for fa fb a b = result)
    by (unfold fp8_product_word_for, fp32_mul_word; rewrite Computed; reflexivity).
  rewrite Word.
  destruct (finite_units_complete Binary32 result (floating_compute_binary_valid _ _ _ _ _ _ Computed) Finite)
    as [un Un].
  rewrite Un. f_equal.
  destruct (fp32_units_real result un Un) as [_ Rn].
  assert (Exact : fp32_round (IZR (x * y) * bpow radix2 (-(ea + eb))) =
    (IZR (x * y) * bpow radix2 (-(ea + eb)))%R).
  { unfold fp32_round, reference_round.
    apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode|].
    apply generic_format_FLT.
    econstructor 1 with (f := Float radix2 (ma * mb) (ka + kb - (ea + eb))); simpl.
    - unfold F2R; cbn [Fnum Fexp]. rewrite Xa, Xb.
      replace (ma * 2^ka * (mb * 2^kb)) with (ma * mb * 2^(ka + kb)) by (rewrite Z.pow_add_r by lia; ring).
      rewrite mult_IZR, (IZR_pow2 (ka + kb)) by lia.
      replace (ka + kb - (ea + eb)) with ((ka + kb) + -(ea + eb)) by ring.
      rewrite (bpow_plus radix2 (ka + kb) (-(ea + eb))). ring.
    - change (Z.abs (ma * mb) < 16777216). rewrite Z.abs_mul.
      assert (Z.abs ma * Z.abs mb <= 15 * 15) by (apply Z.mul_le_mono_nonneg; lia). lia.
    - change (-149 <= ka + kb - (ea + eb)). lia. }
  rewrite Value, Exact in Rounded. rewrite Rn in Rounded.
  apply eq_IZR. apply Rmult_eq_reg_r with (bpow radix2 (-149)); [|apply Rgt_not_eq, bpow_gt_0].
  rewrite Hps, Rounded, (mult_IZR (2^(149 - ea - eb)) (x * y)), (IZR_pow2 (149 - ea - eb)) by lia.
  replace (bpow radix2 (-(ea + eb))) with (bpow radix2 (149 - ea - eb) * bpow radix2 (-149))%R
    by (rewrite <- bpow_plus; f_equal; lia).
  ring.
Qed.

Theorem fp8_product_exact : forall a b x y,
  floating_finite_units Float8E4M3FN a = Some x ->
  floating_finite_units Float8E4M3FN b = Some y ->
  floating_finite_units Binary32 (fp8_product_word a b) = Some (2^131 * (x * y)).
Proof.
  intros a b x y Ha Hb.
  exact (fp8_product_exact_for Float8E4M3FN Float8E4M3FN a b x y eq_refl eq_refl Ha Hb).
Qed.

(** ** The source block fold *)
Definition fp8_split_step_for (fa fb : floating_format) carry (term : Z * Z) :=
  fp32_add_word carry (fp8_product_word_for fa fb (fst term) (snd term)).

Definition fp8_split_step carry (term : Z * Z) :=
  fp8_split_step_for Float8E4M3FN Float8E4M3FN carry term.

Definition fp8_block_partial_for (fa fb : floating_format) lhs rhs :=
  fold_left (fp8_split_step_for fa fb) (combine lhs rhs) 0.

Definition fp8_block_partial lhs rhs :=
  fp8_block_partial_for Float8E4M3FN Float8E4M3FN lhs rhs.

Definition fp8_term_product_for (fa fb : floating_format) (term : Z * Z) :=
  match floating_finite_units fa (fst term), floating_finite_units fb (snd term) with
  | Some x, Some y => fp8_pair_product_scale fa fb * (x * y)
  | _, _ => 0
  end.

Definition fp8_term_product (term : Z * Z) :=
  fp8_term_product_for Float8E4M3FN Float8E4M3FN term.

Definition fp8_term_finite_for (fa fb : floating_format) (term : Z * Z) :=
  exists x y, floating_finite_units fa (fst term) = Some x /\
    floating_finite_units fb (snd term) = Some y.

Definition fp8_term_finite (term : Z * Z) :=
  fp8_term_finite_for Float8E4M3FN Float8E4M3FN term.

Lemma fp8_unscaled_products_terms_for : forall fa fb lhs rhs unscaled,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  mma_unscaled_products (fp8_pair_spec fa fb) lhs rhs = Some unscaled ->
  Forall (fp8_term_finite_for fa fb) (combine lhs rhs) /\
  map (Z.mul (fp8_pair_product_scale fa fb)) unscaled = map (fp8_term_product_for fa fb) (combine lhs rhs).
Proof.
  intros fa fb. induction lhs as [|a lhs IH]; intros [|b rhs] unscaled Hfa Hfb H;
    assert (Hl : mma_left_format (fp8_pair_spec fa fb) = fa)
      by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity);
    assert (Hr : mma_right_format (fp8_pair_spec fa fb) = fb)
      by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity);
    assert (Hlo : mma_left_operandb (fp8_pair_spec fa fb) = floating_raw_validb fa)
      by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity);
    assert (Hro : mma_right_operandb (fp8_pair_spec fa fb) = floating_raw_validb fb)
      by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  - unfold mma_unscaled_products in H. cbn [MmaEnvelope.mma_unscaled_products_for] in H.
    injection H as <-. split; [constructor|reflexivity].
  - unfold mma_unscaled_products in H. cbn [MmaEnvelope.mma_unscaled_products_for] in H. discriminate.
  - unfold mma_unscaled_products in H. cbn [MmaEnvelope.mma_unscaled_products_for] in H. discriminate.
  - unfold mma_unscaled_products in H. cbn [MmaEnvelope.mma_unscaled_products_for] in H.
    rewrite Hl, Hr, Hlo, Hro in H.
    destruct (floating_raw_validb fa a && floating_raw_validb fb b); [|discriminate].
    destruct (floating_finite_units fa a) as [x|] eqn:X,
      (floating_finite_units fb b) as [y|] eqn:Y; try discriminate.
    match type of H with
    | match ?t with _ => _ end = Some _ =>
        replace t with (mma_unscaled_products (fp8_pair_spec fa fb) lhs rhs) in H
          by (unfold mma_unscaled_products; rewrite Hl, Hr, Hlo, Hro; reflexivity)
    end.
    destruct (mma_unscaled_products (fp8_pair_spec fa fb) lhs rhs) as [tail|] eqn:Tail; try discriminate.
    injection H as <-. destruct (IH rhs tail Hfa Hfb Tail) as [Finite Values].
    split.
    + constructor; [exists x, y; split; assumption|exact Finite].
    + cbn [combine map]. rewrite Values. unfold fp8_term_product_for at 2. cbn [fst snd].
      rewrite X, Y. reflexivity.
Qed.

Lemma fp8_unscaled_products_terms : forall lhs rhs unscaled,
  mma_unscaled_products e4m3_mma_spec lhs rhs = Some unscaled ->
  Forall fp8_term_finite (combine lhs rhs) /\
  map (Z.mul (2^131)) unscaled = map fp8_term_product (combine lhs rhs).
Proof.
  intros lhs rhs unscaled H.
  exact (fp8_unscaled_products_terms_for Float8E4M3FN Float8E4M3FN lhs rhs unscaled eq_refl eq_refl H).
Qed.

Lemma fp8_mma_products_terms_for : forall fa fb lhs rhs products,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  mma_products (fp8_pair_spec fa fb) lhs rhs = Some products ->
  Forall (fp8_term_finite_for fa fb) (combine lhs rhs) /\
  products = map (fp8_term_product_for fa fb) (combine lhs rhs).
Proof.
  intros fa fb lhs rhs products Hfa Hfb H. unfold mma_products in H.
  assert (Hne1 : (mma_product_scale (fp8_pair_spec fa fb) =? 1) = false)
    by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  rewrite Hne1 in H.
  destruct (mma_unscaled_products (fp8_pair_spec fa fb) lhs rhs) as [unscaled|] eqn:Unscaled; [|discriminate].
  cbn [option_map] in H. injection H as <-.
  exact (fp8_unscaled_products_terms_for fa fb _ _ _ Hfa Hfb Unscaled).
Qed.

Lemma fp8_mma_products_terms : forall lhs rhs products,
  mma_products e4m3_mma_spec lhs rhs = Some products ->
  Forall fp8_term_finite (combine lhs rhs) /\ products = map fp8_term_product (combine lhs rhs).
Proof.
  intros lhs rhs products H.
  exact (fp8_mma_products_terms_for Float8E4M3FN Float8E4M3FN lhs rhs products eq_refl eq_refl H).
Qed.

Definition fp8_fine_product_for (fa fb : floating_format) (term : Z * Z) :=
  2^149 * fp8_term_product_for fa fb term.

Definition fp8_fine_product (term : Z * Z) :=
  fp8_fine_product_for Float8E4M3FN Float8E4M3FN term.

Lemma fp8_split_trace_for : forall fa fb terms carry uc tree count,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  Forall (fp8_term_finite_for fa fb) terms ->
  floating_finite_units Binary32 carry = Some uc ->
  rounded_reduction_tree 16777216 (2^148) tree count (2^149 * uc) ->
  (count + length terms <= 4608)%nat ->
  reduction_terms_norm tree + reduction_terms_norm (map (fp8_fine_product_for fa fb) terms) <= 2^423 ->
  exists u, floating_finite_units Binary32 (fold_left (fp8_split_step_for fa fb) terms carry) = Some u /\
    rounded_reduction_tree 16777216 (2^148) (tree ++ map (fp8_fine_product_for fa fb) terms)
      (count + length terms) (2^149 * u).
Proof.
  intros fa fb. induction terms as [|t terms IH]; intros carry uc tree count Hfa Hfb Finite Carry Trace Count Norm.
  - exists uc. rewrite app_nil_r, Nat.add_0_r. split; assumption.
  - inversion Finite as [|? ? [x [y [X Y]]] Rest]; subst.
    cbn [length map fold_left] in *.
    pose proof (fp8_product_exact_for fa fb _ _ _ _ Hfa Hfb X Y) as P.
    assert (Prod : fp8_fine_product_for fa fb t = 2^149 * (fp8_pair_product_scale fa fb * (x * y))).
    { unfold fp8_fine_product_for, fp8_term_product_for. rewrite X, Y. reflexivity. }
    cbn [reduction_terms_norm] in Norm.
    pose proof (reduction_terms_norm_nonnegative tree).
    pose proof (reduction_terms_norm_nonnegative (map (fp8_fine_product_for fa fb) terms)).
    pose proof (Z.abs_nonneg (fp8_fine_product_for fa fb t)).
    assert (Room : Z.abs (2^149 * uc + 2^149 * (fp8_pair_product_scale fa fb * (x * y))) <= 2^425).
    { rewrite <- Prod.
      apply (pair_room _ [fp8_fine_product_for fa fb t] _ 0 _ _ Trace (RoundedTreeLeaf _ _ _));
        cbn [reduction_terms_norm]; lia. }
    destruct (fp32_add_word_units carry (fp8_product_word_for fa fb (fst t) (snd t)) uc _ Carry P Room)
      as [un [Un Local]].
    assert (Step : rounded_reduction_tree 16777216 (2^148) (tree ++ [fp8_fine_product_for fa fb t])
      (S (count + 0)) (2^149 * un)).
    { apply RoundedTreeJoin with (left_value := 2^149 * uc) (right_value := fp8_fine_product_for fa fb t);
        [exact Trace|apply RoundedTreeLeaf|].
      rewrite Prod. exact Local. }
    assert (NormNext : reduction_terms_norm (tree ++ [fp8_fine_product_for fa fb t]) +
      reduction_terms_norm (map (fp8_fine_product_for fa fb) terms) <= 2^423).
    { rewrite reduction_terms_norm_append. cbn [reduction_terms_norm]. lia. }
    destruct (IH (fp8_split_step_for fa fb carry t) un (tree ++ [fp8_fine_product_for fa fb t]) (S (count + 0))
      Hfa Hfb Rest Un Step ltac:(lia) NormNext) as [u [U T]].
    exists u. split; [exact U|].
    rewrite <- app_assoc in T. cbn [app] in T.
    replace (count + S (length terms))%nat with (S (count + 0) + length terms)%nat by lia.
    exact T.
Qed.

Lemma fp8_split_trace : forall terms carry uc tree count,
  Forall fp8_term_finite terms ->
  floating_finite_units Binary32 carry = Some uc ->
  rounded_reduction_tree 16777216 (2^148) tree count (2^149 * uc) ->
  (count + length terms <= 4608)%nat ->
  reduction_terms_norm tree + reduction_terms_norm (map fp8_fine_product terms) <= 2^423 ->
  exists u, floating_finite_units Binary32 (fold_left fp8_split_step terms carry) = Some u /\
    rounded_reduction_tree 16777216 (2^148) (tree ++ map fp8_fine_product terms)
      (count + length terms) (2^149 * u).
Proof.
  intros terms carry uc tree count.
  exact (fp8_split_trace_for Float8E4M3FN Float8E4M3FN terms carry uc tree count eq_refl eq_refl).
Qed.

Lemma fp8_fine_sums_for : forall fa fb terms,
  reduction_terms_sum (map (fp8_fine_product_for fa fb) terms) =
    2^149 * mma_sum (map (fp8_term_product_for fa fb) terms) /\
  reduction_terms_norm (map (fp8_fine_product_for fa fb) terms) =
    2^149 * mma_abs_sum (map (fp8_term_product_for fa fb) terms).
Proof.
  intros fa fb. induction terms as [|t terms [Sum Norm]]; [split; reflexivity|].
  unfold mma_sum, mma_abs_sum in *.
  cbn [map fold_right reduction_terms_sum reduction_terms_norm].
  rewrite Sum, Norm. unfold fp8_fine_product_for.
  rewrite Z.abs_mul, (Z.abs_eq (2^149)) by (apply Z.pow_nonneg; lia).
  split; ring.
Qed.

Lemma fp8_fine_sums : forall terms,
  reduction_terms_sum (map fp8_fine_product terms) = 2^149 * mma_sum (map fp8_term_product terms) /\
  reduction_terms_norm (map fp8_fine_product terms) = 2^149 * mma_abs_sum (map fp8_term_product terms).
Proof. exact (fp8_fine_sums_for Float8E4M3FN Float8E4M3FN). Qed.

(** The FP32 source fold of one block, against the exact block sum. *)
Theorem fp8_block_partial_rounding_for : forall fa fb lhs rhs products,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  mma_products (fp8_pair_spec fa fb) lhs rhs = Some products ->
  (length products <= 4608)%nat ->
  2^149 * mma_abs_sum products <= 2^423 ->
  exists units, floating_finite_units Binary32 (fp8_block_partial_for fa fb lhs rhs) = Some units /\
  Z.abs (2^149 * units - 2^149 * mma_sum products) <=
    tf32_source_budget (length products) (2^149 * mma_abs_sum products).
Proof.
  intros fa fb lhs rhs products Hfa Hfb Products Length Room.
  destruct (fp8_mma_products_terms_for fa fb _ _ _ Hfa Hfb Products) as [Finite ->].
  destruct (fp8_fine_sums_for fa fb (combine lhs rhs)) as [Sum Norm].
  rewrite length_map in Length |- *.
  assert (Seed : rounded_reduction_tree 16777216 (2^148) [0] 0 (2^149 * 0)).
  { replace (2^149 * 0) with 0 by ring. apply RoundedTreeLeaf. }
  destruct (fp8_split_trace_for fa fb (combine lhs rhs) 0 0 [0] 0 Hfa Hfb Finite eq_refl Seed ltac:(lia)
      ltac:(cbn [reduction_terms_norm]; rewrite Norm; lia)) as [units [Units Trace]].
  exists units. split; [exact Units|].
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Trace) as Bound.
  change (Z.abs (2^149 * units - (0 + reduction_terms_sum (map (fp8_fine_product_for fa fb) (combine lhs rhs)))) <=
    accumulation_error_budget (0 + length (combine lhs rhs)) 16777216 (2^148)
      (Z.abs 0 + reduction_terms_norm (map (fp8_fine_product_for fa fb) (combine lhs rhs)))) in Bound.
  rewrite Sum, Norm, Z.add_0_l, Nat.add_0_l in Bound.
  exact Bound.
Qed.

Theorem fp8_block_partial_rounding : forall lhs rhs products,
  mma_products e4m3_mma_spec lhs rhs = Some products ->
  (length products <= 4608)%nat ->
  2^149 * mma_abs_sum products <= 2^423 ->
  exists units, floating_finite_units Binary32 (fp8_block_partial lhs rhs) = Some units /\
  Z.abs (2^149 * units - 2^149 * mma_sum products) <=
    tf32_source_budget (length products) (2^149 * mma_abs_sum products).
Proof.
  intros lhs rhs products.
  exact (fp8_block_partial_rounding_for Float8E4M3FN Float8E4M3FN lhs rhs products eq_refl eq_refl).
Qed.

(** ** One FP32 multiplication in units of [2^-298] *)
Theorem fp32_mul_word_units : forall a b ua ub,
  floating_finite_units Binary32 a = Some ua -> floating_finite_units Binary32 b = Some ub ->
  Z.abs (ua * ub) <= 2^425 ->
  exists un, floating_finite_units Binary32 (fp32_mul_word a b) = Some un /\
  16777216 * Z.abs (2^149 * un - ua * ub) <= Z.abs (ua * ub) + 16777216 * 2^148.
Proof.
  intros a b ua ub Ha Hb Bound.
  destruct (fp32_units_real a ua Ha) as [Fa Ra]; destruct (fp32_units_real b ub Hb) as [Fb Rb].
  set (N := ua * ub) in *.
  assert (Value : (fp32_word_real a * fp32_word_real b = IZR N * bpow radix2 (-298))%R).
  { rewrite Ra, Rb; unfold N; rewrite mult_IZR.
    replace (bpow radix2 (-298)) with (bpow radix2 (-149) * bpow radix2 (-149))%R
      by (rewrite <- bpow_plus; reflexivity).
    ring. }
  assert (Small : (Rabs (fp32_word_real a * fp32_word_real b) <= 170141183460469231731687303715884105728)%R).
  { rewrite Value, Rabs_mult, (Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
    rewrite <- abs_IZR.
    apply IZR_le in Bound; rewrite (IZR_pow2 425) in Bound by lia.
    replace 170141183460469231731687303715884105728%R with (bpow radix2 425 * bpow radix2 (-298))%R
      by (rewrite <- bpow_plus; reflexivity).
    apply Rmult_le_compat_r; [apply bpow_ge_0|exact Bound]. }
  assert (Va : floating_raw_valid Binary32 a) by exact (finite_units_valid _ _ _ Ha).
  assert (Vb : floating_raw_valid Binary32 b) by exact (finite_units_valid _ _ _ Hb).
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply a b Va Vb) as [result Computed].
  destruct (fp32_multiply_round a b result Fa Fb Small Computed) as [Finite Rounded].
  assert (Word : fp32_mul_word a b = result) by (unfold fp32_mul_word; rewrite Computed; reflexivity).
  rewrite Word.
  destruct (finite_units_complete Binary32 result (floating_compute_binary_valid _ _ _ _ _ _ Computed) Finite)
    as [un Un].
  exists un; split; [exact Un|].
  destruct (fp32_units_real result un Un) as [_ Rn].
  pose proof (fp32_round_error (fp32_word_real a * fp32_word_real b)) as Error.
  rewrite <- Rounded, Rn, Value in Error.
  rewrite fp32_u_value in Error.
  replace (bpow radix2 (-150)) with (bpow radix2 148 * bpow radix2 (-298))%R in Error
    by (rewrite <- bpow_plus; reflexivity).
  replace (IZR un * bpow radix2 (-149))%R with (IZR (2^149 * un) * bpow radix2 (-298))%R in Error.
  2:{ rewrite mult_IZR, (IZR_pow2 149) by lia.
      replace (bpow radix2 (-149)) with (bpow radix2 149 * bpow radix2 (-298))%R
        by (rewrite <- bpow_plus; reflexivity); ring. }
  rewrite <- Rmult_minus_distr_r, !Rabs_mult, (Rabs_pos_eq (bpow radix2 (-298))) in Error
    by apply bpow_ge_0.
  assert (Pos : (0 < bpow radix2 (-298))%R) by apply bpow_gt_0.
  assert (Scaled : (Rabs (IZR (2^149 * un) - IZR N) <= / 16777216 * Rabs (IZR N) + bpow radix2 148)%R).
  { apply Rmult_le_reg_r with (bpow radix2 (-298)); [exact Pos|].
    replace ((/ 16777216 * Rabs (IZR N) + bpow radix2 148) * bpow radix2 (-298))%R with
      (/ 16777216 * (Rabs (IZR N) * bpow radix2 (-298)) + bpow radix2 148 * bpow radix2 (-298))%R by ring.
    exact Error. }
  rewrite <- minus_IZR, <- !abs_IZR in Scaled.
  apply le_IZR; rewrite plus_IZR, !mult_IZR, (IZR_pow2 148) by lia.
  replace (IZR 16777216) with 16777216%R by reflexivity.
  lra.
Qed.

(** ** The scaled epilogue *)
Definition fp8_scale_step acc (pair : Z * Z) := fp32_add_word acc (fp32_mul_word (fst pair) (snd pair)).

Definition fp8_epilogue (pairs : list (Z * Z)) := fold_left fp8_scale_step pairs 0.

(** Rounding error of an exact value of magnitude at most [limit]. *)
Definition fp8_round_bound limit := budget_ceil limit 16777216 + 2^148.

(** One block on the bounds [(accumulated, deviation)]: [accumulated]
    bounds both accumulators, [deviation] their difference, [magnitude]
    both block partials, [difference] their difference, [sigma] is the
    scale's magnitude in units of [2^-149]. *)
Definition fp8_scale_bound (state : Z * Z) (magnitude difference sigma : Z) : option (Z * Z) :=
  let '(accumulated, deviation) := state in
  let product := budget_ceil (magnitude * sigma) (2^149) in
  let sum := accumulated + (product + fp8_round_bound product) in
  if (product <=? 2^425) && (sum <=? 2^425) then
    Some (sum + fp8_round_bound sum,
      deviation + budget_ceil (difference * sigma) (2^149) + 2 * fp8_round_bound product +
        2 * fp8_round_bound sum)
  else None.

Lemma fp8_round_within : forall exact rounded limit,
  16777216 * Z.abs (rounded - exact) <= Z.abs exact + 16777216 * 2^148 ->
  Z.abs exact <= limit -> Z.abs (rounded - exact) <= fp8_round_bound limit.
Proof.
  intros exact rounded limit Local Bound. unfold fp8_round_bound.
  pose proof (budget_ceil_upper limit 16777216 ltac:(lia)). lia.
Qed.

Lemma fp8_scaled_within : forall u s m,
  Z.abs (2^149 * u) <= m -> Z.abs (u * s) <= budget_ceil (m * Z.abs s) (2^149).
Proof.
  intros u s m H.
  pose proof (budget_ceil_upper (m * Z.abs s) (2^149) ltac:(lia)) as C.
  pose proof (Z.abs_nonneg s) as Ns. pose proof (Z.abs_nonneg u) as Nu.
  assert (M : Z.abs (2^149 * u) * Z.abs s <= m * Z.abs s) by (apply Z.mul_le_mono_nonneg_r; assumption).
  rewrite Z.abs_mul, (Z.abs_eq (2^149)) in M by lia.
  rewrite Z.abs_mul.
  set (P := Z.abs u * Z.abs s) in *.
  assert (Scaled : 2^149 * P <= 2^149 * budget_ceil (m * Z.abs s) (2^149)) by (unfold P; lia).
  apply Z.mul_le_mono_pos_l in Scaled; [exact Scaled|lia].
Qed.

Lemma fp8_abs_shift : forall a b x y, Z.abs (a - b) <= x -> Z.abs b <= y -> Z.abs a <= y + x.
Proof. intros; lia. Qed.

Lemma fp8_abs_sum : forall a b x y, Z.abs a <= x -> Z.abs b <= y -> Z.abs (a + b) <= x + y.
Proof. intros; lia. Qed.

Lemma fp8_abs_sum_difference : forall a a2 b b2 x y,
  Z.abs (a2 - a) <= x -> Z.abs (b2 - b) <= y -> Z.abs ((a2 + b2) - (a + b)) <= x + y.
Proof. intros; lia. Qed.

Lemma fp8_abs_rounded_difference : forall a a2 b b2 x y z,
  Z.abs (a - b) <= x -> Z.abs (a2 - b2) <= y -> Z.abs (b2 - b) <= z -> Z.abs (a2 - a) <= z + x + y.
Proof. intros; lia. Qed.

Lemma fp8_regroup : forall a dev b c d,
  a <= dev + (b + c + c) + d + d -> a <= dev + b + 2 * c + 2 * d.
Proof. intros; lia. Qed.

Lemma fp8_scale_step_bound : forall acc acc2 p d s ua ua2 up ud us
    accumulated deviation magnitude difference next,
  floating_finite_units Binary32 acc = Some ua -> floating_finite_units Binary32 acc2 = Some ua2 ->
  floating_finite_units Binary32 p = Some up -> floating_finite_units Binary32 d = Some ud ->
  floating_finite_units Binary32 s = Some us ->
  Z.abs (2^149 * ua) <= accumulated -> Z.abs (2^149 * ua2) <= accumulated ->
  Z.abs (2^149 * ua2 - 2^149 * ua) <= deviation ->
  Z.abs (2^149 * up) <= magnitude -> Z.abs (2^149 * ud) <= magnitude ->
  Z.abs (2^149 * ud - 2^149 * up) <= difference ->
  fp8_scale_bound (accumulated, deviation) magnitude difference (Z.abs us) = Some next ->
  exists ub ub2, floating_finite_units Binary32 (fp8_scale_step acc (p, s)) = Some ub /\
    floating_finite_units Binary32 (fp8_scale_step acc2 (d, s)) = Some ub2 /\
    Z.abs (2^149 * ub) <= fst next /\ Z.abs (2^149 * ub2) <= fst next /\
    Z.abs (2^149 * ub2 - 2^149 * ub) <= snd next.
Proof.
  intros acc acc2 p d s ua ua2 up ud us accumulated deviation magnitude difference next
    A A2 Pw Dw Sw HA HA2 HD Hp Hd Hdiff Bound.
  unfold fp8_scale_bound in Bound.
  set (X := budget_ceil (magnitude * Z.abs us) (2^149)) in *.
  set (rX := fp8_round_bound X) in *.
  set (Y := accumulated + (X + rX)) in *.
  destruct ((X <=? 2^425) && (Y <=? 2^425)) eqn:G; [|discriminate].
  apply andb_true_iff in G as [GX GY]; apply Z.leb_le in GX, GY.
  injection Bound as <-. cbv beta iota delta [fst snd].
  pose proof (fp8_scaled_within up us magnitude Hp) as Pp.
  pose proof (fp8_scaled_within ud us magnitude Hd) as Pd.
  fold X in Pp, Pd.
  set (DP := budget_ceil (difference * Z.abs us) (2^149)) in *.
  assert (Dp : Z.abs (ud * us - up * us) <= DP).
  { replace (ud * us - up * us) with ((ud - up) * us) by ring.
    apply fp8_scaled_within. replace (2^149 * (ud - up)) with (2^149 * ud - 2^149 * up) by ring.
    exact Hdiff. }
  destruct (fp32_mul_word_units p s up us Pw Sw (Z.le_trans _ _ _ Pp GX)) as [uq [Uq Lq]].
  destruct (fp32_mul_word_units d s ud us Dw Sw (Z.le_trans _ _ _ Pd GX)) as [uq2 [Uq2 Lq2]].
  pose proof (fp8_round_within _ _ X Lq Pp) as Eq.
  pose proof (fp8_round_within _ _ X Lq2 Pd) as Eq2.
  fold rX in Eq, Eq2.
  pose proof (fp8_abs_shift _ _ _ _ Eq Pp) as Mq.
  pose proof (fp8_abs_shift _ _ _ _ Eq2 Pd) as Mq2.
  pose proof (fp8_abs_rounded_difference _ _ _ _ _ _ _ Eq Eq2 Dp) as Dq.
  pose proof (fp8_abs_sum _ _ _ _ HA Mq) as Ra.
  pose proof (fp8_abs_sum _ _ _ _ HA2 Mq2) as Ra2.
  fold Y in Ra, Ra2.
  destruct (fp32_add_word_units acc (fp32_mul_word p s) ua uq A Uq (Z.le_trans _ _ _ Ra GY)) as [ub [Ub Lb]].
  destruct (fp32_add_word_units acc2 (fp32_mul_word d s) ua2 uq2 A2 Uq2 (Z.le_trans _ _ _ Ra2 GY))
    as [ub2 [Ub2 Lb2]].
  pose proof (fp8_round_within _ _ Y Lb Ra) as Eb.
  pose proof (fp8_round_within _ _ Y Lb2 Ra2) as Eb2.
  exists ub, ub2. split; [exact Ub|]. split; [exact Ub2|].
  split; [exact (fp8_abs_shift _ _ _ _ Eb Ra)|].
  split; [exact (fp8_abs_shift _ _ _ _ Eb2 Ra2)|].
  pose proof (fp8_abs_sum_difference _ _ _ _ _ _ HD Dq) as Inputs.
  pose proof (fp8_abs_rounded_difference _ _ _ _ _ _ _ Eb Eb2 Inputs) as Total.
  exact (fp8_regroup _ _ _ _ _ Total).
Qed.

(** ** Cells *)
Definition fp8_block_input (block : list Z * list Z * Z) :=
  {| mma_left := fst (fst block); mma_right := snd (fst block); mma_accumulator := 0 |}.

(** [error] bounds the tensor-core result, in units of [2^-149]. *)
Definition fp8_block_magnitudes (products : list Z) (error : Z) : Z * Z :=
  let norm := 2^149 * mma_abs_sum products in
  let source := tf32_source_budget (length products) norm in
  let native := 2^149 * error in
  (norm + source + native, source + native).

(** The error bound of the FP8 premise for one block input of format pair [(fa, fb)]. *)
Definition fp8_block_error_for (fa fb : floating_format) (block : list Z * list Z * Z) : option Z :=
  let spec := fp8_pair_spec fa fb in
  let cap := fp8_pair_cap_parameters fa fb in
  option_map (fp8_mma_error spec fp8_mma_k32_parameters cap (fp8_block_input block))
    (decode_mma_dot spec fp8_mma_k32_parameters (fp8_block_input block)).

Definition fp8_block_error (block : list Z * list Z * Z) : option Z :=
  fp8_block_error_for Float8E4M3FN Float8E4M3FN block.

(** The caller-dependent facts of one block: the tensor-core guard of its
    zero-seeded input, finite FP32 scale, source headroom, and the error
    bound of the premise for its operands. *)
Definition fp8_block_check_for (fa fb : floating_format) (block : list Z * list Z * Z) : option (Z * Z * Z) :=
  let spec := fp8_pair_spec fa fb in
  if mma_guardb spec fp8_mma_k32_parameters (fp8_block_input block) then
    match mma_products spec (fst (fst block)) (snd (fst block)),
          floating_finite_units Binary32 (snd block), fp8_block_error_for fa fb block with
    | Some products, Some units, Some error =>
        if 2^149 * mma_abs_sum products <=? 2^423 then
          Some (fst (fp8_block_magnitudes products error), snd (fp8_block_magnitudes products error), Z.abs units)
        else None
    | _, _, _ => None
    end
  else None.

Definition fp8_block_check (block : list Z * list Z * Z) : option (Z * Z * Z) :=
  fp8_block_check_for Float8E4M3FN Float8E4M3FN block.

Fixpoint fp8_blocks_bound_for (fa fb : floating_format) (state : Z * Z) (blocks : list (list Z * list Z * Z))
    : option (Z * Z) :=
  match blocks with
  | [] => Some state
  | block :: rest =>
      match fp8_block_check_for fa fb block with
      | Some (magnitude, difference, sigma) =>
          match fp8_scale_bound state magnitude difference sigma with
          | Some next => fp8_blocks_bound_for fa fb next rest
          | None => None
          end
      | None => None
      end
  end.

Definition fp8_blocks_bound (state : Z * Z) (blocks : list (list Z * list Z * Z)) : option (Z * Z) :=
  fp8_blocks_bound_for Float8E4M3FN Float8E4M3FN state blocks.

(** The checked budget of one output cell, in units of [2^-149]. *)
Definition fp8_block_cell_budget_for (fa fb : floating_format) (blocks : list (list Z * list Z * Z)) : option Z :=
  option_map (fun state => budget_ceil (snd state) (2^149)) (fp8_blocks_bound_for fa fb (0, 0) blocks).

Definition fp8_block_cell_budget (blocks : list (list Z * list Z * Z)) : option Z :=
  fp8_block_cell_budget_for Float8E4M3FN Float8E4M3FN blocks.

Definition fp8_block_source_pairs_for (fa fb : floating_format) (blocks : list (list Z * list Z * Z)) :=
  map (fun block => (fp8_block_partial_for fa fb (fst (fst block)) (snd (fst block)), snd block)) blocks.

Definition fp8_block_source_pairs (blocks : list (list Z * list Z * Z)) :=
  fp8_block_source_pairs_for Float8E4M3FN Float8E4M3FN blocks.

(** The source cell and the native cell for the same blocks. *)
Definition fp8_block_source_for (fa fb : floating_format) (blocks : list (list Z * list Z * Z)) :=
  fp8_epilogue (fp8_block_source_pairs_for fa fb blocks).

Definition fp8_block_source (blocks : list (list Z * list Z * Z)) :=
  fp8_block_source_for Float8E4M3FN Float8E4M3FN blocks.

Definition fp8_block_native (partials : list Z) (blocks : list (list Z * list Z * Z)) :=
  fp8_epilogue (combine partials (map snd blocks)).

Lemma fp8_decode_zero_for : forall fa fb block decoded products,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  decode_mma_dot (fp8_pair_spec fa fb) fp8_mma_k32_parameters (fp8_block_input block) = Some decoded ->
  mma_products (fp8_pair_spec fa fb) (fst (fst block)) (snd (fst block)) = Some products ->
  mma_initial_units decoded = 0 /\ mma_product_units decoded = products.
Proof.
  intros fa fb block decoded products Hfa Hfb D P. rewrite decode_mma_dot_scaled in D.
  unfold fp8_block_input in D. cbn [mma_left mma_right mma_accumulator] in D.
  destruct (_ && _ && _); [|discriminate].
  assert (Hacc : mma_acc_format (fp8_pair_spec fa fb) = Binary32)
    by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  assert (Hss : mma_seed_scale (fp8_pair_spec fa fb) = 1)
    by (destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  rewrite Hacc, Hss in D.
  replace (floating_finite_units Binary32 0) with (Some 0) in D by reflexivity.
  rewrite P in D. injection D as <-. split; reflexivity.
Qed.

Lemma fp8_decode_zero : forall block decoded products,
  decode_mma_dot e4m3_mma_spec fp8_mma_k32_parameters (fp8_block_input block) = Some decoded ->
  mma_products e4m3_mma_spec (fst (fst block)) (snd (fst block)) = Some products ->
  mma_initial_units decoded = 0 /\ mma_product_units decoded = products.
Proof.
  intros block decoded products.
  exact (fp8_decode_zero_for Float8E4M3FN Float8E4M3FN block decoded products eq_refl eq_refl).
Qed.

(** One block's partials: the source fold and a conforming native result. *)
Lemma fp8_block_partials_bound_for : forall fa fb native block d magnitude difference sigma,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  fp8_mma_numerical_conformance (fp8_pair_spec fa fb) fp8_mma_k32_parameters (fp8_pair_cap_parameters fa fb) native ->
  native (fp8_block_input block) d ->
  fp8_block_check_for fa fb block = Some (magnitude, difference, sigma) ->
  exists up ud us,
    floating_finite_units Binary32 (fp8_block_partial_for fa fb (fst (fst block)) (snd (fst block))) = Some up /\
    floating_finite_units Binary32 d = Some ud /\
    floating_finite_units Binary32 (snd block) = Some us /\ sigma = Z.abs us /\
    Z.abs (2^149 * up) <= magnitude /\ Z.abs (2^149 * ud) <= magnitude /\
    Z.abs (2^149 * ud - 2^149 * up) <= difference.
Proof.
  intros fa fb native block d magnitude difference sigma Hfa Hfb Conforms Native Check.
  unfold fp8_block_check_for in Check.
  set (spec := fp8_pair_spec fa fb) in *.
  set (cap := fp8_pair_cap_parameters fa fb) in *.
  destruct (mma_guardb spec fp8_mma_k32_parameters (fp8_block_input block)) eqn:Guard;
    [|discriminate].
  destruct (mma_products spec (fst (fst block)) (snd (fst block))) as [products|] eqn:Products;
    [|discriminate].
  destruct (floating_finite_units Binary32 (snd block)) as [us|] eqn:Scale; [|discriminate].
  destruct (fp8_block_error_for fa fb block) as [err|] eqn:Bound; [|discriminate].
  destruct (2^149 * mma_abs_sum products <=? 2^423) eqn:Room; [|discriminate].
  apply Z.leb_le in Room.
  remember (fp8_block_magnitudes products err) as M eqn:HM in Check.
  remember (Z.abs us) as U eqn:HU in Check.
  injection Check as Hm Hd Hs. subst M U.
  destruct (Conforms _ _ Guard Native) as [decoded [ud [Decoded [_ [Ud Error]]]]].
  unfold fp8_block_error_for in Bound. fold spec cap in Bound. rewrite Decoded in Bound.
  apply (fun a b (E : Some a = Some b) => f_equal (fun o => match o with Some x => x | None => a end) E)
    in Bound.
  rewrite Bound in Error.
  pose proof (fp8_mma_error_nonnegative spec fp8_mma_k32_parameters cap
    (fp8_block_input block) decoded) as ErrNonneg. rewrite Bound in ErrNonneg.
  destruct (fp8_decode_zero_for fa fb _ _ _ Hfa Hfb Decoded Products) as [Initial Units].
  pose proof (decoded_mma_inputs_supported _ _ _ _ Decoded) as [Len _].
  destruct (mma_products_length _ _ _ _ Products) as [ProductsLen _].
  unfold fp8_block_input in Len. cbn [mma_left] in Len.
  change (mma_inner_dimension fp8_mma_k32_parameters) with 32%nat in Len.
  destruct (fp8_block_partial_rounding_for fa fb _ _ _ Hfa Hfb Products ltac:(lia) Room) as [up [Up Source]].
  assert (Hacc : mma_acc_format spec = Binary32)
    by (unfold spec; destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  assert (Hss : mma_seed_scale spec = 1)
    by (unfold spec; destruct fa; try discriminate Hfa; destruct fb; try discriminate Hfb; reflexivity).
  rewrite Hacc in Ud.
  exists up, ud, us. split; [exact Up|]. split; [exact Ud|]. split; [first [exact Scale|reflexivity]|].
  split; [symmetry; exact Hs|].
  unfold mma_ideal, mma_norm in Error. rewrite Initial, Units, !Z.add_0_l in Error.
  rewrite mma_scale_mul, Hss, Z.mul_1_l in Error.
  subst magnitude difference. unfold fp8_block_magnitudes. cbn [fst snd].
  set (norm := mma_abs_sum products) in *.
  set (es := tf32_source_budget (length products) (2^149 * norm)) in *.
  pose proof (mma_sum_within products) as Within. fold norm in Within.
  assert (Native2 : Z.abs (2^149 * ud - 2^149 * mma_sum products) <= 2^149 * err).
  { replace (2^149 * ud - 2^149 * mma_sum products) with (2^149 * (ud - mma_sum products)) by ring.
    rewrite Z.abs_mul, (Z.abs_eq (2^149)) by lia. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Sum2 : Z.abs (2^149 * mma_sum products) <= 2^149 * norm).
  { rewrite Z.abs_mul, (Z.abs_eq (2^149)) by lia. apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Es : 0 <= es).
  { unfold es, tf32_source_budget. apply accumulation_error_nonnegative; [lia|apply noise_nonneg|].
    pose proof (mma_abs_sum_nonnegative products). lia. }
  assert (Err : 0 <= 2^149 * err) by lia.
  set (fs := 2^149 * mma_sum products) in *. set (fe := 2^149 * err) in *.
  set (fn := 2^149 * norm) in *. set (fu := 2^149 * up) in *. set (fd := 2^149 * ud) in *.
  pose proof (fp8_abs_shift _ _ _ _ Source Sum2) as Mu.
  pose proof (fp8_abs_shift _ _ _ _ Native2 Sum2) as Md.
  assert (Dd : Z.abs (fd - fu) <= es + fe).
  { pose proof (fp8_abs_rounded_difference fu fd fs fs es fe 0 Source Native2
      ltac:(rewrite Z.sub_diag; reflexivity)) as T.
    rewrite Z.add_0_l in T. exact T. }
  split; [apply (Z.le_trans _ (fn + es)); [exact Mu|clear - Err; lia]|].
  split; [apply (Z.le_trans _ (fn + fe)); [exact Md|clear - Es; lia]|].
  exact Dd.
Qed.

Lemma fp8_block_partials_bound : forall native block d magnitude difference sigma,
  fp8_mma_numerical_conformance e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters native ->
  native (fp8_block_input block) d ->
  fp8_block_check block = Some (magnitude, difference, sigma) ->
  exists up ud us,
    floating_finite_units Binary32 (fp8_block_partial (fst (fst block)) (snd (fst block))) = Some up /\
    floating_finite_units Binary32 d = Some ud /\
    floating_finite_units Binary32 (snd block) = Some us /\ sigma = Z.abs us /\
    Z.abs (2^149 * up) <= magnitude /\ Z.abs (2^149 * ud) <= magnitude /\
    Z.abs (2^149 * ud - 2^149 * up) <= difference.
Proof.
  intros native block d magnitude difference sigma.
  exact (fp8_block_partials_bound_for Float8E4M3FN Float8E4M3FN native block d magnitude difference sigma eq_refl eq_refl).
Qed.

Lemma fp8_blocks_perturb_for : forall fa fb native blocks partials acc acc2 ua ua2 state final,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  fp8_mma_numerical_conformance (fp8_pair_spec fa fb) fp8_mma_k32_parameters (fp8_pair_cap_parameters fa fb) native ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_finite_units Binary32 acc = Some ua -> floating_finite_units Binary32 acc2 = Some ua2 ->
  Z.abs (2^149 * ua) <= fst state -> Z.abs (2^149 * ua2) <= fst state ->
  Z.abs (2^149 * ua2 - 2^149 * ua) <= snd state ->
  fp8_blocks_bound_for fa fb state blocks = Some final ->
  exists ub ub2,
    floating_finite_units Binary32 (fold_left fp8_scale_step (fp8_block_source_pairs_for fa fb blocks) acc) = Some ub /\
    floating_finite_units Binary32 (fold_left fp8_scale_step (combine partials (map snd blocks)) acc2) = Some ub2 /\
    Z.abs (2^149 * ub2 - 2^149 * ub) <= snd final.
Proof.
  intros fa fb native blocks partials acc acc2 ua ua2 state final Hfa Hfb Conforms Natives.
  revert acc acc2 ua ua2 state.
  induction Natives as [|block d blocks partials Native Natives IH];
    intros acc acc2 ua ua2 state A A2 HA HA2 HD Bound.
  - cbn in Bound. injection Bound as <-. exists ua, ua2. cbn. repeat split; assumption.
  - cbn [fp8_blocks_bound_for] in Bound.
    destruct (fp8_block_check_for fa fb block) as [[[magnitude difference] sigma]|] eqn:Check; [|discriminate].
    destruct (fp8_scale_bound state magnitude difference sigma) as [next|] eqn:Next; [|discriminate].
    destruct (fp8_block_partials_bound_for fa fb _ _ _ _ _ _ Hfa Hfb Conforms Native Check)
      as [up [ud [us [Up [Ud [Us [Sigma [Mp [Md Diff]]]]]]]]].
    subst sigma. destruct state as [accumulated deviation]. cbn [fst snd] in HA, HA2, HD.
    destruct (fp8_scale_step_bound acc acc2 _ d (snd block) ua ua2 up ud us accumulated deviation
      magnitude difference next A A2 Up Ud Us HA HA2 HD Mp Md Diff Next)
      as [ub [ub2 [Ub [Ub2 [Mb [Mb2 Db]]]]]].
    exact (IH _ _ ub ub2 next Ub Ub2 Mb Mb2 Db Bound).
Qed.

Lemma fp8_blocks_perturb : forall native blocks partials acc acc2 ua ua2 state final,
  fp8_mma_numerical_conformance e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters native ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_finite_units Binary32 acc = Some ua -> floating_finite_units Binary32 acc2 = Some ua2 ->
  Z.abs (2^149 * ua) <= fst state -> Z.abs (2^149 * ua2) <= fst state ->
  Z.abs (2^149 * ua2 - 2^149 * ua) <= snd state ->
  fp8_blocks_bound state blocks = Some final ->
  exists ub ub2,
    floating_finite_units Binary32 (fold_left fp8_scale_step (fp8_block_source_pairs blocks) acc) = Some ub /\
    floating_finite_units Binary32 (fold_left fp8_scale_step (combine partials (map snd blocks)) acc2) = Some ub2 /\
    Z.abs (2^149 * ub2 - 2^149 * ub) <= snd final.
Proof.
  intros native blocks partials acc acc2 ua ua2 state final.
  exact (fp8_blocks_perturb_for Float8E4M3FN Float8E4M3FN native blocks partials acc acc2 ua ua2 state final eq_refl eq_refl).
Qed.

(** Under the device premise for format pair [(fa, fb)], each output cell of
    the native kernel is within the checked budget of the source cell. *)
Theorem fp8_block_cell_refines_for : forall fa fb native blocks partials budget,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  fp8_mma_numerical_conformance (fp8_pair_spec fa fb) fp8_mma_k32_parameters (fp8_pair_cap_parameters fa fb) native ->
  fp8_block_cell_budget_for fa fb blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source_for fa fb blocks) (fp8_block_native partials blocks).
Proof.
  intros fa fb native blocks partials budget Hfa Hfb Conforms Budget Natives.
  unfold fp8_block_cell_budget_for in Budget.
  destruct (fp8_blocks_bound_for fa fb (0, 0) blocks) as [final|] eqn:Final; [|discriminate].
  cbn [option_map] in Budget. injection Budget as <-.
  destruct (fp8_blocks_perturb_for fa fb native blocks partials 0 0 0 0 (0, 0) final Hfa Hfb Conforms Natives
    eq_refl eq_refl ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Final) as [ub [ub2 [Ub [Ub2 Diff]]]].
  pose proof (budget_ceil_upper (snd final) (2^149) ltac:(lia)) as Upper.
  pose proof (Z.abs_nonneg (2^149 * ub2 - 2^149 * ub)).
  split; [apply budget_ceil_nonnegative; lia|].
  split; [eapply finite_units_valid; exact Ub|].
  split; [eapply finite_units_valid; exact Ub2|].
  right. exists ub, ub2. split; [exact Ub|]. split; [exact Ub2|].
  replace (2^149 * ub2 - 2^149 * ub) with (2^149 * (ub2 - ub)) in Diff by ring.
  rewrite Z.abs_mul, (Z.abs_eq (2^149)) in Diff by lia.
  replace (Z.abs (ub - ub2)) with (Z.abs (ub2 - ub)) by (rewrite <- Z.abs_opp; f_equal; ring).
  set (c := budget_ceil (snd final) (2^149)) in *.
  assert (Scaled : 2^149 * Z.abs (ub2 - ub) <= 2^149 * c) by lia.
  apply Z.mul_le_mono_pos_l in Scaled; [exact Scaled|lia].
Qed.

Theorem fp8_block_cell_refines : forall native blocks partials budget,
  fp8_mma_numerical_conformance e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters native ->
  fp8_block_cell_budget blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source blocks) (fp8_block_native partials blocks).
Proof.
  intros native blocks partials budget.
  exact (fp8_block_cell_refines_for Float8E4M3FN Float8E4M3FN native blocks partials budget eq_refl eq_refl).
Qed.

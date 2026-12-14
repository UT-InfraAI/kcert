(** The guarded BF16 source dot and its FP32 accumulator. *)
From Stdlib Require Import ZArith.ZArith Lists.List Sorting.Permutation Bool.Bool Reals.Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingResult FloatingNumericalBudget
  AccumulationBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingOutput FloatingArithmetic
  FloatingConversionBridge BFloatProductFma.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import Tf32SourceChain ReassociatedFmaChains.
Import ListNotations.
Open Scope Z_scope.

Definition bf16_widen_word raw :=
  match floating_compute_format BFloat16 Binary32 NearestEven raw with
  | Some word => word
  | None => 0
  end.

Lemma bf16_widen_word_units : forall raw units,
  floating_finite_units BFloat16 raw = Some units ->
  floating_finite_units Binary32 (bf16_widen_word raw) = Some (2^16 * units).
Proof.
  intros raw units H.
  destruct (finite_units_reference _ _ _ H) as [Finite Value].
  pose proof (finite_units_valid _ _ _ H) as Valid.
  destruct (floating_compute_format BFloat16 Binary32 NearestEven raw) as [word|] eqn:Widen.
  2:{ unfold floating_compute_format in Widen.
      rewrite (proj2 (floating_raw_validb_spec _ _) Valid) in Widen; discriminate. }
  unfold bf16_widen_word; rewrite Widen.
  destruct (compute_format_finite BFloat16 Binary32 NearestEven raw word Valid Finite
    (bfloat_widen_headroom _ _) Widen) as [WordValid [WordFinite WordValue]].
  destruct (finite_units_complete _ _ WordValid WordFinite) as [result Result].
  rewrite Result; f_equal. destruct (finite_units_reference _ _ _ Result) as [_ UnitValue].
  rewrite bfloat_real_fp32_round, Value, UnitValue in WordValue.
  apply eq_IZR.
  apply (Rmult_eq_reg_r (bpow radix2 (-149))); [|apply Rgt_not_eq, bpow_gt_0].
  change (IZR result * bpow radix2 (-149) = IZR (2^16 * units) * bpow radix2 (-149))%R.
  rewrite mult_IZR, (IZR_pow2 16) by lia.
  replace (bpow radix2 16 * IZR units * bpow radix2 (-149))%R with
    (IZR units * bpow radix2 (-133))%R by
      (replace (-133) with (16 + -149) by lia; rewrite bpow_plus; ring).
  exact WordValue.
Qed.

Local Lemma bf16_mma_products_scale : forall products,
  reduction_terms_sum (map (Z.mul (2^32)) products) = 2^32 * mma_sum products /\
  reduction_terms_norm (map (Z.mul (2^32)) products) = 2^32 * mma_abs_sum products.
Proof.
  induction products as [|product rest [Sum Norm]]; [split; reflexivity|].
  change (2^32 * product + reduction_terms_sum (map (Z.mul (2^32)) rest) =
    2^32 * (product + mma_sum rest) /\
    Z.abs (2^32 * product) + reduction_terms_norm (map (Z.mul (2^32)) rest) =
    2^32 * (Z.abs product + mma_abs_sum rest)).
  rewrite Sum, Norm, Z.abs_mul, (Z.abs_eq (2^32)) by lia. split; ring.
Qed.

Definition bf16_widen_pair (term : Z * Z) :=
  (bf16_widen_word (fst term), bf16_widen_word (snd term)).

Definition bf16_split_step carry (term : Z * Z) :=
  let (a, b) := bf16_widen_pair term in
  match floating_compute_binary Binary32 NearestEven ComputeMultiply a b with
  | Some product => fp32_add_word product carry
  | None => 0
  end.

Definition bf16_exact_term (term : Z * Z) :=
  floating_raw_valid BFloat16 (fst term) /\ floating_raw_valid BFloat16 (snd term) /\
  bfloat_widening_fma_guardb (fst term) (snd term) = true.

Lemma bf16_split_step_exact : forall term carry,
  bf16_exact_term term -> floating_raw_valid Binary32 carry ->
  bf16_split_step carry term = fp32_fma_word (fst (bf16_widen_pair term))
    (snd (bf16_widen_pair term)) carry.
Proof.
  intros [left right] carry [L [R Guard]] C.
  cbn [fst snd] in L,R,Guard.
  pose proof (compute_format_reference BFloat16 Binary32 NearestEven left L) as WidenL.
  pose proof (compute_format_reference BFloat16 Binary32 NearestEven right R) as WidenR.
  cbn [bf16_split_step bf16_widen_pair fst snd].
  unfold bf16_widen_word.
  rewrite WidenL, WidenR.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply
    (reference_to_bits Binary32 (reference_format BFloat16 Binary32 NearestEven (reference_from_bits BFloat16 left)))
    (reference_to_bits Binary32 (reference_format BFloat16 Binary32 NearestEven (reference_from_bits BFloat16 right))))
    as [product Product]; try (apply reference_bits_valid); try reflexivity.
  rewrite Product.
  unfold fp32_add_word, fp32_fma_word.
  now rewrite (compute_bfloat_product_fma _ _ _ _ _ _ Guard L R C WidenL WidenR Product).
Qed.

Lemma bf16_split_chain_exact : forall terms carry,
  Forall bf16_exact_term terms -> floating_raw_valid Binary32 carry ->
  fold_left bf16_split_step terms carry = fma_chain carry (map bf16_widen_pair terms).
Proof.
  intros terms carry Exact; revert carry.
  induction Exact as [|term terms Head Tail IH]; intros carry Valid; [reflexivity|].
  cbn [map fold_left fma_chain].
  rewrite bf16_split_step_exact by assumption.
  apply IH, fp32_fma_word_valid.
Qed.

Lemma bf16_mma_products_widen : forall lhs rhs products,
  mma_products bf16_mma_spec lhs rhs = Some products ->
  Forall (fun term => term_finiteb term = true) (map bf16_widen_pair (combine lhs rhs)) /\
  map term_product (map bf16_widen_pair (combine lhs rhs)) = map (Z.mul (2^32)) products.
Proof.
  induction lhs as [|a lhs IH]; intros [|b rhs] products H;
    cbn [mma_products mma_unscaled_products MmaEnvelope.mma_unscaled_products_for bf16_mma_spec
      mma_product_scale mma_left_format mma_right_format mma_left_operandb mma_right_operandb] in H;
    try discriminate.
  - injection H as <-; split; [constructor|reflexivity].
  - change ((if floating_raw_validb BFloat16 a && floating_raw_validb BFloat16 b then
      match floating_finite_units BFloat16 a, floating_finite_units BFloat16 b,
        mma_products bf16_mma_spec lhs rhs with
      | Some au, Some bu, Some tail => Some (au * bu :: tail)
      | _, _, _ => None
      end else None) = Some products) in H.
    destruct (floating_raw_validb BFloat16 a && floating_raw_validb BFloat16 b); [|discriminate].
    destruct (floating_finite_units BFloat16 a) as [au|] eqn:Au,
      (floating_finite_units BFloat16 b) as [bu|] eqn:Bu,
      (mma_products bf16_mma_spec lhs rhs) as [tail|] eqn:Tail; try discriminate.
    injection H as <-.
    destruct (IH rhs tail Tail) as [Finite Values].
    pose proof (bf16_widen_word_units _ _ Au) as A.
    pose proof (bf16_widen_word_units _ _ Bu) as B.
    split.
    + constructor; [unfold term_finiteb, bf16_widen_pair; cbn [fst snd]; now rewrite A,B|exact Finite].
    + cbn [combine map]; rewrite Values.
      unfold term_product at 1; cbn [bf16_widen_pair fst snd]; rewrite A,B.
      f_equal; ring.
Qed.

Definition bf16_serial_dot lhs rhs := fold_left bf16_split_step (combine lhs rhs) 0.

Definition bf16_dot_headroom products := 2^32 * mma_abs_sum products <= 2^423.

(** The source budget is in units of [2^-298], as in [chain_finite_trace].
    Multiplying the native envelope by [2^32] puts it on the same grid. *)
Definition bf16_dot_endpoint_budget products :=
  budget_ceil (tf32_source_budget (length products) (2^32 * mma_abs_sum products) +
    2^32 * mma_error bf16_mma_k16_parameters (mma_abs_sum products)) (2^149).

Theorem bf16_serial_dot_rounding : forall lhs rhs products,
  mma_products bf16_mma_spec lhs rhs = Some products ->
  Forall bf16_exact_term (combine lhs rhs) ->
  (length products <= 4608)%nat ->
  bf16_dot_headroom products ->
  exists units, floating_finite_units Binary32 (bf16_serial_dot lhs rhs) = Some units /\
  Z.abs (2^149 * units - 2^32 * mma_sum products) <=
    tf32_source_budget (length products) (2^32 * mma_abs_sum products).
Proof.
  intros lhs rhs products Products Exact Length Room.
  destruct (bf16_mma_products_widen _ _ _ Products) as [Finite Match].
  destruct (mma_products_length _ _ _ _ Products) as [Lhs Rhs].
  set (terms := map bf16_widen_pair (combine lhs rhs)) in *.
  assert (LengthTerms : length terms = length products).
  { unfold terms; rewrite length_map, length_combine, Rhs, Nat.min_id; symmetry; exact Lhs. }
  destruct (bf16_mma_products_scale products) as [Sum Norm].
  destruct (chain_finite_trace terms Finite ltac:(lia) ltac:(rewrite Match, Norm; exact Room))
    as [units [Units Trace]].
  exists units; split.
  - unfold bf16_serial_dot; rewrite bf16_split_chain_exact by (assumption || apply raw_zero_valid).
    exact Units.
  - pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Trace) as Bound.
    change (Z.abs (2^149 * units - (0 + reduction_terms_sum (map term_product terms))) <=
      tf32_source_budget (length terms) (0 + reduction_terms_norm (map term_product terms))) in Bound.
    now rewrite !Z.add_0_l, LengthTerms, Match, Sum, Norm in Bound.
Qed.

(** A single K16 instruction satisfies the software source's output budget
    under either of the BF16 device conformance premises. *)
Theorem bf16_mma_dot_refines_source : forall native lhs rhs products actual,
  mma_numerical_conformance bf16_mma_spec bf16_mma_k16_parameters native ->
  let input := {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} in
  decode_mma_dot bf16_mma_spec bf16_mma_k16_parameters input =
    Some {| mma_initial_units := 0; mma_product_units := products |} ->
  Forall bf16_exact_term (combine lhs rhs) ->
  bf16_dot_headroom products ->
  mma_guardb bf16_mma_spec bf16_mma_k16_parameters input = true ->
  native input actual ->
  floating_budget_equiv Binary32 (bf16_dot_endpoint_budget products) (bf16_serial_dot lhs rhs) actual.
Proof.
  intros native lhs rhs products actual Conforms input Decode Exact Room Guard Native.
  pose proof (decoded_mma_inputs_supported _ _ _ _ Decode) as [LeftLen _].
  pose proof Decode as Products.
  rewrite decode_mma_dot_scaled in Products.
  cbn [input mma_left mma_right mma_accumulator mma_acc_format bf16_mma_spec] in Products.
  destruct (_ && _ && _); [|discriminate].
  change (floating_finite_units Binary32 0) with (Some 0) in Products.
  destruct (mma_products bf16_mma_spec lhs rhs) as [ps|] eqn:Ps; [|discriminate].
  injection Products as <-.
  destruct (mma_products_length _ _ _ _ Ps) as [Len _].
  cbn [input mma_left bf16_mma_k16_parameters mma_inner_dimension] in LeftLen.
  destruct (bf16_serial_dot_rounding _ _ _ Ps Exact ltac:(lia) Room) as [ref [Ref SourceError]].
  destruct (Conforms _ _ Guard Native) as [decoded [out [Decoded [Valid [Out NativeError]]]]].
  rewrite Decode in Decoded; injection Decoded as <-.
  change (floating_finite_units Binary32 actual = Some out) in Out.
  change (Z.abs (2^117 * out - (0 + mma_sum ps)) <=
    mma_error bf16_mma_k16_parameters (0 + mma_abs_sum ps)) in NativeError.
  rewrite !Z.add_0_l in NativeError.
  unfold bf16_dot_endpoint_budget.
  assert (Norm : 0 <= mma_abs_sum ps) by apply (mma_abs_sum_nonnegative ps).
  assert (ReferenceBudget : 0 <= tf32_source_budget (length ps) (2^32 * mma_abs_sum ps)).
  { unfold tf32_source_budget; apply accumulation_error_nonnegative; lia. }
  assert (NativeBudget : 0 <= mma_error bf16_mma_k16_parameters (mma_abs_sum ps))
    by (apply mma_error_nonnegative; exact Norm).
  split; [apply budget_ceil_nonnegative; lia|].
  split; [eapply finite_units_valid; exact Ref|].
  split; [exact Valid|].
  right; exists ref, out; repeat split; try assumption.
  eapply (finite_outputs_budget (2^149) _ _ (2^32 * mma_sum ps));
    [lia|exact SourceError|].
  replace (2^149 * out - 2^32 * mma_sum ps) with (2^32 * (2^117 * out - mma_sum ps)) by ring.
  rewrite Z.abs_mul, (Z.abs_eq (2^32)) by lia. lia.
Qed.

(** Both a left-associated join and a balanced join are instances of this
    theorem. The leaves enumerate the lanes once, and each term belongs to
    one lane. Neither association changes the exact products being summed. *)
Theorem bf16_parallel_dot_refines_source : forall lhs rhs products assign lanes tree,
  mma_products bf16_mma_spec lhs rhs = Some products ->
  Forall bf16_exact_term (combine lhs rhs) ->
  (length products <= 2304)%nat ->
  bf16_dot_headroom products ->
  Permutation (join_leaves tree) (seq 0 lanes) ->
  (forall i, (i < length products)%nat -> (assign i < lanes)%nat) ->
  floating_budget_equiv Binary32
    (reassociated_fma_limit (length products) (2^32 * mma_abs_sum products))
    (bf16_serial_dot lhs rhs)
    (reassociated_candidate assign tree (map bf16_widen_pair (combine lhs rhs))).
Proof.
  intros lhs rhs products assign lanes tree Products Exact Limit Room Leaves Assign.
  set (terms := map bf16_widen_pair (combine lhs rhs)).
  set (partition := fun lane => lane_terms assign lane terms).
  destruct (bf16_mma_products_widen _ _ _ Products) as [Finite Match].
  change (Forall (fun term => term_finiteb term = true) terms) in Finite.
  change (map term_product terms = map (Z.mul (2^32)) products) in Match.
  destruct (bf16_mma_products_scale products) as [Sum Norm].
  assert (Len : length terms = length products) by
    (apply (f_equal (@length Z)) in Match; now rewrite !length_map in Match).
  pose proof (lane_terms_permutation assign lanes terms tree Leaves ltac:(intros; apply Assign; lia)) as Perm.
  pose proof (Permutation_length Perm) as TreeLen.
  destruct (reduction_terms_permutation _ _ (Permutation_map term_product Perm)) as [TreeSum TreeNorm].
  fold partition in TreeLen, TreeSum, TreeNorm.
  assert (TreeFinite : Forall (fun term => term_finiteb term = true) (tree_terms partition tree))
    by (eapply forall_perm; eassumption).
  destruct (tree_finite_trace partition tree TreeFinite ltac:(lia)
      ltac:(rewrite TreeNorm, Match, Norm; exact Room)) as [actual [Actual Trace]].
  destruct (bf16_serial_dot_rounding _ _ _ Products Exact ltac:(lia) Room) as [reference [Reference ReferenceError]].
  change (floating_finite_units Binary32 (reassociated_candidate assign tree terms) = Some actual) in Actual.
  assert (Budget : 0 <= reassociated_fma_limit (length products) (2^32 * mma_abs_sum products)).
  { unfold reassociated_fma_limit. destruct (length products) as [|n]; [lia|].
    pose proof (mma_abs_sum_nonnegative products).
    apply budget_ceil_nonnegative; [|lia].
    pose proof (accumulation_error_nonnegative (S n) 16777216 (2^148)
      (2^32 * mma_abs_sum products) ltac:(lia) noise_nonneg ltac:(lia)).
    pose proof (accumulation_error_nonnegative (2*S n-1) 16777216 (2^148)
      (2^32 * mma_abs_sum products) ltac:(lia) noise_nonneg ltac:(lia)); lia. }
  split; [exact Budget|].
  split; [eapply finite_units_valid; exact Reference|].
  split; [eapply finite_units_valid; exact Actual|].
  right; exists reference, actual; split; [exact Reference|]; split; [exact Actual|].
  destruct Trace as [[Empty ->]|[Nonempty [terms' [steps [Rounded [Sums [Norms Steps]]]]]]].
  - rewrite Empty in TreeLen; cbn in TreeLen.
    destruct products; [|cbn in Len; lia].
    cbn [length mma_sum tf32_source_budget accumulation_error_budget reassociated_fma_limit] in *.
    change (Z.abs (2^149 * reference - 0) <= 0) in ReferenceError.
    pose proof (Z.abs_nonneg (2^149 * reference - 0)).
    assert (Zero : 2^149 * reference - 0 = 0) by (apply Z.abs_0_iff; lia).
    assert (reference = 0) by lia. subst reference; reflexivity.
  - assert (Positive : (0 < length products)%nat).
    { destruct (tree_terms partition tree); [contradiction|cbn in TreeLen; lia]. }
    pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Rounded) as Error.
    rewrite Sums, Norms, TreeSum, TreeNorm, Match, Sum, Norm in Error.
    pose proof (mma_abs_sum_nonnegative products).
    assert (StepBound : (steps <= 2*length products-1)%nat) by lia.
    pose proof (tree_budget_count_monotone steps (2*length products-1) 16777216 (2^148)
      (2^32 * mma_abs_sum products) StepBound ltac:(lia) noise_nonneg ltac:(lia)).
    unfold reassociated_fma_limit; destruct (length products); [lia|].
    eapply (finite_outputs_budget (2^149) _ _ (2^32 * mma_sum products)); [lia|exact ReferenceError|lia].
Qed.

Definition bf16_exact_termb (term : Z * Z) :=
  floating_raw_validb BFloat16 (fst term) && floating_raw_validb BFloat16 (snd term) &&
  bfloat_widening_fma_guardb (fst term) (snd term).

Lemma bf16_exact_termb_sound : forall term,
  bf16_exact_termb term = true -> bf16_exact_term term.
Proof.
  intros term H. unfold bf16_exact_termb in H.
  rewrite !andb_true_iff in H.
  destruct H as [[Left Right] Range].
  unfold bf16_exact_term.
  now rewrite !floating_raw_validb_spec in Left, Right.
Qed.

Definition bf16_dot_fast_products lhs rhs :=
  match mma_products bf16_mma_spec lhs rhs with
  | Some products =>
      if (length products <=? 2304)%nat && (2^32 * mma_abs_sum products <=? 2^423) &&
         forallb bf16_exact_termb (combine lhs rhs) then Some products else None
  | None => None
  end.

Lemma bf16_dot_fast_products_sound : forall lhs rhs products,
  bf16_dot_fast_products lhs rhs = Some products ->
  mma_products bf16_mma_spec lhs rhs = Some products /\
  Forall bf16_exact_term (combine lhs rhs) /\ (length products <= 2304)%nat /\
  bf16_dot_headroom products.
Proof.
  intros lhs rhs products Accepted; unfold bf16_dot_fast_products in Accepted.
  destruct (mma_products bf16_mma_spec lhs rhs) as [found|] eqn:Products; [|discriminate].
  destruct (_ && _ && _) eqn:Guard; [|discriminate].
  injection Accepted as <-.
  apply andb_true_iff in Guard as [Bounds Exponents].
  apply andb_true_iff in Bounds as [Count Headroom].
  apply Nat.leb_le in Count; apply Z.leb_le in Headroom.
  split; [reflexivity|].
  split; [|split; assumption].
  apply Forall_forall; intros term InTerms.
  apply bf16_exact_termb_sound.
  now apply (proj1 (forallb_forall _ _) Exponents).
Qed.

Lemma bf16_serial_dot_valid : forall lhs rhs,
  floating_raw_valid Binary32 (bf16_serial_dot lhs rhs).
Proof.
  intros lhs rhs; unfold bf16_serial_dot.
  assert (Valid : forall terms carry,
    floating_raw_valid Binary32 carry -> floating_raw_valid Binary32 (fold_left bf16_split_step terms carry)).
  { induction terms as [|term rest IH]; intros carry Carry; [exact Carry|].
    cbn [fold_left]. apply IH.
    unfold bf16_split_step. destruct (bf16_widen_pair term) as [a b].
    destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply a b);
      [apply fp32_add_word_valid|apply raw_zero_valid]. }
  apply Valid, raw_zero_valid.
Qed.

Definition bf16_checked_parallel_dot lhs rhs assign tree :=
  match bf16_dot_fast_products lhs rhs with
  | Some _ => reassociated_candidate assign tree (map bf16_widen_pair (combine lhs rhs))
  | None => bf16_serial_dot lhs rhs
  end.

Definition bf16_checked_parallel_budget lhs rhs :=
  match bf16_dot_fast_products lhs rhs with
  | Some products => reassociated_fma_limit (length products) (2^32 * mma_abs_sum products)
  | None => 0
  end.

Theorem bf16_checked_parallel_dot_refines : forall lhs rhs assign lanes tree,
  Permutation (join_leaves tree) (seq 0 lanes) ->
  (forall i, (i < length (combine lhs rhs))%nat -> (assign i < lanes)%nat) ->
  floating_budget_equiv Binary32 (bf16_checked_parallel_budget lhs rhs)
    (bf16_serial_dot lhs rhs) (bf16_checked_parallel_dot lhs rhs assign tree).
Proof.
  intros lhs rhs assign lanes tree Leaves Assign.
  unfold bf16_checked_parallel_dot, bf16_checked_parallel_budget.
  destruct (bf16_dot_fast_products lhs rhs) as [products|] eqn:Guard.
  - destruct (bf16_dot_fast_products_sound _ _ _ Guard) as [Products [Exact [Len Room]]].
    destruct (mma_products_length _ _ _ _ Products) as [L R].
    eapply bf16_parallel_dot_refines_source; try eassumption.
    intros i Less; apply Assign; now rewrite length_combine, R, Nat.min_id, <- L.
  - apply floating_budget_exact; [lia|apply floating_result_equiv_refl, bf16_serial_dot_valid].
Qed.

(** The operand guard of [spec] decides which dots the instruction may
    compute: the premises of both targets use [bf16_mma_normal_spec]. *)
Definition bf16_mma_tile_products_for spec lhs rhs :=
  let input := {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} in
  if mma_guardb spec bf16_mma_k16_parameters input then
    bf16_dot_fast_products lhs rhs else None.

Definition bf16_mma_tile_products := bf16_mma_tile_products_for bf16_mma_spec.

Definition bf16_checked_mma_dot lhs rhs actual :=
  match bf16_mma_tile_products lhs rhs with
  | Some _ => actual
  | None => bf16_serial_dot lhs rhs
  end.

Definition bf16_checked_mma_budget lhs rhs :=
  match bf16_mma_tile_products lhs rhs with
  | Some products => bf16_dot_endpoint_budget products
  | None => 0
  end.

Theorem bf16_checked_mma_dot_refines : forall native lhs rhs actual,
  mma_numerical_conformance bf16_mma_spec bf16_mma_k16_parameters native ->
  (forall products, bf16_mma_tile_products lhs rhs = Some products ->
    native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual) ->
  floating_budget_equiv Binary32 (bf16_checked_mma_budget lhs rhs)
    (bf16_serial_dot lhs rhs) (bf16_checked_mma_dot lhs rhs actual).
Proof.
  intros native lhs rhs actual Conforms Runs.
  unfold bf16_checked_mma_dot, bf16_checked_mma_budget.
  destruct (bf16_mma_tile_products lhs rhs) as [products|] eqn:Tile.
  2:{ apply floating_budget_exact; [lia|apply floating_result_equiv_refl, bf16_serial_dot_valid]. }
  pose proof (Runs products eq_refl) as Native.
  set (input := {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |}) in *.
  unfold bf16_mma_tile_products, bf16_mma_tile_products_for in Tile; fold input in Tile.
  destruct (mma_guardb bf16_mma_spec bf16_mma_k16_parameters input) eqn:Guard; [|discriminate].
  destruct (bf16_dot_fast_products_sound _ _ _ Tile) as [Products [Exact [_ Room]]].
  destruct (mma_guard_has_headroom _ _ _ Guard) as [decoded [Decode _]].
  rewrite decode_mma_dot_scaled in Decode.
  cbn [input mma_left mma_right mma_accumulator bf16_mma_spec mma_acc_format] in Decode.
  rewrite Products in Decode.
  change (floating_finite_units Binary32 0) with (Some 0) in Decode.
  destruct (_ && _ && _) eqn:Shape; [|discriminate].
  injection Decode as <-.
  eapply bf16_mma_dot_refines_source; try eassumption.
  rewrite decode_mma_dot_scaled.
  cbn [input mma_left mma_right mma_accumulator bf16_mma_spec mma_acc_format].
  rewrite Shape, Products; reflexivity.
Qed.

(** A dot that decodes with zero-or-normal operands decodes to the same units
    when every finite operand is admitted. *)
Lemma bf16_normal_products : forall lhs rhs products,
  mma_unscaled_products bf16_mma_normal_spec lhs rhs = Some products ->
  mma_unscaled_products bf16_mma_spec lhs rhs = Some products.
Proof.
  induction lhs as [|a lhs IH]; intros [|b rhs] products H; try discriminate; [exact H|].
  change ((if bf16_normal_operandb a && bf16_normal_operandb b then
    match floating_finite_units BFloat16 a, floating_finite_units BFloat16 b,
      mma_unscaled_products bf16_mma_normal_spec lhs rhs with
    | Some x, Some y, Some rest => Some (x * y :: rest)
    | _, _, _ => None
    end else None) = Some products) in H.
  change ((if floating_raw_validb BFloat16 a && floating_raw_validb BFloat16 b then
    match floating_finite_units BFloat16 a, floating_finite_units BFloat16 b,
      mma_unscaled_products bf16_mma_spec lhs rhs with
    | Some x, Some y, Some rest => Some (x * y :: rest)
    | _, _, _ => None
    end else None) = Some products).
  unfold bf16_normal_operandb in H.
  destruct (floating_raw_validb BFloat16 a); [|discriminate].
  destruct (bf16_not_subnormalb a); [|discriminate].
  destruct (floating_raw_validb BFloat16 b); [|discriminate].
  destruct (bf16_not_subnormalb b); [|discriminate].
  cbn [andb] in *.
  destruct (mma_unscaled_products bf16_mma_normal_spec lhs rhs) as [rest|] eqn:Rest;
    [now rewrite (IH rhs rest Rest)|].
  destruct (floating_finite_units BFloat16 a), (floating_finite_units BFloat16 b); discriminate.
Qed.

Lemma bf16_normal_decode : forall parameters input decoded,
  decode_mma_dot bf16_mma_normal_spec parameters input = Some decoded ->
  decode_mma_dot bf16_mma_spec parameters input = Some decoded.
Proof.
  intros parameters input decoded H; unfold decode_mma_dot in *.
  change (mma_acc_operandb bf16_mma_normal_spec) with (mma_acc_operandb bf16_mma_spec) in H.
  change (mma_acc_format bf16_mma_normal_spec) with (mma_acc_format bf16_mma_spec) in H.
  destruct (_ && _ && _); [|discriminate].
  destruct (floating_finite_units (mma_acc_format bf16_mma_spec) (mma_accumulator input)); [|discriminate].
  destruct (mma_unscaled_products bf16_mma_normal_spec _ _) as [products|] eqn:Products; [|discriminate].
  rewrite (bf16_normal_products _ _ _ Products); exact H.
Qed.

Lemma bf16_normal_guard : forall parameters input,
  mma_guardb bf16_mma_normal_spec parameters input = true ->
  mma_guardb bf16_mma_spec parameters input = true.
Proof.
  intros parameters input H; unfold mma_guardb in *.
  destruct (decode_mma_dot bf16_mma_normal_spec parameters input) as [decoded|] eqn:Decode; [|discriminate].
  rewrite (bf16_normal_decode _ _ _ Decode); exact H.
Qed.

(** The zero-or-normal premise gives the [bf16_mma_spec] premise for the
    responses to inputs that pass the zero-or-normal guard, and no others. *)
Lemma bf16_normal_conformance : forall parameters native,
  mma_numerical_conformance bf16_mma_normal_spec parameters native ->
  mma_numerical_conformance bf16_mma_spec parameters (fun input actual =>
    mma_guardb bf16_mma_normal_spec parameters input = true /\ native input actual).
Proof.
  intros parameters native Conforms input actual _ [Guard Native].
  destruct (Conforms input actual Guard Native) as [decoded [units [Decode Result]]].
  exists decoded, units; split; [exact (bf16_normal_decode _ _ _ Decode)|exact Result].
Qed.

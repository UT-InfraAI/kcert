(** Exact singleton centering after a bounded ordered FP32 contraction.
    Only the observed output is replaced. The positive-zero result includes
    the negative-zero input case, and holds for every nonempty reduction
    partition independently of the maximum's tie order. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Bool.Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget FloatingConversions FloatingErfSoftware.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingDivision
 FloatingSubtraction FloatingUnits FloatingExpInput PolicyOperations PolicySelection.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.numerics Require Import SplitTf32Words Tf32SourceChain ReassociatedFmaChains.
Open Scope Z_scope.

Lemma singleton_divide_one : forall word, policy_finite word -> policy_divide word policy_one=word.
Proof.
  intros word W.
  destruct policy_one_finite as [One Value].
  pose proof (policy_binary_some ComputeDivide word policy_one W One) as Computed.
  pose proof (policy_binary_valid ComputeDivide word policy_one W One) as Valid.
  change (reference_real Binary32 (reference_from_bits Binary32 policy_one)=1%R) in Value.
  assert (Rounded:reference_round Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 word) /
     reference_real Binary32 (reference_from_bits Binary32 policy_one))%R = fp32_word_real word).
  { rewrite Value,Rdiv_1_r. apply policy_round_format,policy_word_format. }
  assert (Head:reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 word) /
     reference_real Binary32 (reference_from_bits Binary32 policy_one))%R=true).
  { unfold reference_below_overflow. rewrite Rounded.
    apply Rlt_bool_true.
    change (Rabs (Binary.B2R _ _ (reference_from_bits Binary32 word)) <
      bpow radix2 (reference_emax Binary32))%R.
    apply Binary.abs_B2R_lt_emax. }
  destruct (compute_divide_finite_rounded _ _ _ _ _ (proj2 W) ltac:(rewrite Value;lra) Head Computed)
    as [Real [Finite Sign]].
  assert (Same:reference_from_bits Binary32 (policy_divide word policy_one)=reference_from_bits Binary32 word).
  { apply Binary.B2R_Bsign_inj; try assumption.
    - exact (proj2 W).
    - change (reference_real Binary32 (reference_from_bits Binary32 (policy_divide word policy_one)) =
        fp32_word_real word).
      unfold policy_divide. rewrite Real,Rounded. reflexivity.
    - unfold policy_divide. rewrite Sign.
      change (xorb (Binary.Bsign _ _ (reference_from_bits Binary32 word)) false =
        Binary.Bsign _ _ (reference_from_bits Binary32 word)).
      apply xorb_false_r. }
  apply (f_equal (reference_to_bits Binary32)) in Same.
  unfold policy_divide in Same |- *.
  rewrite (reference_bits_roundtrip _ _ Valid),(reference_bits_roundtrip _ _ (proj1 W)) in Same.
  exact Same.
Qed.

Lemma singleton_subtract_self : forall word, policy_finite word -> policy_subtract word word=0.
Proof.
  intros word W.
  pose proof (policy_binary_some ComputeSubtract word word W W) as Computed.
  pose proof (policy_binary_valid ComputeSubtract word word W W) as Valid.
  destruct (compute_subtract_exact_zero_nearest _ _ _ _ (proj2 W) (proj2 W) eq_refl Computed)
    as [Real [Finite Sign]].
  assert (Same:reference_from_bits Binary32 (policy_subtract word word)=reference_from_bits Binary32 0).
  { apply Binary.B2R_Bsign_inj.
    - exact Finite.
    - reflexivity.
    - exact Real.
    - unfold policy_subtract. rewrite Sign. destruct (Binary.Bsign _ _ (reference_from_bits Binary32 word));reflexivity. }
  apply (f_equal (reference_to_bits Binary32)) in Same.
  unfold policy_subtract in Same |- *.
  rewrite (reference_bits_roundtrip _ _ Valid) in Same. exact Same.
Qed.

Definition singleton_gelu word :=
  let argument := policy_multiply word 1060439283 in
  let erf := match fp32_erf_approx argument with Some result=>result | None=>0 end in
  policy_multiply (policy_multiply word 1056964608) (policy_add policy_one erf).
Definition singleton_center_gelu word := singleton_gelu (policy_subtract word (policy_divide word policy_one)).

Theorem singleton_center_gelu_positive_zero : forall word,
  policy_finite word -> singleton_center_gelu word=0.
Proof.
  intros word Finite. unfold singleton_center_gelu.
  rewrite singleton_divide_one,singleton_subtract_self by exact Finite.
  vm_compute. reflexivity.
Qed.

Definition singleton_input_wordb word :=
  floating_raw_validb Binary32 word && (word mod 2147483648 <? 181*8388608).

Lemma singleton_input_word_units : forall word, singleton_input_wordb word=true ->
  exists units, floating_finite_units Binary32 word=Some units /\ Z.abs units<=2^203.
Proof.
  intros word Accepted. unfold singleton_input_wordb in Accepted.
  apply andb_true_iff in Accepted as [Valid Bound].
  apply floating_raw_validb_spec in Valid. apply Z.ltb_lt in Bound.
  set (magnitude:=word mod 2147483648) in *.
  assert (Exponent:magnitude/8388608<181) by (apply Z.div_lt_upper_bound;lia).
  exists (sw_units word). split.
  - apply sw_finite_units; [exact Valid|unfold magnitude in Exponent;lia].
  - assert (Small:Z.abs (sw_magnitude magnitude)<=2^203).
    { unfold sw_magnitude.
      pose proof (Z.mod_pos_bound magnitude 8388608 ltac:(lia)) as Fraction.
      destruct (magnitude/8388608 =? 0) eqn:Zero.
      - rewrite Z.abs_eq by lia. lia.
      - assert (E:0<=magnitude/8388608-1).
        { apply Z.eqb_neq in Zero. pose proof (Z.mod_pos_bound word 2147483648 ltac:(lia)).
          assert (0<=magnitude/8388608) by (apply Z.div_pos;unfold magnitude;lia). lia. }
        rewrite Z.abs_mul,(Z.abs_eq (8388608+magnitude mod 8388608)) by lia.
        rewrite Z.abs_eq by (apply Z.pow_nonneg;lia).
        assert (Pow:2^(magnitude/8388608-1)<=2^179) by (apply Z.pow_le_mono_r;lia).
        nia. }
    unfold sw_units. fold magnitude. destruct (2147483648 <=? word);rewrite ?Z.abs_opp;exact Small.
Qed.

Lemma singleton_dot_units : forall a b n,
  (n<=8192)%nat ->
  (forall t,(t<n)%nat -> singleton_input_wordb (a t)=true /\ singleton_input_wordb (b t)=true) ->
  exists units, floating_finite_units Binary32 (tf32_chain_word a b n)=Some units /\
    Z.abs units<=Z.of_nat n*2^258.
Proof.
  intros a b n. induction n as [|n IH];intros Count Operands.
  - exists 0. split;reflexivity.
  - destruct (IH ltac:(lia) ltac:(intros;apply Operands;lia)) as [carry [Carry Magnitude]].
    destruct (Operands n ltac:(lia)) as [A B].
    destruct (singleton_input_word_units _ A) as [x [X BX]].
    destruct (singleton_input_word_units _ B) as [y [Y BY]].
    assert (Product:Z.abs (x*y)<=2^406).
    { rewrite Z.abs_mul. pose proof (Z.abs_nonneg x). pose proof (Z.abs_nonneg y). nia. }
    set (total:=x*y+2^149*carry).
    assert (Head:Z.abs total<=2^421).
    { pose proof (Z.abs_triangle (x*y) (2^149*carry)) as Sum.
      rewrite (Z.abs_mul (2^149) carry),(Z.abs_eq (2^149)) in Sum by lia.
      apply Nat2Z.inj_le in Count. change (Z.of_nat (S n)<=8192) in Count.
      rewrite Nat2Z.inj_succ in Count. unfold total. lia. }
    destruct (fp32_fma_word_units _ _ _ _ _ _ X Y Carry ltac:(unfold total in Head;lia))
      as [next [Result Round]].
    assert (Error:Z.abs (2^149*next-total)<=2^406) by (unfold total in *;lia).
    exists next. split.
    + unfold tf32_chain_word. rewrite seq_S,fold_left_app. exact Result.
    + pose proof (Z.abs_triangle (x*y) (2^149*carry)) as Ideal.
      rewrite (Z.abs_mul (2^149) carry),(Z.abs_eq (2^149)) in Ideal by lia.
      pose proof (Z.abs_triangle (2^149*next-total) total) as Rounded.
      replace (2^149*next-total+total) with (2^149*next) in Rounded by ring.
      rewrite (Z.abs_mul (2^149) next),(Z.abs_eq (2^149)) in Rounded by lia.
      rewrite Nat2Z.inj_succ. unfold total in *. nia.
Qed.

Theorem singleton_biased_dot_finite : forall a b bias depth,
  (depth<=8192)%nat -> singleton_input_wordb bias=true ->
  (forall t,(t<depth)%nat -> singleton_input_wordb (a t)=true /\ singleton_input_wordb (b t)=true) ->
  policy_finite (fp32_add_word (tf32_chain_word a b depth) bias).
Proof.
  intros a b bias depth Depth Bias Inputs.
  destruct (singleton_dot_units _ _ _ Depth Inputs) as [dot [Dot DotBound]].
  destruct (singleton_input_word_units _ Bias) as [offset [Offset OffsetBound]].
  assert (Head:Z.abs (2^149*dot+2^149*offset)<=2^425).
  { pose proof (Z.abs_triangle (2^149*dot) (2^149*offset)) as Sum.
    rewrite !Z.abs_mul,(Z.abs_eq (2^149)) in Sum by lia.
    apply Nat2Z.inj_le in Depth. change (Z.of_nat depth<=8192) in Depth. lia. }
  destruct (fp32_add_word_real _ _ _ _ Dot Offset Head) as [result [Result _]].
  split;[exact (finite_units_valid _ _ _ Result)|exact (proj1 (fp32_units_real _ _ Result))].
Qed.

Definition singleton_max_step carry value :=
  if policy_compare FloatOrderedLessEqual value carry then carry else value.

Fixpoint singleton_max_fold count (values:nat->Z) :=
  match count with
  | O=>policy_negative_infinity
  | S n=>singleton_max_step (singleton_max_fold n values) (values n)
  end.

Lemma singleton_max_fold_finite : forall count values,
  (0<count)%nat -> (forall j,(j<count)%nat -> policy_finite (values j)) ->
  policy_finite (singleton_max_fold count values).
Proof.
  induction count as [|count IH];intros values Positive Values;[lia|].
  cbn [singleton_max_fold]. unfold singleton_max_step.
  destruct count as [|count].
  - cbn [singleton_max_fold]. rewrite policy_compare_above_negative_infinity by (apply Values;lia).
    apply Values;lia.
  - destruct (policy_compare FloatOrderedLessEqual (values (S count)) (singleton_max_fold (S count) values)).
    + apply IH;[lia|intros;apply Values;lia].
    + apply Values;lia.
Qed.

Theorem singleton_partitioned_max_center_gelu :
  forall columns parts biased,
  (0<columns)%nat -> (0<parts)%nat ->
  (forall part column,(part<parts)%nat -> (column<columns)%nat -> policy_finite (biased part column)) ->
  singleton_center_gelu
    (singleton_max_fold parts (fun part=>singleton_max_fold columns (biased part)))=0.
Proof.
  intros columns parts biased Columns Parts Inputs. apply singleton_center_gelu_positive_zero.
  apply singleton_max_fold_finite;[exact Parts|].
  intros part Part. apply singleton_max_fold_finite;[exact Columns|].
  intros column Column. exact (Inputs part column Part Column).
Qed.

Theorem singleton_biased_gemm_to_positive_zero :
  forall columns parts depth x weight bias,
  (0<columns)%nat -> (0<parts)%nat -> (depth<=8192)%nat ->
  (forall t,(t<depth)%nat -> singleton_input_wordb (x t)=true) ->
  (forall part column,(part<parts)%nat -> (column<columns)%nat ->
    singleton_input_wordb (bias part column)=true /\
    forall t,(t<depth)%nat -> singleton_input_wordb (weight part column t)=true) ->
  singleton_center_gelu
    (singleton_max_fold parts
      (fun part=>singleton_max_fold columns
        (fun column=>fp32_add_word (tf32_chain_word x (weight part column) depth) (bias part column))))=0.
Proof.
  intros columns parts depth x weight bias Columns Parts Depth X Other.
  apply singleton_partitioned_max_center_gelu;try assumption.
  intros part column Part Column. destruct (Other part column Part Column) as [Bias Weight].
  apply singleton_biased_dot_finite;try assumption.
  intros t T. split;[apply X|apply Weight];exact T.
Qed.

Lemma singleton_centering_signed_zero :
  singleton_center_gelu 2147483648=0 /\ singleton_center_gelu 0=0.
Proof. vm_compute;auto. Qed.

Lemma singleton_centering_nonfinite_and_overflow_refused :
  singleton_input_wordb 2139095040=false /\ singleton_input_wordb 4286578688=false /\
  singleton_input_wordb 2143289425=false /\ singleton_input_wordb 1518338048=false.
Proof. vm_compute;auto. Qed.

(** * Hardware instruction models of the A100 profile [a100-fp32-approx-instructions/v1] (#370, #373).
    No axioms. A hardware model [hw : fp32_hardware_functions] is a record of
    functions on FP32 words: [hardware_ex2 hw t] is the word that one
    non-[.ftz] [ex2.approx.f32] returns for [t], [hardware_rcp hw b] is the
    word that one non-[.ftz] [rcp.approx.f32] returns for [b], and
    [hardware_lg2 hw a] is the word that one non-[.ftz] [lg2.approx.f32]
    returns for [a]. The source
    semantics takes the model from the memory configuration
    ([config_hardware], spec/machine/ByteMemory.v), so a theorem that is
    generic in the configuration holds for every model.

    The documented bounds and special values form the hypothesis
    [fp32_hardware_documented hw]: each result lies in the permitted set of
    spec/ir/FloatingHardware.v (PTX ISA 8.3 sections 9.7.3.21, 9.7.3.13 and
    9.7.3.20, read as in docs/FP32_HW_APPROX_GUIDE.md). Theorems that need the
    bounds take it as a hypothesis. The native coupling also takes
    [fp32_hardware_device_contract hw ex2 rcp lg2]: the device instructions
    compute the model. [a100_fp32_approx_instructions_conformance] names the pair.

    The source semantics reads the 32-bit result register,
    [fp32_hw_register (hardware_ex2 hw t)]. Under [fp32_hardware_documented hw]
    that is [hardware_ex2 hw t] itself. Reading the register keeps every
    validity and totality proof free of the hypothesis.

    The witness [fp32_witness_hardware] is the model of the target library
    (spec/target/MemoryLayout.v) and of the extracted CPU model. It is the
    nearest-even FP32 [2^t] ([fp32_ex2_nearest], defined with exact integer
    comparisons, so strict theorems about the target stay closed) together
    with the correctly rounded FP32 [1/b] and the correctly rounded FP32
    [log2 a] ([fp32_lg2_nearest], also defined with exact integer
    comparisons). spec/numerics/FloatingHardwareConsistency.v
    proves [fp32_hardware_documented fp32_witness_hardware]. *)
From Stdlib Require Import ZArith.ZArith Strings.String Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingResult FloatingCompute FloatingUnary
  FloatingHardware FloatingErfSoftware FloatingErfHardware FloatingApproxSoftware.
Local Open Scope Z_scope.

(** A hardware model: the result of each instruction on each FP32 word. *)
Record fp32_hardware_functions := {
  hardware_ex2 : Z -> Z;
  hardware_rcp : Z -> Z;
  hardware_lg2 : Z -> Z;
  hardware_hopper_unary : fp32_hopper_unary -> Z -> Z
}.
(** The documented properties of a model. Theorems that use them take this
    as a hypothesis. *)
Record fp32_hardware_documented (hw:fp32_hardware_functions) : Prop := {
  hardware_ex2_documented : forall t,floating_raw_valid Binary32 t -> fp32_ex2_approx_permitted t (hardware_ex2 hw t);
  hardware_rcp_documented : forall b,floating_raw_valid Binary32 b -> fp32_rcp_approx_permitted b (hardware_rcp hw b);
  hardware_lg2_documented : forall a,floating_raw_valid Binary32 a -> fp32_lg2_approx_permitted a (hardware_lg2 hw a)
}.

Definition fp32_hardware_profile_name := "a100-fp32-approx-instructions/v1"%string.
Definition fp32_hardware_ex2_instruction := "ex2.approx.f32"%string.
Definition fp32_hardware_rcp_instruction := "rcp.approx.f32"%string.
Definition fp32_hardware_lg2_instruction := "lg2.approx.f32"%string.
Definition fp32_hw_canonical_nan := 2143289344.  (* 0x7fc00000 *)

(** The 32-bit result register of an instruction. *)
Definition fp32_hw_register (word:Z) := word mod 4294967296.
Lemma fp32_hw_register_valid : forall word,floating_raw_valid Binary32 (fp32_hw_register word).
Proof. intros word;unfold floating_raw_valid,fp32_hw_register;cbn;apply Z.mod_pos_bound;lia. Qed.
Lemma fp32_hw_register_word : forall word,floating_raw_valid Binary32 word -> fp32_hw_register word=word.
Proof. intros word Valid;unfold floating_raw_valid in Valid;cbn in Valid;unfold fp32_hw_register;apply Z.mod_small;lia. Qed.

(** The source semantics of the two profiles: strict IEEE multiplications around the instruction functions of [hw]. *)
Definition fp32_exp_hw_compute hw x :=
  match floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e with
  | Some t=>Some (fp32_hw_register (hardware_ex2 hw t)) | None=>None end.
Definition fp32_div_hw_compute hw a b :=
  if floating_raw_validb Binary32 b
  then floating_compute_binary Binary32 NearestEven ComputeMultiply a (fp32_hw_register (hardware_rcp hw b)) else None.
(** The logarithm: [lg2.approx.f32] then the strict product by [fp32_hw_ln2].
    A NaN input gives the canonical NaN without consulting the model, so the
    operation respects NaN classes for every model; a documented model gives a
    NaN for it too ([fp32_log_hw_compute_permitted]). *)
Definition fp32_log_hw_compute hw x :=
  if floating_nanb Binary32 x then Some fp32_hw_canonical_nan
  else floating_compute_binary Binary32 NearestEven ComputeMultiply (fp32_hw_register (hardware_lg2 hw x)) fp32_hw_ln2.
Definition fp32_erf_hw_compute hw := fp32_erf_hw_compute_with (fp32_exp_hw_compute hw).
Definition fp32_hopper_unary_compute hw instruction x :=
  if floating_raw_validb Binary32 x then
    if floating_nanb Binary32 x then Some fp32_hw_canonical_nan
    else Some (fp32_hw_register (hardware_hopper_unary hw instruction x))
  else None.
Definition floating_hardware_compute hw algorithm := match algorithm with
  | HardwareFP32ExpV1=>fp32_exp_hw_compute hw | HardwareFP32LogV1=>fp32_log_hw_compute hw
  | HardwareFP32ErfV1=>fp32_erf_hw_compute hw
  | HardwareFP32HopperUnary instruction=>fp32_hopper_unary_compute hw instruction end.
Definition floating_hardware_binary_compute hw (_:floating_hardware_binary_algorithm) := fp32_div_hw_compute hw.

Lemma fp32_hw_log2e_valid : floating_raw_valid Binary32 fp32_hw_log2e.
Proof. unfold floating_raw_valid,fp32_hw_log2e;cbn;lia. Qed.
Lemma fp32_hw_ln2_valid : floating_raw_valid Binary32 fp32_hw_ln2.
Proof. unfold floating_raw_valid,fp32_hw_ln2;cbn;lia. Qed.
Lemma fp32_hw_canonical_nan_valid : floating_raw_valid Binary32 fp32_hw_canonical_nan.
Proof. unfold floating_raw_valid,fp32_hw_canonical_nan;cbn;lia. Qed.
Lemma fp32_hopper_unary_compute_defined : forall hw instruction raw,
  floating_raw_valid Binary32 raw -> exists result,
  fp32_hopper_unary_compute hw instruction raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
  intros hw instruction raw Valid;unfold fp32_hopper_unary_compute.
  rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
  destruct (floating_nanb Binary32 raw);eexists;split;try reflexivity;
    [exact fp32_hw_canonical_nan_valid|apply fp32_hw_register_valid].
Qed.
Lemma fp32_hopper_unary_compute_valid : forall hw instruction raw result,
  fp32_hopper_unary_compute hw instruction raw=Some result -> floating_raw_valid Binary32 result.
Proof.
  intros hw instruction raw result Computed;unfold fp32_hopper_unary_compute in Computed.
  destruct (floating_raw_validb Binary32 raw);[|discriminate].
  destruct (floating_nanb Binary32 raw);injection Computed as <-;
    [exact fp32_hw_canonical_nan_valid|apply fp32_hw_register_valid].
Qed.
Theorem floating_hardware_defined : forall hw algorithm raw,
  floating_raw_valid Binary32 raw -> exists result,
  floating_hardware_compute hw algorithm raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
  intros hw [] raw Valid;cbn [floating_hardware_compute].
  - unfold fp32_exp_hw_compute.
    destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply raw fp32_hw_log2e Valid fp32_hw_log2e_valid)
      as [t Product].
    rewrite Product;exists (fp32_hw_register (hardware_ex2 hw t));split;[reflexivity|apply fp32_hw_register_valid].
  - unfold fp32_log_hw_compute;destruct (floating_nanb Binary32 raw).
    + exists fp32_hw_canonical_nan;split;[reflexivity|exact fp32_hw_canonical_nan_valid].
    + destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply (fp32_hw_register (hardware_lg2 hw raw))
        fp32_hw_ln2 (fp32_hw_register_valid _) fp32_hw_ln2_valid) as [y Product].
      exists y;split;[exact Product|eapply floating_compute_binary_valid;exact Product].
  - unfold fp32_erf_hw_compute,fp32_erf_hw_compute_with. destruct (erh_middle raw);[|apply fp32_erf_approx_defined;exact Valid].
    rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
    unfold fp32_exp_hw_compute.
    destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply _ _ (erh_argument_valid raw) fp32_hw_log2e_valid) as [t Eq].
    rewrite Eq;eexists;split;[reflexivity|apply fp32_word_wrap_valid].
  - now apply fp32_hopper_unary_compute_defined.
Qed.
Theorem floating_hardware_valid : forall hw algorithm raw result,
  floating_hardware_compute hw algorithm raw=Some result -> floating_raw_valid Binary32 result.
Proof.
  intros hw [] raw result Computed;cbn [floating_hardware_compute] in Computed.
  - unfold fp32_exp_hw_compute in Computed.
    destruct (floating_compute_binary _ _ _ _ _) as [t|];[|discriminate].
    injection Computed as <-;apply fp32_hw_register_valid.
  - unfold fp32_log_hw_compute in Computed;destruct (floating_nanb Binary32 raw).
    + injection Computed as <-;exact fp32_hw_canonical_nan_valid.
    + eapply floating_compute_binary_valid;exact Computed.
  - unfold fp32_erf_hw_compute,fp32_erf_hw_compute_with in Computed.
    destruct (erh_middle raw);[|eapply fp32_erf_approx_valid;exact Computed].
    destruct (floating_raw_validb Binary32 raw);[|discriminate].
    destruct (fp32_exp_hw_compute hw (erh_argument raw));[|discriminate].
    injection Computed as <-;apply fp32_word_wrap_valid.
  - eapply fp32_hopper_unary_compute_valid;exact Computed.
Qed.
Theorem floating_hardware_congruent : forall hw algorithm first second,
  floating_result_equiv Binary32 first second ->
  floating_hardware_compute hw algorithm first=floating_hardware_compute hw algorithm second.
Proof.
  intros hw [] first second Related;cbn [floating_hardware_compute].
  - unfold fp32_exp_hw_compute.
    assert (L:floating_result_equiv Binary32 fp32_hw_log2e fp32_hw_log2e)
      by (apply floating_result_equiv_refl;exact fp32_hw_log2e_valid).
    rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ Related L);reflexivity.
  - unfold fp32_log_hw_compute;destruct Related as [_ [_ [<-|[First Second]]]];[reflexivity|].
    apply floating_nanb_spec in First,Second;rewrite First,Second;reflexivity.
  - unfold fp32_erf_hw_compute,fp32_erf_hw_compute_with.
    destruct Related as [FV [SV [<-|[FN SN]]]];[reflexivity|].
    rewrite (erh_nan_outside _ FV FN),(erh_nan_outside _ SV SN).
    rewrite (fp32_erf_approx_nan _ FV FN),(fp32_erf_approx_nan _ SV SN);reflexivity.
  - destruct Related as [FV [SV [<-|[FN SN]]]];[reflexivity|].
    unfold fp32_hopper_unary_compute.
    apply floating_nanb_spec in FN,SN.
    now rewrite (proj2 (floating_raw_validb_spec _ _) FV), (proj2 (floating_raw_validb_spec _ _) SV), FN, SN.
Qed.
Theorem floating_hardware_binary_defined : forall hw algorithm first second,
  floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second -> exists result,
  floating_hardware_binary_compute hw algorithm first second=Some result /\ floating_raw_valid Binary32 result.
Proof.
  intros hw [] first second First Second;unfold floating_hardware_binary_compute,fp32_div_hw_compute.
  rewrite (proj2 (floating_raw_validb_spec _ _) Second).
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply first (fp32_hw_register (hardware_rcp hw second))
    First (fp32_hw_register_valid _)) as [q Product].
  exists q;split;[exact Product|eapply floating_compute_binary_valid;exact Product].
Qed.
Theorem floating_hardware_binary_valid : forall hw algorithm first second result,
  floating_hardware_binary_compute hw algorithm first second=Some result -> floating_raw_valid Binary32 result.
Proof.
  intros hw [] first second result Computed;unfold floating_hardware_binary_compute,fp32_div_hw_compute in Computed.
  destruct (floating_raw_validb Binary32 second);[|discriminate].
  eapply floating_compute_binary_valid;exact Computed.
Qed.
(** The binary operation is congruent in its numerator (NaN classes); in its
    divisor it is congruent on equal words. *)
Theorem floating_hardware_binary_numerator_congruent : forall hw algorithm first first' second,
  floating_result_equiv Binary32 first first' -> floating_raw_valid Binary32 second ->
  floating_hardware_binary_compute hw algorithm first second=floating_hardware_binary_compute hw algorithm first' second.
Proof.
  intros hw [] first first' second Related Second;unfold floating_hardware_binary_compute,fp32_div_hw_compute.
  rewrite (proj2 (floating_raw_validb_spec _ _) Second).
  apply floating_compute_binary_congruent;[exact Related|apply floating_result_equiv_refl;apply fp32_hw_register_valid].
Qed.

(** Under [fp32_hardware_documented hw], the result registers hold the words of the instruction functions. *)
Section Documented.
Variable hw:fp32_hardware_functions.
Hypothesis Documented:fp32_hardware_documented hw.
Lemma hardware_ex2_register : forall t,floating_raw_valid Binary32 t -> fp32_hw_register (hardware_ex2 hw t)=hardware_ex2 hw t.
Proof. intros t T;apply fp32_hw_register_word,(fp32_ex2_approx_permitted_valid _ _ (hardware_ex2_documented _ Documented t T)). Qed.
Lemma hardware_rcp_register : forall b,floating_raw_valid Binary32 b -> fp32_hw_register (hardware_rcp hw b)=hardware_rcp hw b.
Proof. intros b B;apply fp32_hw_register_word,(fp32_rcp_approx_permitted_valid _ _ (hardware_rcp_documented _ Documented b B)). Qed.
Lemma hardware_lg2_register : forall a,floating_raw_valid Binary32 a -> fp32_hw_register (hardware_lg2 hw a)=hardware_lg2 hw a.
Proof. intros a A;apply fp32_hw_register_word,(fp32_lg2_approx_permitted_valid _ _ (hardware_lg2_documented _ Documented a A)). Qed.

(** The computed source result is a member of the permitted set, so every
    bound proved about the permitted sets (spec/numerics/FloatingHardwareBound.v)
    holds for the source semantics of a documented model. *)
Theorem fp32_exp_hw_compute_permitted : forall x y,
  fp32_exp_hw_compute hw x=Some y -> fp32_exp_hw_permitted x y.
Proof.
  intros x y Computed;unfold fp32_exp_hw_compute in Computed.
  destruct (floating_compute_binary _ _ _ _ _) as [t|] eqn:Product;[|discriminate].
  injection Computed as <-.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as T.
  rewrite (hardware_ex2_register t T).
  exists t,t;split;[exact Product|split;[apply floating_result_equiv_refl;exact T|exact (hardware_ex2_documented _ Documented t T)]].
Qed.
Theorem fp32_div_hw_compute_permitted : forall a b y,
  fp32_div_hw_compute hw a b=Some y -> fp32_div_hw_permitted a b y.
Proof.
  intros a b y Computed;unfold fp32_div_hw_compute in Computed.
  destruct (floating_raw_validb Binary32 b) eqn:B;[|discriminate].
  apply floating_raw_validb_spec in B;rewrite (hardware_rcp_register b B) in Computed.
  exists (hardware_rcp hw b),y;split;[exact (hardware_rcp_documented _ Documented b B)|split;[exact Computed|]].
  apply floating_result_equiv_refl;eapply floating_compute_binary_valid;exact Computed.
Qed.
(** For a NaN input the source gives the canonical NaN; the model's result,
    a NaN, times [fp32_hw_ln2] is a NaN too. *)
Theorem fp32_log_hw_compute_permitted : forall x y,
  floating_raw_valid Binary32 x -> fp32_log_hw_compute hw x=Some y -> fp32_log_hw_permitted x y.
Proof.
  intros x y X Computed;unfold fp32_log_hw_compute in Computed.
  pose proof (hardware_lg2_documented _ Documented x X) as Lg2.
  pose proof (fp32_lg2_approx_permitted_valid _ _ Lg2) as T.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply (hardware_lg2 hw x) fp32_hw_ln2 T
    fp32_hw_ln2_valid) as [q Product].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as Q.
  exists (hardware_lg2 hw x),q;split;[exact Lg2|split;[exact Product|]].
  destruct (floating_nanb Binary32 x) eqn:XNaN.
  - injection Computed as <-;apply floating_nanb_spec in XNaN.
    destruct Lg2 as [_ [_ Lg2]];unfold fp32_hw_class in Lg2;fold (floating_is_nan Binary32 x) in Lg2.
    unfold floating_is_nan in XNaN;rewrite XNaN in Lg2;fold (floating_is_nan Binary32 (hardware_lg2 hw x)) in Lg2.
    assert (Canonical:floating_result_equiv Binary32 (hardware_lg2 hw x) fp32_hw_canonical_nan).
    { split;[exact T|split;[exact fp32_hw_canonical_nan_valid|right;split;[exact Lg2|
        apply floating_nanb_spec;vm_compute;reflexivity]]]. }
    assert (L:floating_result_equiv Binary32 fp32_hw_ln2 fp32_hw_ln2) by (apply floating_result_equiv_refl;exact fp32_hw_ln2_valid).
    rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ Canonical L) in Product.
    vm_compute in Product;injection Product as <-.
    apply floating_result_equiv_refl;exact fp32_hw_canonical_nan_valid.
  - rewrite (hardware_lg2_register x X),Product in Computed;injection Computed as <-.
    apply floating_result_equiv_refl;exact Q.
Qed.
Theorem floating_hardware_compute_permitted : forall algorithm x y,
  floating_raw_valid Binary32 x ->
  floating_hardware_compute hw algorithm x=Some y -> floating_hardware_unary_permitted algorithm x y.
Proof.
  intros [] x y X.
  - apply fp32_exp_hw_compute_permitted.
  - exact (fp32_log_hw_compute_permitted x y X).
  - apply fp32_erf_hw_compute_with_permitted;exact fp32_exp_hw_compute_permitted.
  - intro Compute;split;[exact X|eapply fp32_hopper_unary_compute_valid;exact Compute].
Qed.
Theorem floating_hardware_binary_compute_permitted : forall algorithm a b y,
  floating_hardware_binary_compute hw algorithm a b=Some y -> floating_hardware_binary_permitted algorithm a b y.
Proof. intros [];exact fp32_div_hw_compute_permitted. Qed.

(** A NaN input gives a NaN result, so [hardware_ex2 hw] respects the NaN class. *)
Theorem hardware_ex2_congruent : forall a b,floating_result_equiv Binary32 a b ->
  floating_result_equiv Binary32 (hardware_ex2 hw a) (hardware_ex2 hw b).
Proof.
  intros a b [A [B [Same|[NA NB]]]].
  - subst;pose proof (fp32_ex2_approx_permitted_valid _ _ (hardware_ex2_documented _ Documented b B)) as V.
    split;[exact V|split;[exact V|left;reflexivity]].
  - pose proof (hardware_ex2_documented _ Documented a A) as [_ [VA PA]].
    pose proof (hardware_ex2_documented _ Documented b B) as [_ [VB PB]].
    unfold floating_is_nan in NA,NB;fold (fp32_hw_class a) in NA;fold (fp32_hw_class b) in NB.
    rewrite NA in PA;rewrite NB in PB.
    split;[exact VA|split;[exact VB|right;split;assumption]].
Qed.
End Documented.

(** Native conformance of the device to a model: one [ex2.approx.f32] on [t]
    returns [hardware_ex2 hw t], one [rcp.approx.f32] on [b] returns
    [hardware_rcp hw b] and one [lg2.approx.f32] on [a] returns
    [hardware_lg2 hw a], each up to the NaN class of the result. It is a
    premise of [hardware_native_instruction_refinement]. *)
Record fp32_hardware_device_contract (hw:fp32_hardware_functions) (ex2 rcp lg2:Z->Z->Prop) : Prop := {
  device_ex2_is_hw_ex2 : forall t y,floating_raw_valid Binary32 t -> ex2 t y -> floating_result_equiv Binary32 (hardware_ex2 hw t) y;
  device_rcp_is_hw_rcp : forall b r,floating_raw_valid Binary32 b -> rcp b r -> floating_result_equiv Binary32 (hardware_rcp hw b) r;
  device_lg2_is_hw_lg2 : forall a y,floating_raw_valid Binary32 a -> lg2 a y -> floating_result_equiv Binary32 (hardware_lg2 hw a) y
}.
(** The device premise of an FP32 approximate-instruction profile, for
    example [a100-fp32-approx-instructions/v1]: the device instructions
    [ex2], [rcp] and [lg2] compute the model [hw], and [hw]
    has the documented properties. Theorems that use it take it as a
    hypothesis. The GPU sweeps of study/compiler_requests/fp32-hw-approx are
    finite evidence for it, not a proof. *)
Definition fp32_approx_instructions_conformance hw (ex2 rcp lg2:Z->Z->Prop) : Prop :=
  fp32_hardware_documented hw /\ fp32_hardware_device_contract hw ex2 rcp lg2.
(** The premise is stated over the documented PTX permitted sets, so it is
    the same proposition for every profile; a profile names its instance
    (#561). The A100 instance keeps its name. *)
Definition a100_fp32_approx_instructions_conformance hw (ex2 rcp lg2:Z->Z->Prop) : Prop :=
  fp32_approx_instructions_conformance hw ex2 rcp lg2.

(** ** The witness model
    [fp32_ex2_nearest t] is the nearest-even FP32 value of [2^t] for a normal
    [t], overflowing to [+inf], and the documented special value otherwise.
    It is defined without real numbers. The result is the first nonnegative
    word [w] whose upper midpoint [(units w + units (w+1)) / 2^150] is at
    least [2^t], where the word [+inf] counts as [2^128]. It is found by
    bisection with the exact comparison [hw_pow2_at_most]. The only tie,
    [t = -150], goes to the even word [+0]. The CPU model realizes it in
    extract/Extraction.v.

    The two functions are sealed behind an opaque equation
    ([fp32_witness_sealed]), so reduction tactics never unfold them: the
    strong normalization of the bisection under its binder is exponential,
    and like the instruction itself the witness is never computed inside the
    prover. [fp32_ex2_nearest_eq] and [fp32_rcp_nearest_eq] give their values. *)
Definition hw_pow2_at_mostb power root numerator denominator : bool :=
  (0 <? numerator) && (denominator ^ (2 ^ root) * 2 ^ Z.max 0 power <=? numerator ^ (2 ^ root) * 2 ^ Z.max 0 (- power)).
Lemma hw_pow2_at_mostb_spec : forall power root numerator denominator,
  hw_pow2_at_mostb power root numerator denominator=true <-> hw_pow2_at_most power root numerator denominator.
Proof. intros;unfold hw_pow2_at_mostb,hw_pow2_at_most;rewrite Bool.andb_true_iff,Z.ltb_lt,Z.leb_le;tauto. Qed.
Definition hw_pow2_at_leastb power root numerator denominator : bool :=
  (numerator <=? 0) || (numerator ^ (2 ^ root) * 2 ^ Z.max 0 (- power) <=? denominator ^ (2 ^ root) * 2 ^ Z.max 0 power).
Lemma hw_pow2_at_leastb_spec : forall power root numerator denominator,
  hw_pow2_at_leastb power root numerator denominator=true <-> hw_pow2_at_least power root numerator denominator.
Proof. intros;unfold hw_pow2_at_leastb,hw_pow2_at_least;rewrite Bool.orb_true_iff,!Z.leb_le;tauto. Qed.
(** The units of [2^-149] of a nonnegative word, reading [+inf] as [2^128]. *)
Definition fp32_hw_upper_units w := if w =? fp32_hw_positive_infinity then 2 ^ 277 else fp32_hw_units w.
Definition fp32_ex2_within_midpoint t w : bool :=
  (fp32_hw_positive_infinity <=? w) ||
  hw_pow2_at_mostb (fp32_hw_power t) (fp32_hw_root t) (fp32_hw_units w + fp32_hw_upper_units (w + 1)) (2 ^ 150).
(** The first word of [[lo, hi]] that satisfies [P], by bisection. *)
Fixpoint fp32_hw_first (P:Z -> bool) (fuel:nat) lo hi : Z :=
  match fuel with
  | O=>hi
  | S fuel=>if lo <? hi then
      let middle := (lo + hi) / 2 in
      if P middle then fp32_hw_first P fuel lo middle else fp32_hw_first P fuel (middle + 1) hi
    else hi
  end.
Definition fp32_ex2_nearest_value t : Z :=
  match fp32_hw_class t with
  | FloatingNaN=>fp32_hw_canonical_nan
  | FloatingInfinity=>if fp32_hw_negative t then 0 else fp32_hw_positive_infinity
  | FloatingZero | FloatingSubnormal=>fp32_hw_one
  | FloatingNormal=>fp32_hw_first (fp32_ex2_within_midpoint t) 31 0 fp32_hw_positive_infinity
  end.
(** The correctly rounded FP32 [log2 a] (#373) for a positive finite [a]. With
    [mid w = (units w + units (w+1)) / 2^150], the midpoint of a nonnegative
    word [w] and its successor, [fp32_lg2_within_midpoint a w] is
    [|log2 a| <= mid w]: [a <= 2^(mid w)] for [a >= 1], and
    [2^(-mid w) <= a] for [a < 1]. The result is the first such word,
    searched up to the word of [128] (for [a >= 1]) or of [150] (for [a < 1]),
    with the sign of [log2 a]. Since [log2 a] is rational only at powers of
    two, where it is an integer, there are no ties. *)
Definition fp32_hw_word_128 := 1124073472.  (* 0x43000000 *)
Definition fp32_hw_word_150 := 1125515264.  (* 0x43160000 *)
Definition fp32_lg2_midpoint_power w := fp32_hw_units w + fp32_hw_units (w + 1).
Definition fp32_lg2_within_midpoint a w : bool :=
  if 2 ^ 149 <=? fp32_hw_units a
  then hw_pow2_at_leastb (fp32_lg2_midpoint_power w) 150 (fp32_hw_units a) (2 ^ 149)
  else hw_pow2_at_mostb (- fp32_lg2_midpoint_power w) 150 (fp32_hw_units a) (2 ^ 149).
Definition fp32_lg2_nearest_value a : Z :=
  match fp32_hw_class a with
  | FloatingNaN=>fp32_hw_canonical_nan
  | FloatingInfinity=>if fp32_hw_negative a then fp32_hw_canonical_nan else fp32_hw_positive_infinity
  | FloatingZero=>fp32_hw_negative_infinity
  | FloatingSubnormal | FloatingNormal=>if fp32_hw_negative a then fp32_hw_canonical_nan else
      if 2 ^ 149 <=? fp32_hw_units a then fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_128
      else 2147483648 + fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_150
  end.
(** The correctly rounded FP32 [1/b]: the strict division. *)
Definition fp32_rcp_nearest_value b : Z :=
  match floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one b with
  | Some r=>r | None=>fp32_hw_canonical_nan end.
(** The record type does not mention the values in its parameters, so a
    projection of the opaque [fp32_witness_sealed] is a term without them. *)
Record fp32_sealed_witness := {
  sealed_ex2 : Z -> Z;
  sealed_rcp : Z -> Z;
  sealed_lg2 : Z -> Z;
  sealed_ex2_eq : forall t,sealed_ex2 t=fp32_ex2_nearest_value t;
  sealed_rcp_eq : forall b,sealed_rcp b=fp32_rcp_nearest_value b;
  sealed_lg2_eq : forall a,sealed_lg2 a=fp32_lg2_nearest_value a
}.
Definition fp32_witness_sealed : fp32_sealed_witness.
Proof.
  exact {|sealed_ex2:=fp32_ex2_nearest_value;sealed_rcp:=fp32_rcp_nearest_value;sealed_lg2:=fp32_lg2_nearest_value;
    sealed_ex2_eq:=fun _=>eq_refl;sealed_rcp_eq:=fun _=>eq_refl;sealed_lg2_eq:=fun _=>eq_refl|}.
Qed.
Definition fp32_ex2_nearest : Z -> Z := sealed_ex2 fp32_witness_sealed.
Definition fp32_rcp_nearest : Z -> Z := sealed_rcp fp32_witness_sealed.
Definition fp32_lg2_nearest : Z -> Z := sealed_lg2 fp32_witness_sealed.
Lemma fp32_ex2_nearest_eq : forall t,fp32_ex2_nearest t=fp32_ex2_nearest_value t.
Proof. exact (sealed_ex2_eq fp32_witness_sealed). Qed.
Lemma fp32_rcp_nearest_eq : forall b,fp32_rcp_nearest b=fp32_rcp_nearest_value b.
Proof. exact (sealed_rcp_eq fp32_witness_sealed). Qed.
Lemma fp32_lg2_nearest_eq : forall a,fp32_lg2_nearest a=fp32_lg2_nearest_value a.
Proof. exact (sealed_lg2_eq fp32_witness_sealed). Qed.

(** Executable reference functions for CPU evaluation. These fall under no
    Hopper conformance claim. Tanh evaluates (1 - exp(-2|x|))/(1 + exp(-2|x|))
    off the small interval where the linear approximation avoids cancellation. *)
Definition fp32_reference_or_nan word := match word with Some x=>x | None=>fp32_hw_canonical_nan end.
Definition fp32_tanh_reference x :=
  let mag:=x mod 2^31 in let sign:=x-mag in
  if mag <? 0x3c800000 then x else
  if 0x41800000 <=? mag then sign+fp32_hw_one else
  let t:=fp32_reference_or_nan (floating_compute_binary Binary32 NearestEven ComputeMultiply mag 0xc0000000) in
  let e:=fp32_reference_or_nan (fp32_exp_approx t) in
  let a:=fp32_reference_or_nan (floating_compute_binary Binary32 NearestEven ComputeSubtract fp32_hw_one e) in
  let b:=fp32_reference_or_nan (floating_compute_binary Binary32 NearestEven ComputeAdd fp32_hw_one e) in
  sign+fp32_reference_or_nan (floating_compute_binary Binary32 NearestEven ComputeDivide a b).
Definition fp32_rsqrt_reference x :=
  let root:=fp32_reference_or_nan (floating_compute_unary Binary32 NearestEven ComputeSqrt x) in
  fp32_reference_or_nan (floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one root).
Definition fp32_hopper_reference instruction := match instruction with
  | HopperFP32Tanh=>fp32_tanh_reference | HopperFP32Rsqrt=>fp32_rsqrt_reference end.
Record fp32_sealed_hopper_witness := {
  hopper_witness_value : fp32_hopper_unary -> Z -> Z;
  hopper_witness_equation : hopper_witness_value=fp32_hopper_reference
}.
Definition fp32_hopper_witness : fp32_sealed_hopper_witness.
Proof. exact {|hopper_witness_value:=fp32_hopper_reference;hopper_witness_equation:=eq_refl|}. Qed.
Definition fp32_hopper_witness_word := hopper_witness_value fp32_hopper_witness.
Definition fp32_witness_hardware : fp32_hardware_functions :=
  {|hardware_ex2:=fp32_ex2_nearest;hardware_rcp:=fp32_rcp_nearest;hardware_lg2:=fp32_lg2_nearest;
    hardware_hopper_unary:=fp32_hopper_witness_word|}.

(** Bisection returns a word of [[lo, hi]] that satisfies [P] and whose
    predecessor does not, or that is [0]. *)
Theorem fp32_hw_first_spec : forall P fuel lo hi,
  0 <= lo <= hi -> hi - lo < 2 ^ Z.of_nat fuel -> P hi=true -> (lo=0 \/ P (lo - 1)=false) ->
  lo <= fp32_hw_first P fuel lo hi <= hi /\ P (fp32_hw_first P fuel lo hi)=true /\
  (fp32_hw_first P fuel lo hi=0 \/ P (fp32_hw_first P fuel lo hi - 1)=false).
Proof.
  intros P fuel;induction fuel as [|fuel IH];intros lo hi Range Width High Low.
  - cbn in Width|-*;assert (lo=hi) by lia;subst lo;split;[lia|split;assumption].
  - cbn [fp32_hw_first];rewrite Nat2Z.inj_succ,Z.pow_succ_r in Width by lia.
    destruct (lo <? hi) eqn:Less;
      [apply Z.ltb_lt in Less|apply Z.ltb_ge in Less;assert (lo=hi) by lia;subst lo;split;[lia|split;assumption]].
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat fuel) ltac:(lia) ltac:(lia)) as Positive.
    pose proof (Z.div_mod (lo + hi) 2 ltac:(lia)) as Split.
    pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia)) as Remainder.
    destruct (P ((lo + hi) / 2)) eqn:At.
    + destruct (IH lo ((lo + hi) / 2) ltac:(lia) ltac:(lia) At Low) as [Bounds Rest];split;[lia|exact Rest].
    + destruct (IH ((lo + hi) / 2 + 1) hi ltac:(lia) ltac:(lia) High
        ltac:(right;rewrite Z.add_simpl_r;exact At)) as [Bounds Rest];split;[lia|exact Rest].
Qed.

(** * Declared hardware FP32 arithmetic: the documented result sets of fixed PTX sequences.
    [fp32-exp-hw/v1] is [mul.rn.f32] by [0x3fb8aa3b] (log2 e rounded to FP32)
    followed by [ex2.approx.f32]; [fp32-div-hw/v1] is [rcp.approx.f32] of the
    divisor followed by [mul.rn.f32] by the numerator; [fp32-log-hw/v1] (#373)
    is [lg2.approx.f32] followed by [mul.rn.f32] by [0x3f317218] (ln 2 rounded
    to FP32). None uses [.ftz].

    This module defines, in exact integer arithmetic and without any
    assumption, the result sets that the PTX ISA 8.3 statements permit for the
    three instructions. The source semantics uses the instruction functions of
    a hardware model (spec/target/HardwareArithmetic.v); the hypothesis
    [fp32_hardware_documented] states that their results lie in these sets.
    The real-valued reading of the statements and the accuracy bounds are in
    spec/numerics. *)
From Stdlib Require Import ZArith.ZArith Strings.String Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingResult FloatingCompute FloatingApproxSoftware FloatingErfSoftware FloatingErfHardware.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Inductive fp32_hopper_unary := HopperFP32Tanh | HopperFP32Rsqrt.
Inductive floating_hardware_algorithm :=
  HardwareFP32ExpV1 | HardwareFP32LogV1 | HardwareFP32ErfV1
  | HardwareFP32HopperUnary (instruction:fp32_hopper_unary).
Definition fp32_hopper_unary_profile instruction := match instruction with
  | HopperFP32Tanh=>"h100-tanh-fp32/v1"
  | HopperFP32Rsqrt=>"h100-rsqrt-fp32-positive-normal/v1" end.
Definition fp32_hopper_unary_source instruction := match instruction with
  | HopperFP32Tanh=>"math.tanh" | HopperFP32Rsqrt=>"math.rsqrt" end.
Definition fp32_hopper_unary_ptx instruction := match instruction with
  | HopperFP32Tanh=>"tanh.approx.f32" | HopperFP32Rsqrt=>"rsqrt.approx.f32" end.
Inductive floating_hardware_binary_algorithm := HardwareFP32DivV1.
Definition floating_hardware_profile algorithm := match algorithm with
  | HardwareFP32ExpV1=>"fp32-exp-hw/v1" | HardwareFP32LogV1=>"fp32-log-hw/v1"
  | HardwareFP32ErfV1=>fp32_erf_hw_profile
  | HardwareFP32HopperUnary instruction=>fp32_hopper_unary_profile instruction end.
Definition floating_hardware_binary_profile (_:floating_hardware_binary_algorithm) := "fp32-div-hw/v1".

(** FP32 words used below. *)
Definition fp32_hw_log2e := 1069066811.         (* 0x3fb8aa3b = 1.44269502162933349609375 *)
Definition fp32_hw_one := 1065353216.           (* 0x3f800000 *)
Definition fp32_hw_positive_infinity := 2139095040.  (* 0x7f800000 *)
Definition fp32_hw_negative_infinity := 4286578688.  (* 0xff800000 *)
Definition fp32_hw_negative_zero := 2147483648.      (* 0x80000000 *)
Definition fp32_hw_ln2 := 1060205080.                (* 0x3f317218 = 0.693147182464599609375 *)

(** Exact pieces of a word: a finite value is [(-1)^sign * magnitude * 2^scale]. *)
Definition fp32_hw_class raw := floating_classify Binary32 (floating_unpack Binary32 raw).
Definition fp32_hw_negative raw := floating_sign (floating_unpack Binary32 raw).
Definition fp32_hw_magnitude raw :=
  let fields := floating_unpack Binary32 raw in
  if floating_exponent fields =? 0 then floating_fraction fields else floating_fraction fields + 2 ^ 23.
Definition fp32_hw_scale raw :=
  let fields := floating_unpack Binary32 raw in
  if floating_exponent fields =? 0 then -149 else floating_exponent fields - 150.
Definition fp32_hw_signed raw := if fp32_hw_negative raw then - fp32_hw_magnitude raw else fp32_hw_magnitude raw.
(** A finite value in units of [2^-149] (an integer, since every scale is at least -149). *)
Definition fp32_hw_units raw := fp32_hw_magnitude raw * 2 ^ (fp32_hw_scale raw + 149).
(** A finite value [t] is [power / 2^root]. *)
Definition fp32_hw_root raw := Z.max 0 (- fp32_hw_scale raw).
Definition fp32_hw_power raw := fp32_hw_signed raw * 2 ^ Z.max 0 (fp32_hw_scale raw).

(** [numerator/denominator <= 2^(power/2^root)], for a positive denominator,
    stated without real numbers by raising both sides to the power [2^root]. *)
Definition hw_pow2_at_least power root numerator denominator : Prop :=
  numerator <= 0 \/
  numerator ^ (2 ^ root) * 2 ^ Z.max 0 (- power) <= denominator ^ (2 ^ root) * 2 ^ Z.max 0 power.
(** [2^(power/2^root) <= numerator/denominator], for a positive denominator. *)
Definition hw_pow2_at_most power root numerator denominator : Prop :=
  0 < numerator /\
  denominator ^ (2 ^ root) * 2 ^ Z.max 0 power <= numerator ^ (2 ^ root) * 2 ^ Z.max 0 (- power).

(** The relative allowance of [ex2.approx.f32]: the documented [2^-22.5],
    rounded up to [fp32_ex2_relative_numerator / 2^46]. *)
Definition fp32_ex2_relative_numerator := 11863284.

(** Permitted [ex2.approx.f32] results (PTX ISA 8.3, section 9.7.3.21, without [.ftz]):
    - NaN gives a NaN; [-inf] gives [+0]; [+inf] gives [+inf];
    - both zeros and every subnormal input give exactly [+1];
    - a normal input [t] gives a result with a clear sign bit that is either
      finite with [|y - 2^t| <= e * 2^t + 2^-147], or [+inf] with
      [2^t * (1 + e) >= 2^128], where [e = fp32_ex2_relative_numerator / 2^46].
    The finite case is the conjunction
    [(y - 2^-147) / (1 + e) <= 2^t] and [2^t <= (y + 2^-147) / (1 - e)]. *)
Definition fp32_ex2_approx_permitted t y : Prop :=
  floating_raw_valid Binary32 t /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class t with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>y=(if fp32_hw_negative t then 0 else fp32_hw_positive_infinity)
  | FloatingZero | FloatingSubnormal=>y=fp32_hw_one
  | FloatingNormal=>fp32_hw_negative y=false /\
    match fp32_hw_class y with
    | FloatingNaN=>False
    | FloatingInfinity=>hw_pow2_at_least (fp32_hw_power t) (fp32_hw_root t)
        (2 ^ 174) (2 ^ 46 + fp32_ex2_relative_numerator)
    | FloatingZero | FloatingSubnormal | FloatingNormal=>
      hw_pow2_at_least (fp32_hw_power t) (fp32_hw_root t)
        ((fp32_hw_units y - 4) * 2 ^ 46) ((2 ^ 46 + fp32_ex2_relative_numerator) * 2 ^ 149) /\
      hw_pow2_at_most (fp32_hw_power t) (fp32_hw_root t)
        ((fp32_hw_units y + 4) * 2 ^ 46) ((2 ^ 46 - fp32_ex2_relative_numerator) * 2 ^ 149)
    end
  end.

(** Permitted [rcp.approx.f32] results (PTX ISA 8.3, section 9.7.3.13, without [.ftz]):
    - NaN gives a NaN; [+-inf] gives [+-0]; [+-0] gives [+-inf];
    - a finite nonzero [b] with [2^e <= |b| < 2^(e+1)] gives a result of the
      sign of [b] that is either finite with [|r - 1/b| <= 2^(-23-e) + 2^-149],
      or, for a subnormal [b] only, the infinity of that sign.
    The finite case is stated multiplied by [|b| * 2^300]. *)
Definition fp32_rcp_approx_permitted b r : Prop :=
  floating_raw_valid Binary32 b /\ floating_raw_valid Binary32 r /\
  match fp32_hw_class b with
  | FloatingNaN=>fp32_hw_class r=FloatingNaN
  | FloatingInfinity=>r=(if fp32_hw_negative b then fp32_hw_negative_zero else 0)
  | FloatingZero=>r=(if fp32_hw_negative b then fp32_hw_negative_infinity else fp32_hw_positive_infinity)
  | FloatingSubnormal | FloatingNormal=>fp32_hw_negative r=fp32_hw_negative b /\
    match fp32_hw_class r with
    | FloatingNaN=>False
    | FloatingInfinity=>fp32_hw_class b=FloatingSubnormal
    | FloatingZero | FloatingSubnormal | FloatingNormal=>
      Z.abs (fp32_hw_magnitude r * fp32_hw_magnitude b * 2 ^ (fp32_hw_scale r + fp32_hw_scale b + 300) - 2 ^ 300) <=
        fp32_hw_magnitude b * 2 ^ (277 - Z.log2 (fp32_hw_magnitude b)) +
        fp32_hw_magnitude b * 2 ^ (fp32_hw_scale b + 151)
    end
  end.

(** ** [lg2.approx.f32] (#373)
    The signed value of a finite word in units of [2^-149], and the binade [E]
    of a finite nonzero word, [2^E <= |a| < 2^(E+1)]. *)
Definition fp32_hw_signed_units raw := if fp32_hw_negative raw then - fp32_hw_units raw else fp32_hw_units raw.
Definition fp32_lg2_binade raw := Z.log2 (fp32_hw_magnitude raw) + fp32_hw_scale raw.
(** The absolute allowance of [lg2.approx.f32] on [1 <= a < 2]: the documented
    [2^-22.6], read as stated to one decimal (at most [2^-22.55]), rounded up
    to [fp32_lg2_absolute_numerator / 2^46]. Outside that binade the allowance
    grows by [2^-22] per binade: [A + 2^-22 |E|], in units of [2^-149]. *)
Definition fp32_lg2_absolute_numerator := 11459177.
Definition fp32_lg2_allowance_units a := fp32_lg2_absolute_numerator * 2 ^ 103 + Z.abs (fp32_lg2_binade a) * 2 ^ 127.
(** [|y - log2 a| <= A + 2^-22 |E|] for a positive finite [a] and a finite [y],
    stated without real numbers: [2^(y - D) <= a <= 2^(y + D)]. *)
Definition fp32_lg2_within a y : Prop :=
  hw_pow2_at_most (fp32_hw_signed_units y - fp32_lg2_allowance_units a) 149 (fp32_hw_units a) (2 ^ 149) /\
  hw_pow2_at_least (fp32_hw_signed_units y + fp32_lg2_allowance_units a) 149 (fp32_hw_units a) (2 ^ 149).
(** Permitted [lg2.approx.f32] results (PTX ISA 8.3, section 9.7.3.20, without [.ftz]):
    - NaN gives a NaN; [+inf] gives [+inf]; both zeros give [-inf];
    - [-inf] and every negative normal input give a NaN;
    - a negative subnormal input gives [-inf] (the table) or a NaN;
    - a positive subnormal input gives [-inf] (the table) or, since subnormal
      inputs are supported, a finite result within the allowance;
    - a positive normal input [a] gives a finite [y] with
      [|y - log2 a| <= A + 2^-22 |E|]. *)
Definition fp32_lg2_approx_permitted a y : Prop :=
  floating_raw_valid Binary32 a /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class a with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>if fp32_hw_negative a then fp32_hw_class y=FloatingNaN else y=fp32_hw_positive_infinity
  | FloatingZero=>y=fp32_hw_negative_infinity
  | FloatingSubnormal=>if fp32_hw_negative a then y=fp32_hw_negative_infinity \/ fp32_hw_class y=FloatingNaN
    else y=fp32_hw_negative_infinity \/
      match fp32_hw_class y with FloatingNaN | FloatingInfinity=>False | _=>fp32_lg2_within a y end
  | FloatingNormal=>if fp32_hw_negative a then fp32_hw_class y=FloatingNaN
    else match fp32_hw_class y with FloatingNaN | FloatingInfinity=>False | _=>fp32_lg2_within a y end
  end.

(** Source result sets. The exponential multiplies by [fp32_hw_log2e] with the
    strict nearest-even product, whose result may be any member of its NaN
    class, then applies [ex2.approx.f32]. The division takes a permitted
    reciprocal and multiplies the numerator by it with the strict product. *)
Definition fp32_exp_hw_permitted x y : Prop :=
  exists t actual,floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e=Some t /\
    floating_result_equiv Binary32 t actual /\ fp32_ex2_approx_permitted actual y.
Definition fp32_div_hw_permitted a b y : Prop :=
  exists r q,fp32_rcp_approx_permitted b r /\
    floating_compute_binary Binary32 NearestEven ComputeMultiply a r=Some q /\ floating_result_equiv Binary32 q y.
(** The logarithm takes a permitted [lg2.approx.f32] result and multiplies it by
    [fp32_hw_ln2] with the strict product, whose result may be any member of
    its NaN class. *)
Definition fp32_log_hw_permitted x y : Prop :=
  exists t q,fp32_lg2_approx_permitted x t /\
    floating_compute_binary Binary32 NearestEven ComputeMultiply t fp32_hw_ln2=Some q /\ floating_result_equiv Binary32 q y.

(** The correctly rounded reciprocal followed by the strict product. Its
    reciprocal is a permitted [rcp.approx.f32] result
    (FloatingHardwareBound.hw_correct_reciprocal_permitted); it is one of the
    witnesses of the consistency lemma for the hardware axioms. *)
Definition fp32_div_hw_reference a b :=
  match floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one b with
  | Some r=>floating_compute_binary Binary32 NearestEven ComputeMultiply a r
  | None=>None end.
Definition fp32_erf_hw_permitted x y :=
 if erh_middle x then floating_raw_valid Binary32 x /\
   exists e, fp32_exp_hw_permitted (erh_argument x) e /\ y = erh_signed x e
 else fp32_erf_approx x = Some y.

Lemma fp32_erf_hw_permitted_valid : forall x y, fp32_erf_hw_permitted x y -> floating_raw_valid Binary32 y.
Proof.
 intros x y. unfold fp32_erf_hw_permitted. destruct (erh_middle x).
 - intros [_ [e [_ ->]]]. apply fp32_word_wrap_valid.
 - apply fp32_erf_approx_valid.
Qed.

Theorem fp32_erf_hw_compute_with_permitted : forall f x y,
 (forall a e, f a=Some e -> fp32_exp_hw_permitted a e) ->
 fp32_erf_hw_compute_with f x=Some y -> fp32_erf_hw_permitted x y.
Proof.
 intros f x y Exp. unfold fp32_erf_hw_compute_with,fp32_erf_hw_permitted.
 destruct (erh_middle x);[|trivial].
 destruct (floating_raw_validb Binary32 x) eqn:Valid;[|discriminate].
 destruct (f (erh_argument x)) as [e|] eqn:Computed;[|discriminate].
 intros [= <-]. split;[apply floating_raw_validb_spec;exact Valid|].
 exists e;split;[apply Exp;exact Computed|reflexivity].
Qed.

(** Generic permitted sets. The Hopper unary bounds use separate, target-specific
    premises, so the generic model guarantees only valid register words for them. *)
Definition floating_hardware_unary_permitted algorithm := match algorithm with
  | HardwareFP32ExpV1=>fp32_exp_hw_permitted | HardwareFP32LogV1=>fp32_log_hw_permitted
  | HardwareFP32ErfV1=>fp32_erf_hw_permitted
  | HardwareFP32HopperUnary _=>fun x y=>floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y end.
Definition floating_hardware_binary_permitted (_:floating_hardware_binary_algorithm) := fp32_div_hw_permitted.
Lemma fp32_hw_one_valid : floating_raw_valid Binary32 fp32_hw_one.
Proof. unfold floating_raw_valid,fp32_hw_one;cbn;lia. Qed.
Lemma fp32_hw_one_equiv : floating_result_equiv Binary32 fp32_hw_one fp32_hw_one.
Proof. split;[exact fp32_hw_one_valid|split;[exact fp32_hw_one_valid|left;reflexivity]]. Qed.

(** Every permitted result is a valid FP32 word. *)
Theorem fp32_ex2_approx_permitted_valid : forall t y,
  fp32_ex2_approx_permitted t y -> floating_raw_valid Binary32 y.
Proof. intros t y [_ [Valid _]];exact Valid. Qed.
Theorem fp32_rcp_approx_permitted_valid : forall b r,
  fp32_rcp_approx_permitted b r -> floating_raw_valid Binary32 r.
Proof. intros b r [_ [Valid _]];exact Valid. Qed.
Theorem fp32_lg2_approx_permitted_valid : forall a y,
  fp32_lg2_approx_permitted a y -> floating_raw_valid Binary32 y.
Proof. intros a y [_ [Valid _]];exact Valid. Qed.
Theorem floating_hardware_unary_permitted_valid : forall algorithm x y,
  floating_hardware_unary_permitted algorithm x y -> floating_raw_valid Binary32 y.
Proof.
  intros [] x y.
  - intros [t [actual [_ [_ Permitted]]]];eapply fp32_ex2_approx_permitted_valid;exact Permitted.
  - intros [t [q [_ [_ [_ [Valid _]]]]]];exact Valid.
  - apply fp32_erf_hw_permitted_valid.
  - intros [_ Valid];exact Valid.
Qed.
Theorem floating_hardware_binary_permitted_valid : forall algorithm a b y,
  floating_hardware_binary_permitted algorithm a b y -> floating_raw_valid Binary32 y.
Proof. intros [] a b y [r [q [_ [_ [_ [Valid _]]]]]];exact Valid. Qed.

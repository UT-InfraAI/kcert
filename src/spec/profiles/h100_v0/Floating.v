(** * H100 scalar FP16, BF16 and FP32 capability data, with explicit conformance premises (#577).
    FP8 (#1549): [cvt.f16x2.{e4m3x2,e5m2x2}] widening and
    [cvt.rn.satfinite.{e4m3x2,e5m2x2}.f32] narrowing (sm_89+); no FP8 arithmetic.
    The same declared modes as the A100 instance: PTX ISA 8.0 gives sm_90a the
    sm_80 rounding modes, conversions and paired FP16 arithmetic. *)
From Stdlib Require Import Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingOps RuntimeTypes.
From Kcert.Spec.target Require Import Floating.
Definition h100_floating_rounding rounding := match rounding with
  | NearestEven | TowardZero | TowardNegative | TowardPositive=>true | NearestAway=>false end.
Definition h100_floating_arithmetic_mode format rounding := match format with
  | Binary16 | BFloat16=>match rounding with NearestEven=>true | _=>false end
  | Binary32=>h100_floating_rounding rounding
  | Float8E5M2 | Float8E4M3FN=>false end.
Definition h100_floating_conversion_width width := match width with W1=>false | _=>true end.
Definition h100_floating_unary_mode format (_:floating_compute_unary_operation) mode :=
  match format,mode with Binary32,NearestEven=>true | _,_=>false end.
Definition h100_floating_capabilities : floating_capabilities :=
  {|floating_format_supported:=fun _=>true;
    floating_arithmetic_mode_supported:=h100_floating_arithmetic_mode;
    floating_narrowing_mode_supported:=h100_floating_rounding;
    floating_integer_mode_supported:=fun format mode=>negb (floating_format_eqb format BFloat16) && h100_floating_rounding mode;
    floating_conversion_width_supported:=h100_floating_conversion_width;
    floating_unary_mode_supported:=h100_floating_unary_mode;
    floating_packed_half_supported:=true;
    floating_bf16_binary_supported:=true;
    floating_bf16_fma_supported:=true;floating_bf16_conversion_supported:=true;
    floating_fp8_extend_supported:=true;floating_fp8_truncate_supported:=true;
    floating_hardware_approx_supported:=true;floating_hopper_unary_supported:=true|}.
Theorem h100_half_arithmetic_nearest_even : forall mode,
  h100_floating_arithmetic_mode Binary16 mode=true <-> mode=NearestEven.
Proof. destruct mode;cbn;split;intros H;try discriminate;reflexivity. Qed.
Theorem h100_single_arithmetic_rounding : forall mode,
  h100_floating_arithmetic_mode Binary32 mode=true <-> mode<>NearestAway.
Proof. destruct mode;cbn;split;intros H;try discriminate;congruence. Qed.
Theorem h100_round_nearest_away_excluded : forall format operation,
  floating_operation_supported h100_floating_capabilities (FloatBinary format NearestAway operation)=false.
Proof. destruct format,operation;reflexivity. Qed.
Theorem h100_i1_conversion_excluded : forall format signed mode,
  floating_operation_supported h100_floating_capabilities (FloatFromInteger signed W1 format mode)=false /\
  floating_operation_supported h100_floating_capabilities (FloatToInteger format signed W1)=false.
Proof. destruct format;split;reflexivity. Qed.
Theorem h100_floating_native_typed : forall native iw operation args actual,
  floating_instruction_refinement h100_floating_capabilities native ->
  floating_operation_supported h100_floating_capabilities operation=true -> floating_operation_defined iw operation args ->
  native iw operation args actual -> runtime_binding_check iw (floating_operation_result operation) actual=true.
Proof. intros;eapply supported_floating_instruction_typed;eauto. Qed.

Theorem h100_packed_half_arithmetic_enabled:floating_packed_half_enabled h100_floating_capabilities=true.
Proof. reflexivity. Qed.

Theorem h100_half_division_excluded : forall mode,
  floating_operation_supported h100_floating_capabilities (FloatBinary Binary16 mode ComputeDivide)=false.
Proof. reflexivity. Qed.
Theorem h100_half_subtraction_nearest_even : forall mode,
  floating_operation_supported h100_floating_capabilities (FloatBinary Binary16 mode ComputeSubtract)=true <->
    mode=NearestEven.
Proof. destruct mode;cbn;split;intros H;try discriminate;reflexivity. Qed.
Theorem h100_single_subtraction_rounding : forall mode,
  floating_operation_supported h100_floating_capabilities (FloatBinary Binary32 mode ComputeSubtract)=true <->
    mode<>NearestAway.
Proof. destruct mode;cbn;split;intros H;try discriminate;try congruence;reflexivity. Qed.

Theorem h100_single_sqrt_nearest_even :
  floating_operation_supported h100_floating_capabilities (FloatUnary Binary32 NearestEven ComputeSqrt)=true.
Proof. reflexivity. Qed.
Theorem h100_sqrt_supported_scope : forall format rounding,
  floating_operation_supported h100_floating_capabilities (FloatUnary format rounding ComputeSqrt)=true <->
    format=Binary32 /\ rounding=NearestEven.
Proof. destruct format,rounding;cbn;split;intros H;try discriminate;intuition discriminate. Qed.

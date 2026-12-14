(** * Portable floating-point capabilities and instruction refinement premises. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingOps FloatingHardware RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
Import ListNotations.
Record floating_capabilities := {
  floating_format_supported : floating_format -> bool;
  floating_arithmetic_mode_supported : floating_format -> floating_rounding -> bool;
  floating_narrowing_mode_supported : floating_rounding -> bool;
  floating_integer_mode_supported : floating_format -> floating_rounding -> bool;
  floating_conversion_width_supported : integer_width -> bool;
  floating_unary_mode_supported : floating_format -> floating_compute_unary_operation -> floating_rounding -> bool;
  floating_packed_half_supported : bool;
  floating_bf16_binary_supported : bool;
  floating_bf16_fma_supported : bool;
  floating_bf16_conversion_supported : bool;
  (** FP8 values are storage and conversion operands only; no scalar FP8
      arithmetic, comparison or integer conversion is declared. Widening
      from FP8 is exact (RNE, no saturation); narrowing to FP8 is RNE with
      [satfinite] saturation, the only mode [cvt] provides. *)
  floating_fp8_extend_supported : bool;
  floating_fp8_truncate_supported : bool;
  (** The target declares [ex2.approx.f32] and [rcp.approx.f32] (non-[.ftz]).
      Their results are governed by the separate device premise of
      spec/target/HardwareArithmetic.v, never by this flag. *)
  floating_hardware_approx_supported : bool;
  floating_hopper_unary_supported : bool;
}.
Definition floating_hardware_unary_supported capabilities algorithm :=
  floating_hardware_approx_supported capabilities &&
  match algorithm with
  | HardwareFP32HopperUnary _=>floating_hopper_unary_supported capabilities
  | _=>true end.
Definition floating_format_arithmeticb format := negb (floating_format_fp8b format).
Definition floating_fp8_conversion_pairb source destination :=
  match source,destination with
  | (Binary32 | Binary16 | BFloat16),(Float8E5M2 | Float8E4M3FN)
  | (Float8E5M2 | Float8E4M3FN),(Binary32 | Binary16 | BFloat16) => true
  | _,_ => false end.
Definition floating_operation_supported capabilities operation :=
  match operation with
  | FloatConstant format _ | FloatSelect format => floating_format_supported capabilities format
  | FloatCompare format _ => floating_format_arithmeticb format && floating_format_supported capabilities format
  | FloatBinary format rounding code => floating_compute_binary_supported format code &&
      floating_format_supported capabilities format && floating_arithmetic_mode_supported capabilities format rounding &&
      (if floating_format_eqb format BFloat16 then floating_bf16_binary_supported capabilities else true)
  | FloatUnary format rounding code => floating_compute_unary_supported format code &&
      floating_format_supported capabilities format && floating_unary_mode_supported capabilities format code rounding
  | FloatFMA format rounding => floating_format_arithmeticb format &&
      floating_format_supported capabilities format && floating_arithmetic_mode_supported capabilities format rounding &&
      (if floating_format_eqb format BFloat16 then floating_bf16_fma_supported capabilities else true)
  | FloatExtend=>floating_format_supported capabilities Binary16 && floating_format_supported capabilities Binary32
  | FloatTruncate rounding=>floating_format_supported capabilities Binary16 && floating_format_supported capabilities Binary32 &&
      floating_narrowing_mode_supported capabilities rounding
  | FloatConvert source destination NearestEven false=>
      match source,destination with
      | BFloat16,Binary32 | Binary32,BFloat16=>
          floating_bf16_conversion_supported capabilities &&
          floating_format_supported capabilities source && floating_format_supported capabilities destination
      | _,_=>floating_fp8_conversion_pairb source destination && negb (floating_format_arithmeticb source) &&
          floating_fp8_extend_supported capabilities &&
          floating_format_supported capabilities source && floating_format_supported capabilities destination end
  | FloatConvert source destination NearestEven true=>
      floating_fp8_conversion_pairb source destination && floating_format_arithmeticb source &&
      floating_fp8_truncate_supported capabilities &&
      floating_format_supported capabilities source && floating_format_supported capabilities destination
  | FloatConvert _ _ _ _=>false
  | FloatFromInteger _ width format rounding=>floating_format_arithmeticb format && floating_format_supported capabilities format &&
      floating_conversion_width_supported capabilities width && floating_integer_mode_supported capabilities format rounding
  | FloatToInteger format _ width=>floating_format_arithmeticb format && floating_format_supported capabilities format && floating_conversion_width_supported capabilities width && negb (floating_format_eqb format BFloat16)
  | FloatBitcast _ format=>floating_format_supported capabilities format
  | FloatSoftwareUnary _ | FloatSoftwareBinary _ | FloatGuardedSoftwareUnary _=>floating_format_supported capabilities Binary32 &&
      floating_arithmetic_mode_supported capabilities Binary32 NearestEven
  | FloatHardwareUnary algorithm=>floating_hardware_unary_supported capabilities algorithm &&
      floating_format_supported capabilities Binary32 && floating_arithmetic_mode_supported capabilities Binary32 NearestEven
  | FloatHardwareBinary _=>floating_hardware_approx_supported capabilities &&
      floating_format_supported capabilities Binary32 && floating_arithmetic_mode_supported capabilities Binary32 NearestEven
  end.
Definition numerical_runtime_type_supported capabilities ty := match ty with
  | FloatingType format | FloatingMemrefType format _=>match capabilities with
      Some supported=>floating_format_supported supported format | None=>false end
  | _=>true end.
Fixpoint numerical_region_supported capabilities region := match region with
  | RegionEnd _ _=>true
  | RegionDo instruction next=>numerical_instruction_supported capabilities instruction && numerical_region_supported capabilities next
  end
with numerical_instruction_supported capabilities instruction := match instruction with
  | FloatingInstruction _ operation _=>match capabilities with Some supported=>floating_operation_supported supported operation | None=>false end
  | IfInstruction _ _ types yes no=>forallb (numerical_runtime_type_supported capabilities) types &&
      numerical_region_supported capabilities yes && numerical_region_supported capabilities no
  | ForInstruction _ _ _ _ _ _ _ types body=>forallb (numerical_runtime_type_supported capabilities) types && numerical_region_supported capabilities body
  | _=>true end.
Definition runtime_scalar_defined binding := match binding with
  | ScalarBinding (Bits _ _) | FloatingBinding (FloatBits _ _)=>True | _=>False end.
Definition floating_operation_defined iw operation args :=
  exists result,eval_floating iw operation args=Returned result /\ runtime_scalar_defined result.
Definition floating_instruction_refinement capabilities
    (native:index_width->floating_operation->list runtime_binding->runtime_binding->Prop) :=
  forall iw operation args actual,
    floating_operation_supported capabilities operation=true -> floating_operation_defined iw operation args ->
    native iw operation args actual -> floating_operation_outcome iw operation args actual.
(** The same premise for a hardware model [hw] (#370): the declared hardware
    operations are defined and refined with [hw]. *)
Definition floating_operation_defined_in hw iw operation args :=
  exists result,eval_floating_in hw iw operation args=Returned result /\ runtime_scalar_defined result.
Definition floating_instruction_refinement_in hw capabilities
    (native:index_width->floating_operation->list runtime_binding->runtime_binding->Prop) :=
  forall iw operation args actual,
    floating_operation_supported capabilities operation=true -> floating_operation_defined_in hw iw operation args ->
    native iw operation args actual -> floating_operation_outcome_in hw iw operation args actual.
Theorem supported_floating_instruction_typed : forall capabilities native iw operation args actual,
  floating_instruction_refinement capabilities native -> floating_operation_supported capabilities operation=true ->
  floating_operation_defined iw operation args -> native iw operation args actual ->
  runtime_binding_check iw (floating_operation_result operation) actual=true.
Proof. intros;eapply floating_operation_outcome_typed;eauto. Qed.
Theorem integer_capability_excludes_floating_type : forall format constraints,
  numerical_runtime_type_supported None (FloatingType format)=false /\
  numerical_runtime_type_supported None (FloatingMemrefType format constraints)=false.
Proof. intros;split;reflexivity. Qed.
Theorem integer_capability_excludes_floating_instruction : forall id operation operands,
  numerical_instruction_supported None (FloatingInstruction id operation operands)=false.
Proof. reflexivity. Qed.
Theorem supported_region_next : forall capabilities instruction next,
  numerical_region_supported capabilities (RegionDo instruction next)=true ->
  numerical_instruction_supported capabilities instruction=true /\ numerical_region_supported capabilities next=true.
Proof. intros;apply Bool.andb_true_iff;exact H. Qed.

Definition floating_packed_half_enabled capabilities:=
 floating_packed_half_supported capabilities &&
 floating_operation_supported capabilities(FloatBinary Binary16 NearestEven ComputeAdd) &&
 floating_operation_supported capabilities(FloatBinary Binary16 NearestEven ComputeMultiply).
Theorem floating_packed_half_enabled_sound:forall capabilities,
 floating_packed_half_enabled capabilities=true->floating_packed_half_supported capabilities=true /\
 floating_operation_supported capabilities(FloatBinary Binary16 NearestEven ComputeAdd)=true /\
 floating_operation_supported capabilities(FloatBinary Binary16 NearestEven ComputeMultiply)=true.
Proof. intros capabilities Enabled;unfold floating_packed_half_enabled in Enabled;repeat rewrite Bool.andb_true_iff in Enabled;tauto. Qed.

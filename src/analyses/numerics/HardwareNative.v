(** * Native refinement of the printed hardware sequences under the explicit device premise.
    [fp32-exp-hw/v1] prints as [mul.rn.f32] by [0x3fb8aa3b] and one
    [ex2.approx.f32]; [fp32-div-hw/v1] prints as one [rcp.approx.f32] of the
    divisor and [mul.rn.f32] by the numerator; [fp32-log-hw/v1] (#373) prints
    as one [lg2.approx.f32] and [mul.rn.f32] by [0x3f317218]. The
    multiplications use the ordinary instruction premise. The approximate
    instructions use the device premise
    [a100_fp32_approx_instructions_conformance hw ex2 rcp lg2]: the device
    computes the hardware model [hw], and [hw] has the documented properties.
    Both premises appear as hypotheses below, and the source semantics is the
    one with the model [hw] ([floating_instruction_refinement_in hw]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingResult FloatingMode FloatingCompute FloatingOps
 FloatingHardware RuntimeBinding RuntimeTypes ExecutionOutcome.
From Kcert.Spec.target Require Import Floating HardwareArithmetic.
From Kcert.Spec.profiles.h100_v0 Require Import ScalarEpilogueArithmetic.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.numerics Require Import SoftwareUnaryNative HardwareErfNative.
From Kcert.Spec.ir Require Import FloatingErfHardware FloatingErfSoftware FloatingSoftware.
Import ListNotations.
Local Open Scope Z_scope.

Notation fp32_hw_binding raw := (FloatingBinding (FloatBits Binary32 raw)) (only parsing).
(** One native run of a printed hardware sequence. *)
Definition hardware_sequence_native (ex2 rcp lg2:Z->Z->Prop)
 (native:index_width->floating_operation->list runtime_binding->runtime_binding->Prop)
 iw operation args actual : Prop :=
 match operation,args,actual with
 | FloatHardwareUnary HardwareFP32ExpV1,[FloatingBinding (FloatBits Binary32 x)],FloatingBinding (FloatBits Binary32 y)=>
   exists t,native iw (FloatBinary Binary32 NearestEven ComputeMultiply) [fp32_hw_binding x;fp32_hw_binding fp32_hw_log2e]
     (fp32_hw_binding t) /\ ex2 t y
 | FloatHardwareUnary HardwareFP32ErfV1,[FloatingBinding (FloatBits Binary32 x)],_=>
   if erh_middle x then match actual with
   | FloatingBinding (FloatBits Binary32 y)=>erh_native_middle ex2 x y | _=>False end
   else software_erfa_macro_execution iw [fp32_hw_binding x] actual
 | FloatHardwareUnary HardwareFP32LogV1,[FloatingBinding (FloatBits Binary32 x)],_=>
   exists t,lg2 x t /\ native iw (FloatBinary Binary32 NearestEven ComputeMultiply) [fp32_hw_binding t;fp32_hw_binding fp32_hw_ln2] actual
 | FloatHardwareBinary HardwareFP32DivV1,[FloatingBinding (FloatBits Binary32 a);FloatingBinding (FloatBits Binary32 b)],_=>
   exists r,rcp b r /\ native iw (FloatBinary Binary32 NearestEven ComputeMultiply) [fp32_hw_binding a;fp32_hw_binding r] actual
 | _,_,_=>False end.
(** Every native instruction: hardware sequences, declared software expansions, and ordinary instructions. *)
Definition hardware_floating_native ex2 rcp lg2 native iw operation args actual : Prop :=
 match operation with
 | FloatHardwareUnary _ | FloatHardwareBinary _=>hardware_sequence_native ex2 rcp lg2 (ordinary_floating_native native) iw operation args actual
 | _=>expanded_software_floating_native native iw operation args actual end.

Lemma hardware_multiply_supported : forall capabilities operation,
 match operation with FloatHardwareUnary _ | FloatHardwareBinary _=>True | _=>False end ->
 floating_operation_supported capabilities operation=true ->
 floating_operation_supported capabilities (FloatBinary Binary32 NearestEven ComputeMultiply)=true.
Proof.
 intros capabilities operation Hardware Supported;destruct operation;try contradiction;
  cbn [floating_operation_supported] in Supported|-*;repeat rewrite Bool.andb_true_iff in Supported;
  destruct Supported as [[_ Format] Mode];rewrite Format,Mode;reflexivity.
Qed.
Lemma hardware_multiply_defined : forall iw first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 exists result,floating_compute_binary Binary32 NearestEven ComputeMultiply first second=Some result /\
 floating_operation_defined iw (FloatBinary Binary32 NearestEven ComputeMultiply) [fp32_hw_binding first;fp32_hw_binding second].
Proof.
 intros iw first second First Second.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply first second First Second) as [result Computed].
 exists result;split;[exact Computed|].
 exists (fp32_hw_binding result);split;[apply eval_floating_binary_bits;assumption|exact I].
Qed.
Lemma hardware_multiply_outcome : forall iw first second actual,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 floating_operation_outcome iw (FloatBinary Binary32 NearestEven ComputeMultiply) [fp32_hw_binding first;fp32_hw_binding second] actual ->
 exists reference raw,floating_compute_binary Binary32 NearestEven ComputeMultiply first second=Some reference /\
 actual=fp32_hw_binding raw /\ floating_result_equiv Binary32 reference raw.
Proof.
 intros iw first second actual First Second [reference [Eval Result]].
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply first second First Second) as [expected Computed].
 rewrite (eval_floating_binary_bits iw Binary32 NearestEven ComputeMultiply first second expected First Second Computed) in Eval.
 injection Eval as <-;cbn [floating_operation_arithmetic] in Result.
 destruct actual as [integer|view|[format raw|format]|format view];cbn [floating_binding_result] in Result;
  try discriminate;try contradiction.
 destruct Result as [<- Related];exists expected,raw;split;[exact Computed|split;[reflexivity|exact Related]].
Qed.
Lemma hardware_operand_valid : forall hw iw operation args,
 floating_operation_defined_in hw iw operation args ->
 runtime_arguments_valid iw (floating_operation_operands operation) args.
Proof. intros hw iw operation args [result [Eval _]];exact (proj2 (eval_floating_in_requires_checked_inputs _ _ _ _ _ Eval)). Qed.

Lemma hardware_poison_undefined : forall hw iw operation args,
 floating_operation_hardware operation=true -> floating_operation_defined_in hw iw operation args ->
 eval_floating_hardware_payload hw operation args<>Returned (floating_operation_poison operation).
Proof.
 intros hw iw operation args Hardware [result [Eval Scalar]] Payload.
 destruct operation;try discriminate;cbn [eval_floating_in] in Eval;unfold eval_floating_hardware in Eval;
  (destruct (_ && _);[|discriminate]);rewrite Payload in Eval;cbn [bind_execution] in Eval;
  (destruct (runtime_binding_check _ _ _);[|discriminate]);
  injection Eval as <-;unfold floating_operation_poison in Scalar;cbn in Scalar;contradiction.
Qed.
Lemma hardware_unary_defined_bits : forall hw iw algorithm args,
 floating_operation_defined_in hw iw (FloatHardwareUnary algorithm) args ->
 exists x,args=[fp32_hw_binding x] /\ floating_raw_valid Binary32 x.
Proof.
 intros hw iw algorithm args Defined.
 pose proof (hardware_operand_valid _ _ _ _ Defined) as Valid.
 inversion Valid as [|? x ? rest X Rest];subst;inversion Rest;subst.
 destruct x as [integer|view|[format raw|format]|format view];cbn in X;try discriminate.
 - apply Bool.andb_true_iff in X as [Format RawValid];apply floating_format_eqb_spec in Format;subst format.
   exists raw;split;[reflexivity|apply floating_raw_validb_spec;exact RawValid].
 - exfalso;apply (hardware_poison_undefined hw iw (FloatHardwareUnary algorithm) _ eq_refl Defined);reflexivity.
Qed.
Lemma hardware_binary_defined_bits : forall hw iw algorithm args,
 floating_operation_defined_in hw iw (FloatHardwareBinary algorithm) args ->
 exists a b,args=[fp32_hw_binding a;fp32_hw_binding b] /\ floating_raw_valid Binary32 a /\ floating_raw_valid Binary32 b.
Proof.
 intros hw iw algorithm args Defined.
 pose proof (hardware_operand_valid _ _ _ _ Defined) as Valid.
 inversion Valid as [|? a ? rest A Rest];subst;inversion Rest as [|? b ? tail B Tail];subst;inversion Tail;subst.
 destruct a as [integer|view|[format first|format]|format view];cbn in A;try discriminate;
 destruct b as [integer'|view'|[format' second|format']|format' view'];cbn in B;try discriminate;
 try (exfalso;apply (hardware_poison_undefined hw iw (FloatHardwareBinary algorithm) _ eq_refl Defined);reflexivity).
 apply Bool.andb_true_iff in A as [Format FirstValid];apply floating_format_eqb_spec in Format;subst format.
 apply Bool.andb_true_iff in B as [Format SecondValid];apply floating_format_eqb_spec in Format;subst format'.
 exists first,second;split;[reflexivity|split;apply floating_raw_validb_spec;assumption].
Qed.

(** Under the device premise and the ordinary premise, every native result of
    a hardware sequence is a numerical outcome of the declared operation. *)
Theorem hardware_sequence_native_outcome_at : forall capabilities native hw ex2 rcp lg2,
 fp32_approx_instructions_conformance hw ex2 rcp lg2 ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 forall iw operation args actual,
 match operation with FloatHardwareUnary _ | FloatHardwareBinary _=>True | _=>False end ->
 floating_operation_supported capabilities operation=true -> floating_operation_defined_in hw iw operation args ->
 hardware_sequence_native ex2 rcp lg2 (ordinary_floating_native native) iw operation args actual ->
 floating_operation_outcome_in hw iw operation args actual.
Proof.
 intros capabilities native hw ex2 rcp lg2 [Documented Device] Ordinary iw operation args actual Hardware Supported Defined Native.
 destruct operation;try contradiction.
 - destruct algorithm;destruct (hardware_unary_defined_bits _ _ _ _ Defined) as [raw [-> RawValid]].
   4:{ cbn [hardware_sequence_native] in Native;contradiction. }
   3:{ (* fp32-erf-hw/v1 *)
   cbn [hardware_sequence_native] in Native.
   destruct (floating_hardware_defined hw HardwareFP32ErfV1 raw RawValid) as [model [Model MV]].
   exists (fp32_hw_binding model);split.
   - apply eval_floating_in_hardware_checked_payload;[reflexivity|reflexivity| |
       cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Model;reflexivity|].
     + cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
         floating_value_validb floating_format_eqb];rewrite (proj2 (floating_raw_validb_spec _ _) RawValid);reflexivity.
     + cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
       rewrite (proj2 (floating_raw_validb_spec _ _) MV);reflexivity.
   - destruct (erh_middle raw) eqn:M.
     + destruct actual as [integer|view|[format y|format]|format view];try contradiction.
       destruct format;try contradiction.
       destruct (erh_native_middle_refines hw ex2 rcp lg2 (conj Documented Device) raw y RawValid M Native)
         as [ret [Computed Eq]]. change (fp32_erf_hw_compute hw raw=Some model) in Model.
       rewrite Model in Computed;injection Computed as <-. split;[reflexivity|exact Eq].
     + unfold floating_hardware_compute,fp32_erf_hw_compute,fp32_erf_hw_compute_with in Model;rewrite M in Model.
       destruct (erh_native_fallback_refines iw raw actual model RawValid M Model Native) as [y [-> Eq]].
       split;[reflexivity|exact Eq]. }
   2:{ (* fp32-log-hw/v1 *)
   cbn [hardware_sequence_native] in Native.
   destruct Native as [t [Lg2 Multiply]].
   pose proof (device_lg2_is_hw_lg2 _ _ _ _ Device raw t RawValid Lg2) as TSame.
   pose proof (proj1 (proj2 TSame)) as TValid.
   assert (L:floating_raw_valid Binary32 fp32_hw_ln2) by (unfold floating_raw_valid,fp32_hw_ln2;cbn;lia).
   destruct (hardware_multiply_defined iw t fp32_hw_ln2 TValid L) as [product [Product MulDefined]].
   pose proof (Ordinary iw _ _ _ (hardware_multiply_supported capabilities (FloatHardwareUnary HardwareFP32LogV1) I Supported)
     MulDefined Multiply) as MulOutcome.
   destruct (hardware_multiply_outcome iw t fp32_hw_ln2 _ TValid L MulOutcome) as [reference [y [Computed [-> Related]]]].
   destruct (floating_hardware_defined hw HardwareFP32LogV1 raw RawValid) as [model [Model ModelValid]].
   exists (fp32_hw_binding model);split.
   + apply eval_floating_in_hardware_checked_payload;[reflexivity|reflexivity| |
      cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Model;reflexivity|].
     * cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
         floating_value_validb floating_format_eqb];rewrite (proj2 (floating_raw_validb_spec _ _) RawValid);reflexivity.
     * cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
       rewrite (proj2 (floating_raw_validb_spec _ _) ModelValid);reflexivity.
   + cbn [floating_operation_arithmetic floating_binding_result];split;[reflexivity|].
     assert (LEquiv:floating_result_equiv Binary32 fp32_hw_ln2 fp32_hw_ln2) by (apply floating_result_equiv_refl;exact L).
     cbn [floating_hardware_compute] in Model;unfold fp32_log_hw_compute in Model.
     destruct (floating_nanb Binary32 raw) eqn:RawNaN.
     * injection Model as <-.
       (** A NaN input: the model's [lg2] result is a NaN, so are [t], the product and [y]. *)
       pose proof (hardware_lg2_documented _ Documented raw RawValid) as [_ [_ Permitted]].
       apply floating_nanb_spec in RawNaN;unfold floating_is_nan in RawNaN;fold (fp32_hw_class raw) in RawNaN.
       rewrite RawNaN in Permitted;unfold fp32_hw_class in Permitted;fold (floating_is_nan Binary32 (hardware_lg2 hw raw)) in Permitted.
       assert (TNaN:floating_is_nan Binary32 t) by exact (proj1 (floating_result_equiv_nan_class _ _ _ TSame) Permitted).
       assert (Canonical:floating_result_equiv Binary32 t fp32_hw_canonical_nan).
       { split;[exact TValid|split;[unfold floating_raw_valid,fp32_hw_canonical_nan;cbn;lia|right;split;[exact TNaN|
           apply floating_nanb_spec;vm_compute;reflexivity]]]. }
       rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ Canonical LEquiv) in Computed.
       vm_compute in Computed;injection Computed as <-;exact Related.
     * rewrite (hardware_lg2_register hw Documented raw RawValid) in Model.
       rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ TSame LEquiv),Computed in Model.
       injection Model as <-;exact Related. }
   cbn [hardware_sequence_native] in Native.
   destruct actual as [integer|view|[format y|format]|format view];try (cbn in Native;contradiction);
     destruct format;try (cbn in Native;contradiction).
   destruct Native as [t [Multiply Ex2]].
   assert (L:floating_raw_valid Binary32 fp32_hw_log2e) by (unfold floating_raw_valid,fp32_hw_log2e;cbn;lia).
   destruct (hardware_multiply_defined iw raw fp32_hw_log2e RawValid L) as [product [Product MulDefined]].
   pose proof (Ordinary iw _ _ _ (hardware_multiply_supported capabilities (FloatHardwareUnary HardwareFP32ExpV1) I Supported)
     MulDefined Multiply) as MulOutcome.
   destruct (hardware_multiply_outcome iw raw fp32_hw_log2e _ RawValid L MulOutcome) as [reference [t' [Computed [Same Related]]]].
   injection Same as <-.
   destruct (floating_hardware_defined hw HardwareFP32ExpV1 raw RawValid) as [model [Model ModelValid]].
   exists (fp32_hw_binding model);split.
   + apply eval_floating_in_hardware_checked_payload;[reflexivity|reflexivity| |
      cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Model;reflexivity|].
     * cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
         floating_value_validb floating_format_eqb];rewrite (proj2 (floating_raw_validb_spec _ _) RawValid);reflexivity.
     * cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
       rewrite (proj2 (floating_raw_validb_spec _ _) ModelValid);reflexivity.
   + cbn [floating_operation_arithmetic floating_binding_result];split;[reflexivity|].
     unfold floating_hardware_compute,fp32_exp_hw_compute in Model;rewrite Computed in Model;injection Model as <-.
     rewrite (hardware_ex2_register hw Documented reference (proj1 Related)).
     eapply floating_result_equiv_trans;[apply (hardware_ex2_congruent hw Documented);exact Related|].
     apply (device_ex2_is_hw_ex2 _ _ _ _ Device);[|exact Ex2].
     destruct Related as [_ [Valid' _]];exact Valid'.
 - destruct algorithm;destruct (hardware_binary_defined_bits _ _ _ _ Defined) as [first [second [-> [FirstValid SecondValid]]]].
   cbn [hardware_sequence_native] in Native.
   destruct Native as [r [Reciprocal Multiply]].
   pose proof (device_rcp_is_hw_rcp _ _ _ _ Device second r SecondValid Reciprocal) as RSame.
   pose proof (proj1 (proj2 RSame)) as RValid.
   destruct (hardware_multiply_defined iw first r FirstValid RValid) as [product [Product MulDefined]].
   pose proof (Ordinary iw _ _ _ (hardware_multiply_supported capabilities (FloatHardwareBinary HardwareFP32DivV1) I Supported)
     MulDefined Multiply) as MulOutcome.
   destruct (hardware_multiply_outcome iw first r _ FirstValid RValid MulOutcome) as [reference [y [Computed [-> Related]]]].
   destruct (floating_hardware_binary_defined hw HardwareFP32DivV1 first second FirstValid SecondValid) as [model [Model ModelValid]].
   exists (fp32_hw_binding model);split.
   + apply eval_floating_in_hardware_checked_payload;[reflexivity|reflexivity| |
      cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Model;reflexivity|].
     * cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
         floating_value_validb floating_format_eqb].
       rewrite (proj2 (floating_raw_validb_spec _ _) FirstValid),(proj2 (floating_raw_validb_spec _ _) SecondValid);reflexivity.
     * cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
       rewrite (proj2 (floating_raw_validb_spec _ _) ModelValid);reflexivity.
   + cbn [floating_operation_arithmetic floating_binding_result];split;[reflexivity|].
     unfold floating_hardware_binary_compute,fp32_div_hw_compute in Model.
     rewrite (proj2 (floating_raw_validb_spec _ _) SecondValid),(hardware_rcp_register hw Documented second SecondValid) in Model.
     rewrite (floating_compute_binary_congruent _ _ _ _ first _ r
       (floating_result_equiv_refl _ _ FirstValid) RSame) in Model.
     rewrite Computed in Model;injection Model as <-;exact Related.
Qed.
Theorem hardware_sequence_native_outcome : forall capabilities native hw ex2 rcp lg2,
 a100_fp32_approx_instructions_conformance hw ex2 rcp lg2 ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 forall iw operation args actual,
 match operation with FloatHardwareUnary _ | FloatHardwareBinary _=>True | _=>False end ->
 floating_operation_supported capabilities operation=true -> floating_operation_defined_in hw iw operation args ->
 hardware_sequence_native ex2 rcp lg2 (ordinary_floating_native native) iw operation args actual ->
 floating_operation_outcome_in hw iw operation args actual.
Proof. exact hardware_sequence_native_outcome_at. Qed.
(** Every native instruction, with the hardware sequences under the explicit
    device premise. The source semantics uses the model [hw] that the device
    computes. The software cases use the existing expansion proofs. *)
Theorem hardware_native_instruction_refinement_at : forall capabilities native hw ex2 rcp lg2,
 fp32_approx_instructions_conformance hw ex2 rcp lg2 ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 floating_instruction_refinement_in hw capabilities (hardware_floating_native ex2 rcp lg2 native).
Proof.
 intros capabilities native hw ex2 rcp lg2 Conformance Ordinary iw operation args actual Supported Defined Native.
 destruct (floating_operation_hardware operation) eqn:Hardware.
 - destruct operation;try discriminate;
   (eapply hardware_sequence_native_outcome_at;[exact Conformance|exact Ordinary|exact I|exact Supported|exact Defined|exact Native]).
 - apply (floating_operation_outcome_in_non_hardware hw iw operation args actual Hardware).
   destruct Defined as [result [Eval Scalar]];rewrite (eval_floating_in_non_hardware _ _ _ _ Hardware) in Eval.
   destruct operation;try discriminate;
   (apply (expanded_software_native_instruction_refinement capabilities native Ordinary);
    [exact Supported|exists result;split;[exact Eval|exact Scalar]|exact Native]).
Qed.
Theorem hardware_native_instruction_refinement : forall capabilities native hw ex2 rcp lg2,
 a100_fp32_approx_instructions_conformance hw ex2 rcp lg2 ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 floating_instruction_refinement_in hw capabilities (hardware_floating_native ex2 rcp lg2 native).
Proof. exact hardware_native_instruction_refinement_at. Qed.

Definition hopper_unary_native (hopper:fp32_hopper_unary->Z->Z->Prop) instruction args actual : Prop :=
  match args,actual with
  | [FloatingBinding (FloatBits Binary32 x)],FloatingBinding (FloatBits Binary32 y)=>hopper instruction x y
  | _,_=>False end.

Theorem hopper_unary_native_outcome : forall hw hopper instruction,
 h100_scalar_epilogue_unary_conformance hw instruction (hopper instruction) ->
 forall iw args actual,
 let operation:=FloatHardwareUnary (HardwareFP32HopperUnary instruction) in
 floating_operation_defined_in hw iw operation args ->
 hopper_unary_native hopper instruction args actual ->
 floating_operation_outcome_in hw iw operation args actual.
Proof.
 intros hw hopper instruction Conformance iw args actual operation Defined Native.
 subst operation.
 destruct (hardware_unary_defined_bits _ _ _ _ Defined) as [raw [-> Valid]].
 destruct actual as [integer|view|[format actual|format]|format view];try (cbn in Native;contradiction).
 destruct format;try (cbn in Native;contradiction).
 destruct (h100_scalar_epilogue_unary_refines hw instruction (hopper instruction) raw actual Conformance Valid Native)
   as [model [Computed [Related _]]].
 exists (fp32_hw_binding model);split.
 - apply eval_floating_in_hardware_checked_payload;[reflexivity|reflexivity| | |].
   + cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
       floating_value_validb floating_format_eqb].
     rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity.
   + cbn [eval_floating_hardware_payload floating_hardware_compute];unfold floating_raw_outcome;now rewrite Computed.
   + cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
     rewrite (proj2 (floating_raw_validb_spec _ _) (proj1 Related));reflexivity.
 - split;[reflexivity|exact Related].
Qed.

Definition hopper_floating_native hopper ex2 rcp lg2 native iw operation args actual :=
  match operation with
  | FloatHardwareUnary (HardwareFP32HopperUnary instruction)=>hopper_unary_native hopper instruction args actual
  | _=>hardware_floating_native ex2 rcp lg2 native iw operation args actual end.

Theorem hopper_native_instruction_refinement : forall capabilities native hw hopper ex2 rcp lg2,
 fp32_approx_instructions_conformance hw ex2 rcp lg2 ->
 (forall instruction,h100_scalar_epilogue_unary_conformance hw instruction (hopper instruction)) ->
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 floating_instruction_refinement_in hw capabilities (hopper_floating_native hopper ex2 rcp lg2 native).
Proof.
 intros capabilities native hw hopper ex2 rcp lg2 Conformance Hopper Ordinary iw operation args actual
   Supported Defined Native.
 assert (Base:=hardware_native_instruction_refinement_at capabilities native hw ex2 rcp lg2 Conformance Ordinary).
 destruct operation;try (eapply Base;[exact Supported|exact Defined|exact Native]).
 destruct algorithm;try (eapply Base;[exact Supported|exact Defined|exact Native]).
 eapply hopper_unary_native_outcome;[apply Hopper|exact Defined|exact Native].
Qed.

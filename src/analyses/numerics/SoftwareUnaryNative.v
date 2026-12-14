(** * Derive software-arithmetic native refinement without a software device premise.
    Ordinary device conformance is explicitly false on the software constructors.
    Their cases are supplied by the actual alpha-renamed permitted primitive graphs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingResult FloatingOps FloatingSoftware FloatingExpGuarded
 FloatingApproxSoftware RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Floating.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareChoiceExecution SoftwareChoiceRenaming
 FP32ExpExpansion FP32ExpApproxExpansion FP32DivApproxExpansion FP32LogExpansion FP32ErfExpansion.
From Kcert.Analyses.numerics Require Import SoftwareExpNativeCoupling SoftwareExpApproxNativeCoupling
 SoftwareDivApproxNativeCoupling SoftwareLogNativeCoupling SoftwareErfNativeCoupling.
Import ListNotations.
Inductive software_exp_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareExpMacroExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 56 rename ->
   rename_software_instructions rename software_exp_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 1]=Returned [actual] ->
   software_exp_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual.
Theorem software_exp_macro_native_outcome : forall iw args actual,
 software_exp_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareUnary SoftwareFP32ExpV2) args actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_exp_every_renamed_trace_guarded iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply floating_operation_reference_outcome;apply eval_floating_software_bits;assumption.
Qed.
Inductive software_expa_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareExpApproxMacroExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 41 rename ->
   rename_software_instructions rename software_expa_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<41)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 1]=Returned [actual] ->
   software_expa_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual.
Theorem software_expa_macro_native_outcome : forall iw args actual,
 software_expa_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareUnary SoftwareFP32ExpApproxV1) args actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_expa_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply floating_operation_reference_outcome;apply eval_floating_software_bits;assumption.
Qed.
Inductive software_loga_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareLogApproxMacroExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 56 rename ->
   rename_software_instructions rename software_loga_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 1]=Returned [actual] ->
   software_loga_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual.
Theorem software_loga_macro_native_outcome : forall iw args actual,
 software_loga_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareUnary SoftwareFP32LogApproxV1) args actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_loga_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply floating_operation_reference_outcome;apply eval_floating_software_bits;assumption.
Qed.
Inductive software_log1pa_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareLog1pApproxMacroExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 59 rename ->
   rename_software_instructions rename software_log1pa_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<59)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 1]=Returned [actual] ->
   software_log1pa_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual.
Theorem software_log1pa_macro_native_outcome : forall iw args actual,
 software_log1pa_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) args actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_log1pa_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply floating_operation_reference_outcome;apply eval_floating_software_bits;assumption.
Qed.
(** The declared error function prints its shared prefix and then
    [scf.if] on the prefix flag: the native trace is one of the two
    straight paths, with the flag value that selects it. *)
Inductive software_erfa_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareErfApproxSmallExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 68 rename ->
   rename_software_instructions rename software_erfa_small_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<68)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 6]=Returned [ScalarBinding (Bits (Integer W1) 1%Z)] ->
   lookup_bindings final [rename 21]=Returned [actual] ->
   software_erfa_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual
 | SoftwareErfApproxLargeExecution : forall raw rename renamed env final actual,
   vector_renaming_injective 68 rename ->
   rename_software_instructions rename software_erfa_large_instructions=Some renamed ->
   floating_raw_valid Binary32 raw ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
   (forall id,(1<=id<68)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 6]=Returned [ScalarBinding (Bits (Integer W1) 0%Z)] ->
   lookup_bindings final [rename 67]=Returned [actual] ->
   software_erfa_macro_execution iw [FloatingBinding (FloatBits Binary32 raw)] actual.
(** The declared error function expansion's native result is exact on either branch. *)
Theorem software_erfa_macro_exact : forall iw args actual,
 software_erfa_macro_execution iw args actual ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ErfApproxV1) args=Returned actual.
Proof.
 intros iw args actual Trace;destruct Trace as
  [raw rename renamed env final actual Injective Rename Valid Input Fresh Permitted Flag Output|
   raw rename renamed env final actual Injective Rename Valid Input Fresh Permitted Flag Output].
 - destruct (software_erfa_small_branch_exact iw rename renamed raw env final actual Injective Rename Valid Input Fresh
    Permitted Flag Output) as [result [-> Computed]].
   apply eval_floating_software_bits;assumption.
 - destruct (software_erfa_large_branch_exact iw rename renamed raw env final actual Injective Rename Valid Input Fresh
    Permitted Flag Output) as [result [-> Computed]].
   apply eval_floating_software_bits;assumption.
Qed.
Theorem software_erfa_macro_native_outcome : forall iw args actual,
 software_erfa_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareUnary SoftwareFP32ErfApproxV1) args actual.
Proof.
 intros iw args actual Trace;apply floating_operation_reference_outcome;apply software_erfa_macro_exact;exact Trace.
Qed.
Inductive software_diva_macro_execution iw : list runtime_binding->runtime_binding->Prop :=
 | SoftwareDivApproxMacroExecution : forall numerator divisor rename renamed env final actual,
   vector_renaming_injective 32 rename ->
   rename_software_instructions rename software_diva_instructions=Some renamed ->
   floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
   env (rename 0)=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
   env (rename 1)=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
   (forall id,(2<=id<32)%nat -> env(rename id)=None) ->
   software_permitted_sequence iw renamed env final ->
   lookup_bindings final [rename 2]=Returned [actual] ->
   software_diva_macro_execution iw
    [FloatingBinding (FloatBits Binary32 numerator);FloatingBinding (FloatBits Binary32 divisor)] actual.
Theorem eval_floating_software_binary_bits : forall iw algorithm numerator divisor result,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 floating_software_binary_compute algorithm numerator divisor=Some result ->
 eval_floating iw (FloatSoftwareBinary algorithm)
  [FloatingBinding (FloatBits Binary32 numerator);FloatingBinding (FloatBits Binary32 divisor)]=
 Returned (FloatingBinding (FloatBits Binary32 result)).
Proof.
 intros iw algorithm numerator divisor result Numerator Divisor Computed.
 pose proof (floating_software_binary_valid algorithm numerator divisor result Computed) as ResultValid.
 apply floating_raw_validb_spec in Numerator,Divisor,ResultValid.
 apply eval_floating_checked_payload;[reflexivity| | |].
 - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format
    floating_value_validb floating_format_eqb].
   rewrite Numerator,Divisor;reflexivity.
 - cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
 - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
   rewrite ResultValid;reflexivity.
Qed.
Theorem software_diva_macro_native_outcome : forall iw args actual,
 software_diva_macro_execution iw args actual ->
 floating_operation_outcome iw (FloatSoftwareBinary SoftwareFP32DivApproxV1) args actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_diva_every_renamed_trace iw rename renamed numerator divisor env final H H0 H1 H2 H3 H4 H5 H6)
  as [output [reference [Output [Computed Related]]]].
 rewrite H7 in Output;injection Output as Actual;subst actual.
 exists (FloatingBinding (FloatBits Binary32 reference));split.
 - apply eval_floating_software_binary_bits;assumption.
 - cbn [floating_operation_arithmetic floating_binding_result];split;[reflexivity|exact Related].
Qed.
Lemma eval_floating_guarded_skipped : forall iw algorithm ty input value,
 eval_floating iw (FloatGuardedSoftwareUnary algorithm) [ScalarBinding (Bits ty 0);input]=Returned value ->
 value=input.
Proof.
 intros iw algorithm ty input value Eval.
 pose proof (eval_floating_requires_checked_inputs _ _ _ _ Eval) as [_ Valid].
 inversion Valid as [|? ? ? ? _ Rest];subst.
 inversion Rest as [|? ? ? ? Input _];subst.
 unfold eval_floating in Eval.
 destruct (floating_operation_check _ && runtime_arguments_check _ _ _);[|discriminate].
 destruct input as [integer|descriptor|[format raw|format]|format view];cbn in Input;try discriminate.
 - cbn [eval_floating_payload Z.eqb bind_execution] in Eval.
   destruct (runtime_binding_check _ _ _);inversion Eval;reflexivity.
 - apply Bool.andb_true_iff in Input as [Format _];apply floating_format_eqb_spec in Format;subst format.
   cbn [eval_floating_payload bind_execution] in Eval.
   destruct (runtime_binding_check _ _ _);inversion Eval;reflexivity.
Qed.
Lemma eval_floating_guarded_selected : forall iw algorithm ty condition input,
 condition<>0%Z ->
 runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
   [ScalarBinding (Bits ty condition);input]=true ->
 eval_floating iw (FloatGuardedSoftwareUnary algorithm) [ScalarBinding (Bits ty condition);input]=
 eval_floating iw (FloatSoftwareUnary algorithm) [input].
Proof.
 intros iw algorithm ty condition input Selected Checks.
 assert (Input:runtime_arguments_check iw (floating_operation_operands (FloatSoftwareUnary algorithm)) [input]=true).
 { cbn in Checks|-*;apply Bool.andb_true_iff in Checks as [_ Checks];exact Checks. }
 unfold eval_floating;rewrite Checks,Input;cbn [floating_operation_check andb].
 apply Z.eqb_neq in Selected.
 destruct input as [integer|descriptor|[format raw|format]|format view];
  cbn [eval_floating_payload];try rewrite Selected;reflexivity.
Qed.
(** The unconditional V2 expansion's native result is the reference bits exactly. *)
Theorem software_exp_macro_exact : forall iw args actual,
 software_exp_macro_execution iw args actual ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ExpV2) args=Returned actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_exp_every_renamed_trace_guarded iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply eval_floating_software_bits;assumption.
Qed.
(** The unconditional approximate expansion's native result is also exact. *)
Theorem software_expa_macro_exact : forall iw args actual,
 software_expa_macro_execution iw args actual ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32ExpApproxV1) args=Returned actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_expa_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply eval_floating_software_bits;assumption.
Qed.
(** The declared logarithm expansions' native results are exact as well. *)
Theorem software_loga_macro_exact : forall iw args actual,
 software_loga_macro_execution iw args actual ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32LogApproxV1) args=Returned actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_loga_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply eval_floating_software_bits;assumption.
Qed.
Theorem software_log1pa_macro_exact : forall iw args actual,
 software_log1pa_macro_execution iw args actual ->
 eval_floating iw (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) args=Returned actual.
Proof.
 intros iw args actual Trace;destruct Trace.
 destruct (software_log1pa_every_renamed_trace iw rename renamed raw env final H H0 H1 H2 H3 H4)
  as [result [Output Computed]].
 rewrite H5 in Output;injection Output as Actual;subst actual.
 apply eval_floating_software_bits;assumption.
Qed.
(** The printed expansion of each declared software unary algorithm. *)
Definition software_unary_macro_execution iw algorithm args actual :=
 match algorithm with
 | SoftwareFP32ExpV2=>software_exp_macro_execution iw args actual
 | SoftwareFP32ExpApproxV1=>software_expa_macro_execution iw args actual
 | SoftwareFP32LogApproxV1=>software_loga_macro_execution iw args actual
 | SoftwareFP32Log1pApproxV1=>software_log1pa_macro_execution iw args actual
 | SoftwareFP32ErfApproxV1=>software_erfa_macro_execution iw args actual end.
Theorem software_unary_macro_exact : forall iw algorithm args actual,
 software_unary_macro_execution iw algorithm args actual ->
 eval_floating iw (FloatSoftwareUnary algorithm) args=Returned actual.
Proof.
 intros iw algorithm args actual Trace;destruct algorithm;
  [apply software_exp_macro_exact|apply software_expa_macro_exact|
   apply software_loga_macro_exact|apply software_log1pa_macro_exact|apply software_erfa_macro_exact];exact Trace.
Qed.
(** The printed lazy conditional either returns its operand unchanged or runs
    the same alpha-renamed expansion as the unconditional software unary, for
    every declared software unary algorithm. *)
Inductive guarded_software_exp_execution iw (algorithm:floating_software_algorithm)
  : list runtime_binding->runtime_binding->Prop :=
 | GuardedSoftwareExpSkipped : forall ty input,
   guarded_software_exp_execution iw algorithm [ScalarBinding (Bits ty 0);input] input
 | GuardedSoftwareExpSelected : forall ty condition input actual,
   condition<>0%Z -> software_unary_macro_execution iw algorithm [input] actual ->
   guarded_software_exp_execution iw algorithm [ScalarBinding (Bits ty condition);input] actual.
(** Both native branches are exact, so the guarded result relation is equality. *)
Theorem guarded_software_exp_native_outcome : forall iw algorithm args actual,
 floating_operation_defined iw (FloatGuardedSoftwareUnary algorithm) args ->
 guarded_software_exp_execution iw algorithm args actual ->
 floating_operation_outcome iw (FloatGuardedSoftwareUnary algorithm) args actual.
Proof.
 intros iw algorithm args actual [reference [Eval _]] Trace;destruct Trace as [ty input|ty condition input actual Selected Macro].
 - pose proof (eval_floating_guarded_skipped _ _ _ _ _ Eval) as Same;subst reference.
   apply floating_operation_reference_outcome;exact Eval.
 - pose proof (eval_floating_requires_checked_inputs _ _ _ _ Eval) as [_ Checked].
   apply runtime_arguments_check_spec in Checked.
   exists actual;split;[|reflexivity].
   rewrite (eval_floating_guarded_selected _ _ _ _ _ Selected Checked);exact (software_unary_macro_exact _ _ _ _ Macro).
Qed.
Definition ordinary_floating_native
 (native:index_width->floating_operation->list runtime_binding->runtime_binding->Prop)
 iw operation args actual : Prop :=
 match operation with FloatSoftwareUnary _ | FloatSoftwareBinary _ | FloatGuardedSoftwareUnary _=>False
 (* Hardware operations have only the explicit device premise of
    spec/target/HardwareArithmetic.v and HardwareNative.v; the ordinary premise says nothing about them. *)
 | FloatHardwareUnary _ | FloatHardwareBinary _=>False
 | _=>native iw operation args actual end.
Definition expanded_software_floating_native
 (native:index_width->floating_operation->list runtime_binding->runtime_binding->Prop)
 iw operation args actual : Prop :=
 match operation with FloatSoftwareUnary SoftwareFP32ExpV2=>software_exp_macro_execution iw args actual
 | FloatSoftwareUnary SoftwareFP32ExpApproxV1=>software_expa_macro_execution iw args actual
 | FloatSoftwareUnary SoftwareFP32LogApproxV1=>software_loga_macro_execution iw args actual
 | FloatSoftwareUnary SoftwareFP32Log1pApproxV1=>software_log1pa_macro_execution iw args actual
 | FloatSoftwareUnary SoftwareFP32ErfApproxV1=>software_erfa_macro_execution iw args actual
 | FloatSoftwareBinary SoftwareFP32DivApproxV1=>software_diva_macro_execution iw args actual
 | FloatGuardedSoftwareUnary algorithm=>guarded_software_exp_execution iw algorithm args actual
 | FloatHardwareUnary _ | FloatHardwareBinary _=>False
 | _=>native iw operation args actual end.
Theorem expanded_software_native_instruction_refinement : forall capabilities native,
 floating_instruction_refinement capabilities (ordinary_floating_native native) ->
 floating_instruction_refinement capabilities (expanded_software_floating_native native).
Proof.
 intros capabilities native Ordinary iw operation args actual Supported Defined Native.
 destruct operation;try (eapply Ordinary;[exact Supported|exact Defined|exact Native]).
 - destruct algorithm;[apply software_exp_macro_native_outcome|apply software_expa_macro_native_outcome|
    apply software_loga_macro_native_outcome|apply software_log1pa_macro_native_outcome|
    apply software_erfa_macro_native_outcome];exact Native.
 - destruct algorithm;apply software_diva_macro_native_outcome;exact Native.
 - apply guarded_software_exp_native_outcome;assumption.
Qed.

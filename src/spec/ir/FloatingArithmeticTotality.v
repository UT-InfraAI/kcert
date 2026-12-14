(** * Total scalar arithmetic admission through the existing bit semantics.
    Reference results retain deterministic bits. Permitted native arithmetic
    NaN outcomes belong to the separate floating observation relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingCompute FloatingUnary FloatingOps FloatingTransportTotality FloatingSoftware FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
Import ListNotations.

Definition floating_scalar_total_check operation := match operation with
  | FloatBinary _ _ _ | FloatUnary _ _ _ | FloatFMA _ _ | FloatSoftwareUnary _ | FloatSoftwareBinary _
  | FloatGuardedSoftwareUnary _ | FloatHardwareUnary _ | FloatHardwareBinary _=>true
  | _ => floating_transport_total_check operation end.

Theorem floating_binary_total : forall iw format mode code args,
  Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatBinary format mode code)) args ->
  exists value,eval_floating iw (FloatBinary format mode code) args=Returned value /\
    defined_runtime_value iw (floating_operation_result (FloatBinary format mode code)) value.
Proof.
  intros iw format mode code args Hargs.
  pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
  inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
  inversion Hrest as [|? second ? tail Hsecond Htail];subst;inversion Htail;subst.
  destruct first as [integer|view|[actual x|actual]|actual view];cbn in Hfirst;try contradiction.
  destruct second as [integer|view|[other y|other]|other view];cbn in Hsecond;try contradiction.
  destruct Hfirst as [-> Hx],Hsecond as [-> Hy].
  destruct (floating_compute_binary_total format mode code x y Hx Hy) as [raw Ecompute].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Ecompute) as Hraw.
  exists (FloatingBinding (FloatBits format raw));split.
  - apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
    + cbn [eval_floating_payload floating_raw_outcome];rewrite Ecompute;reflexivity.
    + apply defined_runtime_value_checked;split;[reflexivity|exact Hraw].
  - split;[reflexivity|exact Hraw].
Qed.

(** FMA has three defined floating operands and one defined floating result.
    This admission theorem does not justify replacing multiply/add with FMA. *)
Theorem floating_fma_operation_total : forall iw format mode args,
  Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatFMA format mode)) args ->
  exists value,eval_floating iw (FloatFMA format mode) args=Returned value /\
    defined_runtime_value iw (floating_operation_result (FloatFMA format mode)) value.
Proof.
  intros iw format mode args Hargs.
  inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
  inversion Hrest as [|? second ? tail Hsecond Htail];subst.
  inversion Htail as [|? third ? empty Hthird Hempty];subst;inversion Hempty;subst.
  destruct first as [integer|view|[actual x|actual]|actual view];cbn in Hfirst;try contradiction.
  destruct second as [integer|view|[other y|other]|other view];cbn in Hsecond;try contradiction.
  destruct third as [integer|view|[last z|last]|last view];cbn in Hthird;try contradiction.
  destruct Hfirst as [-> Hx],Hsecond as [-> Hy],Hthird as [-> Hz].
  destruct (floating_compute_fma_total format mode x y z Hx Hy Hz) as [raw Ecompute].
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ Ecompute) as Hraw.
  exists (FloatingBinding (FloatBits format raw));split.
  - apply eval_floating_fma_bits;assumption.
  - split;[reflexivity|exact Hraw].
Qed.

Theorem floating_unary_total : forall iw format mode code args,
  Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatUnary format mode code)) args ->
  exists value,eval_floating iw (FloatUnary format mode code) args=Returned value /\
    defined_runtime_value iw (floating_operation_result (FloatUnary format mode code)) value.
Proof.
  intros iw format mode code args Hargs.
  pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
  inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
  destruct first as [integer|view|[actual raw|actual]|actual view];cbn in Hfirst;try contradiction.
  destruct Hfirst as [-> Hraw].
  destruct (floating_compute_unary_total format mode code raw Hraw) as [result Compute].
  pose proof (floating_compute_unary_valid _ _ _ _ _ Compute) as Valid.
  exists (FloatingBinding (FloatBits format result));split.
  - apply eval_floating_checked_payload;try assumption;try reflexivity.
    + cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Compute;reflexivity.
    + apply defined_runtime_value_checked;split;[reflexivity|exact Valid].
  - split;[reflexivity|exact Valid].
Qed.

Theorem floating_software_total : forall iw algorithm args,
 Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatSoftwareUnary algorithm)) args ->
 exists value,eval_floating iw (FloatSoftwareUnary algorithm) args=Returned value /\
   defined_runtime_value iw (floating_operation_result (FloatSoftwareUnary algorithm)) value.
Proof.
 intros iw algorithm args Hargs.
 pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
 inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
 destruct first as [integer|view|[actual raw|actual]|actual view];cbn in Hfirst;try contradiction.
 destruct Hfirst as [-> Raw].
 destruct (floating_software_defined algorithm raw Raw) as [result [Computed Valid]].
 exists (FloatingBinding (FloatBits Binary32 result));split.
 - apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
   + cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
   + apply defined_runtime_value_checked;split;[reflexivity|assumption].
 - split;[reflexivity|assumption].
Qed.
Theorem floating_software_binary_total : forall iw algorithm args,
 Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatSoftwareBinary algorithm)) args ->
 exists value,eval_floating iw (FloatSoftwareBinary algorithm) args=Returned value /\
   defined_runtime_value iw (floating_operation_result (FloatSoftwareBinary algorithm)) value.
Proof.
 intros iw algorithm args Hargs.
 pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
 inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
 inversion Hrest as [|? second ? tail Hsecond Htail];subst;inversion Htail;subst.
 destruct first as [integer|view|[actual x|actual]|actual view];cbn in Hfirst;try contradiction.
 destruct second as [integer|view|[other y|other]|other view];cbn in Hsecond;try contradiction.
 destruct Hfirst as [-> X],Hsecond as [-> Y].
 destruct (floating_software_binary_defined algorithm x y X Y) as [result [Computed Valid]].
 exists (FloatingBinding (FloatBits Binary32 result));split.
 - apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
   + cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
   + apply defined_runtime_value_checked;split;[reflexivity|assumption].
 - split;[reflexivity|assumption].
Qed.
(** A defined condition selects either the unchanged defined operand or the
    declared algorithm's defined result. *)
Theorem floating_guarded_software_total : forall iw algorithm args,
 Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatGuardedSoftwareUnary algorithm)) args ->
 exists value,eval_floating iw (FloatGuardedSoftwareUnary algorithm) args=Returned value /\
   defined_runtime_value iw (floating_operation_result (FloatGuardedSoftwareUnary algorithm)) value.
Proof.
 intros iw algorithm args Hargs.
 pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
 inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
 inversion Hrest as [|? second ? tail Hsecond Htail];subst;inversion Htail;subst.
 destruct first as [[actual condition|actual]|view|floating|actual view];cbn in Hfirst;try contradiction.
 destruct second as [integer|view|[format raw|format]|format view];cbn in Hsecond;try contradiction.
 destruct Hsecond as [-> Raw].
 destruct (Z.eqb condition 0) eqn:Condition.
 - exists (FloatingBinding (FloatBits Binary32 raw));split.
   + apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
     * cbn [eval_floating_payload];rewrite Condition;reflexivity.
     * apply defined_runtime_value_checked;split;[reflexivity|assumption].
   + split;[reflexivity|assumption].
 - destruct (floating_software_defined algorithm raw Raw) as [result [Computed Valid]].
   exists (FloatingBinding (FloatBits Binary32 result));split.
   + apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
     * cbn [eval_floating_payload];rewrite Condition;unfold floating_raw_outcome;rewrite Computed;reflexivity.
     * apply defined_runtime_value_checked;split;[reflexivity|assumption].
   + split;[reflexivity|assumption].
Qed.
(** A declared hardware operation, computed with the instruction functions
    of any hardware model [hw] (spec/target/HardwareArithmetic.v), is defined
    on every defined operand. *)
Theorem floating_hardware_total : forall hw iw algorithm args,
 Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatHardwareUnary algorithm)) args ->
 exists value,eval_floating_in hw iw (FloatHardwareUnary algorithm) args=Returned value /\
   defined_runtime_value iw (floating_operation_result (FloatHardwareUnary algorithm)) value.
Proof.
 intros hw iw algorithm args Hargs.
 pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
 inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
 destruct first as [integer|view|[actual raw|actual]|actual view];cbn in Hfirst;try contradiction.
 destruct Hfirst as [-> Raw].
 destruct (floating_hardware_defined hw algorithm raw Raw) as [result [Computed Valid]].
 exists (FloatingBinding (FloatBits Binary32 result));split.
 - apply eval_floating_in_hardware_checked_payload;try reflexivity;try exact Hchecked.
   + cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
   + apply defined_runtime_value_checked;split;[reflexivity|assumption].
 - split;[reflexivity|assumption].
Qed.
Theorem floating_hardware_binary_total : forall hw iw algorithm args,
 Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatHardwareBinary algorithm)) args ->
 exists value,eval_floating_in hw iw (FloatHardwareBinary algorithm) args=Returned value /\
   defined_runtime_value iw (floating_operation_result (FloatHardwareBinary algorithm)) value.
Proof.
 intros hw iw algorithm args Hargs.
 pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
 inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
 inversion Hrest as [|? second ? tail Hsecond Htail];subst;inversion Htail;subst.
 destruct first as [integer|view|[actual x|actual]|actual view];cbn in Hfirst;try contradiction.
 destruct second as [integer|view|[other y|other]|other view];cbn in Hsecond;try contradiction.
 destruct Hfirst as [-> X],Hsecond as [-> Y].
 destruct (floating_hardware_binary_defined hw algorithm x y X Y) as [result [Computed Valid]].
 exists (FloatingBinding (FloatBits Binary32 result));split.
 - apply eval_floating_in_hardware_checked_payload;try reflexivity;try exact Hchecked.
   + cbn [eval_floating_hardware_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
   + apply defined_runtime_value_checked;split;[reflexivity|assumption].
 - split;[reflexivity|assumption].
Qed.
Theorem floating_scalar_total : forall hw iw operation args,
  floating_scalar_total_check operation=true ->
  Forall2 (defined_runtime_value iw) (floating_operation_operands operation) args ->
  exists value,eval_floating_in hw iw operation args=Returned value /\
    defined_runtime_value iw (floating_operation_result operation) value.
Proof.
  intros hw iw operation args Hcheck Hargs.
  destruct (floating_operation_hardware operation) eqn:Hardware.
  - destruct operation;try discriminate;[apply floating_hardware_total|apply floating_hardware_binary_total];exact Hargs.
  - rewrite eval_floating_in_non_hardware by exact Hardware.
    destruct operation;try discriminate Hardware;try (eapply floating_transport_total;[exact Hcheck|exact Hargs]).
    + apply floating_binary_total;exact Hargs.
    + apply floating_unary_total;exact Hargs.
    + apply floating_fma_operation_total;exact Hargs.
    + apply floating_software_total;exact Hargs.
    + apply floating_software_binary_total;exact Hargs.
    + apply floating_guarded_software_total;exact Hargs.
Qed.

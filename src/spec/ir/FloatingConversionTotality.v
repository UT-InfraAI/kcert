(** * Defined integer-to-floating and floating-format conversions.
    Conversion produces valid storage bits for every defined input.
    Rounding and overflow follow the selected floating operation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingMode FloatingConversions FloatingOps FloatingTransportTotality.
Import ListNotations.

Theorem floating_from_integer_total : forall iw signed width format mode args,
  Forall2 (defined_runtime_value iw) (floating_operation_operands (FloatFromInteger signed width format mode)) args ->
  exists value,eval_floating iw (FloatFromInteger signed width format mode) args=Returned value /\
    defined_runtime_value iw (floating_operation_result (FloatFromInteger signed width format mode)) value.
Proof.
  intros iw signed width format mode args Hargs.
  pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
  inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
  destruct first as [[actual raw|actual]|view|floating|actual view];cbn in Hfirst;try contradiction.
  destruct Hfirst as [-> Hraw].
  pose (result:=floating_compute_from_integer format mode (if signed then signed_bits iw (Integer width) raw else raw)).
  assert (Hresult:floating_raw_valid format result) by apply floating_compute_from_integer_valid.
  exists (FloatingBinding (FloatBits format result));split.
  - apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
    apply defined_runtime_value_checked;split;[reflexivity|exact Hresult].
  - split;[reflexivity|exact Hresult].
Qed.

Definition floating_format_conversion_check operation := match operation with
  | FloatExtend | FloatTruncate _ | FloatConvert _ _ _ _=>true | _=>false end.

Local Lemma floating_convert_bits_total : forall iw source destination mode saturate raw,
  floating_raw_valid source raw ->
  exists value,
    eval_floating iw (FloatConvert source destination mode saturate)
      [FloatingBinding (FloatBits source raw)]=Returned value /\
    defined_runtime_value iw (FloatingType destination) value.
Proof.
  intros iw source destination mode saturate raw Hraw.
  destruct (floating_compute_format_sat_total source destination mode saturate raw Hraw) as [result Hcompute].
  exists (FloatingBinding (FloatBits destination result));split.
  - apply eval_floating_convert_bits;assumption.
  - split;[reflexivity|eapply floating_compute_format_sat_valid;exact Hcompute].
Qed.

Theorem floating_format_conversion_total : forall iw operation args,
  floating_format_conversion_check operation=true ->
  Forall2 (defined_runtime_value iw) (floating_operation_operands operation) args ->
  exists value,eval_floating iw operation args=Returned value /\
    defined_runtime_value iw (floating_operation_result operation) value.
Proof.
  intros iw operation args Hoperation Hargs.
  destruct operation;cbn in Hoperation;try discriminate.
  all:inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
  all:destruct first as [integer|view|[actual raw|actual]|actual view];cbn in Hfirst;try contradiction.
  all:destruct Hfirst as [-> Hraw].
  - exact (floating_convert_bits_total iw Binary16 Binary32 NearestEven false raw Hraw).
  - exact (floating_convert_bits_total iw Binary32 Binary16 rounding false raw Hraw).
  - exact (floating_convert_bits_total iw source destination rounding saturate raw Hraw).
Qed.

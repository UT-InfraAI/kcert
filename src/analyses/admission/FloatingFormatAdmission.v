(** * Shared FP16/FP32 format conversion admission.
    Defined storage operands yield defined destination bits. Source attributes
    and target checks select the supported numerical mode independently. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission
  FloatingOps FloatingConversionTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.

Definition check_floating_format_instruction (iw:index_width) facts instruction := match instruction with
  | FloatingInstruction result operation operands=>
      if floating_format_conversion_check operation &&
        admission_runtime_operands_check facts operands (floating_operation_operands operation)
      then match admission_type_fact (floating_operation_result operation) with
        | Some fact=>admission_bind facts result fact | None=>None end
      else None
  | _=>None end.

Theorem floating_format_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_floating_format_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [ | | | | | |result operation operands| | | | |];
    cbn [check_floating_format_instruction] in Hcheck;try discriminate.
  destruct (floating_format_conversion_check operation &&
    admission_runtime_operands_check facts operands (floating_operation_operands operation)) eqn:Echeck;[|discriminate].
  apply Bool.andb_true_iff in Echeck as [Hoperation Hoperands].
  destruct (admission_type_fact (floating_operation_result operation)) as [fact|] eqn:Efact;[|discriminate].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs Hargs]].
  destruct (floating_format_conversion_total iw operation args Hoperation Hargs) as [value [Evalue Hvalue]].
  pose proof (admission_type_fact_models iw cfg (execution_access_context context) base
    (floating_operation_result operation) value fact Efact Hvalue) as Hmodel.
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hmodel) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];rewrite (eval_floating_in_reference _ _ _ _ _ Evalue);cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

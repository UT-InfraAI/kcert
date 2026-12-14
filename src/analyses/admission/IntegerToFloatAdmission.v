(** * Shared admission for signed and unsigned integer-to-floating conversion.
    The rule uses declared operand types and defined input facts. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission
  FloatingOps FloatingConversionTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Definition check_integer_to_float_instruction (iw:index_width) facts instruction := match instruction with
  | FloatingInstruction result (FloatFromInteger signed width format rounding) operands=>
      if admission_runtime_operands_check facts operands [ScalarType (Integer width)]
      then admission_bind facts result (AdmissionFloating format) else None
  | _=>None end.
Theorem integer_to_float_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_integer_to_float_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [ | | | | | |result operation operands| | | | |];
    cbn [check_integer_to_float_instruction] in Hcheck;try discriminate.
  destruct operation;try discriminate.
  destruct (admission_runtime_operands_check facts operands [ScalarType (Integer width)]) eqn:Eoperands;[|discriminate].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Eoperands Henv) as [args [Eargs Hargs]].
  destruct (floating_from_integer_total iw signed width format rounding args Hargs) as [value [Evalue Hvalue]].
  pose proof (admission_type_fact_models iw cfg (execution_access_context context) base (FloatingType format)
    value (AdmissionFloating format) eq_refl Hvalue) as Hmodel.
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hmodel) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];rewrite (eval_floating_in_reference _ _ _ _ _ Evalue);cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

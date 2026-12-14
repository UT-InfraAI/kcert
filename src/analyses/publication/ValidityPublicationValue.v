(** * Actual zero extension of a defined i1 validity carry to a scratch word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.StructuredBindingFrame execution.IterationFootprints publication.PublicationBindingFrame.
Import ListNotations.
Open Scope Z_scope.
Definition validity_word_operation:scalar_operation:={|scalar_instruction:=Cast ExtendU;
  scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition validity_word_instruction result source:=ScalarInstruction result validity_word_operation[source].
Theorem actual_i1_validity_word : forall iw flag,
  value_well_formed iw(Bits(Integer W1)flag) ->
  eval_scalar iw validity_word_operation[Bits(Integer W1)flag]=Returned(Bits(Integer W32)flag) /\
  (flag=0 \/flag=1) /\value_well_formed iw(Bits(Integer W32)flag).
Proof.
  intros iw flag Valid.
  assert(Range:0<=flag<2)by exact Valid.
  assert(Wide:value_well_formed iw(Bits(Integer W32)flag)).
  { change(0<=flag<4294967296);lia. }
  split.
  - assert(Checked:validate_scalar_operation iw validity_word_operation=true)by reflexivity.
    unfold eval_scalar;rewrite Checked;cbn [validity_word_operation scalar_operands scalar_result scalar_arguments_check value_type
      scalar_type_eqb integer_width_eqb].
    rewrite(proj2(value_wfb_spec _ _)Valid);cbn [bind_execution].
    change(Returned(make_bits iw(Integer W32)flag)=Returned(Bits(Integer W32)flag)).
    unfold make_bits;rewrite(normalize_bits_small _ _ _ Wide);reflexivity.
  - split;[lia|exact Wide].
Qed.
Theorem actual_bound_validity_word_step : forall iw cfg context memory expected types result source following env rest flag,
  check_execution_context iw context=Returned tt ->env source=Some(ScalarBinding(Bits(Integer W1)flag)) ->
  value_well_formed iw(Bits(Integer W1)flag) ->env result=None ->exists local,
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(validity_word_instruction result source)following)env rest)memory=
    Returned(ThreadRunning expected types following local rest,memory) /\
  local result=Some(ScalarBinding(Bits(Integer W32)flag)) /\
  existing_bindings_preserved env local /\(flag=0 \/flag=1) /\value_well_formed iw(Bits(Integer W32)flag).
Proof.
  intros iw cfg context memory expected types result source following env rest flag Context Source Valid Fresh.
  destruct(actual_i1_validity_word _ _ Valid)as [Computed[Boolean Wide]].
  set(local:=fun other=>if Nat.eqb other result then Some(ScalarBinding(Bits(Integer W32)flag))else env other).
  assert(Bound:bind_fresh env result(ScalarBinding(Bits(Integer W32)flag))=Returned local).
  { unfold bind_fresh;rewrite Fresh;reflexivity. }
  exists local;split.
  - unfold step_thread;rewrite Context;cbn [bind_execution validity_word_instruction].
    unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution validity_word_instruction lookup_scalars];rewrite Source;cbn [bind_execution].
    rewrite Computed;cbn [bind_execution];rewrite Bound;reflexivity.
  - split;[unfold local;rewrite Nat.eqb_refl;reflexivity|];split.
    + eapply bind_fresh_preserves_existing;exact Bound.
    + auto.
Qed.
Theorem modeled_validity_word_freshness : forall iw cfg owner base facts env result,
  admission_environment_models iw cfg owner base facts env ->admission_lookup facts result=None ->env result=None.
Proof. intros iw cfg owner base facts env result Models Absent;specialize(Models result);rewrite Absent in Models;exact Models. Qed.

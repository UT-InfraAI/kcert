(** * Safe integer division and remainder from source-derived constant divisors.
    Division/remainder by zero is refused; signed division/remainder by -1 is
    refused so signed overflow (INT_MIN / -1) is impossible for every dividend. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome
  RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition constant_divrem_opcode (code : binary_opcode) : bool :=
  match code with
  | DivS | RemS | DivU | RemU => true
  | _ => false
  end.

Definition constant_divrem_divisor_ok (iw : index_width) (width : integer_width)
    (code : binary_opcode) (literal : Z) : bool :=
  let y := normalize_bits iw (Integer width) literal in
  (0 <? y) &&
  match code with
  | DivS | RemS => negb (signed_bits iw (Integer width) y =? -1)
  | _ => true
  end.

Definition constant_divrem_check (iw : index_width) (facts : admission_facts)
    (operation : scalar_operation) (operands : list nat) : bool :=
  match scalar_instruction operation, scalar_result operation, operands with
  | Binary code, Integer width, [dividend; divisor] =>
      constant_divrem_opcode code && validate_scalar_operation iw operation &&
      admission_operands_check facts operands (scalar_operands operation) &&
      match admission_lookup facts divisor with
      | Some (AdmissionIntegerConstant actual literal) =>
          scalar_type_eqb (Integer actual) (Integer width) &&
          constant_divrem_divisor_ok iw width code literal
      | _ => false
      end
  | _, _, _ => false
  end.

Definition check_constant_divrem_instruction (iw : index_width) (facts : admission_facts)
    (instruction : structured_instruction) : option admission_facts :=
  match instruction with
  | ScalarInstruction result operation operands =>
      if constant_divrem_check iw facts operation operands
      then admission_bind facts result (AdmissionScalar (scalar_result operation))
      else None
  | _ => None
  end.

Lemma lookup_scalars_constant_divisor : forall iw env first second width literal args,
  env second = Some (ScalarBinding (make_bits iw (Integer width) literal)) ->
  lookup_scalars env [first; second] = Returned args ->
  exists value, args = [value; make_bits iw (Integer width) literal].
Proof.
  intros iw env first second width literal args Esecond Eargs.
  cbn [lookup_scalars] in Eargs; rewrite Esecond in Eargs.
  destruct (env first) as [[value|view|floating|format view]|]; try discriminate.
  inversion Eargs; subst args; exists value; reflexivity.
Qed.

Lemma constant_divrem_scalar_total : forall iw operation code width literal first,
  scalar_instruction operation = Binary code ->
  scalar_result operation = Integer width ->
  constant_divrem_opcode code = true ->
  validate_scalar_operation iw operation = true ->
  constant_divrem_divisor_ok iw width code literal = true ->
  scalar_arguments_check iw (scalar_operands operation)
    [first; make_bits iw (Integer width) literal] = true ->
  nonpoison_scalar first ->
  exists bits,
    eval_scalar iw operation [first; make_bits iw (Integer width) literal] =
      Returned (make_bits iw (Integer width) bits).
Proof.
  intros iw operation code width literal first Ecode Etype Hcode Hop Hok Hargs [ty [bits ->]].
  unfold constant_divrem_divisor_ok in Hok.
  apply Bool.andb_true_iff in Hok as [Hpos Hnotm1].
  apply Z.ltb_lt in Hpos.
  assert (Hnz : (normalize_bits iw (Integer width) literal =? 0) = false).
  { apply Z.eqb_neq; lia. }
  unfold eval_scalar; rewrite Hop, Hargs; unfold eval_scalar_payload; rewrite Ecode, Etype.
  cbn [payload_of make_bits].
  destruct code; cbn [constant_divrem_opcode] in Hcode; try discriminate;
    cbn [eval_binary_payload]; rewrite Hnz.
  - apply Bool.negb_true_iff in Hnotm1.
    rewrite Hnotm1, Bool.andb_false_r. eexists; reflexivity.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - eexists; reflexivity.
Qed.

Theorem constant_divrem_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context = Returned tt ->
  check_constant_divrem_instruction iw facts instruction = Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,
    eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [result operation operands| | | | | | | | | | |];
    cbn [check_constant_divrem_instruction] in Hcheck; try discriminate.
  destruct (constant_divrem_check iw facts operation operands) eqn:Echeck; [|discriminate].
  unfold constant_divrem_check in Echeck.
  destruct (scalar_instruction operation) as [literal|code| | | |] eqn:Ecode; try discriminate.
  destruct (scalar_result operation) as [width|] eqn:Etype; try discriminate.
  destruct operands as [|first [|second [|extra tail]]]; try discriminate.
  repeat rewrite Bool.andb_true_iff in Echeck.
  destruct Echeck as [[[Hcode Hop] Hoperands] Hdiv].
  destruct (admission_lookup facts second)
    as [[ty|lo hi|storage extent read write|format|format extent read write|actual literal|range_width range_lower range_upper]|]
    eqn:Esecond; try discriminate.
  apply Bool.andb_true_iff in Hdiv as [Htype Hok].
  apply scalar_type_eqb_spec in Htype; inversion Htype; subst actual.
  pose proof (Henv second) as Hsecond; rewrite Esecond in Hsecond.
  destruct Hsecond as [binding [Ebinding Hbinding]]; cbn [admission_binding_models] in Hbinding; subst binding.
  destruct (admission_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs [Hargs Hnon]]].
  destruct (lookup_scalars_constant_divisor _ _ _ _ _ _ _ Ebinding Eargs) as [value ->].
  inversion Hnon as [|? ? Hvalue _]; subst.
  destruct (constant_divrem_scalar_total iw operation code width literal value
    Ecode Etype Hcode Hop Hok Hargs Hvalue) as [bits Evalue].
  assert (Hresult : admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionScalar (Integer width)) (ScalarBinding (make_bits iw (Integer width) bits))).
  { exists (normalize_bits iw (Integer width) bits); split; [reflexivity|apply normalize_bits_range]. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hresult) as [local [Elocal Hlocal]].
  exists local, memory; split; [|auto].
  unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution]; rewrite Eargs;
    cbn [bind_execution]; rewrite Evalue; cbn [bind_execution]; rewrite Elocal; reflexivity.
Qed.

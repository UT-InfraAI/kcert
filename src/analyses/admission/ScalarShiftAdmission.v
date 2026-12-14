(** * Safe integer shifts from source-derived constant evidence.
    The amount is normalized to the declared integer width before its bound
    is checked. An accepted rule proves completion for every input value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome
  RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition constant_shift_opcode code := match code with
  | ShiftLeft | ShiftRightS | ShiftRightU=>true | _=>false end.
Definition constant_shift_check iw facts operation operands :=
  match scalar_instruction operation,scalar_result operation,operands with
  | Binary code,Integer width,[input;amount]=>
      constant_shift_opcode code && validate_scalar_operation iw operation &&
      admission_operands_check facts operands (scalar_operands operation) &&
      match admission_lookup facts amount with
      | Some (AdmissionIntegerConstant actual literal)=>
          scalar_type_eqb (Integer actual) (Integer width) &&
          (normalize_bits iw (Integer width) literal <? Z.of_nat (integer_bits width))
      | _=>false end
  | _,_,_=>false end.
Definition check_constant_shift_instruction iw facts instruction := match instruction with
  | ScalarInstruction result operation operands=>
      if constant_shift_check iw facts operation operands
      then admission_bind facts result (AdmissionScalar (scalar_result operation)) else None
  | _=>None end.

Lemma lookup_scalars_constant_second : forall iw env first second width literal args,
  env second=Some (ScalarBinding (make_bits iw (Integer width) literal)) ->
  lookup_scalars env [first;second]=Returned args ->
  exists value,args=[value;make_bits iw (Integer width) literal].
Proof.
  intros iw env first second width literal args Esecond Eargs.
  cbn [lookup_scalars] in Eargs;rewrite Esecond in Eargs.
  destruct (env first) as [[value|view|floating|format view]|];try discriminate.
  inversion Eargs;subst args;exists value;reflexivity.
Qed.

Definition bounded_shift_check iw facts operation operands :=
  match scalar_instruction operation,scalar_result operation,operands with
  | Binary code,Integer width,[input;amount]=>
      constant_shift_opcode code && validate_scalar_operation iw operation &&
      admission_operands_check facts operands (scalar_operands operation) &&
      match admission_lookup facts amount with
      | Some (AdmissionIntegerRange actual lower upper)=>
          scalar_type_eqb (Integer actual) (Integer width) &&
          (0<=?lower) && (upper<=?Z.of_nat (integer_bits width))
      | _=>false end
  | _,_,_=>false end.
Definition check_bounded_shift_instruction iw facts instruction := match instruction with
  | ScalarInstruction result operation operands=>
      if bounded_shift_check iw facts operation operands
      then admission_bind facts result (AdmissionScalar (scalar_result operation)) else None
  | _=>None end.

Lemma lookup_scalars_bounded_second : forall env first second width amount args,
  env second=Some (ScalarBinding (Bits (Integer width) amount)) ->
  lookup_scalars env [first;second]=Returned args ->
  exists value,args=[value;Bits (Integer width) amount].
Proof.
  intros env first second width amount args Esecond Eargs.
  cbn [lookup_scalars] in Eargs;rewrite Esecond in Eargs.
  destruct (env first) as [[value|view|floating|format view]|];try discriminate.
  inversion Eargs;subst args;exists value;reflexivity.
Qed.
Lemma bounded_shift_scalar_total : forall iw operation code width amount first,
  scalar_instruction operation=Binary code -> scalar_result operation=Integer width ->
  constant_shift_opcode code=true -> validate_scalar_operation iw operation=true ->
  0<=amount<Z.of_nat (integer_bits width) ->
  scalar_arguments_check iw (scalar_operands operation) [first;Bits (Integer width) amount]=true ->
  nonpoison_scalar first ->
  exists bits,eval_scalar iw operation [first;Bits (Integer width) amount]=Returned (make_bits iw (Integer width) bits).
Proof.
  intros iw operation code width amount first Ecode Etype Hcode Hop Hbound Hargs [ty [bits ->]].
  assert (Ebound:(amount<?Z.of_nat (integer_bits width))=true) by (apply Z.ltb_lt;lia).
  unfold eval_scalar;rewrite Hop,Hargs;unfold eval_scalar_payload;rewrite Ecode,Etype.
  cbn [payload_of];destruct code;cbn in Hcode;try discriminate;
    cbn [eval_binary_payload scalar_bits];rewrite Ebound;eexists;reflexivity.
Qed.

Theorem bounded_shift_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_bounded_shift_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [result operation operands| | | | | | | | | | |];
    cbn [check_bounded_shift_instruction] in Hcheck;try discriminate.
  destruct (bounded_shift_check iw facts operation operands) eqn:Echeck;[|discriminate].
  unfold bounded_shift_check in Echeck.
  destruct (scalar_instruction operation) as [literal|code| | | |] eqn:Ecode;try discriminate.
  destruct (scalar_result operation) as [width|] eqn:Etype;try discriminate.
  destruct operands as [|first [|second [|extra tail]]];try discriminate.
  repeat rewrite Bool.andb_true_iff in Echeck.
  destruct Echeck as [[[Hcode Hop] Hoperands] Hamount].
  destruct (admission_lookup facts second) as [[ty|lo hi|storage extent read write|format|format extent read write|actual literal|actual lower upper]|]
    eqn:Esecond;try discriminate.
  repeat rewrite Bool.andb_true_iff in Hamount;destruct Hamount as [[Htype Hlower] Hupper].
  apply scalar_type_eqb_spec in Htype;inversion Htype;subst actual.
  apply Z.leb_le in Hlower,Hupper.
  pose proof (Henv second) as Hsecond;rewrite Esecond in Hsecond.
  destruct Hsecond as [binding [Ebinding [amount [-> [Hvalid Hbounds]]]]].
  destruct (admission_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs [Hargs Hnon]]].
  destruct (lookup_scalars_bounded_second _ _ _ _ _ _ Ebinding Eargs) as [value ->].
  inversion Hnon as [|? ? Hvalue _];subst.
  assert (Hbound:0<=amount<Z.of_nat (integer_bits width)) by lia.
  destruct (bounded_shift_scalar_total iw operation code width amount value Ecode Etype Hcode Hop Hbound Hargs Hvalue) as [bits Evalue].
  assert (Hresult:admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionScalar (Integer width)) (ScalarBinding (make_bits iw (Integer width) bits))).
  { exists (normalize_bits iw (Integer width) bits);split;[reflexivity|apply normalize_bits_range]. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hresult) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.
Lemma constant_shift_scalar_total : forall iw operation code width literal first,
  scalar_instruction operation=Binary code -> scalar_result operation=Integer width ->
  constant_shift_opcode code=true -> validate_scalar_operation iw operation=true ->
  (normalize_bits iw (Integer width) literal <? Z.of_nat (integer_bits width))=true ->
  scalar_arguments_check iw (scalar_operands operation) [first;make_bits iw (Integer width) literal]=true ->
  nonpoison_scalar first ->
  exists bits,eval_scalar iw operation [first;make_bits iw (Integer width) literal]=
    Returned (make_bits iw (Integer width) bits).
Proof.
  intros iw operation code width literal first Ecode Etype Hcode Hop Hbound Hargs [ty [bits ->]].
  unfold eval_scalar;rewrite Hop,Hargs;unfold eval_scalar_payload;rewrite Ecode,Etype.
  cbn [payload_of make_bits];destruct code;cbn in Hcode;try discriminate;
    cbn [eval_binary_payload scalar_bits];rewrite Hbound;eexists;reflexivity.
Qed.

Theorem constant_shift_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_constant_shift_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [result operation operands| | | | | | | | | | |];
    cbn [check_constant_shift_instruction] in Hcheck;try discriminate.
  destruct (constant_shift_check iw facts operation operands) eqn:Echeck;[|discriminate].
  unfold constant_shift_check in Echeck.
  destruct (scalar_instruction operation) as [literal|code| | | |] eqn:Ecode;try discriminate.
  destruct (scalar_result operation) as [width|] eqn:Etype;try discriminate.
  destruct operands as [|first [|second [|extra tail]]];try discriminate.
  repeat rewrite Bool.andb_true_iff in Echeck.
  destruct Echeck as [[[Hcode Hop] Hoperands] Hamount].
  destruct (admission_lookup facts second) as [[ty|lo hi|storage extent read write|format|format extent read write|actual literal|range_width range_lower range_upper]|] eqn:Esecond;try discriminate.
  apply Bool.andb_true_iff in Hamount as [Htype Hbound];apply scalar_type_eqb_spec in Htype.
  inversion Htype;subst actual.
  pose proof (Henv second) as Hsecond;rewrite Esecond in Hsecond.
  destruct Hsecond as [binding [Ebinding Hbinding]];cbn [admission_binding_models] in Hbinding;subst binding.
  destruct (admission_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs [Hargs Hnon]]].
  destruct (lookup_scalars_constant_second _ _ _ _ _ _ _ Ebinding Eargs) as [value ->].
  inversion Hnon as [|? ? Hvalue _];subst.
  destruct (constant_shift_scalar_total _ _ _ _ _ _ Ecode Etype Hcode Hop Hbound Hargs Hvalue) as [bits Evalue].
  assert (Hresult:admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionScalar (Integer width)) (ScalarBinding (make_bits iw (Integer width) bits))).
  { exists (normalize_bits iw (Integer width) bits);split;[reflexivity|apply normalize_bits_range]. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hresult) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

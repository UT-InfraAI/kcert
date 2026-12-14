(** * Exact nonnegative integer ranges from checked unsigned index casts.
    Bounds survive only when every source value fits the destination width.
    The rule makes no range assertion for wrapping or unbounded casts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeBinding
  StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition bounded_index_cast_operation width : scalar_operation :=
  {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer width;scalar_properties:=[]|}.
Definition derive_integer_cast_range iw facts source width := match admission_lookup facts source with
  | Some (AdmissionIndex lower upper)=>
      if (0<=?lower) && (lower<?upper) && (upper<=?scalar_modulus iw (Integer width))
      then Some (AdmissionIntegerRange width lower upper) else None
  | _=>None end.
Definition check_integer_range_instruction iw facts instruction := match instruction with
  | ScalarInstruction result
      {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer width;scalar_properties:=[]|}
      [source]=>
      match derive_integer_cast_range iw facts source width with
      | Some fact=>admission_bind facts result fact | None=>None end
  | _=>None end.

Theorem derived_integer_cast_range_total : forall iw cfg ctx base facts env source width fact,
  derive_integer_cast_range iw facts source width=Some fact ->
  admission_environment_models iw cfg ctx base facts env ->
  exists args binding,lookup_scalars env [source]=Returned args /\
    eval_scalar iw (bounded_index_cast_operation width) args=Returned binding /\
    admission_binding_models iw cfg ctx base fact (ScalarBinding binding).
Proof.
  intros iw cfg ctx base facts env source width fact Hcheck Henv.
  unfold derive_integer_cast_range in Hcheck.
  destruct (admission_lookup facts source) as [[ty|lower upper|storage extent read write|format|format extent read write|actual literal|range_width range_lower range_upper]|]
    eqn:Esource;try discriminate.
  destruct ((0<=?lower) && (lower<?upper) && (upper<=?scalar_modulus iw (Integer width))) eqn:Erange;[|discriminate].
  inversion Hcheck;subst fact;repeat rewrite Bool.andb_true_iff in Erange.
  destruct Erange as [[Hlower Horder] Hupper];apply Z.leb_le in Hlower,Hupper;apply Z.ltb_lt in Horder.
  pose proof (Henv source) as Hsource;rewrite Esource in Hsource.
  destruct Hsource as [binding [Ebinding [bits [-> [Hvalid Hbounds]]]]].
  assert (Hinteger:value_well_formed iw (Bits (Integer width) bits)) by (unfold value_well_formed;lia).
  exists [Bits Index bits],(make_bits iw (Integer width) bits);split.
  - cbn [lookup_scalars];rewrite Ebinding;reflexivity.
  - split.
    + assert (Hop:validate_scalar_operation iw (bounded_index_cast_operation width)=true) by (destruct width;reflexivity).
      unfold eval_scalar;rewrite Hop;cbn [bounded_index_cast_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb].
      rewrite (proj2 (value_wfb_spec _ _) Hvalid);reflexivity.
    + unfold make_bits;rewrite (normalize_bits_small _ _ _ Hinteger).
      exists bits;split;[reflexivity|split;assumption].
Qed.

Theorem integer_range_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_integer_range_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [result [opcode inputs output properties] operands| | | | | | | | | | |];
    cbn [check_integer_range_instruction] in Hcheck;try discriminate.
  destruct opcode as [literal|code|predicate|cast| |name];try discriminate;destruct cast;try discriminate.
  destruct inputs as [|[input_width|] [|extra tail]];try discriminate;
    destruct output as [width|];try discriminate;destruct properties;try discriminate;
    destruct operands as [|source [|extra tail]];try discriminate.
  destruct (derive_integer_cast_range iw facts source width) as [fact|] eqn:Ederived;[|discriminate].
  destruct (derived_integer_cast_range_total _ _ _ _ _ _ _ _ _ Ederived Henv) as [args [binding [Eargs [Evalue Hvalue]]]].
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hcheck Henv Hvalue) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];unfold bounded_index_cast_operation in Evalue;rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

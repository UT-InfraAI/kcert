(** * Checked unsigned integer ranges and widening back to index.
    Only source-derived ranges are consumed. Wrapping and missing facts refuse. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
  StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition unsigned_integer_range_lookup facts width id :=
  match admission_lookup facts id with
  | Some (AdmissionIntegerRange actual lower upper)=>
      if integer_width_eqb actual width then Some (lower,upper) else None
  | _=>None end.

Lemma unsigned_integer_range_lookup_sound : forall iw cfg ctx base facts env width id lower upper,
  unsigned_integer_range_lookup facts width id=Some (lower,upper) ->
  admission_environment_models iw cfg ctx base facts env ->
  exists bits,env id=Some (ScalarBinding (Bits (Integer width) bits)) /\
    value_well_formed iw (Bits (Integer width) bits) /\ lower<=bits<upper.
Proof.
  intros iw cfg ctx base facts env width id lower upper Checked Models.
  unfold unsigned_integer_range_lookup in Checked.
  destruct (admission_lookup facts id) as [[ty|lo hi|storage extent read write|format|
    format extent read write|actual literal|actual lo hi]|] eqn:Found;try discriminate.
  destruct (integer_width_eqb actual width) eqn:Equal;[|discriminate].
  change (scalar_type_eqb (Integer actual) (Integer width)=true) in Equal.
  apply scalar_type_eqb_spec in Equal;inversion Equal;subst actual.
  inversion Checked;subst lo hi.
  specialize (Models id);rewrite Found in Models.
  destruct Models as [binding [Binding [bits [Value [Valid Range]]]]].
  subst binding;exists bits;auto.
Qed.

Definition unsigned_integer_binary_operation width code : scalar_operation :=
  {|scalar_instruction:=Binary code;scalar_operands:=[Integer width;Integer width];
    scalar_result:=Integer width;scalar_properties:=[]|}.
Definition unsigned_integer_binary_value code first second := match code with
  | Add=>first+second | Mul=>first*second | DivU=>first/second | RemU=>first mod second | _=>0 end.
Definition unsigned_integer_binary_interval code lower upper divisor divisor_end := match code with
  | Add=>Some (lower+divisor,upper+divisor_end-1)
  | Mul=>Some (lower*divisor,(upper-1)*(divisor_end-1)+1)
  | DivU=>if (0<?divisor) && (divisor_end=?divisor+1)
      then Some (lower/divisor,(upper-1)/divisor+1) else None
  | RemU=>if (0<?divisor) && (divisor_end=?divisor+1) then Some (0,divisor) else None
  | _=>None end.
Definition derive_unsigned_integer_binary iw facts width code first second :=
  match unsigned_integer_range_lookup facts width first,unsigned_integer_range_lookup facts width second with
  | Some (lower,upper),Some (divisor,divisor_end)=>
      if (0<=?lower) && (lower<?upper) && (upper<=?scalar_modulus iw (Integer width)) &&
         (0<=?divisor) && (divisor<?divisor_end) && (divisor_end<=?scalar_modulus iw (Integer width)) then
        match unsigned_integer_binary_interval code lower upper divisor divisor_end with
        | Some (result_lower,result_upper)=>
            if (0<=?result_lower) && (result_lower<?result_upper) &&
              (result_upper<=?scalar_modulus iw (Integer width))
            then Some (AdmissionIntegerRange width result_lower result_upper) else None
        | None=>None end
      else None
  | _,_=>None end.

Lemma unsigned_integer_binary_interval_sound : forall code lower upper divisor divisor_end
    result_lower result_upper first second,
  0<=lower -> lower<upper -> 0<=divisor -> divisor<divisor_end ->
  lower<=first<upper -> divisor<=second<divisor_end ->
  unsigned_integer_binary_interval code lower upper divisor divisor_end=Some (result_lower,result_upper) ->
  (code=Add \/ code=Mul \/ code=DivU \/ code=RemU) /\
  ((code=DivU \/ code=RemU) -> 0<second) /\
  result_lower<=unsigned_integer_binary_value code first second<result_upper.
Proof.
  intros code lower upper divisor divisor_end result_lower result_upper first second
    Lower Order Divisor DivisorOrder First Second Checked.
  destruct code;cbn [unsigned_integer_binary_interval] in Checked;try discriminate.
  - inversion Checked;subst;split;[auto|split;[intros [Bad|Bad];discriminate|]].
    cbn [unsigned_integer_binary_value];lia.
  - inversion Checked;subst;split;[auto|split;[intros [Bad|Bad];discriminate|]].
    cbn [unsigned_integer_binary_value];nia.
  - destruct ((0<?divisor) && (divisor_end=?divisor+1)) eqn:Constant;[|discriminate].
    apply Bool.andb_true_iff in Constant as [Positive End].
    apply Z.ltb_lt in Positive;apply Z.eqb_eq in End.
    assert (Equal:second=divisor) by lia;subst second.
    inversion Checked;subst;split;[auto|split;[auto|]].
    cbn [unsigned_integer_binary_value].
    assert (Low:lower/divisor<=first/divisor) by (apply Z.div_le_mono;lia).
    assert (High:first/divisor<=(upper-1)/divisor) by (apply Z.div_le_mono;lia).
    lia.
  - destruct ((0<?divisor) && (divisor_end=?divisor+1)) eqn:Constant;[|discriminate].
    apply Bool.andb_true_iff in Constant as [Positive End].
    apply Z.ltb_lt in Positive;apply Z.eqb_eq in End.
    assert (Equal:second=divisor) by lia;subst second.
    inversion Checked;subst;split;[auto|split;[auto|]].
    cbn [unsigned_integer_binary_value];apply Z.mod_pos_bound;exact Positive.
Qed.

Lemma unsigned_integer_binary_eval : forall iw width code first second,
  (code=Add \/ code=Mul \/ code=DivU \/ code=RemU) ->
  ((code=DivU \/ code=RemU) -> 0<second) ->
  value_well_formed iw (Bits (Integer width) first) ->
  value_well_formed iw (Bits (Integer width) second) ->
  eval_scalar iw (unsigned_integer_binary_operation width code)
    [Bits (Integer width) first;Bits (Integer width) second]=
    Returned (make_bits iw (Integer width) (unsigned_integer_binary_value code first second)).
Proof.
  intros iw width code first second Supported Positive First Second.
  assert (Schema:forall operation,validate_scalar_operation iw (unsigned_integer_binary_operation width operation)=true)
    by (intros operation;destruct operation,width;reflexivity).
  destruct Supported as [Case|[Case|[Case|Case]]];subst code;
    assert (Width:integer_width_eqb width width=true) by (destruct width;reflexivity);
    unfold eval_scalar;rewrite Schema;
    cbn [unsigned_integer_binary_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb];
    rewrite Width,(proj2 (value_wfb_spec _ _) First),(proj2 (value_wfb_spec _ _) Second);
    cbn [andb eval_scalar_payload unsigned_integer_binary_operation scalar_instruction scalar_result
      eval_binary_payload payload_of bind_execution pack_scalar unsigned_integer_binary_value];try reflexivity.
  all:rewrite (proj2 (Z.eqb_neq second 0) ltac:(assert (0<second) by (apply Positive;auto);lia));reflexivity.
Qed.

Theorem derived_unsigned_integer_binary_total : forall iw cfg ctx base facts env width code first second fact,
  derive_unsigned_integer_binary iw facts width code first second=Some fact ->
  admission_environment_models iw cfg ctx base facts env ->
  exists args binding,lookup_scalars env [first;second]=Returned args /\
    eval_scalar iw (unsigned_integer_binary_operation width code) args=Returned binding /\
    admission_binding_models iw cfg ctx base fact (ScalarBinding binding).
Proof.
  intros iw cfg ctx base facts env width code first second fact Checked Models.
  unfold derive_unsigned_integer_binary in Checked.
  destruct (unsigned_integer_range_lookup facts width first) as [[lower upper]|] eqn:FirstRange;[|discriminate].
  destruct (unsigned_integer_range_lookup facts width second) as [[divisor divisor_end]|] eqn:SecondRange;[|discriminate].
  destruct ((0<=?lower) && (lower<?upper) && (upper<=?scalar_modulus iw (Integer width)) &&
    (0<=?divisor) && (divisor<?divisor_end) && (divisor_end<=?scalar_modulus iw (Integer width))) eqn:InputBounds;[|discriminate].
  destruct (unsigned_integer_binary_interval code lower upper divisor divisor_end)
    as [[result_lower result_upper]|] eqn:ResultRange;[|discriminate].
  destruct ((0<=?result_lower) && (result_lower<?result_upper) &&
    (result_upper<=?scalar_modulus iw (Integer width))) eqn:ResultBounds;[|discriminate].
  inversion Checked;subst fact.
  repeat rewrite Bool.andb_true_iff in InputBounds.
  repeat rewrite Bool.andb_true_iff in ResultBounds.
  destruct InputBounds as [[[[[Lower Order] Upper] Divisor] DivisorOrder] DivisorEnd].
  destruct ResultBounds as [[ResultLower ResultOrder] ResultUpper].
  apply Z.leb_le in Lower,Upper,Divisor,DivisorEnd,ResultLower,ResultUpper.
  apply Z.ltb_lt in Order,DivisorOrder,ResultOrder.
  destruct (unsigned_integer_range_lookup_sound _ _ _ _ _ _ _ _ _ _ FirstRange Models)
    as [left [Left [LeftValid LeftBounds]]].
  destruct (unsigned_integer_range_lookup_sound _ _ _ _ _ _ _ _ _ _ SecondRange Models)
    as [right [Right [RightValid RightBounds]]].
  destruct (unsigned_integer_binary_interval_sound _ _ _ _ _ _ _ _ _
    Lower Order Divisor DivisorOrder LeftBounds RightBounds ResultRange)
    as [Supported [Positive Result]].
  assert (Valid:value_well_formed iw
    (Bits (Integer width) (unsigned_integer_binary_value code left right))) by (unfold value_well_formed;lia).
  exists [Bits (Integer width) left;Bits (Integer width) right],
    (make_bits iw (Integer width) (unsigned_integer_binary_value code left right));split.
  - cbn [lookup_scalars];rewrite Left,Right;reflexivity.
  - split;[apply unsigned_integer_binary_eval;assumption|].
    unfold make_bits;rewrite (normalize_bits_small _ _ _ Valid).
    exists (unsigned_integer_binary_value code left right);split;[reflexivity|split;assumption].
Qed.

Definition check_unsigned_integer_binary iw facts instruction := match instruction with
  | ScalarInstruction result {|scalar_instruction:=Binary code;
      scalar_operands:=[Integer first_width;Integer second_width];
      scalar_result:=Integer result_width;scalar_properties:=[]|} [first;second]=>
      if integer_width_eqb first_width second_width && integer_width_eqb first_width result_width then
        match derive_unsigned_integer_binary iw facts first_width code first second with
        | Some fact=>admission_bind facts result fact | None=>None end
      else None
  | _=>None end.

Lemma unsigned_integer_width_equal : forall first second,
  integer_width_eqb first second=true -> first=second.
Proof. intros first second Equal;change (scalar_type_eqb (Integer first) (Integer second)=true) in Equal.
  apply scalar_type_eqb_spec in Equal;inversion Equal;reflexivity. Qed.

Theorem unsigned_integer_binary_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_unsigned_integer_binary iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Context Checked Models Memory.
  destruct instruction as [result [opcode inputs output properties] operands| | | | | | | | | | |];
    cbn [check_unsigned_integer_binary] in Checked;try discriminate.
  destruct opcode as [literal|code|predicate|cast| |name];try discriminate.
  destruct inputs as [|[first_width|] [|[second_width|] [|extra tail]]];try discriminate;
    destruct output as [result_width|];try discriminate;destruct properties;try discriminate;
    destruct operands as [|first [|second [|extra tail]]];try discriminate.
  destruct (integer_width_eqb first_width second_width && integer_width_eqb first_width result_width) eqn:Widths;[|discriminate].
  apply Bool.andb_true_iff in Widths as [SecondWidth ResultWidth].
  apply unsigned_integer_width_equal in SecondWidth,ResultWidth;subst second_width result_width.
  destruct (derive_unsigned_integer_binary iw facts first_width code first second) as [fact|] eqn:Derived;[|discriminate].
  destruct (derived_unsigned_integer_binary_total _ _ _ _ _ _ _ _ _ _ _ Derived Models)
    as [args [binding [Arguments [Value Result]]]].
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Checked Models Result)
    as [local [Bound Local]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution];rewrite Arguments;
    cbn [bind_execution];unfold unsigned_integer_binary_operation in Value;rewrite Value;
    cbn [bind_execution];rewrite Bound;reflexivity.
Qed.

Definition canonical_unsigned_arithmetic instruction := match instruction with
  | ScalarInstruction result
      {|scalar_instruction:=Binary code;scalar_operands:=inputs;scalar_result:=output;
        scalar_properties:=[OverflowFlags false false]|} operands=>
      match code with
      | Add | Mul=>ScalarInstruction result
          {|scalar_instruction:=Binary code;scalar_operands:=inputs;scalar_result:=output;
            scalar_properties:=[]|} operands
      | _=>instruction end
  | _=>instruction end.
Lemma canonical_unsigned_arithmetic_execution : forall instruction iw cfg context fuel run env memory,
  eval_instruction_in_context iw cfg context fuel run (canonical_unsigned_arithmetic instruction) env memory=
    eval_instruction_in_context iw cfg context fuel run instruction env memory.
Proof.
  intros [result [opcode inputs output properties] operands| | | | | | | | | | |] iw cfg context fuel run env memory;
    try reflexivity.
  destruct opcode as [literal|code| | | |];try reflexivity.
  destruct code;try reflexivity.
  all:destruct properties as [|property [|extra tail]];try reflexivity;
    destruct property as [nsw nuw| |name];try reflexivity;destruct nsw,nuw;reflexivity.
Qed.
Definition check_canonical_unsigned_integer_binary iw facts instruction :=
  check_unsigned_integer_binary iw facts (canonical_unsigned_arithmetic instruction).
Theorem canonical_unsigned_integer_binary_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_canonical_unsigned_integer_binary iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Context Checked Models Memory.
  destruct (unsigned_integer_binary_instruction_total iw cfg context fuel run facts
    (canonical_unsigned_arithmetic instruction) next base env memory Context Checked Models Memory)
    as [local [final [Execution Rest]]].
  rewrite canonical_unsigned_arithmetic_execution in Execution;exists local,final;auto.
Qed.

Definition unsigned_index_widen_operation width : scalar_operation :=
  {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Integer width];
    scalar_result:=Index;scalar_properties:=[]|}.
Definition derive_unsigned_index_widen iw facts source width :=
  match unsigned_integer_range_lookup facts width source with
  | Some (lower,upper)=>if (0<=?lower) && (lower<?upper) && (upper<=?scalar_half iw Index)
      then Some (AdmissionIndex lower upper) else None
  | None=>None end.
Definition check_unsigned_index_widen iw facts instruction := match instruction with
  | ScalarInstruction result
      {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Integer width];
        scalar_result:=Index;scalar_properties:=[]|} [source]=>
      match derive_unsigned_index_widen iw facts source width with
      | Some fact=>admission_bind facts result fact | None=>None end
  | _=>None end.

Lemma unsigned_index_widen_eval : forall iw width bits,
  value_well_formed iw (Bits (Integer width) bits) ->
  eval_scalar iw (unsigned_index_widen_operation width) [Bits (Integer width) bits]=
    Returned (make_bits iw Index bits).
Proof.
  intros iw width bits Valid.
  assert (Schema:validate_scalar_operation iw (unsigned_index_widen_operation width)=true)
    by (destruct width;reflexivity).
  assert (Width:integer_width_eqb width width=true) by (destruct width;reflexivity).
  unfold eval_scalar;rewrite Schema.
  cbn [unsigned_index_widen_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb].
  rewrite Width,(proj2 (value_wfb_spec _ _) Valid);reflexivity.
Qed.

Theorem derived_unsigned_index_widen_total : forall iw cfg ctx base facts env source width fact,
  derive_unsigned_index_widen iw facts source width=Some fact ->
  admission_environment_models iw cfg ctx base facts env ->
  exists args binding,lookup_scalars env [source]=Returned args /\
    eval_scalar iw (unsigned_index_widen_operation width) args=Returned binding /\
    admission_binding_models iw cfg ctx base fact (ScalarBinding binding).
Proof.
  intros iw cfg ctx base facts env source width fact Checked Models.
  unfold derive_unsigned_index_widen in Checked.
  destruct (unsigned_integer_range_lookup facts width source) as [[lower upper]|] eqn:Range;[|discriminate].
  destruct ((0<=?lower) && (lower<?upper) && (upper<=?scalar_half iw Index)) eqn:Bounds;[|discriminate].
  inversion Checked;subst fact.
  repeat rewrite Bool.andb_true_iff in Bounds;destruct Bounds as [[Lower Order] Upper].
  apply Z.leb_le in Lower,Upper;apply Z.ltb_lt in Order.
  destruct (unsigned_integer_range_lookup_sound _ _ _ _ _ _ _ _ _ _ Range Models)
    as [bits [Binding [Valid Interval]]].
  assert (IndexValid:value_well_formed iw (Bits Index bits)).
  { assert (Half:scalar_half iw Index<scalar_modulus iw Index) by (destruct iw;vm_compute;reflexivity).
    unfold value_well_formed;lia. }
  exists [Bits (Integer width) bits],(make_bits iw Index bits);split.
  - cbn [lookup_scalars];rewrite Binding;reflexivity.
  - split;[apply unsigned_index_widen_eval;exact Valid|].
    unfold make_bits;rewrite (normalize_bits_small _ _ _ IndexValid).
    exists bits;split;[reflexivity|split;[exact IndexValid|exact Interval]].
Qed.

Theorem unsigned_index_widen_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_unsigned_index_widen iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Context Checked Models Memory.
  destruct instruction as [result [opcode inputs output properties] operands| | | | | | | | | | |];
    cbn [check_unsigned_index_widen] in Checked;try discriminate.
  destruct opcode as [literal|code|predicate|cast| |name];try discriminate;destruct cast;try discriminate.
  destruct inputs as [|[width|] [|extra tail]];try discriminate;
    destruct output;try discriminate;destruct properties;try discriminate;
    destruct operands as [|source [|extra tail]];try discriminate.
  destruct (derive_unsigned_index_widen iw facts source width) as [fact|] eqn:Derived;[|discriminate].
  destruct (derived_unsigned_index_widen_total _ _ _ _ _ _ _ _ _ Derived Models)
    as [args [binding [Arguments [Value Result]]]].
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Checked Models Result)
    as [local [Bound Local]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution];rewrite Arguments;
    cbn [bind_execution];unfold unsigned_index_widen_operation in Value;rewrite Value;
    cbn [bind_execution];rewrite Bound;reflexivity.
Qed.

(** * Exact decoded operations for generated lane transport.
    The normalized arithmetic and memory operations use the existing scalar
    decoder. Successful decoding retains their fixed operation correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR StaticTypes StaticStructured
  NormalizedTypes NormalizedPrimitive NormalizedVector.
From Kcert.Spec.machine Require Import VectorTransport.
From Kcert.Analyses Require Import admission.LaunchAdmission vector.VectorGroupIndices.
Import ListNotations.
Open Scope Z_scope.

Lemma vector_normalized_constant_decoded : forall iw env id value instruction final,
  decode_normalized_primitive iw env (normalized_vector_constant id value)=Some (instruction,final) ->
  instruction=ScalarInstruction id (vector_index_constant_operation (normalize_bits iw Index value)) [].
Proof.
  intros iw env id value instruction final E.
  change (match check_instruction iw env
      (ScalarInstruction id (vector_index_constant_operation (normalize_bits iw Index value)) []) with
    | Some next=>if operand_typesb next [id] [ScalarType Index] then
        Some (ScalarInstruction id (vector_index_constant_operation (normalize_bits iw Index value)) [],next)
      else None
    | None=>None end=Some (instruction,final)) in E.
  destruct (check_instruction _ _ _) as [next|];[|discriminate].
  destruct (operand_typesb _ _ _);[|discriminate];inversion E;reflexivity.
Qed.

Theorem vector_normalized_lane_memory_decoded : forall transport index lane iw env instruction final,
  decode_normalized_primitive iw env (normalized_vector_lane_operation transport index lane)=Some (instruction,final) ->
  instruction=match normalized_vector_mode transport with
    | NormalizedVectorLoad=>LoadInstruction lane (normalized_vector_view transport) [index]
    | NormalizedVectorStore=>StoreInstruction (normalized_vector_view transport) lane [index] end.
Proof.
  intros transport index lane iw env instruction final E.
  unfold decode_normalized_primitive in E.
  destruct (normalized_vector_mode transport) eqn:Emode;
    unfold normalized_vector_lane_operation in E;rewrite Emode in E;
    cbn [primitive_region_count primitive_name primitive_operands primitive_results
      primitive_attributes primitive_static_site lookup_named primitive_codes decode_annotations] in E|-*.
  all:destruct (decode_normalized_type iw (normalized_vector_view_type transport)) as [view_type|] eqn:Eview;cbn in E;try discriminate.
  all:destruct (decode_normalized_type iw (normalized_vector_scalar_type (normalized_vector_kind transport))) as [value_type|]
      eqn:Evalue;cbn in E;try discriminate.
  all:cbn [construct_code construct_floating_instruction primitive_floating_code construct_integer_code] in E.
  all:repeat match type of E with
    | context[if ?condition then _ else _]=>let equation:=fresh "Echeck" in destruct condition eqn:equation;cbn in E;try discriminate
    | context[match ?outcome with Some _=>_ | None=>_ end]=>let result:=fresh "checked" in let equation:=fresh "Echecked" in
        destruct outcome as [result|] eqn:equation;cbn in E;try discriminate
    end.
  all:inversion E;reflexivity.
Qed.

Definition vector_memory_instructions transport :=
  map (fun pair=>match normalized_vector_mode transport with
    | NormalizedVectorLoad=>LoadInstruction (snd pair) (normalized_vector_view transport) [fst pair]
    | NormalizedVectorStore=>StoreInstruction (normalized_vector_view transport) (snd pair) [fst pair] end)
    (combine (four_lanes (normalized_vector_indices transport)) (four_lanes (normalized_vector_lanes transport))).

Theorem vector_normalized_memory_expansion_decoded : forall transport iw env instructions final,
  decode_normalized_primitive_sequence iw env (normalized_vector_memory_expansion transport)=Some (instructions,final) ->
  instructions=vector_memory_instructions transport.
Proof.
  intros transport iw env instructions final E.
  unfold normalized_vector_memory_expansion,vector_memory_instructions in E|-*.
  remember (combine (four_lanes (normalized_vector_indices transport)) (four_lanes (normalized_vector_lanes transport))) as pairs eqn:Epairs in E|-*.
  clear Epairs;revert env instructions final E;induction pairs as [|[index lane] rest IH];intros env instructions final E.
  - cbn [map decode_normalized_primitive_sequence] in E;inversion E;reflexivity.
  - change (match decode_normalized_primitive iw env (normalized_vector_lane_operation transport index lane) with
      | Some (head,middle)=>match decode_normalized_primitive_sequence iw middle
          (map (fun pair=>normalized_vector_lane_operation transport (fst pair) (snd pair)) rest) with
        | Some (tail,after)=>Some (head::tail,after) | None=>None end
      | None=>None end=Some (instructions,final)) in E.
    destruct (decode_normalized_primitive iw env (normalized_vector_lane_operation transport index lane)) as [[head middle]|]
      eqn:Ehead;[|discriminate].
    destruct (decode_normalized_primitive_sequence iw middle (map (fun pair=>normalized_vector_lane_operation transport (fst pair) (snd pair)) rest))
      as [[tail after]|] eqn:Etail;[|discriminate].
    inversion E;subst instructions after;cbn [map].
    rewrite (vector_normalized_lane_memory_decoded _ _ _ _ _ _ _ Ehead),(IH _ _ _ Etail);reflexivity.
Qed.


Lemma vector_normalized_add_decoded : forall iw env id first second instruction final,
  decode_normalized_primitive iw env (normalized_vector_add id first second)=Some (instruction,final) ->
  instruction=ScalarInstruction id (index_arithmetic_operation IndexSum) [first;second].
Proof.
  intros iw env id first second instruction final E.
  change ((if operand_typesb env [first;second] [ScalarType Index;ScalarType Index] then
    match check_instruction iw env (ScalarInstruction id (index_arithmetic_operation IndexSum) [first;second]) with
    | Some next=>if operand_typesb next [id] [ScalarType Index] then
        Some (ScalarInstruction id (index_arithmetic_operation IndexSum) [first;second],next) else None
    | None=>None end else None)=Some (instruction,final)) in E.
  destruct (operand_typesb env _ _);[|discriminate].
  destruct (check_instruction _ _ _) as [next|];[|discriminate].
  destruct (operand_typesb next _ _);[|discriminate];inversion E;reflexivity.
Qed.

Theorem vector_normalized_index_prefix_decoded : forall transport iw env instructions final,
  decode_normalized_primitive_sequence iw env (normalized_vector_index_prefix transport)=Some (instructions,final) ->
  instructions=vector_group_index_prefix transport.
Proof.
  intros transport iw env instructions final E.
  unfold normalized_vector_index_prefix in E;cbn [decode_normalized_primitive_sequence] in E.
  destruct (decode_normalized_primitive _ env _) as [[i1 e1]|] eqn:E1;[|discriminate].
  destruct (decode_normalized_primitive _ e1 _) as [[i2 e2]|] eqn:E2;[|discriminate].
  destruct (decode_normalized_primitive _ e2 _) as [[i3 e3]|] eqn:E3;[|discriminate].
  destruct (decode_normalized_primitive _ e3 _) as [[i4 e4]|] eqn:E4;[|discriminate].
  destruct (decode_normalized_primitive _ e4 _) as [[i5 e5]|] eqn:E5;[|discriminate].
  destruct (decode_normalized_primitive _ e5 _) as [[i6 e6]|] eqn:E6;[|discriminate].
  inversion E;subst instructions final.
  apply vector_normalized_constant_decoded in E1,E2,E3.
  apply vector_normalized_add_decoded in E4,E5,E6;subst i1 i2 i3 i4 i5 i6.
  destruct iw;reflexivity.
Qed.

Theorem vector_normalized_sequence_append : forall iw env prefix suffix instructions final,
  decode_normalized_primitive_sequence iw env (prefix++suffix)=Some (instructions,final) ->
  exists first middle second,
    decode_normalized_primitive_sequence iw env prefix=Some (first,middle) /\
    decode_normalized_primitive_sequence iw middle suffix=Some (second,final) /\
    instructions=first++second.
Proof.
  intros iw env prefix;revert env;induction prefix as [|source rest IH];intros env suffix instructions final E.
  - exists [],env,instructions;cbn;auto.
  - cbn [app decode_normalized_primitive_sequence] in E.
    destruct (decode_normalized_primitive iw env source) as [[instruction middle]|] eqn:Ehead;[|discriminate].
    destruct (decode_normalized_primitive_sequence iw middle (rest++suffix)) as [[tail after]|] eqn:Etail;[|discriminate].
    inversion E;subst instructions after.
    destruct (IH middle suffix tail final Etail) as [first [local [second [Efirst [Esecond Elist]]]]].
    exists (instruction::first),local,second;split;[cbn;rewrite Ehead,Efirst;reflexivity|].
    split;[exact Esecond|cbn;rewrite Elist;reflexivity].
Qed.

Theorem vector_normalized_transport_decoded_prefix : forall transport iw env instructions final,
  decode_normalized_vector_transport iw env transport=Some (instructions,final) ->
  exists middle memory,
    instructions=vector_group_index_prefix transport++memory /\
    decode_normalized_primitive_sequence iw env (normalized_vector_index_prefix transport)=
      Some (vector_group_index_prefix transport,middle) /\
    decode_normalized_primitive_sequence iw middle (normalized_vector_memory_expansion transport)=Some (memory,final).
Proof.
  intros transport iw env instructions final E;unfold decode_normalized_vector_transport in E.
  destruct (normalized_vector_shapeb transport);[|discriminate].
  unfold normalized_vector_expansion in E.
  destruct (vector_normalized_sequence_append _ _ _ _ _ _ E)
    as [first [middle [memory [Efirst [Ememory Elist]]]]].
  pose proof (vector_normalized_index_prefix_decoded _ _ _ _ _ Efirst) as Eprefix;subst first.
  exists middle,memory;auto.
Qed.

Theorem vector_normalized_transport_decoded : forall transport iw env instructions final,
  decode_normalized_vector_transport iw env transport=Some (instructions,final) ->
  instructions=vector_group_index_prefix transport++vector_memory_instructions transport.
Proof.
  intros transport iw env instructions final E.
  destruct (vector_normalized_transport_decoded_prefix _ _ _ _ _ E)
    as [middle [memory [Elist [Eprefix Ememory]]]].
  rewrite (vector_normalized_memory_expansion_decoded _ _ _ _ _ Ememory) in Elist;exact Elist.
Qed.

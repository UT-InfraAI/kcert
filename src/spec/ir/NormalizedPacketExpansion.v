(** * Exact scalar expansion of admitted normalized transport nodes.
    Successful decoding retains the same structured region after expansion.
    Source instruction movement requires a separate transformation proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticStructured
  NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro NormalizedStructured.
Import ListNotations.

Fixpoint normalized_primitive_body operations following := match operations with
  | []=>following
  | operation::rest=>NormalizedDo (NormalizedPrimitiveInstruction operation) (normalized_primitive_body rest following) end.
Theorem normalized_primitive_body_decodes : forall operations iw env expected returns following,
  decode_normalized_body iw env expected returns (normalized_primitive_body operations following)=
    match decode_normalized_primitive_sequence iw env operations with
    | Some (instructions,middle)=>match decode_normalized_body iw middle expected returns following with
      | Some tail=>Some (fold_right RegionDo tail instructions) | None=>None end
    | None=>None end.
Proof.
  induction operations as [|operation operations IH];intros iw env expected returns following.
  - cbn [normalized_primitive_body fold_right decode_normalized_primitive_sequence].
    destruct (decode_normalized_body iw env expected returns following);reflexivity.
  - cbn [normalized_primitive_body fold_right decode_normalized_body decode_normalized_instruction
      decode_normalized_primitive_sequence].
    destruct (decode_normalized_primitive iw env operation) as [[instruction middle]|];[|reflexivity].
    rewrite IH.
    destruct (decode_normalized_primitive_sequence iw middle operations) as [[instructions final]|];[|reflexivity].
    destruct (decode_normalized_body iw final expected returns following);reflexivity.
Qed.
Fixpoint normalized_transport_scalar_region (source:normalized_region) {struct source} : normalized_region :=
  match source with NormalizedRegion header body=>NormalizedRegion header (normalized_transport_scalar_body body) end
with normalized_transport_scalar_body (source:normalized_body) {struct source} : normalized_body := match source with
  | NormalizedEnd operation=>NormalizedEnd operation
  | NormalizedDo instruction next=>NormalizedDo (normalized_transport_scalar_instruction instruction) (normalized_transport_scalar_body next)
  | NormalizedVectorDo transport next=>normalized_primitive_body (normalized_vector_expansion transport) (normalized_transport_scalar_body next)
  | NormalizedPacketDo packet next=>normalized_primitive_body (fp16_packet_expansion packet) (normalized_transport_scalar_body next)
  | NormalizedMacroDo macro_value next=>normalized_primitive_body(normalized_macro_expansion macro_value)(normalized_transport_scalar_body next) end
with normalized_transport_scalar_instruction (source:normalized_instruction) {struct source} : normalized_instruction := match source with
  | NormalizedPrimitiveInstruction operation=>NormalizedPrimitiveInstruction operation
  | NormalizedIfInstruction operation yes no=>NormalizedIfInstruction operation (normalized_transport_scalar_region yes) (normalized_transport_scalar_region no)
  | NormalizedForInstruction operation body=>NormalizedForInstruction operation (normalized_transport_scalar_region body)
  | UnsupportedStructuredInstruction name=>UnsupportedStructuredInstruction name end.

Theorem normalized_transport_scalar_decoding : forall iw,
  (forall source env expected returns decoded,
    decode_normalized_region iw env expected returns source=Some decoded ->
    decode_normalized_region iw env expected returns (normalized_transport_scalar_region source)=Some decoded) /\
  (forall source env expected returns decoded,
    decode_normalized_body iw env expected returns source=Some decoded ->
    decode_normalized_body iw env expected returns (normalized_transport_scalar_body source)=Some decoded) /\
  (forall source env decoded final,
    decode_normalized_instruction iw env source=Some (decoded,final) ->
    decode_normalized_instruction iw env (normalized_transport_scalar_instruction source)=Some (decoded,final)).
Proof.
  intro iw;apply normalized_structured_mutind.
  - intros header body IHbody env expected returns decoded H.
    cbn -[decode_annotations bind_types check_region] in H |- *.
    destruct (Nat.eqb (normalized_block_count header) 1 && no_attributes (normalized_region_attributes header));[|discriminate].
    destruct (decode_annotations iw (normalized_block_arguments header)) as [arguments|];[|discriminate].
    destruct (bind_types env (map fst (normalized_block_arguments header)) arguments) as [local|];[|discriminate].
    destruct (decode_normalized_body iw local expected returns body) as [target|] eqn:Ebody;[|discriminate].
    rewrite (IHbody _ _ _ _ Ebody);exact H.
  - intros;exact H.
  - intros source IHsource next IHnext env expected returns decoded H.
    cbn [normalized_transport_scalar_body decode_normalized_body] in H |- *.
    destruct (decode_normalized_instruction iw env source) as [[instruction middle]|] eqn:Esource;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    rewrite (IHsource _ _ _ Esource),(IHnext _ _ _ _ Enext);exact H.
  - intros transport next IHnext env expected returns decoded H.
    cbn [normalized_transport_scalar_body decode_normalized_body] in H |- *.
    unfold decode_normalized_vector_transport in H.
    destruct (normalized_vector_shapeb transport);[|discriminate].
    destruct (decode_normalized_primitive_sequence iw env (normalized_vector_expansion transport)) as [[instructions middle]|] eqn:Etransport;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    rewrite normalized_primitive_body_decodes,Etransport,(IHnext _ _ _ _ Enext);exact H.
  - intros packet next IHnext env expected returns decoded H.
    cbn [normalized_transport_scalar_body decode_normalized_body] in H |- *.
    unfold decode_normalized_fp16_packet in H.
    destruct (fp16_packet_shapeb packet);[|discriminate].
    destruct (decode_normalized_primitive_sequence iw env (fp16_packet_expansion packet)) as [[instructions middle]|] eqn:Epacket;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    rewrite normalized_primitive_body_decodes,Epacket,(IHnext _ _ _ _ Enext);exact H.
  - intros macro_value next IHnext env expected returns decoded H.
    cbn[normalized_transport_scalar_body decode_normalized_body]in H|-*.
    unfold decode_normalized_macro in H.
    destruct(normalized_macro_shapeb macro_value&&normalized_macro_inputs_typedb env macro_value);[|discriminate].
    destruct(decode_normalized_primitive_sequence iw env(normalized_macro_expansion macro_value))as[[instructions middle]|]eqn:Pair;[|discriminate].
    destruct(decode_normalized_body iw middle expected returns next)as[tail|]eqn:Next;[|discriminate].
    rewrite normalized_primitive_body_decodes,Pair,(IHnext _ _ _ _ Next);exact H.
  - intros;exact H.
  - intros source yes IHyes no IHno env decoded final H.
    cbn -[decode_structured_header decode_normalized_region finish_decoded_instruction] in H |- *.
    destruct (decode_structured_header iw env "scf.if" 2 source) as [[inputs outputs]|];[|discriminate].
    destruct (map fst (primitive_operands source)) as [|condition [|extra rest]];try discriminate.
    destruct (decode_normalized_region iw env YieldTerminator outputs yes) as [yes_body|] eqn:Eyes;[|discriminate].
    destruct (decode_normalized_region iw env YieldTerminator outputs no) as [no_body|] eqn:Eno;[|discriminate].
    rewrite (IHyes _ _ _ _ Eyes),(IHno _ _ _ _ Eno);exact H.
  - intros source body IHbody env decoded final H.
    cbn -[decode_structured_header decode_normalized_region finish_decoded_instruction] in H |- *.
    destruct (decode_structured_header iw env "scf.for" 1 source) as [[inputs outputs]|];[|discriminate].
    destruct (map fst (primitive_operands source)) as [|lower [|upper [|step initial]]];try discriminate.
    destruct (decode_normalized_region iw env YieldTerminator outputs body) as [local_body|] eqn:Ebody;[|discriminate].
    rewrite (IHbody _ _ _ _ Ebody);exact H.
  - intros;exact H.
Qed.
Theorem normalized_transport_scalar_region_same : forall iw env expected returns source decoded,
  decode_normalized_region iw env expected returns source=Some decoded ->
  decode_normalized_region iw env expected returns (normalized_transport_scalar_region source)=Some decoded.
Proof. intros;apply (proj1 (normalized_transport_scalar_decoding iw));exact H. Qed.
Theorem normalized_transport_scalar_body_same : forall iw env expected returns source decoded,
  decode_normalized_body iw env expected returns source=Some decoded ->
  decode_normalized_body iw env expected returns (normalized_transport_scalar_body source)=Some decoded.
Proof. intros;apply (proj1 (proj2 (normalized_transport_scalar_decoding iw)));exact H. Qed.
Theorem normalized_transport_scalar_instruction_same : forall iw env source instruction final,
  decode_normalized_instruction iw env source=Some (instruction,final) ->
  decode_normalized_instruction iw env (normalized_transport_scalar_instruction source)=Some (instruction,final).
Proof. intros;apply (proj2 (proj2 (normalized_transport_scalar_decoding iw)));exact H. Qed.

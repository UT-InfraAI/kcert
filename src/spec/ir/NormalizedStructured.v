(** * Selected normalized SCF regions and terminators
    Functions provide the outer terminator kind and declared result types. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro FloatingOps.
Import ListNotations.
Open Scope string_scope.
Inductive terminator_kind := FunctionTerminator | KernelTerminator | YieldTerminator.
Definition terminator_name kind := match kind with FunctionTerminator=>"func.return" | KernelTerminator=>"gpu.return" | YieldTerminator=>"scf.yield" end.
Definition terminator_exit kind := match kind with YieldTerminator=>YieldExit | _=>ReturnExit end.
Definition no_attributes (attrs:list (string*normalized_attribute)) : bool := match attrs with []=>true | _=>false end.
Lemma no_attributes_spec : forall attrs,no_attributes attrs=true <-> attrs=[].
Proof. destruct attrs;cbn;split;intros H;try discriminate;reflexivity. Qed.
Definition structured_attributes_validb name attrs := match attrs with
  | []=>true
  | [(key,LoopUnrollCount count)]=>String.eqb name "scf.for" &&
      String.eqb key "loop_annotation" && loop_unroll_count_validb count
  | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
      String.eqb name "scf.for" && Nat.eqb width 32 &&
      (((String.eqb key "kcert.phase_staging" || String.eqb key "kcert.row_packed" ||
         String.eqb key "kcert.window_narrow" ||
         String.eqb key "kcert.wgmma_split" || String.eqb key "kcert.window_prerounded") && Z.eqb value 1) ||
       (String.eqb key "kcert.wgmma_tma" && (1 <=? value)%Z && (value <=? 6)%Z) ||
       (String.eqb key "kcert.split_tf32_conv" && (Z.eqb value 128 || Z.eqb value 256)) ||
       (String.eqb key "kcert.window_prerounded" && Z.eqb value 2))
  | _=>false end.
Lemma structured_attributes_validb_exact : forall name attrs,
  structured_attributes_validb name attrs=true ->
  attrs=[] \/ (exists count,name="scf.for" /\ attrs=[("loop_annotation",LoopUnrollCount count)] /\ (2<=count<=64)%Z) \/
  (name="scf.for" /\ attrs=[("kcert.phase_staging",IntegerLiteral 1 (NormalizedInteger 32 Signless))]) \/
  (name="scf.for" /\ attrs=[("kcert.row_packed",IntegerLiteral 1 (NormalizedInteger 32 Signless))]) \/
  (name="scf.for" /\ attrs=[("kcert.window_narrow",IntegerLiteral 1 (NormalizedInteger 32 Signless))]) \/
  (exists mode,name="scf.for" /\ attrs=[("kcert.wgmma_tma",IntegerLiteral mode (NormalizedInteger 32 Signless))] /\ (1<=mode<=6)%Z) \/
  (name="scf.for" /\ attrs=[("kcert.wgmma_split",IntegerLiteral 1 (NormalizedInteger 32 Signless))]) \/
  (exists mode,name="scf.for" /\ attrs=[("kcert.window_prerounded",IntegerLiteral mode (NormalizedInteger 32 Signless))] /\ (mode=1 \/ mode=2)%Z) \/
  (exists slots,name="scf.for" /\ attrs=[("kcert.split_tf32_conv",IntegerLiteral slots (NormalizedInteger 32 Signless))] /\
    (slots=128 \/ slots=256)%Z).
Proof.
  intros name [|[key attr] rest] Checked;[left;reflexivity|].
  destruct rest as [|extra rest].
  - destruct attr;cbn [structured_attributes_validb] in Checked;try discriminate.
    + destruct ty;try discriminate;destruct signedness;try discriminate.
      apply Bool.andb_true_iff in Checked as [Header Variant].
      apply Bool.andb_true_iff in Header as [Name Width].
      apply String.eqb_eq in Name;apply Nat.eqb_eq in Width.
      apply Bool.orb_true_iff in Variant as [Variant|Periodic].
      2: { apply Bool.andb_true_iff in Periodic as [Key Value].
           apply String.eqb_eq in Key;apply Z.eqb_eq in Value.
           do 7 right;left;exists 2%Z;subst;auto. }
      apply Bool.orb_true_iff in Variant as [Within|Three].
      apply Bool.orb_true_iff in Within as [Old|Wgmma].
      * apply Bool.andb_true_iff in Old as [Key Value];apply Z.eqb_eq in Value.
        repeat rewrite Bool.orb_true_iff in Key.
        destruct Key as [[[[Key|Key]|Key]|Key]|Key];apply String.eqb_eq in Key;subst;try tauto.
        do 7 right;left;exists 1%Z;auto.
      * repeat rewrite Bool.andb_true_iff in Wgmma.
        destruct Wgmma as [[Key Lower] Upper];apply String.eqb_eq in Key;apply Z.leb_le in Lower,Upper.
        right;right;right;right;right;left;exists value;subst;repeat split;auto.
      * apply Bool.andb_true_iff in Three as [Key Slots];apply String.eqb_eq in Key.
        rewrite Bool.orb_true_iff,!Z.eqb_eq in Slots.
        subst name key width;repeat right;exists value;repeat split;try reflexivity;exact Slots.
    + repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[Name Key] Count].
      apply String.eqb_eq in Name,Key;apply loop_unroll_count_validb_spec in Count.
      subst;right;left;exists count;repeat split;try reflexivity;lia.
  - destruct attr;try destruct ty;try destruct signedness;discriminate.
Qed.
Definition decode_structured_header iw env name regions source : option (list runtime_type*list runtime_type) :=
  if String.eqb (primitive_name source) name && Nat.eqb (primitive_region_count source) regions && structured_attributes_validb name (primitive_attributes source) then
    match decode_annotations iw (primitive_operands source),decode_annotations iw (primitive_results source) with
    | Some inputs,Some outputs=>if operand_typesb env (map fst (primitive_operands source)) inputs then Some (inputs,outputs) else None
    | _,_=>None end else None.
Definition structured_header_corresponds iw env name regions source inputs outputs : Prop :=
  primitive_name source=name /\ primitive_region_count source=regions /\ structured_attributes_validb name (primitive_attributes source)=true /\
  Forall2 (normalized_type_corresponds iw) (map snd (primitive_operands source)) inputs /\
  Forall2 (normalized_type_corresponds iw) (map snd (primitive_results source)) outputs /\
  operand_types env (map fst (primitive_operands source)) inputs.
Lemma decode_structured_header_sound : forall iw env name regions source inputs outputs,
  decode_structured_header iw env name regions source=Some (inputs,outputs) ->
  structured_header_corresponds iw env name regions source inputs outputs.
Proof.
  intros iw env name regions source inputs outputs H;unfold decode_structured_header in H.
  destruct (String.eqb (primitive_name source) name && Nat.eqb (primitive_region_count source) regions && structured_attributes_validb name (primitive_attributes source)) eqn:E;[|discriminate].
  destruct (decode_annotations iw (primitive_operands source)) as [ins|] eqn:Eins;[|discriminate].
  destruct (decode_annotations iw (primitive_results source)) as [outs|] eqn:Eouts;[|discriminate].
  destruct (operand_typesb env (map fst (primitive_operands source)) ins) eqn:Etypes;[|discriminate].
  inversion H;subst;clear H;repeat rewrite Bool.andb_true_iff in E;destruct E as [[En Er] Ea].
  apply String.eqb_eq in En;apply Nat.eqb_eq in Er.
  split;[exact En|]. split;[exact Er|]. split;[exact Ea|].
  split;[apply decode_annotations_sound;exact Eins|]. split;[apply decode_annotations_sound;exact Eouts|apply operand_typesb_spec;exact Etypes].
Qed.
Definition decode_normalized_terminator iw env expected returns source : option structured_region :=
  match decode_structured_header iw env (terminator_name expected) 0 source with
  | Some (inputs,[])=>match primitive_results source with []=>
      if list_equalb runtime_type_eqb inputs returns then Some (RegionEnd (terminator_exit expected) (map fst (primitive_operands source))) else None
      | _=>None end | _=>None end.
Definition normalized_terminator_corresponds iw env expected returns source region : Prop :=
  structured_header_corresponds iw env (terminator_name expected) 0 source returns [] /\
  primitive_results source=[] /\ region=RegionEnd (terminator_exit expected) (map fst (primitive_operands source)).
Lemma decode_normalized_terminator_sound : forall iw env expected returns source region,
  decode_normalized_terminator iw env expected returns source=Some region ->
  normalized_terminator_corresponds iw env expected returns source region.
Proof.
  intros iw env expected returns source region H;unfold decode_normalized_terminator in H.
  destruct (decode_structured_header iw env (terminator_name expected) 0 source) as [[inputs outputs]|] eqn:E;[|discriminate].
  destruct outputs;[|discriminate]. destruct (primitive_results source) eqn:Er;[|discriminate].
  destruct (list_equalb runtime_type_eqb inputs returns) eqn:Et;[|discriminate].
  apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Et;subst inputs.
  inversion H;subst. split;[apply decode_structured_header_sound;exact E|]. split;[exact Er|reflexivity].
Qed.
Record normalized_block_header := {
  normalized_block_count:nat;
  normalized_block_arguments:list (nat*normalized_type);
  normalized_region_attributes:list (string*normalized_attribute);
}.
Inductive normalized_region := NormalizedRegion (header:normalized_block_header) (body:normalized_body)
with normalized_body :=
  | NormalizedEnd (operation:normalized_primitive)
  | NormalizedDo (instruction:normalized_instruction) (next:normalized_body)
  | NormalizedVectorDo (transport:normalized_vector_transport) (next:normalized_body)
  | NormalizedPacketDo (packet:normalized_fp16_packet) (next:normalized_body)
  | NormalizedMacroDo (macro:normalized_macro) (next:normalized_body)
with normalized_instruction :=
  | NormalizedPrimitiveInstruction (operation:normalized_primitive)
  | NormalizedIfInstruction (operation:normalized_primitive) (yes no:normalized_region)
  | NormalizedForInstruction (operation:normalized_primitive) (body:normalized_region)
  | UnsupportedStructuredInstruction (name:string).
Record decoded_region := {
  decoded_argument_ids:list nat;
  decoded_argument_types:list runtime_type;
  decoded_local_environment:type_environment;
  decoded_body:structured_region;
}.
(** A readonly conditional whose then-branch is exactly one declared software
    unary of [x] yielding its result, and whose else-branch yields [x], is one
    lazy guarded software operation. Both forms evaluate the declared
    algorithm only when the condition is true and otherwise return [x]. *)
Definition guarded_software_decoded condition (results:list nat) (outputs:list runtime_type)
    (yes no:structured_region) : option structured_instruction :=
  match results,outputs,yes,no with
  | [result],[FloatingType Binary32],
    RegionDo (FloatingInstruction local (FloatSoftwareUnary algorithm) [input]) (RegionEnd YieldExit [yielded]),
    RegionEnd YieldExit [passed]=>
      if Nat.eqb local yielded && Nat.eqb input passed
      then Some (FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [condition;input]) else None
  | _,_,_,_=>None end.
Lemma guarded_software_decoded_shape : forall condition results outputs yes no instruction,
  guarded_software_decoded condition results outputs yes no=Some instruction ->
  exists result algorithm local input,results=[result] /\ outputs=[FloatingType Binary32] /\
    yes=RegionDo (FloatingInstruction local (FloatSoftwareUnary algorithm) [input]) (RegionEnd YieldExit [local]) /\
    no=RegionEnd YieldExit [input] /\
    instruction=FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [condition;input].
Proof.
  intros condition results outputs yes no instruction H;unfold guarded_software_decoded in H.
  destruct results as [|result [|extra rest]];try discriminate.
  destruct outputs as [|[scalar|view|format|format view] [|extra rest]];try discriminate;destruct format;try discriminate.
  destruct yes as [kind ids|head following];try discriminate.
  destruct head;try discriminate.
  destruct operation;try discriminate;destruct operands as [|input [|extra rest]];try discriminate.
  destruct following as [[] [|yielded [|extra rest]]|];try discriminate.
  destruct no as [[] [|passed [|extra rest]]|];try discriminate.
  destruct (Nat.eqb result0 yielded && Nat.eqb input passed) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [El Ei];apply Nat.eqb_eq in El,Ei;subst.
  inversion H;subst;do 4 eexists;repeat split;reflexivity.
Qed.
Definition finish_decoded_instruction iw env source instruction : option (structured_instruction*type_environment) :=
  match check_instruction iw env instruction,decode_annotations iw (primitive_results source) with
  | Some final,Some types=>if operand_typesb final (map fst (primitive_results source)) types then Some (instruction,final) else None
  | _,_=>None end.
Fixpoint decode_normalized_region iw env expected returns (region:normalized_region) {struct region} : option decoded_region :=
  match region with NormalizedRegion header source_body=>
    if Nat.eqb (normalized_block_count header) 1 && no_attributes (normalized_region_attributes header) then
      match decode_annotations iw (normalized_block_arguments header) with Some arguments=>
        match bind_types env (map fst (normalized_block_arguments header)) arguments with Some local=>
          match decode_normalized_body iw local expected returns source_body with Some body=>
            if check_region iw local (terminator_exit expected) returns body then
              Some {|decoded_argument_ids:=map fst (normalized_block_arguments header);decoded_argument_types:=arguments;
                decoded_local_environment:=local;decoded_body:=body|} else None
          | None=>None end | None=>None end | None=>None end
    else None end
with decode_normalized_body iw env expected returns (body:normalized_body) {struct body} : option structured_region :=
  match body with NormalizedEnd source=>decode_normalized_terminator iw env expected returns source
  | NormalizedDo instruction next=>match decode_normalized_instruction iw env instruction with
    Some (decoded,middle)=>match decode_normalized_body iw middle expected returns next with Some tail=>Some (RegionDo decoded tail) | None=>None end
    | None=>None end
  | NormalizedVectorDo transport next=>match decode_normalized_vector_transport iw env transport with
    | Some (instructions,middle)=>match decode_normalized_body iw middle expected returns next with
      | Some tail=>Some (fold_right RegionDo tail instructions) | None=>None end
    | None=>None end
  | NormalizedPacketDo packet next=>match decode_normalized_fp16_packet iw env packet with
    | Some (instructions,middle)=>match decode_normalized_body iw middle expected returns next with
      | Some tail=>Some (fold_right RegionDo tail instructions) | None=>None end
    | None=>None end
  | NormalizedMacroDo macro_value next=>match decode_normalized_macro iw env macro_value with
    |Some(instructions,middle)=>match decode_normalized_body iw middle expected returns next with
     |Some tail=>Some(fold_right RegionDo tail instructions)|None=>None end
    |None=>None end end
with decode_normalized_instruction iw env (instruction:normalized_instruction) {struct instruction} : option (structured_instruction*type_environment) :=
  match instruction with
  | NormalizedPrimitiveInstruction source=>decode_normalized_primitive iw env source
  | NormalizedIfInstruction source yes no=>
    match decode_structured_header iw env "scf.if" 2 source with Some (inputs,outputs)=>
      match map fst (primitive_operands source) with [condition]=>
        match decode_normalized_region iw env YieldTerminator outputs yes,decode_normalized_region iw env YieldTerminator outputs no with
        | Some yes_body,Some no_body=>match decoded_argument_ids yes_body,decoded_argument_ids no_body with [],[]=>
            match guarded_software_decoded condition (map fst (primitive_results source)) outputs
              (decoded_body yes_body) (decoded_body no_body) with
            | Some guarded=>finish_decoded_instruction iw env source guarded
            | None=>finish_decoded_instruction iw env source (IfInstruction condition (map fst (primitive_results source)) outputs (decoded_body yes_body) (decoded_body no_body)) end
          | _,_=>None end | _,_=>None end
      | _=>None end | None=>None end
  | NormalizedForInstruction source body=>
    match decode_structured_header iw env "scf.for" 1 source with Some (inputs,outputs)=>
      match map fst (primitive_operands source) with lower::upper::step::initial=>
        match decode_normalized_region iw env YieldTerminator outputs body with Some local_body=>
          match decoded_argument_ids local_body with induction::arguments=>
            if list_equalb runtime_type_eqb (decoded_argument_types local_body) (ScalarType Index::outputs) then
              finish_decoded_instruction iw env source (ForInstruction lower upper step induction arguments initial
                (map fst (primitive_results source)) outputs (decoded_body local_body)) else None
          | []=>None end | None=>None end
      | _=>None end | None=>None end
  | UnsupportedStructuredInstruction _=>None end.
Lemma finish_decoded_instruction_sound : forall iw env source instruction decoded final,
  finish_decoded_instruction iw env source instruction=Some (decoded,final) ->
  decoded=instruction /\ instruction_typed iw env instruction final.
Proof.
  intros iw env source instruction decoded final H;unfold finish_decoded_instruction in H.
  destruct (check_instruction iw env instruction) as [next|] eqn:E;[|discriminate].
  destruct (decode_annotations iw (primitive_results source)) as [types|];[|discriminate].
  destruct (operand_typesb next (map fst (primitive_results source)) types);[|discriminate].
  inversion H;subst;split;[reflexivity|apply check_instruction_sound;exact E].
Qed.
Inductive normalized_region_corresponds (iw:index_width) : type_environment -> terminator_kind -> list runtime_type -> normalized_region -> decoded_region -> Prop :=
| NormalizedRegionCorresponds : forall env expected returns header body arguments local decoded,
    normalized_block_count header=1%nat -> normalized_region_attributes header=[] ->
    Forall2 (normalized_type_corresponds iw) (map snd (normalized_block_arguments header)) arguments ->
    fresh_type_bindings env (map fst (normalized_block_arguments header)) arguments local ->
    normalized_body_corresponds iw local expected returns body decoded ->
    region_typed iw local (terminator_exit expected) returns decoded ->
    normalized_region_corresponds iw env expected returns (NormalizedRegion header body)
      {|decoded_argument_ids:=map fst (normalized_block_arguments header);decoded_argument_types:=arguments;
        decoded_local_environment:=local;decoded_body:=decoded|}
with normalized_body_corresponds (iw:index_width) : type_environment -> terminator_kind -> list runtime_type -> normalized_body -> structured_region -> Prop :=
| NormalizedEndCorresponds : forall env expected returns source region,
    normalized_terminator_corresponds iw env expected returns source region ->
    normalized_body_corresponds iw env expected returns (NormalizedEnd source) region
| NormalizedDoCorresponds : forall env expected returns instruction decoded middle next tail,
    normalized_instruction_corresponds iw env instruction decoded middle ->
    normalized_body_corresponds iw middle expected returns next tail ->
    normalized_body_corresponds iw env expected returns (NormalizedDo instruction next) (RegionDo decoded tail)
| NormalizedVectorDoCorresponds : forall env expected returns transport instructions middle next tail,
    normalized_vector_shapeb transport=true ->
    normalized_primitive_sequence_corresponds iw env (normalized_vector_expansion transport) instructions middle ->
    normalized_body_corresponds iw middle expected returns next tail ->
    normalized_body_corresponds iw env expected returns (NormalizedVectorDo transport next)
      (fold_right RegionDo tail instructions)
| NormalizedPacketDoCorresponds : forall env expected returns packet instructions middle next tail,
    fp16_packet_shapeb packet=true ->
    normalized_primitive_sequence_corresponds iw env (fp16_packet_expansion packet) instructions middle ->
    normalized_body_corresponds iw middle expected returns next tail ->
    normalized_body_corresponds iw env expected returns (NormalizedPacketDo packet next)
      (fold_right RegionDo tail instructions)
| NormalizedMacroDoCorresponds : forall env expected returns macro_value instructions middle next tail,
    normalized_macro_shapeb macro_value=true ->
    normalized_primitive_sequence_corresponds iw env(normalized_macro_expansion macro_value)instructions middle ->
    normalized_body_corresponds iw middle expected returns next tail ->
    normalized_body_corresponds iw env expected returns(NormalizedMacroDo macro_value next)
      (fold_right RegionDo tail instructions)
with normalized_instruction_corresponds (iw:index_width) : type_environment -> normalized_instruction -> structured_instruction -> type_environment -> Prop :=
| NormalizedPrimitiveCorresponds : forall env source instruction final,
    normalized_primitive_corresponds iw env source instruction final ->
    normalized_instruction_corresponds iw env (NormalizedPrimitiveInstruction source) instruction final
| NormalizedIfCorresponds : forall env source yes no inputs outputs condition yes_body no_body final,
    structured_header_corresponds iw env "scf.if" 2 source inputs outputs ->
    map fst (primitive_operands source)=[condition] ->
    normalized_region_corresponds iw env YieldTerminator outputs yes yes_body ->
    normalized_region_corresponds iw env YieldTerminator outputs no no_body ->
    decoded_argument_ids yes_body=[] -> decoded_argument_ids no_body=[] ->
    instruction_typed iw env (IfInstruction condition (map fst (primitive_results source)) outputs (decoded_body yes_body) (decoded_body no_body)) final ->
    normalized_instruction_corresponds iw env (NormalizedIfInstruction source yes no)
      (IfInstruction condition (map fst (primitive_results source)) outputs (decoded_body yes_body) (decoded_body no_body)) final
| NormalizedGuardedSoftwareCorresponds : forall env source yes no inputs outputs condition yes_body no_body guarded final,
    structured_header_corresponds iw env "scf.if" 2 source inputs outputs ->
    map fst (primitive_operands source)=[condition] ->
    normalized_region_corresponds iw env YieldTerminator outputs yes yes_body ->
    normalized_region_corresponds iw env YieldTerminator outputs no no_body ->
    decoded_argument_ids yes_body=[] -> decoded_argument_ids no_body=[] ->
    guarded_software_decoded condition (map fst (primitive_results source)) outputs
      (decoded_body yes_body) (decoded_body no_body)=Some guarded ->
    instruction_typed iw env guarded final ->
    normalized_instruction_corresponds iw env (NormalizedIfInstruction source yes no) guarded final
| NormalizedForCorresponds : forall env source body inputs outputs lower upper step initial local_body induction arguments final,
    structured_header_corresponds iw env "scf.for" 1 source inputs outputs ->
    map fst (primitive_operands source)=lower::upper::step::initial ->
    normalized_region_corresponds iw env YieldTerminator outputs body local_body ->
    decoded_argument_ids local_body=induction::arguments -> decoded_argument_types local_body=ScalarType Index::outputs ->
    instruction_typed iw env (ForInstruction lower upper step induction arguments initial (map fst (primitive_results source)) outputs (decoded_body local_body)) final ->
    normalized_instruction_corresponds iw env (NormalizedForInstruction source body)
      (ForInstruction lower upper step induction arguments initial (map fst (primitive_results source)) outputs (decoded_body local_body)) final.
Scheme normalized_region_mutind := Induction for normalized_region Sort Prop
with normalized_body_mutind := Induction for normalized_body Sort Prop
with normalized_instruction_mutind := Induction for normalized_instruction Sort Prop.
Combined Scheme normalized_structured_mutind from normalized_region_mutind,normalized_body_mutind,normalized_instruction_mutind.
Theorem normalized_structured_decoding_sound : forall iw,
  (forall source env expected returns decoded,
    decode_normalized_region iw env expected returns source=Some decoded -> normalized_region_corresponds iw env expected returns source decoded) /\
  (forall source env expected returns decoded,
    decode_normalized_body iw env expected returns source=Some decoded -> normalized_body_corresponds iw env expected returns source decoded) /\
  (forall source env decoded final,
    decode_normalized_instruction iw env source=Some (decoded,final) -> normalized_instruction_corresponds iw env source decoded final).
Proof.
  intro iw;apply normalized_structured_mutind.
  - intros header body IHbody env expected returns decoded H;cbn -[decode_annotations bind_types check_region] in H.
    destruct (Nat.eqb (normalized_block_count header) 1 && no_attributes (normalized_region_attributes header)) eqn:Eheader;[|discriminate].
    destruct (decode_annotations iw (normalized_block_arguments header)) as [arguments|] eqn:Earguments;[|discriminate].
    destruct (bind_types env (map fst (normalized_block_arguments header)) arguments) as [local|] eqn:Elocal;[|discriminate].
    destruct (decode_normalized_body iw local expected returns body) as [target|] eqn:Ebody;[|discriminate].
    destruct (check_region iw local (terminator_exit expected) returns target) eqn:Echeck;[|discriminate].
    inversion H;subst decoded;apply Bool.andb_true_iff in Eheader as [Eblocks Eattrs].
    econstructor;[apply Nat.eqb_eq;exact Eblocks|apply no_attributes_spec;exact Eattrs|
      apply decode_annotations_sound;exact Earguments|apply bind_types_sound;exact Elocal|
      apply IHbody;exact Ebody|apply check_region_sound;exact Echeck].
  - intros source env expected returns decoded H;constructor;apply decode_normalized_terminator_sound;exact H.
  - intros source IHsource next IHnext env expected returns decoded H;cbn in H.
    destruct (decode_normalized_instruction iw env source) as [[instruction middle]|] eqn:Esource;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    inversion H;subst decoded;econstructor;[apply IHsource;exact Esource|apply IHnext;exact Enext].
  - intros transport next IHnext env expected returns decoded H;cbn in H.
    destruct (decode_normalized_vector_transport iw env transport) as [[instructions middle]|] eqn:Etransport;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    inversion H;subst decoded.
    destruct (decode_normalized_vector_transport_sound _ _ _ _ _ Etransport) as [Hshape Hexpansion].
    econstructor;[exact Hshape|exact Hexpansion|apply IHnext;exact Enext].
  - intros packet next IHnext env expected returns decoded H;cbn in H.
    destruct (decode_normalized_fp16_packet iw env packet) as [[instructions middle]|] eqn:Epacket;[|discriminate].
    destruct (decode_normalized_body iw middle expected returns next) as [tail|] eqn:Enext;[|discriminate].
    inversion H;subst decoded.
    destruct (decode_normalized_fp16_packet_sound _ _ _ _ _ Epacket) as [Hshape Hexpansion].
    econstructor;[exact Hshape|exact Hexpansion|apply IHnext;exact Enext].
  - intros macro_value next IHnext env expected returns decoded H;cbn in H.
    destruct(decode_normalized_macro iw env macro_value)as[[instructions middle]|]eqn:Pair;[|discriminate].
    destruct(decode_normalized_body iw middle expected returns next)as[tail|]eqn:Next;[|discriminate].
    inversion H;subst decoded.
    destruct(decode_normalized_macro_sound _ _ _ _ _ Pair)as[Shape Expansion].
    econstructor;[exact Shape|exact Expansion|apply IHnext;exact Next].
  - intros source env decoded final H;constructor;apply decode_normalized_primitive_sound;exact H.
  - intros source yes IHyes no IHno env decoded final H;cbn -[decode_structured_header decode_normalized_region finish_decoded_instruction] in H.
    destruct (decode_structured_header iw env "scf.if" 2 source) as [[inputs outputs]|] eqn:Eheader;[|discriminate].
    destruct (map fst (primitive_operands source)) as [|condition [|extra rest]] eqn:Eoperands;try discriminate.
    destruct (decode_normalized_region iw env YieldTerminator outputs yes) as [yes_body|] eqn:Eyes;[|discriminate].
    destruct (decode_normalized_region iw env YieldTerminator outputs no) as [no_body|] eqn:Eno;[|discriminate].
    destruct (decoded_argument_ids yes_body) eqn:Eyesargs;[|discriminate].
    destruct (decoded_argument_ids no_body) eqn:Enoargs;[|discriminate].
    destruct (guarded_software_decoded condition (map fst (primitive_results source)) outputs
      (decoded_body yes_body) (decoded_body no_body)) as [guarded|] eqn:Eguarded.
    + destruct (finish_decoded_instruction_sound _ _ _ _ _ _ H) as [Edecoded Htyped];subst decoded.
      eapply NormalizedGuardedSoftwareCorresponds;[apply decode_structured_header_sound;exact Eheader|exact Eoperands|
        apply IHyes;exact Eyes|apply IHno;exact Eno|exact Eyesargs|exact Enoargs|exact Eguarded|exact Htyped].
    + destruct (finish_decoded_instruction_sound _ _ _ _ _ _ H) as [Edecoded Htyped];subst decoded.
      eapply NormalizedIfCorresponds;[apply decode_structured_header_sound;exact Eheader|exact Eoperands|
        apply IHyes;exact Eyes|apply IHno;exact Eno|exact Eyesargs|exact Enoargs|exact Htyped].
  - intros source body IHbody env decoded final H;cbn -[decode_structured_header decode_normalized_region finish_decoded_instruction] in H.
    destruct (decode_structured_header iw env "scf.for" 1 source) as [[inputs outputs]|] eqn:Eheader;[|discriminate].
    destruct (map fst (primitive_operands source)) as [|lower [|upper [|step initial]]] eqn:Eoperands;try discriminate.
    destruct (decode_normalized_region iw env YieldTerminator outputs body) as [local_body|] eqn:Ebody;[|discriminate].
    destruct (decoded_argument_ids local_body) as [|induction arguments] eqn:Earguments;[discriminate|].
    destruct (list_equalb runtime_type_eqb (decoded_argument_types local_body) (ScalarType Index::outputs)) eqn:Etypes;[|discriminate].
    apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Etypes.
    destruct (finish_decoded_instruction_sound _ _ _ _ _ _ H) as [Edecoded Htyped];subst decoded.
    eapply NormalizedForCorresponds;[apply decode_structured_header_sound;exact Eheader|exact Eoperands|
      apply IHbody;exact Ebody|exact Earguments|exact Etypes|exact Htyped].
  - intros;cbn in H;discriminate.
Qed.
Theorem decode_normalized_region_sound : forall iw env expected returns source decoded,
  decode_normalized_region iw env expected returns source=Some decoded -> normalized_region_corresponds iw env expected returns source decoded.
Proof. intros;apply (proj1 (normalized_structured_decoding_sound iw));exact H. Qed.
Theorem decode_normalized_body_sound : forall iw env expected returns source decoded,
  decode_normalized_body iw env expected returns source=Some decoded -> normalized_body_corresponds iw env expected returns source decoded.
Proof. intros;apply (proj1 (proj2 (normalized_structured_decoding_sound iw)));exact H. Qed.
Theorem decode_normalized_instruction_sound : forall iw env source decoded final,
  decode_normalized_instruction iw env source=Some (decoded,final) -> normalized_instruction_corresponds iw env source decoded final.
Proof. intros;apply (proj2 (proj2 (normalized_structured_decoding_sound iw)));exact H. Qed.
Theorem normalized_region_typed : forall iw env expected returns source decoded,
  normalized_region_corresponds iw env expected returns source decoded ->
  region_typed iw (decoded_local_environment decoded) (terminator_exit expected) returns (decoded_body decoded).
Proof. intros iw env expected returns source decoded H;destruct H;cbn;assumption. Qed.
Theorem normalized_region_arguments_fresh : forall iw env expected returns source decoded,
  normalized_region_corresponds iw env expected returns source decoded ->
  fresh_type_bindings env (decoded_argument_ids decoded) (decoded_argument_types decoded) (decoded_local_environment decoded).
Proof. intros iw env expected returns source decoded H;destruct H;cbn;assumption. Qed.
Theorem normalized_region_arguments_valid : forall iw env expected returns source decoded,
  normalized_region_corresponds iw env expected returns source decoded ->
  Forall (runtime_type_valid iw) (decoded_argument_types decoded).
Proof.
  intros iw env expected returns source decoded H;destruct H;cbn.
  clear H H0 H2 H3 H4. induction H1.
  - constructor.
  - constructor;[eapply normalized_type_correspondence_valid;eassumption|assumption].
Qed.
Theorem normalized_instruction_typed : forall iw env source decoded final,
  normalized_instruction_corresponds iw env source decoded final -> instruction_typed iw env decoded final.
Proof.
  intros iw env source decoded final H;destruct H;try assumption.
  unfold normalized_primitive_corresponds in H;destruct H as [_ [code [inputs [outputs [_ [_ [_ [_ [_ [Htyped _]]]]]]]]]];exact Htyped.
Qed.
Definition normalized_instruction_result_ids source :=
  match source with NormalizedPrimitiveInstruction header | NormalizedIfInstruction header _ _
  | NormalizedForInstruction header _=>map fst (primitive_results header) | _=>[] end.
Theorem normalized_instruction_result_ids_exact : forall iw env source decoded final,
  normalized_instruction_corresponds iw env source decoded final -> instruction_result_ids decoded=normalized_instruction_result_ids source.
Proof.
  intros iw env source decoded final H;destruct H;cbn;try reflexivity.
  - unfold normalized_primitive_corresponds in H;destruct H as [_ [code [inputs [outputs [_ [_ [_ [_ [Hschema _]]]]]]]]].
    eapply primitive_schema_result_ids;exact Hschema.
  - destruct (guarded_software_decoded_shape _ _ _ _ _ _ H5) as [result [algorithm [local [input [Eresults [_ [_ [_ Eguarded]]]]]]]].
    subst guarded;cbn;rewrite Eresults;reflexivity.
Qed.
Theorem normalized_instruction_scope : forall iw env source decoded final,
  normalized_instruction_corresponds iw env source decoded final -> forall id,
  ~In id (normalized_instruction_result_ids source) -> final id=env id.
Proof.
  intros iw env source decoded final H id Houtside.
  apply (typed_instruction_scope iw env decoded final (normalized_instruction_typed _ _ _ _ _ H)).
  rewrite (normalized_instruction_result_ids_exact _ _ _ _ _ H);exact Houtside.
Qed.
Theorem normalized_region_unique_arguments : forall iw env expected returns source decoded,
  normalized_region_corresponds iw env expected returns source decoded -> NoDup (decoded_argument_ids decoded).
Proof. intros iw env expected returns source decoded H;eapply fresh_type_bindings_nodup;exact (normalized_region_arguments_fresh iw env expected returns source decoded H). Qed.

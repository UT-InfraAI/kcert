(** * Primitive normalized MLIR operation declarations
    The normalizer must retain attributes, type annotations, operand order, and static sites. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding MixedOperands StructuredIR StaticTypes StaticOperations StaticStructured NormalizedTypes NormalizedFloating FloatingOps FloatingCompute FloatingUnary FloatingValue FloatingHardware.
From Kcert.Spec.machine Require Import Memref LaunchContext.
From Kcert.Spec.target Require Import Barrier.
Import ListNotations.
Open Scope string_scope.
Inductive normalized_attribute :=
  | IntegerLiteral (value:Z) (ty:normalized_type)
  | ComparisonPredicate (predicate:integer_predicate)
  | IntegerOverflowFlags (nsw nuw:bool)
  | DimensionAttribute (axis:dimension_axis)
  | StaticIndexArray (values:list (option Z))
  | LoopUnrollCount (count:Z)
  | UnsupportedAttribute (name:string)
  | FloatingAttribute (attribute:normalized_floating_attribute).
Record normalized_primitive := {
  primitive_name:string;
  primitive_operands:list (nat*normalized_type);
  primitive_results:list (nat*normalized_type);
  primitive_attributes:list (string*normalized_attribute);
  primitive_region_count:nat;
  primitive_static_site:N;
}.
Definition loop_unroll_count_validb count := (2 <=? count)%Z && (count <=? 64)%Z.
Lemma loop_unroll_count_validb_spec : forall count,
  loop_unroll_count_validb count=true <-> (2 <= count <= 64)%Z.
Proof. intros;unfold loop_unroll_count_validb;rewrite Bool.andb_true_iff,Z.leb_le,Z.leb_le;tauto. Qed.
Inductive primitive_code :=
  | CodeConstant | CodeBinary (opcode:binary_opcode) | CodeCompare | CodeCast (opcode:cast_opcode) | CodeSelect
  | CodeLoad | CodeStore | CodeDim | CodeViewCast | CodeSubview
  | CodeIdentity (kind:gpu_identity_kind) | CodeBarrier | CodeGridBarrier | CodeFloating (code:normalized_floating_code).
Definition primitive_codes : list (string*primitive_code) :=
  [("arith.constant",CodeConstant);("arith.addi",CodeBinary Add);("arith.subi",CodeBinary Sub);("arith.muli",CodeBinary Mul);
   ("arith.divsi",CodeBinary DivS);("arith.divui",CodeBinary DivU);("arith.remsi",CodeBinary RemS);("arith.remui",CodeBinary RemU);
   ("arith.andi",CodeBinary And);("arith.ori",CodeBinary Or);("arith.xori",CodeBinary Xor);("arith.shli",CodeBinary ShiftLeft);
   ("arith.shrsi",CodeBinary ShiftRightS);("arith.shrui",CodeBinary ShiftRightU);("arith.cmpi",CodeCompare);
   ("arith.extsi",CodeCast ExtendS);("arith.extui",CodeCast ExtendU);("arith.trunci",CodeCast Truncate);
   ("arith.index_cast",CodeCast IndexCastS);("arith.index_castui",CodeCast IndexCastU);("arith.select",CodeSelect);
   ("arith.bitcast",CodeFloating FloatingBitcastCode);
   ("memref.load",CodeLoad);("memref.store",CodeStore);("memref.dim",CodeDim);("memref.cast",CodeViewCast);("memref.subview",CodeSubview);
   ("gpu.thread_id",CodeIdentity GpuThreadId);("gpu.block_id",CodeIdentity GpuBlockId);
   ("gpu.block_dim",CodeIdentity GpuBlockDim);("gpu.grid_dim",CodeIdentity GpuGridDim);("gpu.barrier",CodeBarrier);("kcert.grid_barrier",CodeGridBarrier);
   ("arith.addf",CodeFloating (FloatingBinaryCode ComputeAdd));("arith.mulf",CodeFloating (FloatingBinaryCode ComputeMultiply));
   ("arith.divf",CodeFloating (FloatingBinaryCode ComputeDivide));
   ("arith.subf",CodeFloating (FloatingBinaryCode ComputeSubtract));
   ("math.sqrt",CodeFloating (FloatingUnaryCode ComputeSqrt));
   ("math.exp",CodeFloating FloatingSoftwareUnaryCode);
   ("math.log",CodeFloating FloatingSoftwareLogCode);("math.log1p",CodeFloating FloatingSoftwareLog1pCode);
   ("math.erf",CodeFloating FloatingSoftwareErfCode);
   (fp32_hopper_unary_source HopperFP32Tanh,CodeFloating (FloatingHopperUnaryCode HopperFP32Tanh));
   (fp32_hopper_unary_source HopperFP32Rsqrt,CodeFloating (FloatingHopperUnaryCode HopperFP32Rsqrt));
   ("math.fma",CodeFloating FloatingFMACode);("arith.cmpf",CodeFloating FloatingCompareCode);
   ("arith.extf",CodeFloating FloatingExtendCode);("arith.truncf",CodeFloating FloatingTruncateCode);
   ("arith.sitofp",CodeFloating (FloatingFromIntegerCode true));("arith.uitofp",CodeFloating (FloatingFromIntegerCode false));
   ("arith.fptosi",CodeFloating (FloatingToIntegerCode true));("arith.fptoui",CodeFloating (FloatingToIntegerCode false))].
Fixpoint lookup_named {A} name (table:list (string*A)) : option A :=
  match table with []=>None | (key,value)::rest=>if String.eqb name key then Some value else lookup_named name rest end.
Lemma lookup_named_sound : forall A name table (value:A),
  lookup_named name table=Some value -> In (name,value) table.
Proof.
  intros A name table;induction table as [|[key head] rest IH];intros value H;cbn in H;[discriminate|].
  destruct (String.eqb name key) eqn:E;[apply String.eqb_eq in E;inversion H;subst;left;reflexivity|right;apply IH;exact H].
Qed.
Fixpoint decode_annotations iw (bindings:list (nat*normalized_type)) : option (list runtime_type) :=
  match bindings with []=>Some [] | (_,ty)::rest=>match decode_normalized_type iw ty,decode_annotations iw rest with
    Some decoded,Some tail=>Some (decoded::tail) | _,_=>None end end.
Lemma decode_annotations_sound : forall iw bindings types,
  decode_annotations iw bindings=Some types -> Forall2 (normalized_type_corresponds iw) (map snd bindings) types.
Proof.
  intros iw bindings;induction bindings as [|[id ty] rest IH];intros types H;cbn in H;[inversion H;constructor|].
  destruct (decode_normalized_type iw ty) as [decoded|] eqn:E;[|discriminate].
  destruct (decode_annotations iw rest) as [tail|] eqn:Er;[|discriminate]. inversion H;subst;constructor.
  - apply decode_normalized_type_sound;exact E.
  - apply IH;reflexivity.
Qed.
Fixpoint scalar_annotation_types (types:list runtime_type) : option (list scalar_type) :=
  match types with []=>Some [] | ScalarType ty::rest=>match scalar_annotation_types rest with Some tail=>Some (ty::tail) | None=>None end | _=>None end.
Lemma scalar_annotation_types_exact : forall types scalars,
  scalar_annotation_types types=Some scalars -> types=map ScalarType scalars.
Proof.
  induction types as [|[ty|ty|format|format ty] rest IH];intros scalars H;cbn in H;try discriminate.
  - inversion H;reflexivity.
  - destruct (scalar_annotation_types rest) as [tail|] eqn:E;[|discriminate]. inversion H;subst;cbn;f_equal;apply IH;reflexivity.
Qed.
Definition decode_overflow_attributes attrs : option (list scalar_property) :=
  match attrs with []=>Some [] | [(name,IntegerOverflowFlags nsw nuw)]=>
    if String.eqb name "overflowFlags" then Some [OverflowFlags nsw nuw] else None | _=>None end.
Definition overflow_attributes_correspond attrs properties : Prop :=
  (attrs=[] /\ properties=[]) \/ exists nsw nuw,attrs=[("overflowFlags",IntegerOverflowFlags nsw nuw)] /\ properties=[OverflowFlags nsw nuw].
Lemma decode_overflow_attributes_sound : forall attrs properties,
  decode_overflow_attributes attrs=Some properties -> overflow_attributes_correspond attrs properties.
Proof.
  intros attrs properties H;unfold overflow_attributes_correspond;destruct attrs as [|[name attr] [|other rest]];cbn in H;try discriminate.
  - inversion H;subst;left;split;reflexivity.
  - destruct attr;try discriminate. destruct (String.eqb name "overflowFlags") eqn:E;[|discriminate].
    apply String.eqb_eq in E;inversion H;subst;right;exists nsw,nuw;split;reflexivity.
  - destruct attr;discriminate.
Qed.
Fixpoint decode_mixed_indices (template:list (option Z)) (operands:list nat) : option (list index_operand*list nat) :=
  match template with []=>Some ([],operands) | Some value::rest=>match decode_mixed_indices rest operands with
    Some (tail,remaining)=>Some (StaticIndex value::tail,remaining) | None=>None end
  | None::rest=>match operands with []=>None | id::ids=>match decode_mixed_indices rest ids with
    Some (tail,remaining)=>Some (DynamicIndex id::tail,remaining) | None=>None end end end.
Inductive mixed_indices_correspond : list (option Z) -> list nat -> list index_operand -> list nat -> Prop :=
| MixedNil : forall operands,mixed_indices_correspond [] operands [] operands
| MixedStatic : forall value rest operands tail remaining,
    mixed_indices_correspond rest operands tail remaining -> mixed_indices_correspond (Some value::rest) operands (StaticIndex value::tail) remaining
| MixedDynamic : forall rest id operands tail remaining,
    mixed_indices_correspond rest operands tail remaining -> mixed_indices_correspond (None::rest) (id::operands) (DynamicIndex id::tail) remaining.
Lemma decode_mixed_indices_sound : forall template operands mixed remaining,
  decode_mixed_indices template operands=Some (mixed,remaining) -> mixed_indices_correspond template operands mixed remaining.
Proof.
  induction template as [|[value|] rest IH];intros operands mixed remaining H;cbn in H.
  - inversion H;constructor.
  - destruct (decode_mixed_indices rest operands) as [[tail final]|] eqn:E;[|discriminate].
    inversion H;subst;constructor;apply IH;exact E.
  - destruct operands as [|id ids];[discriminate|].
    destruct (decode_mixed_indices rest ids) as [[tail final]|] eqn:E;[|discriminate].
    inversion H;subst;constructor;apply IH;exact E.
Qed.
Lemma mixed_indices_correspond_length : forall template operands mixed remaining,
  mixed_indices_correspond template operands mixed remaining -> List.length mixed=List.length template.
Proof. intros;induction H;cbn;congruence. Qed.
Definition scalar_declaration opcode operands result properties : scalar_operation :=
  {|scalar_instruction:=opcode;scalar_operands:=operands;scalar_result:=result;scalar_properties:=properties|}.
Definition construct_scalar iw code attrs inputs result : option scalar_operation :=
  match code with
  | CodeConstant=>match attrs with [(name,IntegerLiteral value ty)]=>
      if String.eqb name "value" then match decode_normalized_type iw ty with
        Some (ScalarType actual)=>if scalar_type_eqb actual result then
          Some (scalar_declaration (Constant (normalize_bits iw result value)) inputs result []) else None
        | _=>None end else None | _=>None end
  | CodeBinary opcode=>match decode_overflow_attributes attrs with Some properties=>Some (scalar_declaration (Binary opcode) inputs result properties) | None=>None end
  | CodeCompare=>match attrs with [(name,ComparisonPredicate predicate)]=>if String.eqb name "predicate"
      then Some (scalar_declaration (Compare predicate) inputs result []) else None | _=>None end
  | CodeCast opcode=>match decode_overflow_attributes attrs with Some properties=>Some (scalar_declaration (Cast opcode) inputs result properties) | None=>None end
  | CodeSelect=>match attrs with []=>Some (scalar_declaration Select inputs result []) | _=>None end
  | _=>None end.
Inductive scalar_declaration_corresponds (iw:index_width) : primitive_code -> list (string*normalized_attribute) -> list scalar_type -> scalar_type -> scalar_operation -> Prop :=
| ScalarLiteralCorresponds : forall value ty inputs result,
    normalized_type_corresponds iw ty (ScalarType result) ->
    scalar_declaration_corresponds iw CodeConstant [("value",IntegerLiteral value ty)] inputs result
      (scalar_declaration (Constant (normalize_bits iw result value)) inputs result [])
| ScalarBinaryCorresponds : forall opcode attrs properties inputs result,
    overflow_attributes_correspond attrs properties ->
    scalar_declaration_corresponds iw (CodeBinary opcode) attrs inputs result (scalar_declaration (Binary opcode) inputs result properties)
| ScalarCompareCorresponds : forall predicate inputs result,
    scalar_declaration_corresponds iw CodeCompare [("predicate",ComparisonPredicate predicate)] inputs result (scalar_declaration (Compare predicate) inputs result [])
| ScalarCastCorresponds : forall opcode attrs properties inputs result,
    overflow_attributes_correspond attrs properties ->
    scalar_declaration_corresponds iw (CodeCast opcode) attrs inputs result (scalar_declaration (Cast opcode) inputs result properties)
| ScalarSelectCorresponds : forall inputs result,
    scalar_declaration_corresponds iw CodeSelect [] inputs result (scalar_declaration Select inputs result []).
Lemma construct_scalar_sound : forall iw code attrs inputs result operation,
  construct_scalar iw code attrs inputs result=Some operation -> scalar_declaration_corresponds iw code attrs inputs result operation.
Proof.
  intros iw code attrs inputs result operation H;destruct code;cbn in H;try discriminate.
  - destruct attrs as [|[name attr] [|other rest]];try discriminate;destruct attr;try discriminate.
    destruct (String.eqb name "value") eqn:En;[|discriminate]. apply String.eqb_eq in En;subst name.
    destruct (decode_normalized_type iw ty) as [[actual|view|floating|floating_format floating_view]|] eqn:Et;try discriminate.
    destruct (scalar_type_eqb actual result) eqn:Er;[|discriminate]. apply scalar_type_eqb_spec in Er;subst actual.
    inversion H;subst;constructor;apply decode_normalized_type_sound;exact Et.
  - destruct (decode_overflow_attributes attrs) as [properties|] eqn:E;[|discriminate].
    inversion H;subst;constructor;apply decode_overflow_attributes_sound;exact E.
  - destruct attrs as [|[name attr] [|other rest]];try discriminate;destruct attr;try discriminate.
    destruct (String.eqb name "predicate") eqn:E;[|discriminate]. apply String.eqb_eq in E;subst name;inversion H;constructor.
  - destruct (decode_overflow_attributes attrs) as [properties|] eqn:E;[|discriminate].
    inversion H;subst;constructor;apply decode_overflow_attributes_sound;exact E.
  - destruct attrs;[inversion H;constructor|discriminate].
Qed.
Definition construct_arithmetic iw code attrs operands operand_types results result_types : option structured_instruction :=
  match results,result_types with [result],[ScalarType ty]=>match scalar_annotation_types operand_types with
    Some inputs=>match construct_scalar iw code attrs inputs ty with Some operation=>Some (ScalarInstruction result operation operands) | None=>None end
    | None=>None end | _,_=>None end.
Inductive primitive_floating_code_relation : primitive_code->normalized_floating_code->Prop :=
  | PrimitiveFloatingConstant : primitive_floating_code_relation CodeConstant FloatingConstantCode
  | PrimitiveFloatingSelect : primitive_floating_code_relation CodeSelect FloatingSelectCode
  | PrimitiveFloatingDirect : forall code,primitive_floating_code_relation (CodeFloating code) code.
Inductive primitive_schema_corresponds (iw:index_width) : primitive_code -> list (string*normalized_attribute) -> N -> list nat -> list runtime_type -> list nat -> list runtime_type -> structured_instruction -> Prop :=
| PrimitiveArithmeticCorresponds : forall code attrs site operands inputs result ty operation,
    scalar_declaration_corresponds iw code attrs inputs ty operation ->
    primitive_schema_corresponds iw code attrs site operands (map ScalarType inputs) [result] [ScalarType ty] (ScalarInstruction result operation operands)
| PrimitiveFloatingCorresponds : forall code attrs site operands inputs result ty operation original original_code,
    primitive_floating_code_relation original_code code ->
    original=map (fun pair=>(fst pair,FloatingAttribute (snd pair))) attrs ->
    normalized_floating_corresponds iw code attrs inputs ty operation ->
    primitive_schema_corresponds iw original_code
      original site operands inputs [result] [ty] (FloatingInstruction result operation operands)
| PrimitiveLoadCorresponds : forall site view indices operand_types result ty,
    primitive_schema_corresponds iw CodeLoad [] site (view::indices) operand_types [result] [ty] (LoadInstruction result view indices)
| PrimitiveStoreCorresponds : forall site value view indices operand_types,
    primitive_schema_corresponds iw CodeStore [] site (value::view::indices) operand_types [] [] (StoreInstruction view value indices)
| PrimitiveDimCorresponds : forall site view dimension operand_types result,
    primitive_schema_corresponds iw CodeDim [] site [view;dimension] operand_types [result] [ScalarType Index] (DimInstruction result view dimension)
| PrimitiveViewCastCorresponds : forall site source operand_types result ty,
    primitive_schema_corresponds iw CodeViewCast [] site [source] operand_types [result] [MemrefType ty] (CastInstruction result source ty)
| PrimitiveFloatingViewCastCorresponds : forall site source operand_types result format ty,
    primitive_schema_corresponds iw CodeViewCast [] site [source] operand_types [result] [FloatingMemrefType format ty] (CastInstruction result source ty)
| PrimitiveFloatingSubviewCorresponds : forall site source operands operand_types result format ty offsets sizes steps os ns ss after_offsets after_sizes,
    mixed_indices_correspond offsets operands os after_offsets ->
    mixed_indices_correspond sizes after_offsets ns after_sizes -> mixed_indices_correspond steps after_sizes ss [] ->
    primitive_schema_corresponds iw CodeSubview [("static_offsets",StaticIndexArray offsets);("static_sizes",StaticIndexArray sizes);("static_strides",StaticIndexArray steps)]
      site (source::operands) operand_types [result] [FloatingMemrefType format ty] (SubViewInstruction result source os ns ss ty)
| PrimitiveSubviewCorresponds : forall site source operands operand_types result ty offsets sizes steps os ns ss after_offsets after_sizes,
    mixed_indices_correspond offsets operands os after_offsets ->
    mixed_indices_correspond sizes after_offsets ns after_sizes -> mixed_indices_correspond steps after_sizes ss [] ->
    primitive_schema_corresponds iw CodeSubview [("static_offsets",StaticIndexArray offsets);("static_sizes",StaticIndexArray sizes);("static_strides",StaticIndexArray steps)]
      site (source::operands) operand_types [result] [MemrefType ty] (SubViewInstruction result source os ns ss ty)
| PrimitiveIdentityCorresponds : forall site kind axis result,
    primitive_schema_corresponds iw (CodeIdentity kind) [("dimension",DimensionAttribute axis)] site [] [] [result] [ScalarType Index]
      (GpuIdentityInstruction result {|identity_kind:=kind;identity_axis:=axis;identity_result:=Index;identity_operands:=[];identity_properties:=[]|} [])
| PrimitiveBarrierCorresponds : forall site,
    primitive_schema_corresponds iw CodeBarrier [] site [] [] [] []
      (BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} [])
| PrimitiveGridBarrierCorresponds : forall site,
    primitive_schema_corresponds iw CodeGridBarrier [] site [] [] [] []
      (BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=["grid"]|} []).
Lemma construct_arithmetic_sound : forall iw code attrs site operands operand_types results result_types instruction,
  construct_arithmetic iw code attrs operands operand_types results result_types=Some instruction ->
  primitive_schema_corresponds iw code attrs site operands operand_types results result_types instruction.
Proof.
  intros iw code attrs site operands operand_types results result_types instruction H;unfold construct_arithmetic in H.
  destruct results as [|result [|other rest]],result_types as [|[ty|ty|format|format ty] [|other_ty rest_types]];try discriminate.
  destruct (scalar_annotation_types operand_types) as [inputs|] eqn:Etypes;[|discriminate].
  destruct (construct_scalar iw code attrs inputs ty) as [operation|] eqn:E;[|discriminate].
  inversion H;subst instruction. apply scalar_annotation_types_exact in Etypes;subst operand_types.
  constructor;apply construct_scalar_sound;exact E.
Qed.
Definition normalized_view_constraints ty := match ty with
  | MemrefType constraints | FloatingMemrefType _ constraints=>Some constraints | _=>None end.
Definition construct_integer_code iw code attrs site operands operand_types results result_types : option structured_instruction :=
  match code with
  | CodeConstant | CodeBinary _ | CodeCompare | CodeCast _ | CodeSelect=>
      construct_arithmetic iw code attrs operands operand_types results result_types
  | CodeLoad=>match attrs,operands,results,result_types with [],view::indices,[result],[_]=>Some (LoadInstruction result view indices) | _,_,_,_=>None end
  | CodeStore=>match attrs,operands,results,result_types with [],value::view::indices,[],[]=>Some (StoreInstruction view value indices) | _,_,_,_=>None end
  | CodeDim=>match attrs,operands,results,result_types with [],[view;dimension],[result],[ScalarType Index]=>Some (DimInstruction result view dimension) | _,_,_,_=>None end
  | CodeViewCast=>match attrs,operands,results,result_types with [],[source],[result],[ty]=>match normalized_view_constraints ty with Some constraints=>Some (CastInstruction result source constraints) | None=>None end | _,_,_,_=>None end
  | CodeSubview=>match attrs,operands,results,result_types with
      [(okey,StaticIndexArray offsets);(nkey,StaticIndexArray sizes);(skey,StaticIndexArray steps)],source::dynamic,[result],[declared]=>match normalized_view_constraints declared with Some ty=>
      if String.eqb okey "static_offsets" && String.eqb nkey "static_sizes" && String.eqb skey "static_strides" then
        match decode_mixed_indices offsets dynamic with Some (os,after_offsets)=>
          match decode_mixed_indices sizes after_offsets with Some (ns,after_sizes)=>
            match decode_mixed_indices steps after_sizes with Some (ss,[])=>Some (SubViewInstruction result source os ns ss ty) | _=>None end
          | None=>None end | None=>None end else None | None=>None end
      | _,_,_,_=>None end
  | CodeIdentity kind=>match attrs,operands,operand_types,results,result_types with
      [(key,DimensionAttribute axis)],[],[],[result],[ScalarType Index]=>if String.eqb key "dimension"
        then Some (GpuIdentityInstruction result {|identity_kind:=kind;identity_axis:=axis;identity_result:=Index;identity_operands:=[];identity_properties:=[]|} []) else None
      | _,_,_,_,_=>None end
  | CodeFloating _=>None
  | CodeBarrier=>match attrs,operands,operand_types,results,result_types with [],[],[],[],[]=>
      Some (BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} []) | _,_,_,_,_=>None end
  | CodeGridBarrier=>match attrs,operands,operand_types,results,result_types with [],[],[],[],[]=>
      Some (BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=["grid"]|} []) | _,_,_,_,_=>None end
  end.
Theorem construct_integer_code_sound : forall iw code attrs site operands operand_types results result_types instruction,
  construct_integer_code iw code attrs site operands operand_types results result_types=Some instruction ->
  primitive_schema_corresponds iw code attrs site operands operand_types results result_types instruction.
Proof.
  intros iw code attrs site operands operand_types results result_types instruction H;
    destruct code;cbn -[construct_arithmetic] in H;try discriminate;
    try solve [eapply construct_arithmetic_sound;exact H].
  - destruct attrs;[|discriminate]. destruct operands as [|view indices];[discriminate|].
    destruct results as [|result [|other rest]],result_types as [|ty [|other_ty rest_types]];try discriminate.
    inversion H;constructor.
  - destruct attrs;[|discriminate]. destruct operands as [|value [|view indices]];try discriminate.
    destruct results,result_types;try discriminate;inversion H;constructor.
  - destruct attrs;[|discriminate]. destruct operands as [|view [|dimension [|extra rest]]];try discriminate.
    destruct results as [|result [|other rest]],result_types as [|[ty|ty|format|format ty] [|other_ty rest_types]];try discriminate;
    destruct ty;try discriminate;inversion H;constructor.
  - destruct attrs;[|discriminate]. destruct operands as [|source [|extra rest]];try discriminate.
    destruct results as [|result [|other rest]],result_types as [|[ty|ty|format|format ty] [|other_ty rest_types]];try discriminate.
    all: inversion H;constructor.
  - destruct attrs as [|[okey oattr] [|[nkey nattr] [|[skey sattr] [|extra rest]]]];try discriminate;
    destruct oattr;try discriminate;destruct nattr;try discriminate;destruct sattr;try discriminate.
    destruct operands as [|source dynamic];[discriminate|].
    destruct results as [|result [|other rest]],result_types as [|[ty|ty|format|format ty] [|other_ty rest_types]];try discriminate.
    all: (destruct (String.eqb okey "static_offsets" && String.eqb nkey "static_sizes" && String.eqb skey "static_strides") eqn:Ekeys;[|discriminate];
    repeat rewrite Bool.andb_true_iff in Ekeys;destruct Ekeys as [[Eo En] Es];
    apply String.eqb_eq in Eo;apply String.eqb_eq in En;apply String.eqb_eq in Es;subst okey nkey skey;
    destruct (decode_mixed_indices values dynamic) as [[os after_offsets]|] eqn:Eoffsets;[|discriminate];
    destruct (decode_mixed_indices values0 after_offsets) as [[ns after_sizes]|] eqn:Esizes;[|discriminate];
    destruct (decode_mixed_indices values1 after_sizes) as [[ss remaining]|] eqn:Esteps;[|discriminate];
    destruct remaining;[|discriminate]; inversion H;subst;
    econstructor;[apply decode_mixed_indices_sound;exact Eoffsets|apply decode_mixed_indices_sound;exact Esizes|apply decode_mixed_indices_sound;exact Esteps]).
  - destruct attrs as [|[key attr] [|extra rest]];try discriminate;destruct attr;try discriminate.
    destruct operands,operand_types;try discriminate.
    destruct results as [|result [|other rest]],result_types as [|[ty|ty|format|format ty] [|other_ty rest_types]];try discriminate;
    destruct ty;try discriminate. destruct (String.eqb key "dimension") eqn:E;[|discriminate].
    apply String.eqb_eq in E;subst key;inversion H;constructor.
  - destruct attrs,operands,operand_types,results,result_types;try discriminate;inversion H;constructor.
  - destruct attrs,operands,operand_types,results,result_types;try discriminate;inversion H;constructor.
Qed.
Fixpoint unwrap_floating_attributes (attrs:list (string*normalized_attribute)) : option (list (string*normalized_floating_attribute)) := match attrs with
  | []=>Some [] | (key,FloatingAttribute attribute)::rest=>match unwrap_floating_attributes rest with
    | Some tail=>Some ((key,attribute)::tail) | None=>None end | _=>None end.
Lemma unwrap_floating_attributes_exact : forall attrs decoded,
  unwrap_floating_attributes attrs=Some decoded -> attrs=map (fun pair=>(fst pair,FloatingAttribute (snd pair))) decoded.
Proof.
  induction attrs as [|[key attribute] rest IH];intros decoded H;cbn in H.
  - inversion H;reflexivity.
  - destruct attribute;try discriminate.
    destruct (unwrap_floating_attributes rest) as [tail|] eqn:E;[|discriminate].
    inversion H;subst;cbn;f_equal;apply IH;reflexivity.
Qed.
Definition primitive_floating_code code := match code with
  | CodeConstant=>Some FloatingConstantCode | CodeSelect=>Some FloatingSelectCode | CodeFloating code=>Some code | _=>None end.
Definition construct_floating_instruction iw code attrs operands inputs results outputs :=
  match primitive_floating_code code,unwrap_floating_attributes attrs,results,outputs with
  | Some floating,Some attributes,[result],[ty]=>match construct_normalized_floating iw floating attributes inputs ty with
      | Some operation=>Some (FloatingInstruction result operation operands) | None=>None end
  | _,_,_,_=>None end.
Lemma primitive_floating_code_sound : forall code floating,
  primitive_floating_code code=Some floating -> primitive_floating_code_relation code floating.
Proof. intros code floating H;destruct code;cbn in H;try discriminate;inversion H;subst;constructor. Qed.
Lemma construct_floating_instruction_sound : forall iw code attrs site operands inputs results outputs instruction,
  construct_floating_instruction iw code attrs operands inputs results outputs=Some instruction ->
  primitive_schema_corresponds iw code attrs site operands inputs results outputs instruction.
Proof.
  intros iw code attrs site operands inputs results outputs instruction H;unfold construct_floating_instruction in H.
  destruct (primitive_floating_code code) as [floating|] eqn:Ec;[|discriminate].
  destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Ea;[|discriminate].
  destruct results as [|result [|extra rest]],outputs as [|ty [|extra_ty rest_ty]];try discriminate.
  destruct (construct_normalized_floating iw floating attributes inputs ty) as [operation|] eqn:E;[|discriminate].
  inversion H;subst;eapply PrimitiveFloatingCorresponds;
    [apply primitive_floating_code_sound;exact Ec|apply unwrap_floating_attributes_exact;exact Ea|apply construct_normalized_floating_sound;exact E].
Qed.
Definition construct_code iw code attrs site operands inputs results outputs :=
  match construct_floating_instruction iw code attrs operands inputs results outputs with
  | Some instruction=>Some instruction
  | None=>construct_integer_code iw code attrs site operands inputs results outputs end.
Theorem construct_code_sound : forall iw code attrs site operands inputs results outputs instruction,
  construct_code iw code attrs site operands inputs results outputs=Some instruction ->
  primitive_schema_corresponds iw code attrs site operands inputs results outputs instruction.
Proof.
  intros iw code attrs site operands inputs results outputs instruction H;unfold construct_code in H.
  destruct (construct_floating_instruction iw code attrs operands inputs results outputs) as [floating|] eqn:E.
  - inversion H;subst;eapply construct_floating_instruction_sound;exact E.
  - eapply construct_integer_code_sound;exact H.
Qed.
Theorem primitive_schema_result_ids : forall iw code attrs site operands operand_types results result_types instruction,
  primitive_schema_corresponds iw code attrs site operands operand_types results result_types instruction ->
  instruction_result_ids instruction=results.
Proof. intros;destruct H;reflexivity. Qed.
Definition decode_normalized_primitive iw (env:type_environment) source : option (structured_instruction*type_environment) :=
  if Nat.eqb (primitive_region_count source) 0 then
    match lookup_named (primitive_name source) primitive_codes,
      decode_annotations iw (primitive_operands source),decode_annotations iw (primitive_results source) with
    | Some code,Some inputs,Some outputs=>
      if operand_typesb env (map fst (primitive_operands source)) inputs then
        match construct_code iw code (primitive_attributes source) (primitive_static_site source)
          (map fst (primitive_operands source)) inputs (map fst (primitive_results source)) outputs with
        | Some instruction=>match check_instruction iw env instruction with
          | Some final=>if operand_typesb final (map fst (primitive_results source)) outputs then Some (instruction,final) else None
          | None=>None end | None=>None end
      else None
    | _,_,_=>None end
  else None.
Definition normalized_primitive_corresponds iw env source instruction final : Prop :=
  primitive_region_count source=0%nat /\ exists code inputs outputs,
  In (primitive_name source,code) primitive_codes /\
  Forall2 (normalized_type_corresponds iw) (map snd (primitive_operands source)) inputs /\
  Forall2 (normalized_type_corresponds iw) (map snd (primitive_results source)) outputs /\
  operand_types env (map fst (primitive_operands source)) inputs /\
  primitive_schema_corresponds iw code (primitive_attributes source) (primitive_static_site source)
    (map fst (primitive_operands source)) inputs (map fst (primitive_results source)) outputs instruction /\
  instruction_typed iw env instruction final /\ operand_types final (map fst (primitive_results source)) outputs.
Theorem decode_normalized_primitive_sound : forall iw env source instruction final,
  decode_normalized_primitive iw env source=Some (instruction,final) ->
  normalized_primitive_corresponds iw env source instruction final.
Proof.
  intros iw env source instruction final H;unfold decode_normalized_primitive in H.
  destruct (Nat.eqb (primitive_region_count source) 0) eqn:Eregions;[|discriminate].
  apply Nat.eqb_eq in Eregions.
  destruct (lookup_named (primitive_name source) primitive_codes) as [code|] eqn:Ecode;[|discriminate].
  destruct (decode_annotations iw (primitive_operands source)) as [inputs|] eqn:Einputs;[|discriminate].
  destruct (decode_annotations iw (primitive_results source)) as [outputs|] eqn:Eoutputs;[|discriminate].
  destruct (operand_typesb env (map fst (primitive_operands source)) inputs) eqn:Eoperands;[|discriminate].
  destruct (construct_code iw code (primitive_attributes source) (primitive_static_site source)
    (map fst (primitive_operands source)) inputs (map fst (primitive_results source)) outputs) as [decoded|] eqn:Econstruct;[|discriminate].
  destruct (check_instruction iw env decoded) as [next|] eqn:Echeck;[|discriminate].
  destruct (operand_typesb next (map fst (primitive_results source)) outputs) eqn:Eresults;[|discriminate].
  inversion H;subst instruction final;clear H. split;[exact Eregions|]. exists code,inputs,outputs.
  split;[apply lookup_named_sound;exact Ecode|].
  split;[apply decode_annotations_sound;exact Einputs|]. split;[apply decode_annotations_sound;exact Eoutputs|].
  split;[apply operand_typesb_spec;exact Eoperands|]. split;[apply construct_code_sound;exact Econstruct|].
  split;[apply check_instruction_sound;exact Echeck|apply operand_typesb_spec;exact Eresults].
Qed.
Theorem decoded_primitive_scope : forall iw env source instruction final,
  decode_normalized_primitive iw env source=Some (instruction,final) -> forall id,
  ~In id (map fst (primitive_results source)) -> final id=env id.
Proof.
  intros iw env source instruction final H id Houtside.
  destruct (decode_normalized_primitive_sound _ _ _ _ _ H) as [_ [code [inputs [outputs [_ [_ [_ [_ [Hschema [Htyped Hresults]]]]]]]]]].
  apply (typed_instruction_scope iw env instruction final Htyped).
  rewrite (primitive_schema_result_ids _ _ _ _ _ _ _ _ _ Hschema);exact Houtside.
Qed.

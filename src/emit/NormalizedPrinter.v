From Kcert.Spec.ir Require Import NormalizedReadonlyCache.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
(** * Direct emission of checked normalized GPU modules and bounded loops.
    Unsupported syntax has no printed result. Large extents use binary-to-decimal
    conversion. The printer retains the modeled operand and result identifiers.
    FP16 FMA uses a native intrinsic for one rounding. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii ZArith.ZArith
  Bool.Bool Numbers.DecimalString Numbers.DecimalZ Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions FloatingMode FloatingUnary FloatingOps FloatingSoftware FloatingHardware RuntimeTypes StructuredIR StaticTypes StaticStructured NormalizedTypes
  NormalizedFloating NormalizedPrimitive NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf NormalizedVector NormalizedPacket PacketGuard NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.machine Require Import Memref LaunchContext TypedStorage VectorTransport I32Subgroup OrderedSubgroup.
From Kcert.Emit Require Import FloatingLiteral.
From Kcert.Spec.ir Require Import NormalizedPackedHalf NormalizedMacro NormalizedBFloatFma NormalizedInt4Pair NormalizedInt4RawPair NormalizedFp16LoadRun NormalizedTernaryDot NormalizedConstantLookup NormalizedPackedDot4 NormalizedOrderedJoin NormalizedOrderedTree.
From Kcert.Analyses Require Import int4.NormalizedInt4Validation int4.ExactDequantFma.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Analyses.reduction Require Import OrderedSourcePattern.
Import ListNotations.
Local Open Scope Z_scope.
Open Scope string_scope.

Definition normalized_decimal value := DecimalString.NilZero.string_of_int (Z.to_int value).
(** Binary recursion keeps generated SSA identifiers printable without a
    unary-depth conversion. Its value is exactly the existing natural embedding. *)
Fixpoint normalized_binary_natural (fuel value:nat) : Z :=
  match fuel, value with
  | O, _ => 0
  | _, O => 0
  | S rest, S _ => 2 * normalized_binary_natural rest (value / 2)%nat
                   + Z.of_nat (value mod 2)%nat
  end.
Lemma normalized_binary_natural_correct fuel value :
  (value <= fuel)%nat -> normalized_binary_natural fuel value = Z.of_nat value.
Proof.
  revert value. induction fuel as [|fuel IH]; intros value Bound.
  - assert (value = O) by lia. subst. reflexivity.
  - destruct value as [|value].
    + reflexivity.
    + cbn [normalized_binary_natural].
      change (2 * normalized_binary_natural fuel (S value / 2)%nat
                 + Z.of_nat (S value mod 2)%nat = Z.of_nat (S value)).
      rewrite IH by (pose proof (Nat.div_lt (S value) 2 ltac:(lia) ltac:(lia)); lia).
      pose proof (Nat.div_mod (S value) 2 ltac:(lia)) as Decompose.
      apply (f_equal Z.of_nat) in Decompose.
      rewrite Nat2Z.inj_add, Nat2Z.inj_mul in Decompose.
      cbn [Z.of_nat] in Decompose. lia.
Qed.
Definition normalized_natural_integer value := normalized_binary_natural value value.
Lemma normalized_natural_integer_correct value :
 normalized_natural_integer value = Z.of_nat value.
Proof. apply normalized_binary_natural_correct. lia. Qed.

(** Static sites in generated index prefixes use the same binary embedding;
    constructing a primitive must not recurse once per identifier value. *)
Definition normalized_natural_N value := Z.to_N(normalized_natural_integer value).
Theorem normalized_natural_N_correct value : normalized_natural_N value=N.of_nat value.
Proof.
 unfold normalized_natural_N;rewrite normalized_natural_integer_correct.
 rewrite <-Z_nat_N,Nat2Z.id;reflexivity.
Qed.
Definition normalized_natural value := normalized_decimal (normalized_natural_integer value).
Lemma normalized_natural_decimal value :
 normalized_natural value = normalized_decimal (Z.of_nat value).
Proof. unfold normalized_natural. now rewrite normalized_natural_integer_correct. Qed.
Definition normalized_ssa value := "%v" ++ normalized_natural value.
Definition normalized_newline := String (Ascii.ascii_of_nat 10) EmptyString.
Fixpoint normalized_join separator values := match values with
  | []=>"" | [value]=>value | value::rest=>value ++ separator ++ normalized_join separator rest end.
Fixpoint normalized_options {A:Type} (values:list (option A)) : option (list A) := match values with
  | []=>Some [] | Some head::rest=>match normalized_options rest with
    | Some tail=>Some (head::tail) | None=>None end | None::_=>None end.
Definition normalized_identifier_char character :=
  let code:=Ascii.nat_of_ascii character in
  ((65<=?code)&&(code<=?90) || (97<=?code)&&(code<=?122) ||
   (48<=?code)&&(code<=?57) || (code=?95))%nat.
Fixpoint normalized_identifier name := match name with
  | EmptyString=>true | String character rest=>normalized_identifier_char character && normalized_identifier rest end.
Definition normalized_symbol name :=
  negb (String.eqb name "") && normalized_identifier name.

Definition normalized_format format := match format with Binary16=>"f16" | Binary32=>"f32" | BFloat16=>"bf16"
  | Float8E5M2=>"f8E5M2" | Float8E4M3FN=>"f8E4M3FN" end.
Definition normalized_extent extent := match extent with Some size=>normalized_decimal size ++ "x" | None=>"?x" end.
Definition normalized_print_type ty := match ty with
  | NormalizedIndex=>Some "index"
  | NormalizedInteger width Signless=>Some ("i" ++ normalized_natural width)
  | NormalizedFloating format=>Some (normalized_format format)
  | NormalizedMemref width GlobalSpace extents NormalizedIdentity=>
      Some ("memref<" ++ normalized_join "" (map normalized_extent extents) ++ "i" ++ normalized_natural width ++ ">")
  | NormalizedFloatingMemref format GlobalSpace extents NormalizedIdentity=>
      Some ("memref<" ++ normalized_join "" (map normalized_extent extents) ++ normalized_format format ++ ">")
  | NormalizedMemref width WorkgroupSpace extents NormalizedIdentity=>
      Some ("memref<" ++ normalized_join "" (map normalized_extent extents) ++ "i" ++ normalized_natural width ++ ", 3>")
  | NormalizedFloatingMemref format WorkgroupSpace extents NormalizedIdentity=>
      Some ("memref<" ++ normalized_join "" (map normalized_extent extents) ++ normalized_format format ++ ", 3>")
  | _=>None end.
Definition normalized_print_types (bindings:list (nat*normalized_type)) := normalized_options (map (fun binding=>normalized_print_type (snd binding)) bindings).
Definition normalized_print_binding binding := match normalized_print_type (snd binding) with
  | Some ty=>Some (normalized_ssa (fst binding) ++ ": " ++ ty) | None=>None end.
Definition normalized_predicate_number predicate : Z := match predicate with
  | Eq=>0 | Ne=>1 | SLt=>2 | SLe=>3 | SGt=>4 | SGe=>5 | ULt=>6 | ULe=>7 | UGt=>8 | UGe=>9 end.
Definition normalized_floating_predicate_number predicate : Z := match predicate with
  | FloatAlwaysFalse=>0 | FloatOrderedEqual=>1 | FloatOrderedGreater=>2 | FloatOrderedGreaterEqual=>3
  | FloatOrderedLess=>4 | FloatOrderedLessEqual=>5 | FloatOrderedNotEqual=>6 | FloatOrdered=>7
  | FloatUnorderedEqual=>8 | FloatUnorderedGreater=>9 | FloatUnorderedGreaterEqual=>10 | FloatUnorderedLess=>11
  | FloatUnorderedLessEqual=>12 | FloatUnorderedNotEqual=>13 | FloatUnordered=>14 | FloatAlwaysTrue=>15 end.
Definition normalized_print_attribute pair := match pair with
  | (key,IntegerLiteral value ty)=>if String.eqb key "value" then match normalized_print_type ty with
      | Some text=>Some ("value = " ++ normalized_decimal value ++ " : " ++ text) | None=>None end else None
  | (key,ComparisonPredicate predicate)=>if String.eqb key "predicate"
      then Some ("predicate = " ++ normalized_decimal (normalized_predicate_number predicate) ++ " : i64") else None
  | (key,IntegerOverflowFlags false false)=>if String.eqb key "overflowFlags"
      then Some "overflowFlags = #arith.overflow<none>" else None
  | (key,DimensionAttribute axis)=>if String.eqb key "dimension" then
      Some ("dimension = #gpu<dim " ++ (match axis with AxisX=>"x"|AxisY=>"y"|AxisZ=>"z" end) ++ ">") else None
  | (key,FloatingAttribute (FloatingLiteral raw (NormalizedFloating format)))=>
      if String.eqb key "value" then
        if Z.eqb raw 0 then Some ("value = 0.0 : " ++ normalized_format format)
        else match floating_literal_text format raw with
          | Some literal=>Some ("value = " ++ literal ++ " : " ++ normalized_format format)
          | None=>None end
      else None
  | (key,FloatingAttribute (FloatingPredicate predicate))=>
      if String.eqb key "predicate"
      then Some ("predicate = " ++ normalized_decimal (normalized_floating_predicate_number predicate) ++ " : i64") else None
  | (key,FloatingAttribute (FloatingFastMath []))=>
      if String.eqb key "fastmath" then Some "fastmath = #arith.fastmath<none>" else None
  | _=>None end.
Definition normalized_print_declaration pair := match pair with
  | (key,UnitDeclaration)=>if String.eqb key "gpu.kernel" then Some "gpu.kernel" else None
  | (key,I32DimensionsDeclaration values)=>
      if String.eqb key "known_block_size" || String.eqb key "known_grid_size" then
        Some (key ++ " = array<i32: " ++ normalized_join ", " (map normalized_decimal values) ++ ">") else None
  | _=>None end.
(** FP16 FMA uses a native intrinsic with one FP16 rounding. The strict
    attribute decoder accepts only the empty numerical core. *)
Definition normalized_fp16_fma_shape operation : option (nat*nat*nat*nat) :=
  if String.eqb (primitive_name operation) "math.fma" &&
      Nat.eqb (primitive_region_count operation) 0 then
    match primitive_operands operation,primitive_results operation,
      unwrap_floating_attributes (primitive_attributes operation) with
    | [(lhs_id,NormalizedFloating Binary16);(rhs_id,NormalizedFloating Binary16);
        (carry,NormalizedFloating Binary16)],[(result,NormalizedFloating Binary16)],Some attrs=>
      match decode_floating_attributes FloatingFMACode attrs with
      | Some []=>Some (lhs_id,rhs_id,carry,result) | _=>None end
    | _,_,_=>None end
  else None.
Theorem normalized_fp16_fma_shape_sound : forall operation lhs_id rhs_id carry result,
  normalized_fp16_fma_shape operation=Some (lhs_id,rhs_id,carry,result) ->
  primitive_name operation="math.fma" /\ primitive_region_count operation=0%nat /\
  primitive_operands operation=[(lhs_id,NormalizedFloating Binary16);(rhs_id,NormalizedFloating Binary16);
    (carry,NormalizedFloating Binary16)] /\
  primitive_results operation=[(result,NormalizedFloating Binary16)] /\
  exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
    decode_floating_attributes FloatingFMACode attrs=Some [].
Proof.
  intros [name operands results attrs regions site] lhs_id rhs_id carry result H.
  unfold normalized_fp16_fma_shape in H;cbn in H.
  destruct (String.eqb name "math.fma" && Nat.eqb regions 0) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [Ename Eregions].
  apply String.eqb_eq in Ename;apply Nat.eqb_eq in Eregions;subst name regions.
  destruct operands as [|[lhs lt] rest];[discriminate|].
  destruct lt as [w sign| |w space dims layout|lf|lf space dims layout|unsupported];try discriminate.
  destruct lf;try discriminate.
  destruct rest as [|[rhs rt] rest];[discriminate|].
  destruct rt as [w sign| |w space dims layout|rf|rf space dims layout|unsupported];try discriminate.
  destruct rf;try discriminate.
  destruct rest as [|[initial ct] rest];[discriminate|].
  destruct ct as [w sign| |w space dims layout|cf|cf space dims layout|unsupported];try discriminate.
  destruct cf;try discriminate.
  destruct rest;[|discriminate].
  destruct results as [|[out ot] rest_results];[discriminate|].
  destruct ot as [w sign| |w space dims layout|ofmt|ofmt space dims layout|unsupported];try discriminate.
  destruct ofmt;try discriminate.
  destruct rest_results;[|discriminate].
  destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Eunwrap;[|discriminate].
  destruct (decode_floating_attributes FloatingFMACode attributes) as [[|attribute remaining]|] eqn:Eattrs;try discriminate.
  inversion H;subst;repeat split;try reflexivity.
  exists attributes;split;assumption.
Qed.
Theorem normalized_fp16_fma_construct : forall iw operation lhs_id rhs_id carry result,
  normalized_fp16_fma_shape operation=Some (lhs_id,rhs_id,carry,result) ->
  construct_code iw (CodeFloating FloatingFMACode) (primitive_attributes operation)
    (primitive_static_site operation) [lhs_id;rhs_id;carry]
    [FloatingType Binary16;FloatingType Binary16;FloatingType Binary16] [result] [FloatingType Binary16]=
    Some (FloatingInstruction result (FloatFMA Binary16 NearestEven) [lhs_id;rhs_id;carry]).
Proof.
  intros iw operation lhs_id rhs_id carry result H.
  destruct (normalized_fp16_fma_shape_sound _ _ _ _ _ H) as
    [_ [_ [_ [_ [attrs [Eunwrap Eattrs]]]]]].
  unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
  rewrite Eunwrap;unfold construct_normalized_floating;rewrite Eattrs;reflexivity.
Qed.
Theorem normalized_fp16_fma_decoded : forall iw env operation instruction final lhs_id rhs_id carry result,
  normalized_fp16_fma_shape operation=Some (lhs_id,rhs_id,carry,result) ->
  decode_normalized_primitive iw env operation=Some (instruction,final) ->
  instruction=FloatingInstruction result (FloatFMA Binary16 NearestEven) [lhs_id;rhs_id;carry].
Proof.
  intros iw env operation instruction final lhs_id rhs_id carry result Hshape Hdecode.
  destruct (normalized_fp16_fma_shape_sound _ _ _ _ _ Hshape) as
    [Ename [Eregions [Eoperands [Eresults Eattrs]]]].
  unfold decode_normalized_primitive in Hdecode;rewrite Ename,Eregions,Eoperands,Eresults in Hdecode.
  cbn -[construct_code operand_typesb check_instruction] in Hdecode.
  rewrite (normalized_fp16_fma_construct _ _ _ _ _ _ Hshape) in Hdecode.
  destruct (operand_typesb env [lhs_id;rhs_id;carry] [FloatingType Binary16;FloatingType Binary16;FloatingType Binary16]);[|discriminate].
  destruct (check_instruction iw env (FloatingInstruction result (FloatFMA Binary16 NearestEven) [lhs_id;rhs_id;carry])) as [next|];[|discriminate].
  destruct (operand_typesb next [result] [FloatingType Binary16]);[|discriminate].
  inversion Hdecode;reflexivity.
Qed.
Definition normalized_print_fp16_fma lhs_id rhs_id carry result :=
  "      "++normalized_ssa result++" = llvm.call_intrinsic ""llvm.nvvm.fma.rn.f16""("++
  normalized_join ", " (map normalized_ssa [lhs_id;rhs_id;carry])++
  ") : (f16, f16, f16) -> f16"++normalized_newline.
(** The generic math lowering uses an approximate libdevice branch. This
    checked template selects the explicit non-FTZ nearest-even intrinsic. *)
Definition normalized_fp32_sqrt_shape operation : option (nat*nat) :=
  if String.eqb (primitive_name operation) "math.sqrt" &&
      Nat.eqb (primitive_region_count operation) 0 then
    match primitive_operands operation,primitive_results operation,
      unwrap_floating_attributes (primitive_attributes operation) with
    | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
      match decode_floating_attributes (FloatingUnaryCode ComputeSqrt) attrs with
      | Some []=>Some (input,result) | _=>None end
    | _,_,_=>None end
  else None.
Theorem normalized_fp32_sqrt_shape_sound : forall operation input result,
  normalized_fp32_sqrt_shape operation=Some (input,result) ->
  primitive_name operation="math.sqrt" /\ primitive_region_count operation=0%nat /\
  primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
  primitive_results operation=[(result,NormalizedFloating Binary32)] /\
  exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
    decode_floating_attributes (FloatingUnaryCode ComputeSqrt) attrs=Some [].
Proof.
  intros [name operands results attrs regions site] input result H.
  unfold normalized_fp32_sqrt_shape in H;cbn in H.
  destruct (String.eqb name "math.sqrt" && Nat.eqb regions 0) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [Ename Eregions].
  apply String.eqb_eq in Ename;apply Nat.eqb_eq in Eregions;subst name regions.
  destruct operands as [|[argument ty] rest];[discriminate|].
  destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
  destruct format;try discriminate.
  destruct rest;[|discriminate].
  destruct results as [|[out ty] rest];[discriminate|].
  destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
  destruct format;try discriminate.
  destruct rest;[|discriminate].
  destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Eunwrap;[|discriminate].
  destruct (decode_floating_attributes (FloatingUnaryCode ComputeSqrt) attributes) as [[|attribute remaining]|] eqn:Eattrs;try discriminate.
  inversion H;subst;repeat split;try reflexivity.
  exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_sqrt_construct : forall iw operation input result,
  normalized_fp32_sqrt_shape operation=Some (input,result) ->
  construct_code iw (CodeFloating (FloatingUnaryCode ComputeSqrt)) (primitive_attributes operation)
    (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
    Some (FloatingInstruction result (FloatUnary Binary32 NearestEven ComputeSqrt) [input]).
Proof.
  intros iw operation input result Shape.
  destruct (normalized_fp32_sqrt_shape_sound _ _ _ Shape) as
    [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
  unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
  rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_sqrt_decoded : forall iw env operation instruction final input result,
  normalized_fp32_sqrt_shape operation=Some (input,result) ->
  decode_normalized_primitive iw env operation=Some (instruction,final) ->
  instruction=FloatingInstruction result (FloatUnary Binary32 NearestEven ComputeSqrt) [input].
Proof.
  intros iw env operation instruction final input result Shape Decode.
  destruct (normalized_fp32_sqrt_shape_sound _ _ _ Shape) as
    [Name [Regions [Operands [Results Attributes]]]].
  unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
  cbn -[construct_code operand_typesb check_instruction] in Decode.
  rewrite (normalized_fp32_sqrt_construct _ _ _ _ Shape) in Decode.
  destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
  destruct (check_instruction iw env (FloatingInstruction result (FloatUnary Binary32 NearestEven ComputeSqrt) [input])) as [next|];[|discriminate].
  destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
  inversion Decode;reflexivity.
Qed.
Definition normalized_print_fp32_sqrt input result :=
  "      "++normalized_ssa result++" = llvm.call_intrinsic ""llvm.nvvm.sqrt.rn.f""("++
    normalized_ssa input++") : (f32) -> f32"++normalized_newline.
Definition normalized_print_plain_operation_with_names (ssa:nat->string) operation :=
  if Nat.eqb (primitive_region_count operation) 0 &&
    existsb (String.eqb (primitive_name operation))
      ["gpu.block_id";"gpu.thread_id";"gpu.block_dim";"gpu.grid_dim";"arith.constant";"arith.addi";"arith.subi";"arith.muli";"arith.divsi";"arith.divui";"arith.remsi";"arith.remui";
       "arith.andi";"arith.ori";"arith.xori";"arith.shli";"arith.shrsi";"arith.shrui";"arith.cmpi";"arith.extsi";"arith.extui";
       "arith.trunci";"arith.index_cast";"arith.index_castui";"arith.bitcast";"arith.sitofp";"arith.uitofp";"arith.fptosi";"arith.fptoui";"arith.extf";"arith.truncf";
       "memref.load";"memref.store";"arith.addf";"arith.subf";"arith.mulf";"arith.divf";"math.fma";"arith.cmpf";"arith.select";"gpu.barrier";"gpu.return";"scf.yield"] then
    match normalized_print_types (primitive_operands operation),normalized_print_types (primitive_results operation),
      normalized_options (map normalized_print_attribute (primitive_attributes operation)) with
    | Some inputs,Some outputs,Some attributes=>
      let result:=match primitive_results operation with []=>Some "" | [(id,_)]=>Some (ssa id ++ " = ") | _=>None end in
      match result with Some result=>Some ("      " ++ result ++ """" ++ primitive_name operation ++ """(" ++
        normalized_join ", " (map (fun binding=>ssa (fst binding)) (primitive_operands operation)) ++ ")" ++
        (match attributes with []=>"" | _=>" <{" ++ normalized_join ", " attributes ++ "}>" end) ++
        " : (" ++ normalized_join ", " inputs ++ ") -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline)
      | None=>None end
    | _,_,_=>None end
  else None.
Definition normalized_fp32_software_exp_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.exp" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareUnaryCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32ExpV2)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Theorem normalized_fp32_software_exp_shape_sound : forall operation input result,
 normalized_fp32_software_exp_shape operation=Some(input,result) ->
 primitive_name operation="math.exp" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes FloatingSoftwareUnaryCode attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ExpV2))].
Proof.
 intros [name operands results attrs regions site] input result H.
 unfold normalized_fp32_software_exp_shape in H;cbn in H.
 destruct (String.eqb name "math.exp" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[argument ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes FloatingSoftwareUnaryCode attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 cbn [floating_software_profile] in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-exp-software/v2") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_exp_construct : forall iw operation input result,
 normalized_fp32_software_exp_shape operation=Some(input,result) ->
 construct_code iw (CodeFloating FloatingSoftwareUnaryCode) (primitive_attributes operation)
 (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpV2) [input]).
Proof.
 intros iw operation input result Shape.
 destruct (normalized_fp32_software_exp_shape_sound _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_exp_decoded : forall iw env operation instruction final input result,
 normalized_fp32_software_exp_shape operation=Some(input,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpV2) [input].
Proof.
 intros iw env operation instruction final input result Shape Decode.
 destruct (normalized_fp32_software_exp_shape_sound _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_exp_construct _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpV2) [input])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
(** Declared approximate exponential and division shapes. *)
Definition normalized_fp32_software_expa_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.exp" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareUnaryCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32ExpApproxV1)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Theorem normalized_fp32_software_expa_shape_sound : forall operation input result,
 normalized_fp32_software_expa_shape operation=Some(input,result) ->
 primitive_name operation="math.exp" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes FloatingSoftwareUnaryCode attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ExpApproxV1))].
Proof.
 intros [name operands results attrs regions site] input result H.
 unfold normalized_fp32_software_expa_shape in H;cbn in H.
 destruct (String.eqb name "math.exp" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[argument ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes FloatingSoftwareUnaryCode attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 cbn [floating_software_profile] in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-exp-approx/v1") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_expa_construct : forall iw operation input result,
 normalized_fp32_software_expa_shape operation=Some(input,result) ->
 construct_code iw (CodeFloating FloatingSoftwareUnaryCode) (primitive_attributes operation)
 (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [input]).
Proof.
 intros iw operation input result Shape.
 destruct (normalized_fp32_software_expa_shape_sound _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_expa_decoded : forall iw env operation instruction final input result,
 normalized_fp32_software_expa_shape operation=Some(input,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [input].
Proof.
 intros iw env operation instruction final input result Shape Decode.
 destruct (normalized_fp32_software_expa_shape_sound _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_expa_construct _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [input])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
(** Declared logarithm shapes. *)
Definition normalized_fp32_software_loga_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.log" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareLogCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32LogApproxV1)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Theorem normalized_fp32_software_loga_shape_sound : forall operation input result,
 normalized_fp32_software_loga_shape operation=Some(input,result) ->
 primitive_name operation="math.log" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes FloatingSoftwareLogCode attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32LogApproxV1))].
Proof.
 intros [name operands results attrs regions site] input result H.
 unfold normalized_fp32_software_loga_shape in H;cbn in H.
 destruct (String.eqb name "math.log" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[argument ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes FloatingSoftwareLogCode attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 cbn [floating_software_profile] in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-log-approx/v1") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_loga_construct : forall iw operation input result,
 normalized_fp32_software_loga_shape operation=Some(input,result) ->
 construct_code iw (CodeFloating FloatingSoftwareLogCode) (primitive_attributes operation)
 (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32LogApproxV1) [input]).
Proof.
 intros iw operation input result Shape.
 destruct (normalized_fp32_software_loga_shape_sound _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_loga_decoded : forall iw env operation instruction final input result,
 normalized_fp32_software_loga_shape operation=Some(input,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareUnary SoftwareFP32LogApproxV1) [input].
Proof.
 intros iw env operation instruction final input result Shape Decode.
 destruct (normalized_fp32_software_loga_shape_sound _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_loga_construct _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32LogApproxV1) [input])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
Definition normalized_fp32_software_log1pa_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.log1p" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareLog1pCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32Log1pApproxV1)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Theorem normalized_fp32_software_log1pa_shape_sound : forall operation input result,
 normalized_fp32_software_log1pa_shape operation=Some(input,result) ->
 primitive_name operation="math.log1p" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes FloatingSoftwareLog1pCode attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32Log1pApproxV1))].
Proof.
 intros [name operands results attrs regions site] input result H.
 unfold normalized_fp32_software_log1pa_shape in H;cbn in H.
 destruct (String.eqb name "math.log1p" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[argument ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes FloatingSoftwareLog1pCode attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 cbn [floating_software_profile] in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-log1p-approx/v1") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_log1pa_construct : forall iw operation input result,
 normalized_fp32_software_log1pa_shape operation=Some(input,result) ->
 construct_code iw (CodeFloating FloatingSoftwareLog1pCode) (primitive_attributes operation)
 (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) [input]).
Proof.
 intros iw operation input result Shape.
 destruct (normalized_fp32_software_log1pa_shape_sound _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_log1pa_decoded : forall iw env operation instruction final input result,
 normalized_fp32_software_log1pa_shape operation=Some(input,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) [input].
Proof.
 intros iw env operation instruction final input result Shape Decode.
 destruct (normalized_fp32_software_log1pa_shape_sound _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_log1pa_construct _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) [input])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
(** Declared error function shape. *)
Definition normalized_fp32_erf_shape profile operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.erf" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareErfCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name profile
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Definition normalized_fp32_software_erfa_shape :=
 normalized_fp32_erf_shape (floating_software_profile SoftwareFP32ErfApproxV1).
Definition normalized_fp32_hardware_erf_shape :=
 normalized_fp32_erf_shape (floating_hardware_profile HardwareFP32ErfV1).
Theorem normalized_fp32_software_erfa_shape_sound : forall operation input result,
 normalized_fp32_software_erfa_shape operation=Some(input,result) ->
 primitive_name operation="math.erf" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(input,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes FloatingSoftwareErfCode attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ErfApproxV1))].
Proof.
 intros [name operands results attrs regions site] input result H.
 unfold normalized_fp32_software_erfa_shape,normalized_fp32_erf_shape in H;cbn in H.
 destruct (String.eqb name "math.erf" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[argument ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes FloatingSoftwareErfCode attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 cbn [floating_software_profile] in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-erf-approx/v1") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_erfa_construct : forall iw operation input result,
 normalized_fp32_software_erfa_shape operation=Some(input,result) ->
 construct_code iw (CodeFloating FloatingSoftwareErfCode) (primitive_attributes operation)
 (primitive_static_site operation) [input] [FloatingType Binary32] [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ErfApproxV1) [input]).
Proof.
 intros iw operation input result Shape.
 destruct (normalized_fp32_software_erfa_shape_sound _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_erfa_decoded : forall iw env operation instruction final input result,
 normalized_fp32_software_erfa_shape operation=Some(input,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ErfApproxV1) [input].
Proof.
 intros iw env operation instruction final input result Shape Decode.
 destruct (normalized_fp32_software_erfa_shape_sound _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_erfa_construct _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [input] [FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareUnary SoftwareFP32ErfApproxV1) [input])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
Definition normalized_fp32_software_diva_shape operation : option (nat*nat*nat) :=
 if String.eqb (primitive_name operation) "arith.divf" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(numerator,NormalizedFloating Binary32);(divisor,NormalizedFloating Binary32)],
   [(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes (FloatingBinaryCode ComputeDivide) attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" &&
          String.eqb name (floating_software_binary_profile SoftwareFP32DivApproxV1)
       then Some(numerator,divisor,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Theorem normalized_fp32_software_diva_shape_sound : forall operation numerator divisor result,
 normalized_fp32_software_diva_shape operation=Some(numerator,divisor,result) ->
 primitive_name operation="arith.divf" /\ primitive_region_count operation=0%nat /\
 primitive_operands operation=[(numerator,NormalizedFloating Binary32);(divisor,NormalizedFloating Binary32)] /\
 primitive_results operation=[(result,NormalizedFloating Binary32)] /\
 exists attrs,unwrap_floating_attributes (primitive_attributes operation)=Some attrs /\
 decode_floating_attributes (FloatingBinaryCode ComputeDivide) attrs=
 Some [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_binary_profile SoftwareFP32DivApproxV1))].
Proof.
 intros [name operands results attrs regions site] numerator divisor result H.
 unfold normalized_fp32_software_diva_shape in H;cbn in H.
 destruct (String.eqb name "arith.divf" && Nat.eqb regions 0) eqn:E;[|discriminate].
 apply Bool.andb_true_iff in E as [Name Regions].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[first ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate.
 destruct rest as [|[second ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct results as [|[out ty] rest];[discriminate|].
 destruct ty as [w sign| |w space dims layout|format|format space dims layout|unsupported];try discriminate.
 destruct format;try discriminate;destruct rest;[|discriminate].
 destruct (unwrap_floating_attributes attrs) as [attributes|] eqn:Unwrap;[|discriminate].
 destruct (decode_floating_attributes (FloatingBinaryCode ComputeDivide) attributes) as [core|] eqn:Attributes;[|discriminate].
 destruct core as [|[key attribute] tail];[discriminate|].
 destruct attribute;try discriminate;destruct tail;[|discriminate].
 unfold floating_software_binary_profile in H|-*.
 destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-div-approx/v1") eqn:Profile;[|discriminate].
 apply Bool.andb_true_iff in Profile as [Key Version];apply String.eqb_eq in Key,Version;subst key name.
 injection H as <- <- <-;repeat split;try reflexivity.
 exists attributes;split;assumption.
Qed.
Theorem normalized_fp32_software_diva_construct : forall iw operation numerator divisor result,
 normalized_fp32_software_diva_shape operation=Some(numerator,divisor,result) ->
 construct_code iw (CodeFloating (FloatingBinaryCode ComputeDivide)) (primitive_attributes operation)
 (primitive_static_site operation) [numerator;divisor] [FloatingType Binary32;FloatingType Binary32]
 [result] [FloatingType Binary32]=
 Some (FloatingInstruction result (FloatSoftwareBinary SoftwareFP32DivApproxV1) [numerator;divisor]).
Proof.
 intros iw operation numerator divisor result Shape.
 destruct (normalized_fp32_software_diva_shape_sound _ _ _ _ Shape) as [_ [_ [_ [_ [attrs [Unwrap Attributes]]]]]].
 unfold construct_code,construct_floating_instruction;cbn [primitive_floating_code].
 rewrite Unwrap;unfold construct_normalized_floating;rewrite Attributes;reflexivity.
Qed.
Theorem normalized_fp32_software_diva_decoded : forall iw env operation instruction final numerator divisor result,
 normalized_fp32_software_diva_shape operation=Some(numerator,divisor,result) ->
 decode_normalized_primitive iw env operation=Some(instruction,final) ->
 instruction=FloatingInstruction result (FloatSoftwareBinary SoftwareFP32DivApproxV1) [numerator;divisor].
Proof.
 intros iw env operation instruction final numerator divisor result Shape Decode.
 destruct (normalized_fp32_software_diva_shape_sound _ _ _ _ Shape) as
  [Name [Regions [Operands [Results Attributes]]]].
 unfold decode_normalized_primitive in Decode;rewrite Name,Regions,Operands,Results in Decode.
 cbn -[construct_code operand_typesb check_instruction] in Decode.
 rewrite (normalized_fp32_software_diva_construct _ _ _ _ _ Shape) in Decode.
 destruct (operand_typesb env [numerator;divisor] [FloatingType Binary32;FloatingType Binary32]);[|discriminate].
 destruct (check_instruction iw env (FloatingInstruction result (FloatSoftwareBinary SoftwareFP32DivApproxV1)
   [numerator;divisor])) as [next|];[|discriminate].
 destruct (operand_typesb next [result] [FloatingType Binary32]);[|discriminate].
 inversion Decode;reflexivity.
Qed.
(** Declared hardware exponential and division shapes (#370). Each prints as
    one fixed PTX sequence: [mul.rn.f32] by [0x3fb8aa3b] then
    [ex2.approx.f32]; [rcp.approx.f32] of the divisor then [mul.rn.f32] by the
    numerator. The approximate instructions are inline PTX without [.ftz]; their
    results are covered only by the device premise of
    spec/target/HardwareArithmetic.v. *)
Definition normalized_fp32_hardware_exp_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.exp" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareUnaryCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_hardware_profile HardwareFP32ExpV1)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Definition normalized_fp32_hardware_div_shape operation : option (nat*nat*nat) :=
 if String.eqb (primitive_name operation) "arith.divf" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(numerator,NormalizedFloating Binary32);(divisor,NormalizedFloating Binary32)],
   [(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes (FloatingBinaryCode ComputeDivide) attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" &&
          String.eqb name (floating_hardware_binary_profile HardwareFP32DivV1)
       then Some(numerator,divisor,result) else None
   | _=>None end
 | _,_,_=>None end else None.
(** Declared hardware logarithm shape (#373): [lg2.approx.f32] (inline PTX,
    no [.ftz]) then [mul.rn.f32] by [0x3f317218]. *)
Definition normalized_fp32_hardware_log_shape operation : option (nat*nat) :=
 if String.eqb (primitive_name operation) "math.log" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,
   unwrap_floating_attributes (primitive_attributes operation) with
 | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
   match decode_floating_attributes FloatingSoftwareLogCode attrs with
   | Some [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_hardware_profile HardwareFP32LogV1)
       then Some(input,result) else None
   | _=>None end
 | _,_,_=>None end else None.
Definition normalized_hardware_exp_constant result := "%__kcert_hwexp_l_"++normalized_natural result.
Definition normalized_hardware_exp_product result := "%__kcert_hwexp_t_"++normalized_natural result.
Definition normalized_hardware_div_reciprocal result := "%__kcert_hwdiv_r_"++normalized_natural result.
Definition normalized_hardware_log_constant result := "%__kcert_hwlog_c_"++normalized_natural result.
Definition normalized_hardware_log_binary result := "%__kcert_hwlog_t_"++normalized_natural result.
Definition normalized_print_fp32_hardware_exp input result :=
 match floating_literal_text Binary32 fp32_hw_log2e with
 | None=>None | Some literal=>Some (
 "      "++normalized_hardware_exp_constant result++" = ""arith.constant""() <{value = "++literal++
   " : f32}> : () -> (f32)"++normalized_newline++
 "      "++normalized_hardware_exp_product result++" = ""arith.mulf""("++normalized_ssa input++", "++
   normalized_hardware_exp_constant result++") : (f32, f32) -> (f32)"++normalized_newline++
 "      "++normalized_ssa result++" = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" "++
   normalized_hardware_exp_product result++" : (f32) -> f32"++normalized_newline) end.
Definition normalized_print_fp32_hardware_div numerator divisor result :=
 "      "++normalized_hardware_div_reciprocal result++" = llvm.inline_asm ""rcp.approx.f32 $0, $1;"", ""=f,f"" "++
   normalized_ssa divisor++" : (f32) -> f32"++normalized_newline++
 "      "++normalized_ssa result++" = ""arith.mulf""("++normalized_ssa numerator++", "++
   normalized_hardware_div_reciprocal result++") : (f32, f32) -> (f32)"++normalized_newline.
Definition normalized_hopper_unary_text instruction (result input:string) :=
 "      "++result++" = llvm.inline_asm """++fp32_hopper_unary_ptx instruction++
 " $0, $1;"", ""=f,f"" "++input++" : (f32) -> f32"++normalized_newline.
Definition normalized_hopper_unary_shape operation : option (fp32_hopper_unary*nat*nat) :=
 match lookup_named (primitive_name operation) primitive_codes with
 | Some (CodeFloating (FloatingHopperUnaryCode instruction))=>
   if Nat.eqb (primitive_region_count operation) 0 then
   match primitive_operands operation,primitive_results operation,
     unwrap_floating_attributes (primitive_attributes operation) with
   | [(input,NormalizedFloating Binary32)],[(result,NormalizedFloating Binary32)],Some attrs=>
     match construct_normalized_floating Index64 (FloatingHopperUnaryCode instruction) attrs
       [FloatingType Binary32] (FloatingType Binary32) with
     | Some _=>Some (instruction,input,result) | None=>None end
   | _,_,_=>None end else None
 | _=>None end.
Definition normalized_print_fp32_hardware_log input result :=
 match floating_literal_text Binary32 fp32_hw_ln2 with
 | None=>None | Some literal=>Some (
 "      "++normalized_hardware_log_binary result++" = llvm.inline_asm ""lg2.approx.f32 $0, $1;"", ""=f,f"" "++
   normalized_ssa input++" : (f32) -> f32"++normalized_newline++
 "      "++normalized_hardware_log_constant result++" = ""arith.constant""() <{value = "++literal++
   " : f32}> : () -> (f32)"++normalized_newline++
 "      "++normalized_ssa result++" = ""arith.mulf""("++normalized_hardware_log_binary result++", "++
   normalized_hardware_log_constant result++") : (f32, f32) -> (f32)"++normalized_newline) end.
Theorem normalized_hardware_log_print_defined : forall input result,
 exists text,normalized_print_fp32_hardware_log input result=Some text.
Proof. intros input result;unfold normalized_print_fp32_hardware_log;vm_compute;eexists;reflexivity. Qed.
Theorem normalized_hardware_log_names_separate : forall result id,
 normalized_hardware_log_constant result<>normalized_ssa id /\
 normalized_hardware_log_binary result<>normalized_ssa id /\
 normalized_hardware_log_constant result<>normalized_hardware_log_binary result.
Proof.
 intros result id;unfold normalized_hardware_log_constant,normalized_hardware_log_binary,normalized_ssa;repeat split;discriminate.
Qed.
Theorem normalized_hardware_exp_print_defined : forall input result,
 exists text,normalized_print_fp32_hardware_exp input result=Some text.
Proof. intros input result;unfold normalized_print_fp32_hardware_exp;vm_compute;eexists;reflexivity. Qed.
Theorem normalized_hardware_names_separate : forall result id,
 normalized_hardware_exp_constant result<>normalized_ssa id /\
 normalized_hardware_exp_product result<>normalized_ssa id /\
 normalized_hardware_div_reciprocal result<>normalized_ssa id /\
 normalized_hardware_exp_constant result<>normalized_hardware_exp_product result.
Proof.
 intros result id;unfold normalized_hardware_exp_constant,normalized_hardware_exp_product,
  normalized_hardware_div_reciprocal,normalized_ssa;repeat split;discriminate.
Qed.
Definition normalized_software_true_name := "%__kcert_software_true".
Definition normalized_software_true_prefix :=
 "      "++normalized_software_true_name++" = arith.constant true"++normalized_newline.
Definition normalized_software_exp_name input id :=
 if Nat.eqb id 0 then normalized_ssa input else "%__kcert_exp_"++normalized_natural id.
Definition normalized_software_exp_commands input :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_exp_name input))
   software_exp_canonical_expansion).
Definition normalized_print_fp32_software_exp input result :=
 match normalized_software_exp_commands input with
 | None=>None | Some commands=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" commands++
 "        scf.yield "++normalized_software_exp_name input 1++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline) end.
Theorem normalized_software_exp_capture_name : forall input,
 normalized_software_exp_name input 0=normalized_ssa input.
Proof. reflexivity. Qed.
Theorem normalized_software_exp_namespace_separate : forall input local id,
 local<>0%nat -> normalized_software_exp_name input local<>normalized_ssa id.
Proof.
 intros input local id Nonzero;unfold normalized_software_exp_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_exp_helper_separate : forall input local,
 local<>0%nat -> normalized_software_exp_name input local<>normalized_software_true_name.
Proof.
 intros input local Nonzero;unfold normalized_software_exp_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);discriminate.
Qed.
Theorem normalized_software_helper_namespace_separate : forall id,
 normalized_software_true_name<>normalized_ssa id.
Proof. intros;unfold normalized_software_true_name,normalized_ssa;discriminate. Qed.
Theorem normalized_software_exp_local_names_distinct :
 NoDup (map (normalized_software_exp_name 0) (seq 1 55)).
Proof.
 apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity.
Qed.
Theorem normalized_software_exp_commands_defined : forall input,
 exists commands,normalized_software_exp_commands input=Some commands /\ List.length commands=55%nat.
Proof. intros input;vm_compute;eexists;split;reflexivity. Qed.
Theorem normalized_software_exp_print_defined : forall input result,
 exists text,normalized_print_fp32_software_exp input result=Some text.
Proof.
 intros input result;unfold normalized_print_fp32_software_exp.
 destruct (normalized_software_exp_commands_defined input) as [commands [Commands _]].
 rewrite Commands;eexists;reflexivity.
Qed.
Definition normalized_software_expa_name input id :=
 if Nat.eqb id 0 then normalized_ssa input else "%__kcert_expa_"++normalized_natural id.
Definition normalized_software_expa_commands input :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_expa_name input))
   software_exp_approx_expansion).
Definition normalized_print_fp32_software_expa input result :=
 match normalized_software_expa_commands input with
 | None=>None | Some commands=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" commands++
 "        scf.yield "++normalized_software_expa_name input 1++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline) end.
Theorem normalized_software_expa_namespace_separate : forall input local id,
 local<>0%nat -> normalized_software_expa_name input local<>normalized_ssa id.
Proof.
 intros input local id Nonzero;unfold normalized_software_expa_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_expa_local_names_distinct :
 NoDup (map (normalized_software_expa_name 0) (seq 1 40)).
Proof. apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity. Qed.
Theorem normalized_software_expa_commands_defined : forall input,
 exists commands,normalized_software_expa_commands input=Some commands /\ List.length commands=40%nat.
Proof. intros input;vm_compute;eexists;split;reflexivity. Qed.
Definition normalized_software_loga_name input id :=
 if Nat.eqb id 0 then normalized_ssa input else "%__kcert_loga_"++normalized_natural id.
Definition normalized_software_loga_commands input :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_loga_name input))
   software_log_approx_expansion).
Definition normalized_print_fp32_software_loga input result :=
 match normalized_software_loga_commands input with
 | None=>None | Some commands=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" commands++
 "        scf.yield "++normalized_software_loga_name input 1++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline) end.
Theorem normalized_software_loga_namespace_separate : forall input local id,
 local<>0%nat -> normalized_software_loga_name input local<>normalized_ssa id.
Proof.
 intros input local id Nonzero;unfold normalized_software_loga_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_loga_local_names_distinct :
 NoDup (map (normalized_software_loga_name 0) (seq 1 55)).
Proof. apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity. Qed.
Theorem normalized_software_loga_commands_defined : forall input,
 exists commands,normalized_software_loga_commands input=Some commands /\ List.length commands=55%nat.
Proof. intros input;vm_compute;eexists;split;reflexivity. Qed.
Definition normalized_software_log1pa_name input id :=
 if Nat.eqb id 0 then normalized_ssa input else "%__kcert_log1pa_"++normalized_natural id.
Definition normalized_software_log1pa_commands input :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_log1pa_name input))
   software_log1p_approx_expansion).
Definition normalized_print_fp32_software_log1pa input result :=
 match normalized_software_log1pa_commands input with
 | None=>None | Some commands=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" commands++
 "        scf.yield "++normalized_software_log1pa_name input 1++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline) end.
Theorem normalized_software_log1pa_namespace_separate : forall input local id,
 local<>0%nat -> normalized_software_log1pa_name input local<>normalized_ssa id.
Proof.
 intros input local id Nonzero;unfold normalized_software_log1pa_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_log1pa_local_names_distinct :
 NoDup (map (normalized_software_log1pa_name 0) (seq 1 58)).
Proof. apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity. Qed.
Theorem normalized_software_log1pa_commands_defined : forall input,
 exists commands,normalized_software_log1pa_commands input=Some commands /\ List.length commands=58%nat.
Proof. intros input;vm_compute;eexists;split;reflexivity. Qed.
(** The declared error function prints its prefix, then [scf.if] on the
    prefix flag (local 6) with the small body yielding local 21 and the large
    body yielding local 67. The inner result is local 1. *)
Definition normalized_software_erfa_name input id :=
 if Nat.eqb id 0 then normalized_ssa input else "%__kcert_erfa_"++normalized_natural id.
Definition normalized_software_erfa_part input part :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_erfa_name input)) part).
Definition normalized_print_fp32_software_erfa_as input output :=
 match normalized_software_erfa_part input software_erf_prefix,
   normalized_software_erfa_part input software_erf_small_body,
   normalized_software_erfa_part input software_erf_large_body with
 | Some prefix,Some small,Some large=>Some (
 "      "++output++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" prefix++
 "      "++normalized_software_erfa_name input 1++" = scf.if "++normalized_software_erfa_name input 6++
   " -> (f32) {"++normalized_newline++
 normalized_join "" small++
 "        scf.yield "++normalized_software_erfa_name input 21++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 normalized_join "" large++
 "        scf.yield "++normalized_software_erfa_name input 67++" : f32"++normalized_newline++
 "      }"++normalized_newline++
 "        scf.yield "++normalized_software_erfa_name input 1++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline)
 | _,_,_=>None end.
Definition normalized_print_fp32_software_erfa input result :=
 normalized_print_fp32_software_erfa_as input (normalized_ssa result).

(** Every scratch name is private to this operation's outer scope. The
    fallback uses the same normalized instructions as the software profile. *)
Definition normalized_print_fp32_hardware_erf input result :=
 let name := fun id=>if Nat.eqb id 0 then normalized_ssa input else "%__kcert_erh_"++normalized_natural id in
 let part := fun ops=>normalized_options (map (normalized_print_plain_operation_with_names name) ops) in
 let classify := List.app (firstn 4 software_erf_prefix)
   [software_exp_word_constant 7 1082130432; software_exp_word_compare ULt 8 4 7;
    software_exp_word_compare UGe 9 4 5] in
 let middle := [software_from_word 10 4; software_exp_fp_constant 11 3212836864;
   software_exp_fp_binary "arith.addf" 12 10 11; software_exp_fp_constant 13 1004111798;
   software_exp_fp_constant 14 3173142397; software_exp_fma 15 13 12 14;
   software_exp_fp_constant 16 3210210301; software_exp_fma 17 15 12 16;
   software_exp_fp_constant 18 3223905467; software_exp_fma 19 17 12 18;
   software_exp_fp_constant 20 0; software_exp_fma 21 19 12 20;
   software_exp_fp_constant 22 1069066811; software_exp_fp_binary "arith.mulf" 23 21 22] in
 let finish := [software_exp_fp_constant 25 3189838603; software_exp_fp_constant 26 1065353216;
   software_exp_fma 27 25 24 26; software_to_word 28 27; software_exp_word_constant 29 2147483648;
   software_word_binary_primitive "arith.andi" 30 2 29; software_word_binary_primitive "arith.addi" 31 28 30;
   software_from_word 32 31] in
 match part classify,part middle,part finish,normalized_print_fp32_software_erfa_as input "%__kcert_erh_fallback" with
 | Some prefix,Some pre,Some post,Some fallback=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" prefix++
 "        %__kcert_erh_mid = arith.andi "++name 8%nat++", "++name 9%nat++" : i1"++normalized_newline++
 "        %__kcert_erh_y = scf.if %__kcert_erh_mid -> (f32) {"++normalized_newline++
 normalized_join "" pre++
 "        "++name 24%nat++" = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" "++name 23%nat++" : (f32) -> f32"++normalized_newline++
 normalized_join "" post++"        scf.yield "++name 32%nat++" : f32"++normalized_newline++
 "        } else {"++normalized_newline++fallback++"        scf.yield %__kcert_erh_fallback : f32"++normalized_newline++
 "        }"++normalized_newline++"        scf.yield %__kcert_erh_y : f32"++normalized_newline++
 "      } else {"++normalized_newline++"        scf.yield "++normalized_ssa input++" : f32"++normalized_newline++
 "      }"++normalized_newline)
 | _,_,_,_=>None end.

Theorem normalized_software_erfa_namespace_separate : forall input local id,
 local<>0%nat -> normalized_software_erfa_name input local<>normalized_ssa id.
Proof.
 intros input local id Nonzero;unfold normalized_software_erfa_name.
 rewrite (proj2 (Nat.eqb_neq local 0) Nonzero);unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_erfa_local_names_distinct :
 NoDup (map (normalized_software_erfa_name 0) (seq 1 67)).
Proof. apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity. Qed.
Theorem normalized_software_erfa_parts_defined : forall input,
 exists prefix small large,normalized_software_erfa_part input software_erf_prefix=Some prefix /\
 normalized_software_erfa_part input software_erf_small_body=Some small /\
 normalized_software_erfa_part input software_erf_large_body=Some large /\
 List.length prefix=5%nat /\ List.length small=15%nat /\ List.length large=46%nat.
Proof. intros input;vm_compute;do 3 eexists;repeat split;reflexivity. Qed.
Definition normalized_software_diva_name numerator divisor id :=
 if Nat.eqb id 0 then normalized_ssa numerator else if Nat.eqb id 1 then normalized_ssa divisor
 else "%__kcert_diva_"++normalized_natural id.
Definition normalized_software_diva_commands numerator divisor :=
 normalized_options (map (normalized_print_plain_operation_with_names (normalized_software_diva_name numerator divisor))
   software_div_approx_expansion).
Definition normalized_print_fp32_software_diva numerator divisor result :=
 match normalized_software_diva_commands numerator divisor with
 | None=>None | Some commands=>Some (
 "      "++normalized_ssa result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
 normalized_join "" commands++
 "        scf.yield "++normalized_software_diva_name numerator divisor 2++" : f32"++normalized_newline++
 "      } else {"++normalized_newline++
 "        scf.yield "++normalized_ssa numerator++" : f32"++normalized_newline++
 "      }"++normalized_newline) end.
Theorem normalized_software_diva_namespace_separate : forall numerator divisor local id,
 (2<=local)%nat -> normalized_software_diva_name numerator divisor local<>normalized_ssa id.
Proof.
 intros numerator divisor local id Local;unfold normalized_software_diva_name.
 assert (Zero:local<>0%nat) by (intros E;subst;inversion Local).
 assert (One:local<>1%nat) by (intros E;subst;inversion Local;inversion H0).
 rewrite (proj2 (Nat.eqb_neq local 0) Zero),(proj2 (Nat.eqb_neq local 1) One).
 unfold normalized_ssa;discriminate.
Qed.
Theorem normalized_software_diva_local_names_distinct :
 NoDup (map (normalized_software_diva_name 0 1) (seq 2 30)).
Proof. apply floating_attribute_names_distinctb_spec;vm_compute;reflexivity. Qed.
Theorem normalized_software_diva_commands_defined : forall numerator divisor,
 exists commands,normalized_software_diva_commands numerator divisor=Some commands /\ List.length commands=30%nat.
Proof. intros numerator divisor;vm_compute;eexists;split;reflexivity. Qed.
Definition normalized_software_exp_operationb operation :=
 match normalized_fp32_software_exp_shape operation with Some _=>true|None=>
 match normalized_fp32_software_expa_shape operation with Some _=>true|None=>
 match normalized_fp32_software_diva_shape operation with Some _=>true|None=>
 match normalized_fp32_software_loga_shape operation with Some _=>true|None=>
 match normalized_fp32_software_log1pa_shape operation with Some _=>true|None=>
 match normalized_fp32_software_erfa_shape operation with Some _=>true|None=>
 match normalized_fp32_hardware_erf_shape operation with Some _=>true|None=>false end end end end end end end.
Fixpoint normalized_region_has_software_exp (source:normalized_region) {struct source} :=
 match source with NormalizedRegion _ body=>normalized_body_has_software_exp body end
with normalized_body_has_software_exp (body:normalized_body) {struct body} := match body with
 | NormalizedEnd operation=>normalized_software_exp_operationb operation
 | NormalizedDo instruction following=>normalized_instruction_has_software_exp instruction || normalized_body_has_software_exp following
 | NormalizedVectorDo transport following=>existsb normalized_software_exp_operationb (normalized_vector_expansion transport) || normalized_body_has_software_exp following
 | NormalizedPacketDo packet following=>existsb normalized_software_exp_operationb (fp16_packet_expansion packet) || normalized_body_has_software_exp following
 | NormalizedMacroDo macro_value following=>existsb normalized_software_exp_operationb (normalized_macro_expansion macro_value) || normalized_body_has_software_exp following end
with normalized_instruction_has_software_exp (instruction:normalized_instruction) {struct instruction} := match instruction with
 | NormalizedPrimitiveInstruction operation=>normalized_software_exp_operationb operation
 | NormalizedForInstruction _ body=>normalized_region_has_software_exp body
 | NormalizedIfInstruction _ yes no=>normalized_region_has_software_exp yes || normalized_region_has_software_exp no
 | UnsupportedStructuredInstruction _=>false end.
Definition normalized_function_software_prefix source :=
 if normalized_region_has_software_exp (function_body source) then normalized_software_true_prefix else "".
(** Ampere has BF16 FMA. Adding through a factor of one and multiplying
    with a negative-zero addend give the respective one-round operations,
    including the sign of a zero product. *)
Definition normalized_print_bfloat_operation operation : option string :=
  if Nat.eqb (primitive_region_count operation) 0 then
  let name:=primitive_name operation in
  match primitive_operands operation,primitive_results operation,
        unwrap_floating_attributes (primitive_attributes operation) with
  | [(a,NormalizedFloating BFloat16);(b,NormalizedFloating BFloat16);
     (c,NormalizedFloating BFloat16)],[(result,NormalizedFloating BFloat16)],Some attrs=>
    if String.eqb name "math.fma" then
      match decode_floating_attributes FloatingFMACode attrs with
      | Some []=>Some ("      "++normalized_ssa result++" = llvm.call_intrinsic ""llvm.nvvm.fma.rn.bf16""("++
          normalized_join ", " (map normalized_ssa [a;b;c])++") : (bf16, bf16, bf16) -> bf16"++normalized_newline)
      | _=>None end
    else None
  | [(a,NormalizedFloating BFloat16);(b,NormalizedFloating BFloat16)],[(result,NormalizedFloating BFloat16)],Some attrs=>
    let add:=String.eqb name "arith.addf" in
    if add || String.eqb name "arith.mulf" then
      match decode_floating_attributes (FloatingBinaryCode (if add then ComputeAdd else ComputeMultiply)) attrs with
      | Some []=>
        let instruction:=if add then
          "mov.b16 c, 0x3f80; fma.rn.bf16 $0, $1, c, $2;"
          else "mov.b16 c, 0x8000; fma.rn.bf16 $0, $1, $2, c;" in
        Some ("      "++normalized_ssa result++" = llvm.inline_asm ""{ .reg .b16 c; "++instruction++
          " }"", ""=h,h,h"" "++normalized_ssa a++", "++normalized_ssa b++
          " : (bf16, bf16) -> bf16"++normalized_newline)
      | _=>None end
    else None
  | _,_,_=>None end else None.
(** FP8 conversions (#1549) lower to the sm_89+ packed [cvt] forms through
    inline PTX, since LLVM has no FP8 type: FP8 values travel as [i8].
    Widening is exact (FP8 to f16 by [cvt.rn.f16x2.*x2], then exact f16 to
    f32/bf16 steps). Narrowing widens the source to f32 exactly and rounds
    once with [cvt.rn.satfinite.*x2.f32]. *)
Definition normalized_fp8_name result role := "%kfp8"++normalized_natural result++"_"++role.
Definition normalized_fp8_packed format :=
  match format with Float8E4M3FN=>Some "e4m3x2" | Float8E5M2=>Some "e5m2x2" | _=>None end.
Definition normalized_print_fp8_extend source destination input result : option string :=
  match normalized_fp8_packed source with
  | None=>None
  | Some packed=>
    let widen:=".reg .b32 p; .reg .b16 l, h; cvt.rn.f16x2."++packed++" p, $1; mov.b32 {l, h}, p; " in
    let asm:=match destination with
      | Binary16=>Some ("{ "++widen++"mov.b16 $0, l; }"", ""=h,h")
      | Binary32=>Some ("{ "++widen++"cvt.f32.f16 $0, l; }"", ""=f,h")
      | BFloat16=>Some ("{ .reg .f32 x; "++widen++"cvt.f32.f16 x, l; cvt.rn.bf16.f32 $0, x; }"", ""=h,h")
      | _=>None end in
    match asm with
    | None=>None
    | Some asm=>Some (
        "      "++normalized_fp8_name result "b"++" = arith.bitcast "++normalized_ssa input++" : "++
          normalized_format source++" to i8"++normalized_newline++
        "      "++normalized_fp8_name result "w"++" = arith.extui "++normalized_fp8_name result "b"++
          " : i8 to i16"++normalized_newline++
        "      "++normalized_ssa result++" = llvm.inline_asm """++asm++""" "++normalized_fp8_name result "w"++
          " : (i16) -> "++normalized_format destination++normalized_newline)
    end
  end.
Definition normalized_print_fp8_truncate source destination input result : option string :=
  match normalized_fp8_packed destination with
  | None=>None
  | Some packed=>
    let narrow:=".reg .f32 z; mov.f32 z, 0f00000000; cvt.rn.satfinite."++packed++".f32 $0, z, " in
    let asm:=match source with
      | Binary32=>Some ("{ "++narrow++"$1; }"", ""=h,f")
      | Binary16=>Some ("{ .reg .f32 x; cvt.f32.f16 x, $1; "++narrow++"x; }"", ""=h,h")
      | BFloat16=>Some ("{ .reg .f32 x; cvt.f32.bf16 x, $1; "++narrow++"x; }"", ""=h,h")
      | _=>None end in
    match asm with
    | None=>None
    | Some asm=>Some (
        "      "++normalized_fp8_name result "w"++" = llvm.inline_asm """++asm++""" "++normalized_ssa input++
          " : ("++normalized_format source++") -> i16"++normalized_newline++
        "      "++normalized_fp8_name result "b"++" = arith.trunci "++normalized_fp8_name result "w"++
          " : i16 to i8"++normalized_newline++
        "      "++normalized_ssa result++" = arith.bitcast "++normalized_fp8_name result "b"++" : i8 to "++
          normalized_format destination++normalized_newline)
    end
  end.
Definition normalized_print_fp8_operation operation : option string :=
  if Nat.eqb (primitive_region_count operation) 0 then
  match primitive_operands operation,primitive_results operation,
        unwrap_floating_attributes (primitive_attributes operation) with
  | [(input,NormalizedFloating source)],[(result,NormalizedFloating destination)],Some attrs=>
    if String.eqb (primitive_name operation) "arith.extf" then
      match decode_floating_attributes FloatingExtendCode attrs with
      | Some []=>normalized_print_fp8_extend source destination input result
      | _=>None end
    else if String.eqb (primitive_name operation) "arith.truncf" then
      match decode_floating_attributes FloatingTruncateCode attrs with
      | Some [(key,FloatingSoftwareProfile name)]=>
          if String.eqb key "kcert.arithmetic" && String.eqb name floating_fp8_satfinite_profile
          then normalized_print_fp8_truncate source destination input result else None
      | _=>None end
    else None
  | _,_,_=>None end else None.
Definition normalized_print_operation operation :=
  match normalized_fp32_sqrt_shape operation with
  | Some (input,result)=>Some (normalized_print_fp32_sqrt input result)
  | None=>match normalized_fp16_fma_shape operation with
  | Some (lhs_id,rhs_id,carry,result)=>Some (normalized_print_fp16_fma lhs_id rhs_id carry result)
  | None=>match normalized_fp32_software_exp_shape operation with
    | Some(input,result)=>normalized_print_fp32_software_exp input result
    | None=>match normalized_fp32_software_expa_shape operation with
    | Some(input,result)=>normalized_print_fp32_software_expa input result
    | None=>match normalized_fp32_software_diva_shape operation with
    | Some(numerator,divisor,result)=>normalized_print_fp32_software_diva numerator divisor result
    | None=>match normalized_fp32_software_loga_shape operation with
    | Some(input,result)=>normalized_print_fp32_software_loga input result
    | None=>match normalized_fp32_software_log1pa_shape operation with
    | Some(input,result)=>normalized_print_fp32_software_log1pa input result
    | None=>match normalized_fp32_software_erfa_shape operation with
    | Some(input,result)=>normalized_print_fp32_software_erfa input result
    | None=>match normalized_fp32_hardware_exp_shape operation with
    | Some(input,result)=>normalized_print_fp32_hardware_exp input result
    | None=>match normalized_fp32_hardware_div_shape operation with
    | Some(numerator,divisor,result)=>Some (normalized_print_fp32_hardware_div numerator divisor result)
    | None=>match normalized_fp32_hardware_log_shape operation with
    | Some(input,result)=>normalized_print_fp32_hardware_log input result
    | None=>match normalized_fp32_hardware_erf_shape operation with
    | Some(input,result)=>normalized_print_fp32_hardware_erf input result
    | None=>match normalized_hopper_unary_shape operation with
    | Some (instruction,input,result)=>Some (normalized_hopper_unary_text instruction (normalized_ssa result) (normalized_ssa input))
    | None=>match normalized_print_bfloat_operation operation with
      | Some text=>Some text | None=>match normalized_print_fp8_operation operation with
      | Some text=>Some text | None=>normalized_print_plain_operation_with_names normalized_ssa operation end end
    end end end end end end end end end end end
  end end.
Theorem normalized_fp32_software_exp_printed : forall operation input result,
 normalized_fp32_software_exp_shape operation=Some(input,result) ->
 normalized_print_operation operation=normalized_print_fp32_software_exp input result.
Proof.
 intros operation input result Shape.
 pose proof (proj1 (normalized_fp32_software_exp_shape_sound _ _ _ Shape)) as Name.
 assert (NotSqrt:normalized_fp32_sqrt_shape operation=None) by (unfold normalized_fp32_sqrt_shape;rewrite Name;reflexivity).
 assert (NotFMA:normalized_fp16_fma_shape operation=None) by (unfold normalized_fp16_fma_shape;rewrite Name;reflexivity).
 unfold normalized_print_operation;rewrite NotSqrt,NotFMA,Shape;reflexivity.
Qed.
Theorem normalized_fp32_sqrt_printed : forall operation input result,
  normalized_fp32_sqrt_shape operation=Some (input,result) ->
  normalized_print_operation operation=Some (normalized_print_fp32_sqrt input result).
Proof. intros;unfold normalized_print_operation;rewrite H;reflexivity. Qed.
Theorem normalized_fp16_fma_printed : forall operation lhs_id rhs_id carry result,
  normalized_fp16_fma_shape operation=Some (lhs_id,rhs_id,carry,result) ->
  normalized_print_operation operation=Some (normalized_print_fp16_fma lhs_id rhs_id carry result).
Proof.
  intros operation lhs_id rhs_id carry result Shape.
  pose proof (proj1 (normalized_fp16_fma_shape_sound _ _ _ _ _ Shape)) as Name.
  assert (NotSqrt:normalized_fp32_sqrt_shape operation=None).
  { unfold normalized_fp32_sqrt_shape;rewrite Name;reflexivity. }
  unfold normalized_print_operation;rewrite NotSqrt,Shape;reflexivity.
Qed.
Definition normalized_print_loop_attributes attrs := match attrs with
  | []=>Some ""
  | [(key,LoopUnrollCount count)]=>if String.eqb key "loop_annotation" && loop_unroll_count_validb count
      then Some (" {loop_annotation = #llvm.loop_annotation<unroll = <count = " ++
        normalized_decimal count ++ " : i32>>}") else None
  | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
      if String.eqb key "kcert.phase_staging" && Z.eqb value 1 && Nat.eqb width 32
      then Some " {kcert.phase_staging = 1 : i32}"
      else if String.eqb key "kcert.row_packed" && Z.eqb value 1 && Nat.eqb width 32
      then Some " {kcert.row_packed = 1 : i32}"
      else if String.eqb key "kcert.window_narrow" && Z.eqb value 1 && Nat.eqb width 32
      then Some " {kcert.window_narrow = 1 : i32}"
      else if String.eqb key "kcert.wgmma_tma" && (1 <=? value)%Z && (value <=? 6)%Z && Nat.eqb width 32
      then Some (" {kcert.wgmma_tma = " ++ normalized_decimal value ++ " : i32}")
      else if String.eqb key "kcert.wgmma_split" && Z.eqb value 1 && Nat.eqb width 32
      then Some " {kcert.wgmma_split = 1 : i32}"
      else if String.eqb key "kcert.window_prerounded" && (Z.eqb value 1 || Z.eqb value 2) && Nat.eqb width 32
      then Some (" {kcert.window_prerounded = " ++ normalized_decimal value ++ " : i32}")
      else if String.eqb key "kcert.split_tf32_conv" && (Z.eqb value 128 || Z.eqb value 256) && Nat.eqb width 32
      then Some (" {kcert.split_tf32_conv = " ++ normalized_decimal value ++ " : i32}") else None
  | _=>None end.
(** Loop results have one name per carried scalar, in source order. *)
Definition normalized_for_result_text (results:list (nat*normalized_type)) :=
  match results with []=>"" | _=>normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) results) ++ " = " end.
Definition normalized_runtime_scalar_typeb ty := match ty with
  | ScalarType _ | FloatingType _=>true | _=>false end.
Record normalized_for_scalar_shape := {
  scalar_for_lower:nat;scalar_for_upper:nat;scalar_for_step:nat;
  scalar_for_initial:list (nat*normalized_type);
  scalar_for_results:list (nat*normalized_type)
}.
Definition describe_normalized_scalar_for operation : option normalized_for_scalar_shape :=
  if String.eqb (primitive_name operation) "scf.for" && Nat.eqb (primitive_region_count operation) 1 &&
    structured_attributes_validb "scf.for" (primitive_attributes operation) then
    match primitive_operands operation with
    | (lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial=>
        match decode_annotations Index64 initial,decode_annotations Index64 (primitive_results operation) with
        | Some inputs,Some outputs=>
            if list_equalb runtime_type_eqb inputs outputs && forallb normalized_runtime_scalar_typeb outputs then
              Some {|scalar_for_lower:=lower;scalar_for_upper:=upper;scalar_for_step:=step;
                scalar_for_initial:=initial;scalar_for_results:=primitive_results operation|}
            else None
        | _,_=>None end
    | _=>None end
  else None.
Definition normalized_print_for operation body :=
  match describe_normalized_scalar_for operation with
  | Some _=>match normalized_print_types (primitive_operands operation),normalized_print_types (primitive_results operation),
      normalized_print_loop_attributes (primitive_attributes operation) with
    | Some inputs,Some outputs,Some attrs=>Some ("      " ++ normalized_for_result_text (primitive_results operation) ++ """scf.for""(" ++
        normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
        ") ({" ++ normalized_newline ++ body ++ "      })" ++ attrs ++ " : (" ++ normalized_join ", " inputs ++
        ") -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline)
    | _,_,_=>None end
  | None=>None end.
(** Native temporaries use a distinct namespace. Normalized identifiers retain
    their original numeric identifiers in both branches. *)
Definition normalized_vector_name base role := "%kvec" ++ normalized_natural base ++ "_" ++ role.
Definition normalized_vector_ssa transport role :=
  normalized_vector_name (normalized_vector_fresh_base transport) role.
Theorem normalized_vector_namespace_separate : forall transport role id,
  normalized_vector_ssa transport role<>normalized_ssa id.
Proof. intros;unfold normalized_vector_ssa,normalized_vector_name,normalized_ssa;discriminate. Qed.
Definition normalized_vector_printableb bits checked transport :=
  Z.eqb bits 64 &&
  (Z.log2 (vector_required_alignment (checked_vector_capabilities checked)) <=? bits)%Z &&
  (vector_required_alignment (checked_vector_capabilities checked) <? 2^63)%Z &&
  normalized_vector_shapeb transport &&
  vector_transport_supportedb (checked_vector_capabilities checked) (normalized_vector_shape transport).
Theorem normalized_vector_printable_sound : forall bits checked transport,
  normalized_vector_printableb bits checked transport=true ->
  bits=64%Z /\
  Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=bits /\
  vector_required_alignment (checked_vector_capabilities checked)<2^63 /\
  normalized_vector_shapeb transport=true /\
  In (normalized_vector_shape transport)
    (vector_supported_shapes (checked_vector_capabilities checked)).
Proof.
  intros bits checked transport H;unfold normalized_vector_printableb in H.
  rewrite !Bool.andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in H.
  destruct H as [[[[Hbits Hfits] Hattribute] Hshape] Hsupported].
  destruct (vector_transport_supportedb_sound _ _ Hsupported) as [_ [Hin Hrest]].
  repeat split;assumption.
Qed.
Definition normalized_vector_line text := "      " ++ text ++ normalized_newline.
(** These emitter builders preserve every field of the existing checked
    vector-index primitives, including their exact static-site identities. *)
Definition normalized_vector_print_constant id value:normalized_primitive:=
 {|primitive_name:="arith.constant";primitive_operands:=[];primitive_results:=[(id,NormalizedIndex)];
   primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];
   primitive_region_count:=0;primitive_static_site:=normalized_natural_N id|}.
Definition normalized_vector_print_add id first second:normalized_primitive:=
 {|primitive_name:="arith.addi";primitive_operands:=[(first,NormalizedIndex);(second,NormalizedIndex)];
   primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[];
   primitive_region_count:=0;primitive_static_site:=normalized_natural_N id|}.
Theorem normalized_vector_print_constant_exact:forall id value,
 normalized_vector_print_constant id value=normalized_vector_constant id value.
Proof. intros;unfold normalized_vector_print_constant,normalized_vector_constant;rewrite normalized_natural_N_correct;reflexivity. Qed.
Theorem normalized_vector_print_add_exact:forall id first second,
 normalized_vector_print_add id first second=normalized_vector_add id first second.
Proof. intros;unfold normalized_vector_print_add,normalized_vector_add;rewrite normalized_natural_N_correct;reflexivity. Qed.
Definition normalized_vector_print_lane_operation transport index lane:normalized_primitive:=
 let scalar:=normalized_vector_scalar_type(normalized_vector_kind transport)in
 let view:=(normalized_vector_view transport,normalized_vector_view_type transport)in
 match normalized_vector_mode transport with
 | NormalizedVectorLoad=>
  {|primitive_name:="memref.load";primitive_operands:=[view;(index,NormalizedIndex)];
    primitive_results:=[(lane,scalar)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=normalized_natural_N lane|}
 | NormalizedVectorStore=>
  {|primitive_name:="memref.store";primitive_operands:=[(lane,scalar);view;(index,NormalizedIndex)];
    primitive_results:=[];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=normalized_natural_N index|}
 end.
Theorem normalized_vector_print_lane_operation_exact:forall transport index lane,
 normalized_vector_print_lane_operation transport index lane=normalized_vector_lane_operation transport index lane.
Proof.
 intros;unfold normalized_vector_print_lane_operation,normalized_vector_lane_operation;
 destruct(normalized_vector_mode transport);rewrite normalized_natural_N_correct;reflexivity.
Qed.
Theorem normalized_vector_print_lane_operations_exact:forall transport pairs,
 map(fun pair=>normalized_vector_print_lane_operation transport(fst pair)(snd pair))pairs=
 map(fun pair=>normalized_vector_lane_operation transport(fst pair)(snd pair))pairs.
Proof. intros;apply map_ext;intros[index lane];apply normalized_vector_print_lane_operation_exact. Qed.
Definition normalized_vector_print_index_prefix transport:=
 let base:=normalized_vector_fresh_base transport in
 let index:=normalized_vector_index transport in
 [normalized_vector_print_constant base 1;
  normalized_vector_print_constant(base+1)%nat 2;
  normalized_vector_print_constant(base+2)%nat 3;
  normalized_vector_print_add(base+3)%nat index base;
  normalized_vector_print_add(base+4)%nat index(base+1)%nat;
  normalized_vector_print_add(base+5)%nat index(base+2)%nat].
Theorem normalized_vector_print_index_prefix_exact:forall transport,
 normalized_vector_print_index_prefix transport=normalized_vector_index_prefix transport.
Proof.
 intros;unfold normalized_vector_print_index_prefix,normalized_vector_index_prefix.
 rewrite !normalized_vector_print_constant_exact,!normalized_vector_print_add_exact;reflexivity.
Qed.
Theorem normalized_vector_print_index_prefix_emission:forall transport,
 normalized_options(map normalized_print_operation(normalized_vector_print_index_prefix transport))=
 normalized_options(map normalized_print_operation(normalized_vector_index_prefix transport)).
Proof. intros;rewrite normalized_vector_print_index_prefix_exact;reflexivity. Qed.
Definition normalized_vector_guard_text checked transport view_type :=
  let temporary:=normalized_vector_ssa transport in
  let line:=normalized_vector_line in
  let index:=normalized_ssa (normalized_vector_index transport) in
  let view:=normalized_ssa (normalized_vector_view transport) in
  line (temporary "zero" ++ " = arith.constant 0 : index") ++
  line (temporary "four" ++ " = arith.constant 4 : index") ++
  line (temporary "mask" ++ " = arith.constant " ++
    normalized_decimal (vector_required_alignment (checked_vector_capabilities checked)-1) ++ " : index") ++
  line (temporary "ptr" ++ " = memref.extract_aligned_pointer_as_index " ++ view ++ " : " ++ view_type ++ " -> index") ++
  line (temporary "byte_offset" ++ " = arith.muli " ++ index ++ ", " ++ temporary "four" ++ " : index") ++
  line (temporary "address" ++ " = arith.addi " ++ temporary "ptr" ++ ", " ++ temporary "byte_offset" ++ " : index") ++
  line (temporary "residue" ++ " = arith.andi " ++ temporary "address" ++ ", " ++ temporary "mask" ++ " : index") ++
  line (temporary "aligned" ++ " = arith.cmpi eq, " ++ temporary "residue" ++ ", " ++ temporary "zero" ++ " : index") ++
  line (temporary "extent" ++ " = memref.dim " ++ view ++ ", " ++ temporary "zero" ++ " : " ++ view_type) ++
  line (temporary "upper" ++ " = arith.subi " ++ temporary "extent" ++ ", " ++ temporary "four" ++ " : index") ++
  line (temporary "nonnegative" ++ " = arith.cmpi sge, " ++ index ++ ", " ++ temporary "zero" ++ " : index") ++
  line (temporary "four_fit" ++ " = arith.cmpi sge, " ++ temporary "extent" ++ ", " ++ temporary "four" ++ " : index") ++
  line (temporary "last_fit" ++ " = arith.cmpi sle, " ++ index ++ ", " ++ temporary "upper" ++ " : index") ++
  line (temporary "bounds0" ++ " = arith.andi " ++ temporary "nonnegative" ++ ", " ++ temporary "four_fit" ++ " : i1") ++
  line (temporary "bounds" ++ " = arith.andi " ++ temporary "bounds0" ++ ", " ++ temporary "last_fit" ++ " : i1") ++
  line (temporary "guard" ++ " = arith.andi " ++ temporary "bounds" ++ ", " ++ temporary "aligned" ++ " : i1").
Definition normalized_print_vector_transport bits checked transport : option string :=
  if normalized_vector_printableb bits checked transport then
    match normalized_print_type (normalized_vector_view_type transport),
      normalized_print_type (normalized_vector_scalar_type (normalized_vector_kind transport)),
      normalized_options (map normalized_print_operation (normalized_vector_print_index_prefix transport)) with
    | Some view_type,Some scalar,Some prefix=>
      let temporary:=normalized_vector_ssa transport in
      let line:=normalized_vector_line in
      let view:=normalized_ssa (normalized_vector_view transport) in
      let index:=normalized_ssa (normalized_vector_index transport) in
      let vector_type:="vector<4x" ++ scalar ++ ">" in
      let alignment:=" {alignment = " ++
        normalized_decimal (vector_required_alignment (checked_vector_capabilities checked)) ++ " : i64}" in
      let lanes:=map normalized_ssa (four_lanes (normalized_vector_lanes transport)) in
      let lane_types:=normalized_join ", " [scalar;scalar;scalar;scalar] in
      let indices:=map normalized_ssa (four_lanes (normalized_vector_indices transport)) in
      let native_lanes:=map temporary ["lane0";"lane1";"lane2";"lane3"] in
      let guard:=normalized_join "" prefix ++ normalized_vector_guard_text checked transport view_type in
      match normalized_vector_mode transport with
      | NormalizedVectorLoad=>
        Some (guard ++ line (temporary "packet" ++ " = scf.if " ++ temporary "guard" ++ " -> (" ++ vector_type ++ ") {") ++
          line (temporary "wide" ++ " = vector.load " ++ view ++ "[" ++ index ++ "]" ++ alignment ++ " : " ++ view_type ++ ", " ++ vector_type) ++
          line ("scf.yield " ++ temporary "wide" ++ " : " ++ vector_type) ++
          line "} else {" ++
          normalized_join "" (map (fun pair=>line (fst pair ++ " = memref.load " ++ view ++ "[" ++ snd pair ++ "] : " ++ view_type))
            (combine native_lanes indices)) ++
          line (temporary "wide" ++ " = vector.from_elements " ++ normalized_join ", " native_lanes ++ " : " ++ vector_type) ++
          line ("scf.yield " ++ temporary "wide" ++ " : " ++ vector_type) ++ line "}" ++
          normalized_join "" (map (fun pair=>line (fst pair ++ " = vector.extract " ++ temporary "packet" ++ "[" ++
            normalized_natural (snd pair) ++ "] : " ++ scalar ++ " from " ++ vector_type)) (combine lanes [0%nat;1%nat;2%nat;3%nat])))
      | NormalizedVectorStore=>
        Some (guard ++ line ("scf.if " ++ temporary "guard" ++ " {") ++
          line (temporary "wide" ++ " = vector.from_elements " ++ normalized_join ", " lanes ++ " : " ++ vector_type) ++
          line ("vector.store " ++ temporary "wide" ++ ", " ++ view ++ "[" ++ index ++ "]" ++ alignment ++ " : " ++ view_type ++ ", " ++ vector_type) ++
          line "scf.yield" ++ line "} else {" ++
          normalized_join "" (map (fun pair=>line ("memref.store " ++ fst pair ++ ", " ++ view ++ "[" ++ snd pair ++ "] : " ++ view_type))
            (combine lanes indices)) ++ line "scf.yield" ++ line "}")
      end
    | _,_,_=>None end
  else None.
Theorem normalized_print_vector_transport_admitted : forall bits checked transport text,
  normalized_print_vector_transport bits checked transport=Some text ->
  vector_transport_capabilities_valid (checked_vector_capabilities checked) /\
  bits=64%Z /\
  Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=bits /\
  vector_required_alignment (checked_vector_capabilities checked)<2^63 /\
  normalized_vector_shapeb transport=true /\
  In (normalized_vector_shape transport) (vector_supported_shapes (checked_vector_capabilities checked)).
Proof.
  intros bits checked transport text H;unfold normalized_print_vector_transport in H.
  destruct (normalized_vector_printableb bits checked transport) eqn:E;[|discriminate].
  split;[apply checked_vector_capabilities_valid|apply normalized_vector_printable_sound;exact E].
Qed.
Definition fp16_packet_name base role := "%kpacket"++normalized_natural base++"_"++role.
Definition fp16_packet_ssa packet role := fp16_packet_name (fp16_packet_fresh_base packet) role.
Theorem fp16_packet_namespace_separate : forall packet role id,fp16_packet_ssa packet role<>normalized_ssa id.
Proof. intros;unfold fp16_packet_ssa,fp16_packet_name,normalized_ssa;discriminate. Qed.
Theorem fp16_packet_vector_namespace_separate : forall packet packet_role transport vector_role,
  fp16_packet_ssa packet packet_role<>normalized_vector_ssa transport vector_role.
Proof. intros;unfold fp16_packet_ssa,fp16_packet_name,normalized_vector_ssa,normalized_vector_name;discriminate. Qed.
Definition fp16_packet_printableb bits checked packet :=
  Z.eqb bits 64 &&
  (Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=?bits)%Z &&
  (vector_required_alignment (checked_vector_capabilities checked)<?2^63)%Z &&
  fp16_packet_shapeb packet && vector_transport_supportedb (checked_vector_capabilities checked) (fp16_packet_shape_for (fp16_packet_format (fp16_packet_view_type packet))).
Theorem fp16_packet_printable_sound : forall bits checked packet,
  fp16_packet_printableb bits checked packet=true ->
  bits=64%Z /\ Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=bits /\
  vector_required_alignment (checked_vector_capabilities checked)<2^63 /\ fp16_packet_shapeb packet=true /\
  In (fp16_packet_shape_for (fp16_packet_format (fp16_packet_view_type packet))) (vector_supported_shapes (checked_vector_capabilities checked)).
Proof.
  intros bits checked packet H;unfold fp16_packet_printableb in H.
  rewrite !Bool.andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in H.
  destruct H as [[[[Hbits Hfits] Hattribute] Hshape] Hsupported].
  destruct (vector_transport_supportedb_sound _ _ Hsupported) as [_ [Hin Hfragment]].
  repeat split;assumption.
Qed.
(** Bounds and actual-address alignment guard for eight FP16 lanes at [index]. *)
Definition fp16_guard_text checked (temporary:string->string) index view view_type :=
  let line:=normalized_vector_line in
  line (temporary "zero"++" = arith.constant 0 : index")++
  line (temporary "two"++" = arith.constant 2 : index")++
  line (temporary "eight"++" = arith.constant 8 : index")++
  line (temporary "mask"++" = arith.constant "++normalized_decimal (vector_required_alignment (checked_vector_capabilities checked)-1)++" : index")++
  line (temporary "ptr"++" = memref.extract_aligned_pointer_as_index "++view++" : "++view_type++" -> index")++
  line (temporary "byte_offset"++" = arith.muli "++index++", "++temporary "two"++" : index")++
  line (temporary "address"++" = arith.addi "++temporary "ptr"++", "++temporary "byte_offset"++" : index")++
  line (temporary "residue"++" = arith.andi "++temporary "address"++", "++temporary "mask"++" : index")++
  line (temporary "aligned"++" = arith.cmpi eq, "++temporary "residue"++", "++temporary "zero"++" : index")++
  line (temporary "extent"++" = memref.dim "++view++", "++temporary "zero"++" : "++view_type)++
  line (temporary "upper"++" = arith.subi "++temporary "extent"++", "++temporary "eight"++" : index")++
  line (temporary "nonnegative"++" = arith.cmpi sge, "++index++", "++temporary "zero"++" : index")++
  line (temporary "eight_fit"++" = arith.cmpi sge, "++temporary "extent"++", "++temporary "eight"++" : index")++
  line (temporary "last_fit"++" = arith.cmpi sle, "++index++", "++temporary "upper"++" : index")++
  line (temporary "bounds0"++" = arith.andi "++temporary "nonnegative"++", "++temporary "eight_fit"++" : i1")++
  line (temporary "bounds"++" = arith.andi "++temporary "bounds0"++", "++temporary "last_fit"++" : i1")++
  line (temporary "guard"++" = arith.andi "++temporary "bounds"++", "++temporary "aligned"++" : i1").
Definition fp16_packet_guard_text checked packet view_type :=
  fp16_guard_text checked (fp16_packet_ssa packet) (normalized_ssa (fp16_packet_index packet))
    (normalized_ssa (fp16_packet_view packet)) view_type.
Definition print_normalized_fp16_packet bits checked packet : option string :=
  if fp16_packet_printableb bits checked packet then
    match normalized_print_type (fp16_packet_view_type packet),
      normalized_options (map normalized_print_operation (fp16_packet_index_prefix packet)) with
    | Some view_type,Some prefix=>
      let temporary:=fp16_packet_ssa packet in
      let line:=normalized_vector_line in
      let view:=normalized_ssa (fp16_packet_view packet) in
      let index:=normalized_ssa (fp16_packet_index packet) in
      let element_type:=normalized_format (fp16_packet_format (fp16_packet_view_type packet)) in
      let vector_type:="vector<8x"++element_type++">" in
      let alignment:=" {alignment = "++normalized_decimal (vector_required_alignment (checked_vector_capabilities checked))++" : i64}" in
      let lanes:=map normalized_ssa (fp16_packet_lanes packet) in
      let indices:=map normalized_ssa (fp16_packet_indices packet) in
      let native_lanes:=map (fun lane=>temporary ("lane"++normalized_natural lane)) (seq 0 8) in
      let guard:=normalized_join "" prefix++fp16_packet_guard_text checked packet view_type in
      match fp16_packet_mode packet with
      | NormalizedVectorLoad=>
        Some (guard++line (temporary "packet"++" = scf.if "++temporary "guard"++" -> (vector<4xi32>) {")++
          line (temporary "native_address"++" = arith.index_cast "++temporary "address"++" : index to i64")++
          line (temporary "native_pointer"++" = llvm.inttoptr "++temporary "native_address"++" : i64 to !llvm.ptr<1>")++
          line (temporary "wide"++" = llvm.load "++temporary "native_pointer"++alignment++" : !llvm.ptr<1> -> vector<4xi32>")++
          line ("scf.yield "++temporary "wide"++" : vector<4xi32>")++line "} else {"++
          normalized_join "" (map (fun pair=>line (fst pair++" = memref.load "++view++"["++snd pair++"] : "++view_type))
            (combine native_lanes indices))++
          line (temporary "wide_half"++" = vector.from_elements "++normalized_join ", " native_lanes++" : "++vector_type)++
          line (temporary "wide"++" = vector.bitcast "++temporary "wide_half"++" : "++vector_type++" to vector<4xi32>")++
          line ("scf.yield "++temporary "wide"++" : vector<4xi32>")++line "}"++
          line (temporary "halves"++" = vector.bitcast "++temporary "packet"++" : vector<4xi32> to "++vector_type)++
          normalized_join "" (map (fun pair=>line (fst pair++" = vector.extract "++temporary "halves"++"["++
            normalized_natural (snd pair)++"] : "++element_type++" from "++vector_type)) (combine lanes (seq 0 8))))
      | NormalizedVectorStore=>
        Some (guard++line ("scf.if "++temporary "guard"++" {")++
          line (temporary "wide"++" = vector.from_elements "++normalized_join ", " lanes++" : "++vector_type)++
          line (temporary "words"++" = vector.bitcast "++temporary "wide"++" : "++vector_type++" to vector<4xi32>")++
          line (temporary "native_address"++" = arith.index_cast "++temporary "address"++" : index to i64")++
          line (temporary "native_pointer"++" = llvm.inttoptr "++temporary "native_address"++" : i64 to !llvm.ptr<1>")++
          line ("llvm.store "++temporary "words"++", "++temporary "native_pointer"++alignment++" : vector<4xi32>, !llvm.ptr<1>")++
          line "scf.yield"++line "} else {"++
          normalized_join "" (map (fun pair=>line ("memref.store "++fst pair++", "++view++"["++snd pair++"] : "++view_type))
            (combine lanes indices))++line "scf.yield"++line "}") end
    | _,_=>None end
  else None.
Theorem print_normalized_fp16_packet_admitted : forall bits checked packet text,
  print_normalized_fp16_packet bits checked packet=Some text ->
  vector_transport_capabilities_valid (checked_vector_capabilities checked) /\
  bits=64%Z /\ Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=bits /\
  vector_required_alignment (checked_vector_capabilities checked)<2^63 /\ fp16_packet_shapeb packet=true /\
  In (fp16_packet_shape_for (fp16_packet_format (fp16_packet_view_type packet))) (vector_supported_shapes (checked_vector_capabilities checked)).
Proof.
  intros bits checked packet text H;unfold print_normalized_fp16_packet in H.
  destruct (fp16_packet_printableb bits checked packet) eqn:E;[|discriminate].
  split;[apply checked_vector_capabilities_valid|apply fp16_packet_printable_sound;exact E].
Qed.

(** A conditional returns one scalar value. Its branch effects are readonly. *)
Definition normalized_conditional_scalarb ty := match ty with
  | NormalizedIndex | NormalizedFloating _=>true
  | NormalizedInteger width Signless=>existsb (Nat.eqb width) [1;8;16;32;64]%nat
  | _=>false end.
Definition normalized_if_shapeb operation :=
  String.eqb (primitive_name operation) "scf.if" && Nat.eqb (primitive_region_count operation) 2 &&
  no_attributes (primitive_attributes operation) &&
  match primitive_operands operation,primitive_results operation with
  | [(_,NormalizedInteger 1 Signless)],[(_,ty)]=>normalized_conditional_scalarb ty
  | _,_=>false end.
Theorem normalized_if_shape_sound : forall operation,
  normalized_if_shapeb operation=true ->
  primitive_name operation="scf.if" /\ primitive_region_count operation=2%nat /\
  primitive_attributes operation=[] /\ exists condition result ty,
    primitive_operands operation=[(condition,NormalizedInteger 1 Signless)] /\
    primitive_results operation=[(result,ty)] /\ normalized_conditional_scalarb ty=true.
Proof.
  intros [name operands results attrs count site] H;unfold normalized_if_shapeb in H;cbn in H.
  rewrite !Bool.andb_true_iff in H;destruct H as [[[Hname Hcount] Hattrs] Hshape].
  apply String.eqb_eq in Hname;apply Nat.eqb_eq in Hcount;apply no_attributes_spec in Hattrs.
  subst name count attrs;repeat split;try reflexivity.
  destruct operands as [|[condition cty] rest];try discriminate.
  destruct cty as [width sign| |width space dims layout|format|format space dims layout|unsupported];try discriminate.
  destruct width as [|[|width]];try discriminate;destruct sign;try discriminate.
  destruct rest;try discriminate.
  destruct results as [|[result ty] rest];try discriminate.
  destruct rest;try discriminate.
  exists condition,result,ty;auto.
Qed.
Theorem normalized_if_decoded_ids : forall iw env operation yes no instruction final,
  normalized_if_shapeb operation=true ->
  decode_normalized_instruction iw env (NormalizedIfInstruction operation yes no)=Some (instruction,final) ->
  exists condition result types yes_body no_body,
    map fst (primitive_operands operation)=[condition] /\ map fst (primitive_results operation)=[result] /\
    (instruction=IfInstruction condition [result] types (decoded_body yes_body) (decoded_body no_body) \/
     guarded_software_decoded condition [result] types (decoded_body yes_body) (decoded_body no_body)=Some instruction) /\
    normalized_region_corresponds iw env YieldTerminator types yes yes_body /\
    normalized_region_corresponds iw env YieldTerminator types no no_body /\
    decoded_argument_ids yes_body=[] /\ decoded_argument_ids no_body=[].
Proof.
  intros iw env operation yes no instruction final Hshape Hdecode.
  destruct (normalized_if_shape_sound _ Hshape) as [_ [_ [_ [condition [result [ty [Hop [Hres Hty]]]]]]]].
  pose proof (decode_normalized_instruction_sound _ _ _ _ _ Hdecode) as Hcorr.
  inversion Hcorr;subst.
  - match goal with
    | Hmap:map fst (primitive_operands operation)=[?id] |- _=>
      rewrite Hop in Hmap;cbn in Hmap;inversion Hmap;subst
    end.
    exists condition0,result,outputs,yes_body,no_body.
    rewrite Hop,Hres;cbn;repeat split;try (left;reflexivity);assumption || reflexivity.
  - match goal with
    | Hmap:map fst (primitive_operands operation)=[?id] |- _=>
      rewrite Hop in Hmap;cbn in Hmap;inversion Hmap;subst
    end.
    exists condition0,result,outputs,yes_body,no_body.
    rewrite Hop,Hres in *;cbn in *;repeat split;try (right;assumption);assumption || reflexivity.
Qed.
(** A readonly conditional can return several independent scalar values. *)
Definition normalized_tuple_if_shapeb operation :=
 String.eqb(primitive_name operation)"scf.if" && Nat.eqb(primitive_region_count operation)2 &&
 no_attributes(primitive_attributes operation) &&
 (match primitive_operands operation with [(_,NormalizedInteger 1 Signless)]=>true|_=>false end) &&
 Nat.leb 2(List.length(primitive_results operation)) &&
 forallb(fun binding=>normalized_conditional_scalarb(snd binding))(primitive_results operation).
Definition normalized_value_if_shapeb operation := normalized_if_shapeb operation || normalized_tuple_if_shapeb operation.
Theorem normalized_tuple_if_shape_sound:forall operation,
 normalized_tuple_if_shapeb operation=true->
 primitive_name operation="scf.if" /\ primitive_region_count operation=2%nat /\ primitive_attributes operation=[] /\
 (exists condition,primitive_operands operation=[(condition,NormalizedInteger 1 Signless)]) /\
 (2<=List.length(primitive_results operation))%nat /\
 Forall(fun binding=>normalized_conditional_scalarb(snd binding)=true)(primitive_results operation).
Proof.
 intros[name operands results attrs count site]Check;unfold normalized_tuple_if_shapeb in Check;cbn in Check.
 repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[[Name Count]Attrs]Operands]Length]Results].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Count;apply no_attributes_spec in Attrs.
 subst;repeat split;try reflexivity.
 - destruct operands as[|[condition ty]rest];try discriminate.
   destruct ty as[width signed| |width space extents layout|format|format space extents layout|unsupported];try discriminate.
   destruct width as[|[|width]];try discriminate;destruct signed;try discriminate.
   destruct rest;try discriminate;exists condition;reflexivity.
 - apply Nat.leb_le;exact Length.
 - apply Forall_forall;intros binding Member;apply forallb_forall with(x:=binding)in Results;assumption.
Qed.
Theorem normalized_tuple_if_decoded_ids:forall iw env operation yes no instruction final,
 normalized_tuple_if_shapeb operation=true->
 decode_normalized_instruction iw env(NormalizedIfInstruction operation yes no)=Some(instruction,final)->
 exists condition types yes_body no_body,
 map fst(primitive_operands operation)=[condition] /\
 instruction=IfInstruction condition(map fst(primitive_results operation))types(decoded_body yes_body)(decoded_body no_body) /\
 normalized_region_corresponds iw env YieldTerminator types yes yes_body /\
 normalized_region_corresponds iw env YieldTerminator types no no_body /\
 decoded_argument_ids yes_body=[] /\ decoded_argument_ids no_body=[].
Proof.
 intros iw env operation yes no instruction final Shape Decoded.
 destruct(normalized_tuple_if_shape_sound _ Shape)as[_[_[_[[condition Operands][Length _]]]]].
 pose proof(decode_normalized_instruction_sound _ _ _ _ _ Decoded)as Corresponds.
 inversion Corresponds;subst.
 - match goal with Hmap:map fst(primitive_operands operation)=[?id]|- _=>
   rewrite Operands in Hmap;cbn in Hmap;inversion Hmap;subst end.
   exists condition0,outputs,yes_body,no_body;rewrite Operands;cbn;repeat split;assumption||reflexivity.
 - (* A guarded software conditional has one result; a tuple has at least two. *)
   exfalso;match goal with G:guarded_software_decoded _ _ _ _ _=Some _|- _=>
   destruct(guarded_software_decoded_shape _ _ _ _ _ _ G)as[single[_[_[_[Single _]]]]] end.
   pose proof(f_equal(@List.length nat)Single)as Count;rewrite length_map in Count;cbn in Count.
   rewrite Count in Length;inversion Length as[|? Smaller];inversion Smaller.
Qed.
Definition normalized_readonly_primitiveb operation :=
  Nat.eqb (primitive_region_count operation) 0 &&
  existsb (String.eqb (primitive_name operation))
    ["arith.constant";"arith.addi";"arith.subi";"arith.muli";"arith.divsi";"arith.divui";"arith.remsi";"arith.remui";
     "arith.andi";"arith.ori";"arith.xori";"arith.shli";"arith.shrsi";"arith.shrui";"arith.cmpi";"arith.extsi";"arith.extui";
     "arith.trunci";"arith.index_cast";"arith.index_castui";"arith.bitcast";"arith.sitofp";"arith.uitofp";"arith.fptosi";"arith.fptoui";"arith.extf";"arith.truncf";
     "memref.load";"arith.addf";"arith.subf";"arith.mulf";"arith.divf";"math.fma";"math.sqrt";"math.exp";"math.log";"math.log1p";"math.erf";
     "arith.cmpf";"arith.select";"gpu.thread_id";"gpu.block_id";"gpu.block_dim";"gpu.grid_dim"].
Definition normalized_no_block_argumentsb region := match region with
  | NormalizedRegion header _=>Nat.eqb (List.length (normalized_block_arguments header)) 0 end.
Definition normalized_void_if_shapeb operation :=
 String.eqb (primitive_name operation) "scf.if" && Nat.eqb (primitive_region_count operation) 2 &&
 no_attributes (primitive_attributes operation) &&
 (match primitive_operands operation,primitive_results operation with
  |[(_,NormalizedInteger 1 Signless)],[]=>true|_,_=>false end).
Definition normalized_readonly_packetb packet := match fp16_packet_mode packet with
 |NormalizedVectorLoad=>fp16_packet_shapeb packet|NormalizedVectorStore=>false end.
Theorem normalized_readonly_packet_loads_only : forall packet,
 normalized_readonly_packetb packet=true -> fp16_packet_mode packet=NormalizedVectorLoad.
Proof.
 intros packet Checked;unfold normalized_readonly_packetb in Checked.
 destruct(fp16_packet_mode packet);[reflexivity|discriminate].
Qed.
Fixpoint normalized_readonly_regionb (region:normalized_region) {struct region} : bool := match region with
  | NormalizedRegion header body=>Nat.eqb (normalized_block_count header) 1 &&
      no_attributes (normalized_region_attributes header) && normalized_readonly_bodyb body end
with normalized_readonly_bodyb (body:normalized_body) {struct body} : bool := match body with
  | NormalizedEnd operation=>String.eqb (primitive_name operation) "scf.yield" &&
      Nat.eqb (primitive_region_count operation) 0 && no_attributes (primitive_attributes operation) &&
      Nat.eqb (List.length (primitive_results operation)) 0
  | NormalizedDo instruction tail=>normalized_readonly_instructionb instruction && normalized_readonly_bodyb tail
  | NormalizedMacroDo macro tail=>forallb normalized_readonly_primitiveb(normalized_macro_expansion macro)&&normalized_readonly_bodyb tail
  | NormalizedPacketDo packet tail=>normalized_readonly_packetb packet&&normalized_readonly_bodyb tail
  | _=>false end
with normalized_readonly_instructionb (instruction:normalized_instruction) {struct instruction} : bool := match instruction with
  | NormalizedPrimitiveInstruction operation=>normalized_readonly_primitiveb operation
  | NormalizedForInstruction _ body=>normalized_readonly_regionb body
  | NormalizedIfInstruction operation yes no=>(normalized_value_if_shapeb operation || normalized_void_if_shapeb operation) &&
      normalized_no_block_argumentsb yes && normalized_no_block_argumentsb no &&
      normalized_readonly_regionb yes && normalized_readonly_regionb no
  | _=>false end.
Definition normalized_readonly_if_branchesb yes no := normalized_no_block_argumentsb yes &&
  normalized_no_block_argumentsb no && normalized_readonly_regionb yes && normalized_readonly_regionb no.
Definition normalized_print_if operation yes no : option string :=
  if normalized_if_shapeb operation then
    match normalized_print_types (primitive_results operation) with
    | Some outputs=>Some ("      " ++ normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_results operation)) ++
        " = ""scf.if""(" ++ normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
        ") ({" ++ normalized_newline ++ yes ++ "      }, {" ++ normalized_newline ++ no ++
        "      }) : (i1) -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline)
    | None=>None end else None.
Theorem normalized_if_print_shape : forall operation yes no text,
  normalized_print_if operation yes no=Some text -> normalized_if_shapeb operation=true.
Proof.
  intros operation yes no text H;unfold normalized_print_if in H.
  destruct (normalized_if_shapeb operation) eqn:E;[reflexivity|discriminate].
Qed.
Definition normalized_print_tuple_if operation yes no:option string:=
 if normalized_tuple_if_shapeb operation then
 match normalized_print_types(primitive_results operation)with
 |Some outputs=>Some("      "++normalized_join ", "(map(fun binding=>normalized_ssa(fst binding))(primitive_results operation))++
 " = ""scf.if""("++normalized_join ", "(map(fun binding=>normalized_ssa(fst binding))(primitive_operands operation))++
 ") ({"++normalized_newline++yes++"      }, {"++normalized_newline++no++
 "      }) : (i1) -> ("++normalized_join ", "outputs++")"++normalized_newline)
 |None=>None end else None.
Theorem normalized_tuple_if_print_shape:forall operation yes no text,
 normalized_print_tuple_if operation yes no=Some text->normalized_tuple_if_shapeb operation=true.
Proof. intros;unfold normalized_print_tuple_if in H;destruct(normalized_tuple_if_shapeb operation);[reflexivity|discriminate]. Qed.
Definition normalized_print_value_if operation yes no:=
 if normalized_if_shapeb operation then normalized_print_if operation yes no else normalized_print_tuple_if operation yes no.
Theorem normalized_readonly_store_refused : forall operation,
  primitive_name operation="memref.store" -> normalized_readonly_primitiveb operation=false.
Proof. intros operation H;unfold normalized_readonly_primitiveb;rewrite H;destruct (Nat.eqb _ _);reflexivity. Qed.
Theorem normalized_readonly_barrier_refused : forall operation,
  primitive_name operation="gpu.barrier" -> normalized_readonly_primitiveb operation=false.
Proof. intros operation H;unfold normalized_readonly_primitiveb;rewrite H;destruct (Nat.eqb _ _);reflexivity. Qed.

Definition normalized_print_void_if operation yes no : option string :=
 if normalized_void_if_shapeb operation then Some
 ("      ""scf.if""(" ++ normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
 ") ({" ++ normalized_newline ++ yes ++ "      }, {" ++ normalized_newline ++ no ++
 "      }) : (i1) -> ()" ++ normalized_newline) else None.
Theorem normalized_void_if_print_shape : forall operation yes no text,
 normalized_print_void_if operation yes no=Some text ->normalized_void_if_shapeb operation=true.
Proof. intros;unfold normalized_print_void_if in H;destruct (normalized_void_if_shapeb operation);[reflexivity|discriminate]. Qed.

Definition normalized_macro_name base role:="%khalf"++normalized_natural base++"_"++role.
Theorem normalized_macro_namespace_separate:forall base role id,
 normalized_macro_name base role<>normalized_ssa id.
Proof. intros;unfold normalized_macro_name,normalized_ssa;discriminate. Qed.
Definition normalized_print_half_pair enabled pair:option string:=
 if enabled && half_pair_shapeb pair then
 let packet:=normalized_macro_name(half_pair_fresh_base pair)"packet" in
 let instruction:=match half_pair_kind pair with
   | NormalizedHalfPairAdd=>"add.rn.f16x2 d, a, b;"
   | NormalizedHalfPairMultiply=>"mul.rn.f16x2 d, a, b;"
   | NormalizedBFloatPairAdd=>"mov.b32 c, 0x3f803f80; fma.rn.bf16x2 d, a, c, b;"
   | NormalizedBFloatPairMultiply=>"mov.b32 c, 0x80008000; fma.rn.bf16x2 d, a, b, c;"
   end in
 let extra_register:=match half_pair_format (half_pair_kind pair) with BFloat16=>", c" | _=>"" end in
 let element_type:=normalized_format (half_pair_format (half_pair_kind pair)) in
 let result_type:="!llvm.struct<("++element_type++", "++element_type++")>" in
 let operands:=[half_pair_first_low pair;half_pair_first_high pair;half_pair_second_low pair;half_pair_second_high pair]in
 Some("      "++packet++" = llvm.inline_asm ""{ .reg .b32 a, b, d"++extra_register++
 "; mov.b32 a, {$2, $3}; mov.b32 b, {$4, $5}; "++instruction++" mov.b32 {$0, $1}, d; }"", ""=h,=h,h,h,h,h"" "++
 normalized_join ", "(map normalized_ssa operands)++" : ("++normalized_join ", " (repeat element_type 4)++
 ") -> "++result_type++normalized_newline++
 "      "++normalized_ssa(half_pair_result_low pair)++" = llvm.extractvalue "++packet++"[0] : "++result_type++normalized_newline++
 "      "++normalized_ssa(half_pair_result_high pair)++" = llvm.extractvalue "++packet++"[1] : "++result_type++normalized_newline)
 else None.
Theorem normalized_half_pair_print_admitted:forall enabled pair text,
 normalized_print_half_pair enabled pair=Some text->enabled=true/\half_pair_shapeb pair=true.
Proof. intros;unfold normalized_print_half_pair in H;destruct(enabled&&half_pair_shapeb pair)eqn:Guard;[apply Bool.andb_true_iff;exact Guard|discriminate]. Qed.
Definition normalized_print_macro enabled macro:=match macro with
 |NormalizedHalfPairMacro operation=>normalized_print_half_pair enabled operation
 |NormalizedInt4PairMacro _=>None|NormalizedInt4RawPairMacro _=>None|NormalizedFp16LoadRunMacro _=>None|NormalizedTernaryDotMacro _=>None|NormalizedConstantLookupMacro _=>None|NormalizedPackedDot4Macro _=>None|NormalizedOrderedJoinMacro _ _=>None|NormalizedReadonlyCacheMacro _=>None|NormalizedBFloatFmaMacro _=>None end.
Theorem normalized_macro_print_admitted:forall enabled macro text,
 normalized_print_macro enabled macro=Some text->enabled=true/\normalized_macro_shapeb macro=true.
Proof. intros enabled macro text Printed;destruct macro;try discriminate;apply(normalized_half_pair_print_admitted _ _ _ Printed). Qed.
(** Context-sensitive decode emission is available only through the module
    renderer after its source-position and launch checks succeed. *)
Definition normalized_print_int4_pair enabled packet:option string:=
 if enabled&&int4_pair_shapeb packet then
 let name:=normalized_macro_name(int4_pair_fresh_base packet)"int4"in
 Some("      "++name++" = llvm.inline_asm ""{ .reg .b32 a, b, d; shr.u32 a, $2, $4; and.b32 a, a, 0x000f000f; or.b32 a, a, 0x64006400; shr.u32 b, $3, $4; and.b32 b, b, 0x000f000f; or.b32 b, b, 0xe400e400; add.rn.f16x2 d, a, b; mov.b32 {$0, $1}, d; }"", ""=h,=h,r,r,r"" "++
 normalized_join ", "(map normalized_ssa(int4_pair_native_inputs packet))++
 " : (i32, i32, i32) -> !llvm.struct<(f16, f16)>"++normalized_newline++
 "      "++normalized_ssa(int4_pair_low_result packet)++" = llvm.extractvalue "++name++"[0] : !llvm.struct<(f16, f16)>"++normalized_newline++
 "      "++normalized_ssa(int4_pair_high_result packet)++" = llvm.extractvalue "++name++"[1] : !llvm.struct<(f16, f16)>"++normalized_newline)
 else None.
Theorem normalized_int4_print_requires_capability:forall enabled packet text,
 normalized_print_int4_pair enabled packet=Some text->enabled=true/\int4_pair_shapeb packet=true.
Proof.
 intros enabled packet text Printed;unfold normalized_print_int4_pair in Printed.
 destruct(enabled&&int4_pair_shapeb packet)eqn:Guard;[apply Bool.andb_true_iff;exact Guard|discriminate].
Qed.
Definition normalized_print_raw_int4_pair enabled packet : option string :=
 if enabled && raw_int4_shapeb packet then
 let name:=normalized_macro_name (raw_int4_fresh_base packet) "raw_int4" in
 Some ("      "++name++" = llvm.inline_asm ""{ .reg .b32 a, b, d; .reg .b16 lo, hi; shr.u32 a, $2, $3; lop3.b32 a, a, 0x000f000f, 0x64006400, 0xea; mov.b32 b, 0xe400e400; add.rn.f16x2 d, a, b; mov.b32 {lo, hi}, d; cvt.f32.f16 $0, lo; cvt.f32.f16 $1, hi; }"", ""=f,=f,r,r"" "++
 normalized_join ", " (map normalized_ssa (raw_int4_native_inputs packet))++
 " : (i32, i32) -> !llvm.struct<(f32, f32)>"++normalized_newline++
 "      "++normalized_ssa (raw_int4_low_result packet)++" = llvm.extractvalue "++name++"[0] : !llvm.struct<(f32, f32)>"++normalized_newline++
 "      "++normalized_ssa (raw_int4_high_result packet)++" = llvm.extractvalue "++name++"[1] : !llvm.struct<(f32, f32)>"++normalized_newline)
 else None.
Theorem normalized_raw_int4_print_requires_capability : forall enabled packet text,
 normalized_print_raw_int4_pair enabled packet=Some text -> enabled=true /\ raw_int4_shapeb packet=true.
Proof.
 intros enabled packet text Printed;unfold normalized_print_raw_int4_pair in Printed.
 destruct (enabled && raw_int4_shapeb packet) eqn:Guard;[apply Bool.andb_true_iff;exact Guard|discriminate].
Qed.
(** An FP16 load run issues one guarded sixteen-byte load where the run
    begins. Lane results take their values there, and the rest of the run
    prints unchanged without the eight scalar lane loads. *)
Definition fp16_load_run_name base role := "%kload"++normalized_natural base++"_"++role.
Theorem fp16_load_run_namespace_separate : forall base role id,fp16_load_run_name base role<>normalized_ssa id.
Proof. intros;unfold fp16_load_run_name,normalized_ssa;discriminate. Qed.
Definition fp16_load_run_printableb bits checked run :=
  Z.eqb bits 64 &&
  (Z.log2 (vector_required_alignment (checked_vector_capabilities checked))<=?bits)%Z &&
  (vector_required_alignment (checked_vector_capabilities checked)<?2^63)%Z &&
  load_run_shapeb run && vector_transport_supportedb (checked_vector_capabilities checked) (fp16_packet_shape_for (load_run_format run)).
Definition load_run_remaining run :=
  filter (fun operation=>match load_run_lane (load_run_view run) operation with Some _=>false | None=>true end) (load_run_body run).
Definition print_fp16_load_run bits checked run : option string :=
  if fp16_load_run_printableb bits checked run then
    match load_run_view_type run with None=>None | Some ty=>
    match normalized_print_type ty,normalized_options (map normalized_print_operation (load_run_remaining run)) with
    | Some view_type,Some remaining=>
      let temporary:=fp16_load_run_name (load_run_fresh_base run) in
      let line:=normalized_vector_line in
      let view:=normalized_ssa (load_run_view run) in
      let index:=normalized_ssa (load_run_index run) in
      let element_type:=normalized_format (load_run_format run) in
      let vector_type:="vector<8x"++element_type++">" in
      let alignment:=" {alignment = "++normalized_decimal (vector_required_alignment (checked_vector_capabilities checked))++" : i64}" in
      let offsets:=seq 0 8 in
      let native_lane:=fun offset=>temporary ("lane"++normalized_natural offset) in
      let fallback:=fun offset=>
        line (temporary ("offset"++normalized_natural offset)++" = arith.constant "++normalized_natural offset++" : index")++
        line (temporary ("index"++normalized_natural offset)++" = arith.addi "++index++", "++
          temporary ("offset"++normalized_natural offset)++" : index")++
        line (native_lane offset++" = memref.load "++view++"["++temporary ("index"++normalized_natural offset)++"] : "++view_type) in
      Some (fp16_guard_text checked temporary index view view_type++
        line (temporary "packet"++" = scf.if "++temporary "guard"++" -> (vector<4xi32>) {")++
        line (temporary "native_address"++" = arith.index_cast "++temporary "address"++" : index to i64")++
        line (temporary "native_pointer"++" = llvm.inttoptr "++temporary "native_address"++" : i64 to !llvm.ptr<1>")++
        line (temporary "wide"++" = llvm.load "++temporary "native_pointer"++alignment++" : !llvm.ptr<1> -> vector<4xi32>")++
        line ("scf.yield "++temporary "wide"++" : vector<4xi32>")++line "} else {"++
        normalized_join "" (map fallback offsets)++
        line (temporary "wide_half"++" = vector.from_elements "++normalized_join ", " (map native_lane offsets)++" : "++vector_type)++
        line (temporary "wide"++" = vector.bitcast "++temporary "wide_half"++" : "++vector_type++" to vector<4xi32>")++
        line ("scf.yield "++temporary "wide"++" : vector<4xi32>")++line "}"++
        line (temporary "halves"++" = vector.bitcast "++temporary "packet"++" : vector<4xi32> to "++vector_type)++
        normalized_join "" (map (fun pair=>line (normalized_ssa (fst pair)++" = vector.extract "++temporary "halves"++"["++
          normalized_natural (snd pair)++"] : "++element_type++" from "++vector_type)) (combine (load_run_results run) offsets))++
        normalized_join "" remaining)
    | _,_=>None end end
  else None.
Theorem print_fp16_load_run_admitted : forall bits checked run text,
  print_fp16_load_run bits checked run=Some text ->
  bits=64%Z /\ load_run_shapeb run=true /\
  In (fp16_packet_shape_for (load_run_format run)) (vector_supported_shapes (checked_vector_capabilities checked)).
Proof.
  intros bits checked run text Printed;unfold print_fp16_load_run in Printed.
  destruct (fp16_load_run_printableb bits checked run) eqn:Printable;[|discriminate].
  unfold fp16_load_run_printableb in Printable;rewrite !Bool.andb_true_iff,Z.eqb_eq in Printable.
  destruct Printable as [[[[Bits _] _] Shape] Supported].
  destruct (vector_transport_supportedb_sound _ _ Supported) as [_ [Member _]].
  repeat split;assumption.
Qed.
Definition ternary_dot_printableb bits checked dot :=
 ternary_dot_transportb bits checked && ternary_dot_shapeb dot.
Definition print_ternary_dot bits checked dot : option string :=
 if ternary_dot_printableb bits checked dot then
 match decode_ternary_dot dot with
 | Some (inputs,lanes)=>match rev lanes,normalized_print_type (dot_view_type inputs),
   normalized_options (map normalized_print_operation
    (filter (fun operation=>negb (String.eqb (primitive_name operation) "memref.load")) (firstn 159 (ternary_dot_body dot)))) with
 | last::previous::_,Some view_type,Some scalar=>
   let tmp:=normalized_macro_name (ternary_dot_fresh_base dot) in
   let line:=normalized_vector_line in
   let view:=normalized_ssa (dot_view inputs) in
   let index:=normalized_ssa (dot_index inputs) in
   let fallback:=fun offset=>
     line (tmp ("offset"++normalized_natural offset)++" = arith.constant "++normalized_natural offset++" : index")++
     line (tmp ("index"++normalized_natural offset)++" = arith.addi "++index++", "++tmp ("offset"++normalized_natural offset)++" : index")++
     line (tmp ("byte"++normalized_natural offset)++" = memref.load "++view++"["++tmp ("index"++normalized_natural offset)++"] : "++view_type) in
   let native_dot:=fun i=>
     let step:=normalized_natural i in
     let before:=match i with O=>normalized_ssa (dot_accumulator inputs)|S earlier=>tmp ("dot"++normalized_natural earlier)end in
     line (tmp ("a"++step)++" = vector.extract "++tmp "packet"++"["++step++"] : i32 from vector<4xi32>")++
     line (tmp ("dot"++step)++" = llvm.inline_asm ""{ .reg .b32 t; shr.u32 t, $2, "++normalized_natural ((2*i)%nat)++
       "; lop3.b32 t, t, 0x03030303, 0x80808080, 0xea; sub.u32 t, t, 0x02020202; xor.b32 t, t, 0x80808080; dp4a.s32.s32 $0, $1, t, $3; }"", ""=r,r,r,r"" "++
       tmp ("a"++step)++", "++normalized_ssa (dot_word inputs)++", "++before++" : (i32, i32, i32) -> i32") in
   Some (
    line (tmp "zero"++" = arith.constant 0 : index")++line (tmp "sixteen"++" = arith.constant 16 : index")++
    line (tmp "fifteen"++" = arith.constant 15 : index")++
    line (tmp "pointer"++" = memref.extract_aligned_pointer_as_index "++view++" : "++view_type++" -> index")++
    line (tmp "address"++" = arith.addi "++tmp "pointer"++", "++index++" : index")++
    line (tmp "residue"++" = arith.andi "++tmp "address"++", "++tmp "fifteen"++" : index")++
    line (tmp "aligned"++" = arith.cmpi eq, "++tmp "residue"++", "++tmp "zero"++" : index")++
    line (tmp "extent"++" = memref.dim "++view++", "++tmp "zero"++" : "++view_type)++
    line (tmp "upper"++" = arith.subi "++tmp "extent"++", "++tmp "sixteen"++" : index")++
    line (tmp "nonnegative"++" = arith.cmpi sge, "++index++", "++tmp "zero"++" : index")++
    line (tmp "fits"++" = arith.cmpi sge, "++tmp "extent"++", "++tmp "sixteen"++" : index")++
    line (tmp "last_fits"++" = arith.cmpi sle, "++index++", "++tmp "upper"++" : index")++
    line (tmp "bounds0"++" = arith.andi "++tmp "nonnegative"++", "++tmp "fits"++" : i1")++
    line (tmp "bounds"++" = arith.andi "++tmp "bounds0"++", "++tmp "last_fits"++" : i1")++
    line (tmp "guard"++" = arith.andi "++tmp "bounds"++", "++tmp "aligned"++" : i1")++
    line (tmp "packet"++" = scf.if "++tmp "guard"++" -> (vector<4xi32>) {")++
    line (tmp "address64"++" = arith.index_cast "++tmp "address"++" : index to i64")++
    line (tmp "native_pointer"++" = llvm.inttoptr "++tmp "address64"++" : i64 to !llvm.ptr<1>")++
    line (tmp "wide"++" = llvm.load "++tmp "native_pointer"++" {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>")++
    line ("scf.yield "++tmp "wide"++" : vector<4xi32>")++line "} else {"++
    normalized_join "" (map fallback (seq 0 16))++
    line (tmp "bytes_fallback"++" = vector.from_elements "++normalized_join ", " (map (fun i=>tmp ("byte"++normalized_natural i)) (seq 0 16))++" : vector<16xi8>")++
    line (tmp "words_fallback"++" = vector.bitcast "++tmp "bytes_fallback"++" : vector<16xi8> to vector<4xi32>")++
    line ("scf.yield "++tmp "words_fallback"++" : vector<4xi32>")++line "}"++
    line (tmp "bytes"++" = vector.bitcast "++tmp "packet"++" : vector<4xi32> to vector<16xi8>")++
    normalized_join "" (map (fun entry=>line (normalized_ssa (dot_lane_byte (fst entry))++" = vector.extract "++tmp "bytes"++"["++normalized_natural (snd entry)++"] : i8 from vector<16xi8>")) (combine lanes (seq 0 16)))++
    normalized_join "" scalar++
    line (tmp "fallback_sum"++" = arith.addi "++normalized_ssa (dot_lane_sum previous)++", "++normalized_ssa (dot_lane_product last)++" : i32")++
    line (tmp "mask3"++" = arith.constant 3 : i32")++line (tmp "bias2"++" = arith.constant 2 : i32")++
    line (tmp "mask_ok"++" = arith.cmpi eq, "++normalized_ssa (dot_mask inputs)++", "++tmp "mask3"++" : i32")++
    line (tmp "bias_ok"++" = arith.cmpi eq, "++normalized_ssa (dot_bias inputs)++", "++tmp "bias2"++" : i32")++
    line (tmp "decode_ok"++" = arith.andi "++tmp "mask_ok"++", "++tmp "bias_ok"++" : i1")++
    line (normalized_ssa (dot_lane_sum last)++" = scf.if "++tmp "decode_ok"++" -> (i32) {")++
    normalized_join "" (map native_dot (seq 0 4))++line ("scf.yield "++tmp "dot3"++" : i32")++
    line "} else {"++line ("scf.yield "++tmp "fallback_sum"++" : i32")++line "}")
 | _,_,_=>None end
 | None=>None end else None.
Theorem print_ternary_dot_requires_checked_shape : forall bits checked dot text,
 print_ternary_dot bits checked dot=Some text -> bits=64%Z /\ ternary_dot_shapeb dot=true.
Proof.
 intros bits checked dot text Printed;unfold print_ternary_dot in Printed.
 destruct (ternary_dot_printableb bits checked dot) eqn:Guard;[|discriminate].
 unfold ternary_dot_printableb,ternary_dot_transportb in Guard;rewrite !Bool.andb_true_iff,Z.eqb_eq in Guard;tauto.
Qed.
(** Exact raw-word lookup. The static metadata is guarded against all actual
    key/value operands; freeze keeps unselected poison from creating new UB. *)
Definition print_constant_lookup bits table run : option string :=
 if Z.eqb bits 64 && constant_lookup_shapeb run then
 match constant_lookup_pairs run,rev(constant_lookup_body run) with
 |Some pairs,last::earlier=>match rev pairs with
 |final::_=>match normalized_options(map normalized_print_operation(rev earlier))with
 |Some original=>
 let tmp:=normalized_macro_name(constant_lookup_fresh_base run)in
 let line:=normalized_vector_line in
 let keys:=constant_lookup_keys pairs in
 let values:=constant_lookup_values pairs in
 let is_float:=lookup_is_float final in
 let value_type:=if is_float then "f32" else "i32" in
 let actual:=fun (entry:nat*bool*Z*nat)=>
  let '(id,is_float,expected,position):=entry in
  let name:=normalized_natural position in
  (if is_float then line(tmp("raw"++name)++" = arith.bitcast "++normalized_ssa id++" : f32 to i32")else "")++
  line(tmp("frozen"++name)++" = llvm.freeze "++(if is_float then tmp("raw"++name)else normalized_ssa id)++" : i32")++
  line(tmp("expected"++name)++" = arith.constant "++normalized_decimal expected++" : i32")++
  line(tmp("equal"++name)++" = arith.cmpi eq, "++tmp("frozen"++name)++", "++tmp("expected"++name)++" : i32")++
  (match position with O=>line(tmp("guard"++name)++" = arith.andi "++tmp("equal"++name)++", "++tmp("equal"++name)++" : i1")
   |S previous=>line(tmp("guard"++name)++" = arith.andi "++tmp("guard"++normalized_natural previous)++", "++tmp("equal"++name)++" : i1")end)in
 let entries:=List.app (map(fun entry=>let '(id,position):=entry in(id,false,Z.of_nat position,position))(combine keys(seq 0 15)))
  (map(fun entry=>let '((id,expected),position):=entry in(id,is_float,expected,position))(combine(combine values(constant_lookup_words run))(seq 15 16)))in
 Some(normalized_join "" original++normalized_join ""(map actual entries)++
 line(normalized_ssa(lookup_result final)++" = scf.if "++tmp"guard30"++" -> ("++value_type++") {")++
 line(tmp"index"++" = llvm.freeze "++normalized_ssa(lookup_index final)++" : i32")++
 line(tmp"last"++" = arith.constant 15 : i32")++
 line(tmp"bounded"++" = arith.minui "++tmp"index"++", "++tmp"last"++" : i32")++
 line(tmp"wide"++" = arith.index_castui "++tmp"bounded"++" : i32 to index")++
 line(tmp"word"++" = memref.load %klut"++normalized_natural table++"["++tmp"wide"++"] : memref<16xi32, 3>")++
(if is_float then line(tmp"value"++" = arith.bitcast "++tmp"word"++" : i32 to f32")else "")++
 line("scf.yield "++(if is_float then tmp"value"else tmp"word")++" : "++value_type)++line"} else {"++
 line(tmp"fallback"++" = arith.select "++normalized_ssa(fst(hd(0%nat,NormalizedIndex)(primitive_operands last)))++", "++
 normalized_ssa(lookup_value final)++", "++normalized_ssa(lookup_previous final)++" : "++value_type)++
 line("scf.yield "++tmp"fallback"++" : "++value_type)++line"}")
 |None=>None end|[]=>None end|_,_=>None end else None.

Theorem print_constant_lookup_requires_checked_shape:forall bits table run text,
 print_constant_lookup bits table run=Some text->bits=64%Z /\ constant_lookup_shapeb run=true.
Proof.
 intros bits table run text Printed;unfold print_constant_lookup in Printed.
 destruct(Z.eqb bits 64 && constant_lookup_shapeb run)eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as[Bits Shape];apply Z.eqb_eq in Bits;auto.
Qed.
Definition print_packed_dot4 bits dot : option string :=
 if Z.eqb bits 64 && packed_dot4_shapeb dot then
 match decode_packed_dot4 dot with
 | Some (inputs,lanes)=>match rev lanes,normalized_options (map normalized_print_operation (firstn 35 (packed_dot4_body dot))) with
   | last::_,Some prefix=>Some (normalized_join "" prefix++
       normalized_vector_line (normalized_ssa (pd4_sum last)++" = llvm.inline_asm ""dp4a.s32.s32 $0, $1, $2, $3;"", ""=r,r,r,r"" "++
       normalized_ssa (pd4_left inputs)++", "++normalized_ssa (pd4_right inputs)++", "++normalized_ssa (pd4_accumulator inputs)++
       " : (i32, i32, i32) -> i32"))
   | _,_=>None end
 | None=>None end else None.
Theorem print_packed_dot4_requires_checked_shape : forall bits dot text,
 print_packed_dot4 bits dot=Some text -> bits=64%Z /\ packed_dot4_shapeb dot=true.
Proof.
 intros bits dot text Printed;unfold print_packed_dot4 in Printed.
 destruct (Z.eqb bits 64 && packed_dot4_shapeb dot) eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as [Bits Shape];apply Z.eqb_eq in Bits;auto.
Qed.
Definition print_guarded_bfloat_fma macro : option string :=
  match describe_bfloat_fma macro,
    normalized_options (map normalized_print_operation (firstn 3 (bfloat_fma_expansion macro))) with
  | Some operands,Some prefix=>
    let tmp:=normalized_macro_name (bfloat_fma_base macro) in
    let line:=normalized_vector_line in
    let lhs:=normalized_ssa (bfloat_wide_left operands) in
    let rhs:=normalized_ssa (bfloat_wide_right operands) in
    let carry:=normalized_ssa (bfloat_carry operands) in
    let exponent:=fun role input=>
      line (tmp (role++"bits")++" = arith.bitcast "++normalized_ssa input++" : bf16 to i16")++
      line (tmp (role++"shift")++" = arith.shrui "++tmp (role++"bits")++", "++tmp "seven"++" : i16")++
      line (tmp (role++"exp")++" = arith.andi "++tmp (role++"shift")++", "++tmp "mask"++" : i16")++
      line (tmp (role++"adjusted")++" = arith.maxui "++tmp (role++"exp")++", "++tmp "one"++" : i16") in
    let product:=normalized_ssa (bfloat_product operands) in
    Some (normalized_join "" prefix++
      line (tmp "seven"++" = arith.constant 7 : i16")++
      line (tmp "mask"++" = arith.constant 255 : i16")++
      line (tmp "one"++" = arith.constant 1 : i16")++
      exponent "lhs" (bfloat_left operands)++exponent "rhs" (bfloat_right operands)++
      line (tmp "low"++" = arith.constant 119 : i16")++
      line (tmp "high"++" = arith.constant 380 : i16")++
      line (tmp "sum"++" = arith.addi "++tmp "lhsadjusted"++", "++tmp "rhsadjusted"++" : i16")++
      line (tmp "above"++" = arith.cmpi uge, "++tmp "sum"++", "++tmp "low"++" : i16")++
      line (tmp "below"++" = arith.cmpi ule, "++tmp "sum"++", "++tmp "high"++" : i16")++
      line (tmp "safe"++" = arith.andi "++tmp "above"++", "++tmp "below"++" : i1")++
      line (normalized_ssa (bfloat_result operands)++" = scf.if "++tmp "safe"++" -> (f32) {")++
      line (tmp "fused"++" = math.fma "++lhs++", "++rhs++", "++carry++" : f32")++
      line ("scf.yield "++tmp "fused"++" : f32")++
      line "} else {"++
      line (tmp "split"++" = arith.addf "++product++", "++carry++" : f32")++
      line ("scf.yield "++tmp "split"++" : f32")++line "}")
  | _,_=>None end.


Definition normalized_print_context_checked_macro bits capabilities enabled macro:=match macro with
 |NormalizedHalfPairMacro packet=>normalized_print_half_pair enabled packet
 |NormalizedInt4PairMacro packet=>normalized_print_int4_pair enabled packet
 |NormalizedInt4RawPairMacro packet=>normalized_print_raw_int4_pair enabled packet
 |NormalizedFp16LoadRunMacro run=>match capabilities with Some checked=>print_fp16_load_run bits checked run | None=>None end
 |NormalizedTernaryDotMacro dot=>match capabilities with Some checked=>print_ternary_dot bits checked dot | None=>None end
 |NormalizedConstantLookupMacro _=>None
 |NormalizedPackedDot4Macro dot=>print_packed_dot4 bits dot|NormalizedOrderedJoinMacro _ _=>None|NormalizedReadonlyCacheMacro _=>None
 |NormalizedBFloatFmaMacro operation=>print_guarded_bfloat_fma operation end.
Fixpoint normalized_print_nested_region_with_macro bits capabilities emit_macro (region:normalized_region) {struct region} : option string :=
  match region with NormalizedRegion header body=>
    if Nat.eqb (normalized_block_count header) 1 && Nat.eqb (List.length (normalized_region_attributes header)) 0 then
      match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
        normalized_print_body_with_macro bits capabilities emit_macro body with
      | Some arguments,Some text=>Some ("      ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++ text)
      | _,_=>None end else None end
with normalized_print_body_with_macro bits capabilities emit_macro (body:normalized_body) {struct body} : option string := match body with
  | NormalizedEnd operation=>normalized_print_operation operation
  | NormalizedDo instruction tail=>
      match normalized_print_instruction_with_macro bits capabilities emit_macro instruction,
        normalized_print_body_with_macro bits capabilities emit_macro tail with
      | Some head,Some rest=>Some (head ++ rest) | _,_=>None end
  | NormalizedVectorDo transport tail=>match capabilities with
    | None=>None
    | Some checked=>match normalized_print_vector_transport bits checked transport,
        normalized_print_body_with_macro bits capabilities emit_macro tail with
      | Some head,Some rest=>Some (head ++ rest) | _,_=>None end end
  | NormalizedPacketDo packet tail=>match capabilities with
    | None=>None
    | Some checked=>match print_normalized_fp16_packet bits checked packet,
        normalized_print_body_with_macro bits capabilities emit_macro tail with
      | Some head,Some rest=>Some (head ++ rest) | _,_=>None end end
  | NormalizedMacroDo macro tail=>match emit_macro macro,
      normalized_print_body_with_macro bits capabilities emit_macro tail with
     |Some head,Some rest=>Some(head++rest)|_,_=>None end end
with normalized_print_instruction_with_macro bits capabilities emit_macro (instruction:normalized_instruction) {struct instruction} : option string := match instruction with
  | NormalizedPrimitiveInstruction operation=>normalized_print_operation operation
  | NormalizedForInstruction operation body=>match normalized_print_nested_region_with_macro bits capabilities emit_macro body with
      | Some text=>normalized_print_for operation text | None=>None end
  | NormalizedIfInstruction operation yes no=>
      if normalized_void_if_shapeb operation && normalized_no_block_argumentsb yes && normalized_no_block_argumentsb no then
        match normalized_print_nested_region_with_macro bits capabilities emit_macro yes,
          normalized_print_nested_region_with_macro bits capabilities emit_macro no with
        | Some yes_text,Some no_text=>normalized_print_void_if operation yes_text no_text
        | _,_=>None end
      else if normalized_readonly_if_branchesb yes no then
        match normalized_print_nested_region_with_macro bits capabilities emit_macro yes,
          normalized_print_nested_region_with_macro bits capabilities emit_macro no with
        | Some yes_text,Some no_text=>normalized_print_value_if operation yes_text no_text
        | _,_=>None end
      else None
  | _=>None end.
Definition normalized_print_nested_region_with_transport bits capabilities:=
 normalized_print_nested_region_with_macro bits capabilities(fun _=>None).
Definition normalized_print_body_with_transport bits capabilities:=
 normalized_print_body_with_macro bits capabilities(fun _=>None).
Definition normalized_print_instruction_with_transport bits capabilities:=
 normalized_print_instruction_with_macro bits capabilities(fun _=>None).
Definition normalized_print_nested_region := normalized_print_nested_region_with_transport 64 None.
Definition normalized_print_body := normalized_print_body_with_transport 64 None.
Definition normalized_print_instruction := normalized_print_instruction_with_transport 64 None.
Definition normalized_native_argument_attributes (flags:list bool) :=
  if existsb (fun flag=>flag) flags then
    "arg_attrs = [" ++ normalized_join ", " (map (fun flag:bool=>if flag then "{llvm.noalias}" else "{}") flags) ++ "], "
  else "".
Definition normalized_native_argument_mask_valid (flags:list bool) (parameters:list (nat*normalized_type)) :=
  Nat.eqb (List.length flags) (List.length parameters) &&
  forallb (fun pair=>negb (fst pair) || match snd (snd pair) with
    | NormalizedMemref _ _ _ _ | NormalizedFloatingMemref _ _ _ _=>true | _=>false end)
    (combine flags parameters).
Definition normalized_native_function_text flags source arguments parameters body declarations :=
  "    ""gpu.func""() <{" ++ normalized_native_argument_attributes flags ++ "function_type = (" ++ normalized_join ", " parameters ++ ") -> ()}> ({" ++ normalized_newline ++
  "    ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++ body ++
  "    }) {sym_name = """ ++ function_symbol source ++ """, workgroup_attributions = " ++ normalized_natural (List.length (function_workgroup source)) ++ " : i64, " ++
  normalized_join ", " declarations ++ "} : () -> ()" ++ normalized_newline.
Definition normalized_print_function_with_renderer(render_body:normalized_body->option string) flags prefix source :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header body=>
      match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
        normalized_print_types (function_parameters source),render_body body,
        normalized_options (map normalized_print_declaration (function_attributes source)) with
      | Some arguments,Some parameters,Some body,Some declarations=>
        Some (normalized_native_function_text flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ body) declarations)
      | _,_,_,_=>None end end
  else None else None.
Definition normalized_print_function_with_native_prefix bits capabilities flags prefix source:=
 normalized_print_function_with_renderer(normalized_print_body_with_transport bits capabilities)flags prefix source.
Theorem normalized_native_prefix_body_retained : forall bits capabilities flags prefix source text,
  normalized_print_function_with_native_prefix bits capabilities flags prefix source=Some text ->
  normalized_native_argument_mask_valid flags (function_parameters source)=true /\
  exists arguments parameters body declarations,
    (match function_body source with NormalizedRegion _ instructions=>
      normalized_print_body_with_transport bits capabilities instructions end)=Some body /\
    text=normalized_native_function_text flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ body) declarations.
Proof.
  intros bits capabilities flags prefix source text Printed.
  unfold normalized_print_function_with_native_prefix,normalized_print_function_with_renderer in Printed.
  destruct (normalized_native_argument_mask_valid flags (function_parameters source)) eqn:Mask;[|discriminate].
  destruct (String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 && Nat.eqb (List.length (function_returns source)) 0);[|discriminate].
  destruct (function_body source) as [header instructions].
  destruct (normalized_options (map normalized_print_binding (normalized_block_arguments header))) as [arguments|];[|discriminate].
  destruct (normalized_print_types (function_parameters source)) as [parameters|];[|discriminate].
  destruct (normalized_print_body_with_transport bits capabilities instructions) as [body|] eqn:Body;[|discriminate].
  destruct (normalized_options (map normalized_print_declaration (function_attributes source))) as [declarations|];[|discriminate].
  inversion Printed;subst text;split;[reflexivity|].
  exists arguments,parameters,body,declarations;split;reflexivity.
Qed.
Theorem normalized_native_software_helper_precedes_body : forall bits capabilities flags prefix source text,
 normalized_region_has_software_exp (function_body source)=true ->
 normalized_print_function_with_native_prefix bits capabilities flags prefix source=Some text ->
 exists arguments parameters body declarations,
  (match function_body source with NormalizedRegion _ instructions=>
   normalized_print_body_with_transport bits capabilities instructions end)=Some body /\
  text=normalized_native_function_text flags source arguments parameters
   (normalized_software_true_prefix++prefix++body) declarations.
Proof.
 intros bits capabilities flags prefix source text HasSoftware Printed.
 destruct (normalized_native_prefix_body_retained _ _ _ _ _ _ Printed) as
  [_ [arguments [parameters [body [declarations [Body Text]]]]]].
 exists arguments,parameters,body,declarations;split;[assumption|].
 unfold normalized_function_software_prefix in Text;rewrite HasSoftware in Text;assumption.
Qed.
Definition normalized_print_function_with_native_arguments bits capabilities flags source :=
  normalized_print_function_with_native_prefix bits capabilities flags "" source.
Theorem normalized_native_function_body_retained : forall bits capabilities flags source text,
  normalized_print_function_with_native_arguments bits capabilities flags source=Some text ->
  normalized_native_argument_mask_valid flags (function_parameters source)=true /\
  exists arguments parameters body declarations,
    (match function_body source with NormalizedRegion _ instructions=>
      normalized_print_body_with_transport bits capabilities instructions end)=Some body /\
    text=normalized_native_function_text flags source arguments parameters
      (normalized_function_software_prefix source ++ body) declarations.
Proof.
  intros;eapply (normalized_native_prefix_body_retained bits capabilities flags "" source text);exact H.
Qed.
Definition normalized_print_function_with_transport bits capabilities source :=
  normalized_print_function_with_native_arguments bits capabilities
    (map (fun _=>false) (function_parameters source)) source.
Definition normalized_print_function := normalized_print_function_with_transport 64 None.
Fixpoint normalized_vector_region_bases (region:normalized_region) {struct region} : list nat :=
  match region with NormalizedRegion _ body=>normalized_vector_body_bases body end
with normalized_vector_body_bases (body:normalized_body) {struct body} : list nat := match body with
  | NormalizedEnd _=>[]
  | NormalizedDo instruction tail=>normalized_vector_instruction_bases instruction ++ normalized_vector_body_bases tail
  | NormalizedVectorDo transport tail=>normalized_vector_fresh_base transport::normalized_vector_body_bases tail
  | NormalizedPacketDo _ tail=>normalized_vector_body_bases tail
  | NormalizedMacroDo _ tail=>normalized_vector_body_bases tail end
with normalized_vector_instruction_bases (instruction:normalized_instruction) {struct instruction} : list nat := match instruction with
  | NormalizedIfInstruction _ yes no=>normalized_vector_region_bases yes ++ normalized_vector_region_bases no
  | NormalizedForInstruction _ body=>normalized_vector_region_bases body
  | _=>[] end.
Fixpoint normalized_packet_region_bases (region:normalized_region) {struct region} : list nat :=
  match region with NormalizedRegion _ body=>normalized_packet_body_bases body end
with normalized_packet_body_bases (body:normalized_body) {struct body} : list nat := match body with
  | NormalizedEnd _=>[]
  | NormalizedDo instruction tail=>normalized_packet_instruction_bases instruction ++ normalized_packet_body_bases tail
  | NormalizedVectorDo _ tail=>normalized_packet_body_bases tail
  | NormalizedPacketDo packet tail=>fp16_packet_fresh_base packet::normalized_packet_body_bases tail
  | NormalizedMacroDo _ tail=>normalized_packet_body_bases tail end
with normalized_packet_instruction_bases (instruction:normalized_instruction) {struct instruction} : list nat := match instruction with
  | NormalizedIfInstruction _ yes no=>normalized_packet_region_bases yes ++ normalized_packet_region_bases no
  | NormalizedForInstruction _ body=>normalized_packet_region_bases body
  | _=>[] end.
Definition normalized_packet_module_bases source := flat_map (fun item=>match item with
  | ReferenceModuleItem function=>normalized_packet_region_bases (function_body function)
  | GpuModuleItem gpu=>flat_map (fun function=>normalized_packet_region_bases (function_body function)) (gpu_module_functions gpu)
  | _=>[] end) (module_items source).
Definition normalized_packet_native_roles :=
  ["zero";"two";"eight";"mask";"ptr";"byte_offset";"address";"residue";"aligned";
   "extent";"upper";"nonnegative";"eight_fit";"last_fit";"bounds0";"bounds";"guard";
   "packet";"wide";"wide_half";"halves";"words";"native_address";"native_pointer";
   "lane0";"lane1";"lane2";"lane3";"lane4";"lane5";"lane6";"lane7"].
Definition normalized_packet_module_names source :=
  flat_map (fun base=>map (fp16_packet_name base) normalized_packet_native_roles)
    (normalized_packet_module_bases source).

Definition normalized_vector_module_bases source := flat_map (fun item=>match item with
  | ReferenceModuleItem function=>normalized_vector_region_bases (function_body function)
  | GpuModuleItem gpu=>flat_map (fun function=>normalized_vector_region_bases (function_body function)) (gpu_module_functions gpu)
  | _=>[] end) (module_items source).
Definition normalized_vector_native_roles :=
  ["zero";"four";"mask";"ptr";"byte_offset";"address";"residue";"aligned";
   "extent";"upper";"nonnegative";"four_fit";"last_fit";"bounds0";"bounds";"guard";
   "packet";"wide";"lane0";"lane1";"lane2";"lane3"].
Definition normalized_vector_module_names source :=
  flat_map (fun base=>map (normalized_vector_name base) normalized_vector_native_roles)
    (normalized_vector_module_bases source).
Fixpoint normalized_distinct_naturalsb values := match values with
  | []=>true | value::rest=>negb (existsb (Nat.eqb value) rest) && normalized_distinct_naturalsb rest end.
Theorem normalized_distinct_naturalsb_spec : forall values,
  normalized_distinct_naturalsb values=true <-> NoDup values.
Proof.
  induction values as [|value rest IH];cbn;[split;constructor|].
  rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
  assert (E:existsb (Nat.eqb value) rest=false <-> ~In value rest).
  { split.
    - intros H Hin;assert (Ht:existsb (Nat.eqb value) rest=true).
      { apply existsb_exists;exists value;split;[exact Hin|apply Nat.eqb_refl]. } congruence.
    - intros H;destruct (existsb _ rest) eqn:Eb;[|reflexivity].
      apply existsb_exists in Eb as [other [Hin Eq]];apply Nat.eqb_eq in Eq;subst;contradiction. }
  rewrite E;split;[intros [Hnot Hdup];constructor;assumption|intros H;inversion H;auto].
Qed.
(** Packet temporaries follow MLIR region scopes. Every child inherits all
    packet names of its enclosing block; sibling regions may reuse names. *)
Fixpoint normalized_packet_local_bases(body:normalized_body):list nat:=match body with
 |NormalizedEnd _=>[]
 |NormalizedPacketDo packet tail=>fp16_packet_fresh_base packet::normalized_packet_local_bases tail
 |NormalizedDo _ tail|NormalizedVectorDo _ tail|NormalizedMacroDo _ tail=>normalized_packet_local_bases tail end.
Fixpoint normalized_packet_region_scopes(inherited:list nat)(region:normalized_region){struct region}:list(list nat):=
 match region with NormalizedRegion _ body=>
 let live:=List.app inherited(normalized_packet_local_bases body)in
 live::normalized_packet_child_scopes live body end
with normalized_packet_child_scopes(inherited:list nat)(body:normalized_body){struct body}:list(list nat):=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction tail=>List.app(normalized_packet_instruction_scopes inherited instruction)(normalized_packet_child_scopes inherited tail)
 |NormalizedVectorDo _ tail|NormalizedPacketDo _ tail|NormalizedMacroDo _ tail=>normalized_packet_child_scopes inherited tail end
with normalized_packet_instruction_scopes(inherited:list nat)(instruction:normalized_instruction){struct instruction}:list(list nat):=match instruction with
 |NormalizedForInstruction _ region=>normalized_packet_region_scopes inherited region
 |NormalizedIfInstruction _ yes no=>List.app(normalized_packet_region_scopes inherited yes)(normalized_packet_region_scopes inherited no)
 |_=>[]end.
Definition normalized_packet_module_scopes source:=flat_map(fun item=>match item with
 |ReferenceModuleItem function=>normalized_packet_region_scopes[](function_body function)
 |GpuModuleItem gpu=>flat_map(fun function=>normalized_packet_region_scopes[](function_body function))(gpu_module_functions gpu)
 |_=>[]end)(module_items source).
Definition normalized_packet_scope_names bases:=
 flat_map(fun base=>map(fp16_packet_name base)normalized_packet_native_roles)bases.
Definition normalized_packet_scopes_check scopes:=forallb(fun bases=>
 normalized_distinct_naturalsb bases&&distinct_symbolsb(normalized_packet_scope_names bases))scopes.
Theorem normalized_packet_scopes_check_sound:forall scopes,
 normalized_packet_scopes_check scopes=true->
 Forall(fun bases=>NoDup bases/\NoDup(normalized_packet_scope_names bases))scopes.
Proof.
 intros scopes Checked;apply Forall_forall;intros bases Member.
 unfold normalized_packet_scopes_check in Checked;apply forallb_forall with(x:=bases)in Checked;[|exact Member].
 apply Bool.andb_true_iff in Checked as[Bases Names];split;
 [apply normalized_distinct_naturalsb_spec|apply distinct_symbolsb_spec];assumption.
Qed.
Fixpoint normalized_region_macros(region:normalized_region){struct region}:list normalized_macro:=match region with
 |NormalizedRegion _ body=>normalized_body_macros body end
with normalized_body_macros(body:normalized_body){struct body}:list normalized_macro:=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction tail=>normalized_instruction_macros instruction++normalized_body_macros tail
 |NormalizedVectorDo _ tail|NormalizedPacketDo _ tail=>normalized_body_macros tail
 |NormalizedMacroDo macro tail=>macro::normalized_body_macros tail end
with normalized_instruction_macros(instruction:normalized_instruction){struct instruction}:list normalized_macro:=match instruction with
 |NormalizedIfInstruction _ yes no=>normalized_region_macros yes++normalized_region_macros no
 |NormalizedForInstruction _ body=>normalized_region_macros body|_=>[]end.
Definition normalized_module_macros source:=flat_map(fun item=>match item with
 |ReferenceModuleItem function=>normalized_region_macros(function_body function)
 |GpuModuleItem gpu=>flat_map(fun function=>normalized_region_macros(function_body function))(gpu_module_functions gpu)
 |_=>[]end)(module_items source).
Definition normalized_macro_module_bases source:=map normalized_macro_fresh_base(normalized_module_macros source).
Definition print_normalized_module_checked_using_function(render_function:normalized_function->option string)source :=
  match decode_normalized_module Index64 source with
  | None=>None
  | Some _=>if normalized_distinct_naturalsb (normalized_vector_module_bases source) &&
    distinct_symbolsb (normalized_vector_module_names source) then
    if normalized_distinct_naturalsb (normalized_packet_module_bases source) &&
      distinct_symbolsb (normalized_packet_module_names source) then
    match module_symbol source,module_attributes source,module_items source with
    | None,[(key,UnitDeclaration)],[GpuModuleItem gpu]=>
      if String.eqb key "gpu.container_module" && normalized_symbol (gpu_module_symbol gpu) &&
        Nat.eqb (List.length (gpu_module_attributes gpu)) 0 then
        match gpu_module_functions gpu with
        | [function]=>match render_function function with
          | Some text=>Some ("""builtin.module""() ({" ++ normalized_newline ++
            "  ""gpu.module""() <{sym_name = """ ++ gpu_module_symbol gpu ++ """}> ({" ++ normalized_newline ++ text ++
            "  }) : () -> ()" ++ normalized_newline ++
            "}) {gpu.container_module} : () -> ()" ++ normalized_newline)
          | None=>None end | _=>None end
      else None
    | _,_,_=>None end else None else None end.
Definition print_normalized_module_checked_with_native_prefix bits capabilities flags prefix source:=
 print_normalized_module_checked_using_function(normalized_print_function_with_native_prefix bits capabilities flags prefix)source.
Definition print_normalized_module_scoped_packets_using_function(render_function:normalized_function->option string)source:=
 match decode_normalized_module Index64 source with
 |None=>None
 |Some _=>if normalized_distinct_naturalsb(normalized_vector_module_bases source)&&
 distinct_symbolsb(normalized_vector_module_names source)then
 if normalized_packet_scopes_check(normalized_packet_module_scopes source)then
 match module_symbol source,module_attributes source,module_items source with
 |None,[(key,UnitDeclaration)],[GpuModuleItem gpu]=>
 if String.eqb key "gpu.container_module"&&normalized_symbol(gpu_module_symbol gpu)&&
 Nat.eqb(List.length(gpu_module_attributes gpu))0 then
 match gpu_module_functions gpu with
 |[function]=>match render_function function with
 |Some text=>Some("""builtin.module""() ({"++normalized_newline++
 "  ""gpu.module""() <{sym_name = """++gpu_module_symbol gpu++"""}> ({"++normalized_newline++text++
 "  }) : () -> ()"++normalized_newline++"}) {gpu.container_module} : () -> ()"++normalized_newline)
 |None=>None end|_=>None end else None
 |_,_,_=>None end else None else None end.
Fixpoint lookup_native_region_tables(region:normalized_region){struct region}:list(list Z):=
 match region with NormalizedRegion _ body=>lookup_native_body_tables body end
with lookup_native_body_tables(body:normalized_body){struct body}:list(list Z):=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction rest=>List.app (lookup_native_instruction_tables instruction)(lookup_native_body_tables rest)
 |NormalizedMacroDo macro rest=>List.app (match macro with NormalizedConstantLookupMacro run=>[constant_lookup_words run]|_=>[]end)(lookup_native_body_tables rest)
 |NormalizedVectorDo _ rest|NormalizedPacketDo _ rest=>lookup_native_body_tables rest end
with lookup_native_instruction_tables(instruction:normalized_instruction){struct instruction}:list(list Z):=match instruction with
 |NormalizedForInstruction _ region=>lookup_native_region_tables region
 |NormalizedIfInstruction _ yes no=>List.app (lookup_native_region_tables yes)(lookup_native_region_tables no)|_=>[]end.
Fixpoint unique_lookup_tables(tables:list(list Z)):=match tables with
 |[]=>[]|table::rest=>let following:=unique_lookup_tables rest in
 if existsb(lookup_words_eqb table)following then following else table::following end.
Fixpoint lookup_table_number table tables : option nat :=match tables with
 |[]=>None|first::rest=>if lookup_words_eqb table first then Some 0%nat else option_map S(lookup_table_number table rest)end.
Definition normalized_lookup_context_checked_macro tables bits capabilities enabled macro:=match macro with
 |NormalizedConstantLookupMacro run=>match capabilities,lookup_table_number(constant_lookup_words run)tables with
 |Some _,Some table=>print_constant_lookup bits table run|_,_=>None end
 |_=>normalized_print_context_checked_macro bits capabilities enabled macro end.
Definition print_lookup_initialization tables :=
 let line:=normalized_vector_line in
 line"%klut_zero = arith.constant 0 : index"++line"%klut_limit = arith.constant 16 : index"++
 line"%klut_x = gpu.thread_id x"++line"%klut_y = gpu.thread_id y"++line"%klut_z = gpu.thread_id z"++
 line"%klut_bx = gpu.block_dim x"++line"%klut_by = gpu.block_dim y"++line"%klut_bz = gpu.block_dim z"++
 line"%klut_zy = arith.muli %klut_z, %klut_by : index"++
 line"%klut_yz = arith.addi %klut_y, %klut_zy : index"++
 line"%klut_yzx = arith.muli %klut_yz, %klut_bx : index"++
 line"%klut_lane = arith.addi %klut_x, %klut_yzx : index"++
 line"%klut_xy = arith.muli %klut_bx, %klut_by : index"++
 line"%klut_threads = arith.muli %klut_xy, %klut_bz : index"++
 normalized_join ""(map(fun entry=>let '(words,number):=entry in
 let name:=fun suffix=>"%klut"++normalized_natural number++"_"++suffix in
 line("scf.for "++name"i"++" = %klut_lane to %klut_limit step %klut_threads {")++
 normalized_join ""(map(fun cell=>let '(word,index):=cell in
 let j:=normalized_natural index in
 line(name("word"++j)++" = arith.constant "++normalized_decimal word++" : i32")++
 (if Nat.eqb index 15 then line(name("zero"++j)++" = arith.constant 0 : i32")++line(name("select"++j)++" = arith.ori "++name("word"++j)++", "++name("zero"++j)++" : i32")else
 line(name("key"++j)++" = arith.constant "++j++" : index")++
 line(name("test"++j)++" = arith.cmpi eq, "++name"i"++", "++name("key"++j)++" : index")++
 line(name("select"++j)++" = arith.select "++name("test"++j)++", "++name("word"++j)++", "++name("select"++normalized_natural(S index))++" : i32")))
 (rev(combine words(seq 0 16))))++
 line("memref.store "++name"select0"++", %klut"++normalized_natural number++"["++name"i"++"] : memref<16xi32, 3>")++line"}")
 (combine tables(seq 0(List.length tables))))++line"gpu.barrier".
Definition ordered_native_name join role:="%kord"++normalized_natural(ordered_join_producer_base join)++"_"++role.
(** A stride equal to the group count reuses the group constant, so the
    32-word interleaved joins print exactly as before. *)
Definition ordered_stride_role join:=if Nat.eqb(ordered_join_stride join)(ordered_join_groups join)then "groups"else "stride".
Definition ordered_join_peer join stage lane:=if Nat.eqb(ordered_join_words join)64 then ordered_wide_peer stage lane else subgroup_peer stage lane.
Fixpoint print_ordered_shared_prefix join levels offset node : string*string :=
 let tmp:=ordered_native_name join in
 let local:=fun role=>tmp("n"++normalized_natural node++"_"++role)in
 let line:=normalized_vector_line in
 match levels with
 |O=>
 (line(local"xor"++" = arith.constant "++normalized_natural offset++" : index")++
 line(local"lane"++" = arith.xori "++tmp"lane"++", "++local"xor"++" : index")++
 line(local"scaled"++" = arith.muli "++local"lane"++", "++tmp(ordered_stride_role join)++" : index")++
 line(local"index"++" = arith.addi "++local"scaled"++", "++normalized_ssa(ordered_join_row join)++" : index")++
 line(local"value"++" = memref.load "++normalized_ssa(ordered_join_view join)++"["++local"index"++"] : memref<"++
 normalized_natural(ordered_join_words join*ordered_join_stride join)++"xf32, 3>"),local"value")
 |S earlier=>
 let '(first_text,first):=print_ordered_shared_prefix join earlier offset((2*node+1)%nat)in
 let '(second_text,second):=print_ordered_shared_prefix join earlier(ordered_join_peer join earlier offset)((2*node+2)%nat)in
 (first_text++second_text++line(local"value"++" = arith.addf "++first++", "++second++" : f32"),local"value")end.
Fixpoint print_ordered_shuffle_stages join count stage current : string*string:=
 let tmp:=ordered_native_name join in
 let local:=fun role=>tmp("s"++normalized_natural stage++"_"++role)in
 let line:=normalized_vector_line in
 match count with
 |O=>("",current)
 |S rest=>let '(following,result):=print_ordered_shuffle_stages join rest(S stage)(local"value")in
 (line(local"delta"++" = arith.constant "++normalized_natural(nth stage subgroup_offsets 0%nat)++" : i32")++
 line(local"bits"++" = arith.bitcast "++current++" : f32 to i32")++
 line(local"other_bits"++" = nvvm.shfl.sync bfly "++tmp"membermask"++", "++local"bits"++", "++local"delta"++", "++tmp"clamp"++" : i32 -> i32")++
 line(local"other"++" = arith.bitcast "++local"other_bits"++" : i32 to f32")++
 line(local"value"++" = arith.addf "++current++", "++local"other"++" : f32")++following,result)end.
Definition print_ordered_join bits side join:option string:=
 if Z.eqb bits 64&&ordered_join_shapeb side join then
 let tmp:=ordered_native_name join in let line:=normalized_vector_line in
 match side with
 |OrderedJoinProducer=>match normalized_print_operation(ordered_join_anchor join)with
 |Some original=>
 let '(shared,partial):=print_ordered_shared_prefix join(ordered_join_shared_levels join)0 0 in
 let '(shuffles,result):=print_ordered_shuffle_stages join(ordered_join_shuffle_levels join)0(tmp"partial")in
 Some(original++
 line(tmp"thread"++" = gpu.thread_id x")++line(tmp"limit"++" = arith.constant 32 : index")++
 line(tmp"groups"++" = arith.constant "++normalized_natural(ordered_join_groups join)++" : index")++
 (if Nat.eqb(ordered_join_stride join)(ordered_join_groups join)then ""
  else line(tmp"stride"++" = arith.constant "++normalized_natural(ordered_join_stride join)++" : index"))++
 line(tmp"zero"++" = arith.constant 0.0 : f32")++
 line(tmp"membermask"++" = arith.constant -1 : i32")++line(tmp"clamp"++" = arith.constant 31 : i32")++
 line(tmp"warp"++" = arith.cmpi ult, "++tmp"thread"++", "++tmp"limit"++" : index")++
 line(tmp"value"++" = scf.if "++tmp"warp"++" -> (f32) {")++
 line(tmp"lane"++" = arith.divui "++tmp"thread"++", "++tmp"groups"++" : index")++
 line(tmp"active"++" = arith.andi "++normalized_ssa(ordered_join_first_guard join)++", "++normalized_ssa(ordered_join_second_guard join)++" : i1")++
 line(tmp"partial"++" = scf.if "++tmp"active"++" -> (f32) {")++shared++
 line("scf.yield "++partial++" : f32")++line"} else {"++line("scf.yield "++tmp"zero"++" : f32")++line"}"++
 shuffles++line("scf.yield "++result++" : f32")++line"} else {"++line("scf.yield "++tmp"zero"++" : f32")++line"}")
 |None=>None end
 |OrderedJoinConsumer=>match ordered_node_of_primitive(ordered_join_root join)with
 |Some node=>Some(
 line(tmp"fallback"++" = arith.addf "++normalized_ssa(ordered_node_left node)++", "++normalized_ssa(ordered_node_right node)++" : f32")++
 line(normalized_ssa(ordered_node_result node)++" = arith.select "++normalized_ssa(ordered_join_condition join)++", "++tmp"value"++", "++tmp"fallback"++" : f32"))
 |None=>None end end else None.
Definition readonly_cache_workspace cache :=
 "%kcache"++normalized_natural(readonly_cache_argument cache).
Fixpoint unique_readonly_caches caches := match caches with
 |[]=>[]|cache::rest=>let following:=unique_readonly_caches rest in
 if existsb(fun other=>Nat.eqb(readonly_cache_argument cache)(readonly_cache_argument other))following
 then following else cache::following end.
Definition readonly_cache_element_text cache:=if readonly_cache_floatingb cache then "f32"else "i32".
Definition print_readonly_cache bits cache : option string :=
 if Z.eqb bits 64 then match readonly_cache_load_ids cache with
 |Some(index,result)=>let tmp:=normalized_macro_name(readonly_cache_fresh_base cache)in
 let extent:=normalized_decimal(readonly_cache_extent cache)in
 let element:=readonly_cache_element_text cache in
 let global_type:="memref<"++extent++"x"++element++">"in
 let shared_type:="memref<"++extent++"x"++element++", 3>"in
 let line:=normalized_vector_line in
 Some(line(tmp"limit"++" = arith.constant "++extent++" : index")++
 line(tmp"inside"++" = arith.cmpi ult, "++normalized_ssa index++", "++tmp"limit"++" : index")++
 line(normalized_ssa result++" = scf.if "++tmp"inside"++" -> ("++element++") {")++
 line(tmp"cached"++" = memref.load "++readonly_cache_workspace cache++"["++normalized_ssa index++"] : "++shared_type)++
 line("scf.yield "++tmp"cached"++" : "++element)++line"} else {"++
 line(tmp"fallback"++" = memref.load "++normalized_ssa(readonly_cache_pointer cache)++"["++normalized_ssa index++"] : "++global_type)++
 line("scf.yield "++tmp"fallback"++" : "++element)++line"}")
 |None=>None end else None.
Theorem print_readonly_cache_requires_the_actual_load : forall bits cache text,
 print_readonly_cache bits cache=Some text -> bits=64%Z /\
 exists index result,readonly_cache_load_ids cache=Some(index,result).
Proof.
 intros bits cache text Printed;unfold print_readonly_cache in Printed.
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate].
 destruct(readonly_cache_load_ids cache)as[[index result]|]eqn:Load;[|discriminate].
 apply Z.eqb_eq in Bits;split;[exact Bits|exists index,result;reflexivity].
Qed.
Definition print_readonly_cache_initialization caches := match caches with
 |[]=>""
 |_=>let line:=normalized_vector_line in
 line"%kcache_x = gpu.thread_id x"++line"%kcache_y = gpu.thread_id y"++line"%kcache_z = gpu.thread_id z"++
 line"%kcache_bx = gpu.block_dim x"++line"%kcache_by = gpu.block_dim y"++line"%kcache_bz = gpu.block_dim z"++
 line"%kcache_zy = arith.muli %kcache_z, %kcache_by : index"++
 line"%kcache_yz = arith.addi %kcache_y, %kcache_zy : index"++
 line"%kcache_yzx = arith.muli %kcache_yz, %kcache_bx : index"++
 line"%kcache_lane = arith.addi %kcache_x, %kcache_yzx : index"++
 line"%kcache_xy = arith.muli %kcache_bx, %kcache_by : index"++
 line"%kcache_threads = arith.muli %kcache_xy, %kcache_bz : index"++
 normalized_join ""(map(fun cache=>let name:=fun suffix=>readonly_cache_workspace cache++"_"++suffix in
 let extent:=normalized_decimal(readonly_cache_extent cache)in
 let element:=readonly_cache_element_text cache in
 line(name"limit"++" = arith.constant "++extent++" : index")++
 line("scf.for "++name"i"++" = %kcache_lane to "++name"limit"++" step %kcache_threads {")++
 line(name"value"++" = memref.load "++normalized_ssa(readonly_cache_pointer cache)++"["++name"i"++"] : memref<"++extent++"x"++element++">")++
 line("memref.store "++name"value"++", "++readonly_cache_workspace cache++"["++name"i"++"] : memref<"++extent++"x"++element++", 3>")++
 line"}")caches)++line"gpu.barrier" end.
Definition normalized_print_ordered_macro tables bits capabilities enabled macro:=match macro with
 |NormalizedReadonlyCacheMacro cache=>match capabilities with Some _=>print_readonly_cache bits cache|None=>None end
 |NormalizedOrderedJoinMacro side join=>match capabilities with Some _=>print_ordered_join bits side join|None=>None end
 |_=>normalized_lookup_context_checked_macro tables bits capabilities enabled macro end.

Definition normalized_print_lookup_function bits capabilities enabled flags prefix source :=
 if ordered_function_checkedb source && cache_function_native_checkedb source then
 let tables:=unique_lookup_tables(lookup_native_region_tables(function_body source))in
 let caches:=unique_readonly_caches(cache_region_annotations(function_body source))in
 if cache_function_storage_fitsb(64*Z.of_nat(List.length tables))source then
 match tables,caches with
 |[],[]=>normalized_print_function_with_renderer
  (normalized_print_body_with_macro bits capabilities(normalized_print_ordered_macro [] bits capabilities enabled))flags prefix source
 |_,_=>if Z.eqb bits 64 && normalized_native_argument_mask_valid flags(function_parameters source) &&
 String.eqb(function_operation source)"gpu.func" && normalized_symbol(function_symbol source) &&
 Nat.eqb(List.length(function_private source))0 && Nat.eqb(List.length(function_returns source))0 then
 match function_body source with NormalizedRegion header body=>
 match normalized_options(map normalized_print_binding(normalized_block_arguments header)),
 normalized_print_types(function_parameters source),
 normalized_print_body_with_macro bits capabilities(normalized_print_ordered_macro tables bits capabilities enabled)body,
 normalized_options(map normalized_print_declaration(function_attributes source))with
 |Some arguments,Some parameters,Some body,Some declarations=>
 let workspaces:=List.app(map(fun i=>"%klut"++normalized_natural i++": memref<16xi32, 3>")(seq 0(List.length tables)))
 (map(fun cache=>readonly_cache_workspace cache++": memref<"++normalized_decimal(readonly_cache_extent cache)++"x"++readonly_cache_element_text cache++", 3>")caches)in
 Some("    ""gpu.func""() <{"++normalized_native_argument_attributes flags++"function_type = ("++normalized_join ", " parameters++") -> ()}> ({"++normalized_newline++
 "    ^bb0("++normalized_join ", "(List.app arguments workspaces)++"):"++normalized_newline++normalized_function_software_prefix source++(match tables with []=>""|_=>print_lookup_initialization tables end)++print_readonly_cache_initialization caches++prefix++body++
 "    }) {sym_name = """++function_symbol source++""", workgroup_attributions = "++normalized_natural(List.length(function_workgroup source)+List.length tables+List.length caches)++" : i64, "++
 normalized_join ", " declarations++"} : () -> ()"++normalized_newline)
 |_,_,_,_=>None end end else None end else None else None.

Definition normalized_print_function_with_int4_fma bits capabilities (enabled:bool) flags prefix function:=
 let plan:=if enabled then int4_fma_function_plan function else [] in
 match function_body function with NormalizedRegion header body=>
 normalized_print_lookup_function bits capabilities enabled flags prefix
  (operand_function_body function(NormalizedRegion header(native_int4_fma_body plan [] 0%nat body)))end.
Definition print_normalized_module_checked_with_macros bits capabilities enabled flags prefix source:=
 if normalized_distinct_naturalsb(normalized_macro_module_bases source)then
 if normalized_int4_module_checkedb Index64 source then
 print_normalized_module_scoped_packets_using_function
 (normalized_print_function_with_int4_fma bits capabilities enabled flags prefix)source else None else None.
Definition print_normalized_module_checked_with_native_arguments bits capabilities flags source :=
  print_normalized_module_checked_with_native_prefix bits capabilities flags "" source.
Definition normalized_module_false_argument_mask source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>map (fun _=>false) (function_parameters function) | _=>[] end
  | _=>[] end.
Definition print_normalized_module_checked_with_transport bits capabilities source :=
  print_normalized_module_checked_with_native_arguments bits capabilities
    (normalized_module_false_argument_mask source) source.
Definition print_normalized_module_checked := print_normalized_module_checked_with_transport 64 None.
Theorem normalized_transport_emission_admitted : forall bits capabilities source text,
  print_normalized_module_checked_with_transport bits capabilities source=Some text -> exists decoded,
  decode_normalized_module Index64 source=Some decoded /\
  normalized_module_corresponds Index64 source decoded /\
  NoDup (normalized_vector_module_bases source) /\ NoDup (normalized_vector_module_names source).
Proof.
  intros bits capabilities source text H;unfold print_normalized_module_checked_with_transport,print_normalized_module_checked_with_native_arguments,print_normalized_module_checked_with_native_prefix,print_normalized_module_checked_using_function in H.
  destruct (decode_normalized_module Index64 source) as [decoded|] eqn:E;[|discriminate].
  destruct (normalized_distinct_naturalsb (normalized_vector_module_bases source) &&
    distinct_symbolsb (normalized_vector_module_names source)) eqn:Eunique;[|discriminate].
  apply Bool.andb_true_iff in Eunique as [Ebases Enames].
  exists decoded;split;[reflexivity|];split.
  - apply decode_normalized_module_sound;exact E.
  - split;[apply normalized_distinct_naturalsb_spec;exact Ebases|apply distinct_symbolsb_spec;exact Enames].
Qed.
Theorem normalized_packet_emission_names_unique : forall bits capabilities source text,
  print_normalized_module_checked_with_transport bits capabilities source=Some text ->
  NoDup (normalized_packet_module_bases source) /\ NoDup (normalized_packet_module_names source).
Proof.
  intros bits capabilities source text H;unfold print_normalized_module_checked_with_transport,print_normalized_module_checked_with_native_arguments,print_normalized_module_checked_with_native_prefix,print_normalized_module_checked_using_function in H.
  destruct (decode_normalized_module Index64 source);[|discriminate].
  destruct (normalized_distinct_naturalsb (normalized_vector_module_bases source) &&
    distinct_symbolsb (normalized_vector_module_names source));[|discriminate].
  destruct (normalized_distinct_naturalsb (normalized_packet_module_bases source) &&
    distinct_symbolsb (normalized_packet_module_names source)) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [Ebases Enames];split.
  - apply normalized_distinct_naturalsb_spec;exact Ebases.
  - apply distinct_symbolsb_spec;exact Enames.
Qed.
Theorem normalized_emission_admitted : forall source text,
  print_normalized_module_checked source=Some text -> exists decoded,
  decode_normalized_module Index64 source=Some decoded /\
  normalized_module_corresponds Index64 source decoded.
Proof.
  intros source text H;destruct (normalized_transport_emission_admitted _ _ _ _ H) as [decoded [E [Hcorr Hunique]]].
  exists decoded;auto.
Qed.
Example normalized_decimal_large : normalized_decimal 1610612736="1610612736".
Proof. vm_compute;reflexivity. Qed.

Theorem normalized_macro_emission_admitted:forall bits capabilities enabled flags prefix source text,
 print_normalized_module_checked_with_macros bits capabilities enabled flags prefix source=Some text->
 exists decoded,decode_normalized_module Index64 source=Some decoded/\normalized_module_corresponds Index64 source decoded/\
 NoDup(normalized_macro_module_bases source).
Proof.
 intros bits capabilities enabled flags prefix source text Printed.
 unfold print_normalized_module_checked_with_macros in Printed.
 destruct(normalized_distinct_naturalsb(normalized_macro_module_bases source))eqn:Unique;[|discriminate].
 destruct(normalized_int4_module_checkedb Index64 source)eqn:Int4;[|discriminate].
 unfold print_normalized_module_scoped_packets_using_function in Printed.
 destruct(decode_normalized_module Index64 source)as[decoded|]eqn:Decoded;[|discriminate].
 exists decoded;split;[reflexivity|];split;[apply decode_normalized_module_sound;exact Decoded|apply normalized_distinct_naturalsb_spec;exact Unique].
Qed.

Theorem normalized_macro_packet_scopes_unique:forall bits capabilities enabled flags prefix source text,
 print_normalized_module_checked_with_macros bits capabilities enabled flags prefix source=Some text->
 Forall(fun bases=>NoDup bases/\NoDup(normalized_packet_scope_names bases))(normalized_packet_module_scopes source).
Proof.
 intros bits capabilities enabled flags prefix source text Printed.
 unfold print_normalized_module_checked_with_macros in Printed.
 destruct(normalized_distinct_naturalsb(normalized_macro_module_bases source));[|discriminate].
 destruct(normalized_int4_module_checkedb Index64 source);[|discriminate].
 unfold print_normalized_module_scoped_packets_using_function in Printed.
 destruct(decode_normalized_module Index64 source);[|discriminate].
 destruct(normalized_distinct_naturalsb(normalized_vector_module_bases source)&&
 distinct_symbolsb(normalized_vector_module_names source));[|discriminate].
 destruct(normalized_packet_scopes_check(normalized_packet_module_scopes source))eqn:Checked;[|discriminate].
 apply normalized_packet_scopes_check_sound;exact Checked.
Qed.

Theorem context_sensitive_int4_emission_checked:forall bits capabilities enabled flags prefix source text,
 print_normalized_module_checked_with_macros bits capabilities enabled flags prefix source=Some text->
 normalized_int4_module_checkedb Index64 source=true.
Proof.
 intros bits capabilities enabled flags prefix source text Printed;unfold print_normalized_module_checked_with_macros in Printed.
 destruct(normalized_distinct_naturalsb(normalized_macro_module_bases source));[|discriminate].
 destruct(normalized_int4_module_checkedb Index64 source)eqn:Checked;[reflexivity|discriminate].
Qed.

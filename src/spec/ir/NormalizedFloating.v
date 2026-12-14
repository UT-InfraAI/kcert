(** * Retained scalar floating-point declarations with strict numerical attributes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingConversions
  FloatingOps FloatingBitcast FloatingSoftware FloatingHardware RuntimeBinding StaticTypes NormalizedTypes.
Import ListNotations.
Open Scope string_scope.
Inductive normalized_floating_code :=
  | FloatingConstantCode | FloatingBinaryCode (operation:floating_compute_binary_operation)
  | FloatingUnaryCode (operation:floating_compute_unary_operation)
  | FloatingFMACode | FloatingCompareCode | FloatingExtendCode | FloatingTruncateCode
  | FloatingFromIntegerCode (signed:bool) | FloatingToIntegerCode (signed:bool) | FloatingSelectCode
  | FloatingBitcastCode | FloatingSoftwareUnaryCode | FloatingSoftwareLogCode | FloatingSoftwareLog1pCode
  | FloatingSoftwareErfCode | FloatingHopperUnaryCode (instruction:fp32_hopper_unary).
Inductive normalized_fastmath_flag := FastReassociate | FastNoNaNs | FastNoInfinities | FastNoSignedZeros
  | FastReciprocal | FastContract | FastApproximate.
Inductive normalized_floating_attribute :=
  | FloatingLiteral (raw:Z) (ty:normalized_type)
  | FloatingPredicate (predicate:floating_predicate)
  | FloatingRounding (rounding:floating_rounding)
  | FloatingFastMath (flags:list normalized_fastmath_flag)
  | FloatingSoftwareProfile (name:string).
Fixpoint floating_attribute_names_distinctb names := match names with
  | []=>true | name::rest=>negb (existsb (String.eqb name) rest) && floating_attribute_names_distinctb rest end.
Lemma floating_attribute_names_distinctb_spec : forall names,
  floating_attribute_names_distinctb names=true <-> NoDup names.
Proof.
  induction names as [|name rest IH];cbn;[split;constructor|].
  rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
  assert (E : existsb (String.eqb name) rest=false <-> ~In name rest).
  { split.
    - intros H Hin;assert (Ht : existsb (String.eqb name) rest=true).
      { apply existsb_exists;exists name;split;[exact Hin|apply String.eqb_refl]. } congruence.
    - intros H;destruct (existsb _ rest) eqn:Eb;[|reflexivity].
      apply existsb_exists in Eb as [other [Hin Eq]];apply String.eqb_eq in Eq;subst;contradiction. }
  rewrite E;split;[intros [Hnot Hdup];constructor;assumption|intros H;inversion H;auto].
Qed.
Definition floating_code_fastmath code := match code with
  | FloatingBinaryCode _ | FloatingUnaryCode _ | FloatingFMACode | FloatingCompareCode | FloatingExtendCode | FloatingTruncateCode
  | FloatingSoftwareUnaryCode | FloatingSoftwareLogCode | FloatingSoftwareLog1pCode | FloatingSoftwareErfCode
  | FloatingHopperUnaryCode _=>true
  | _=>false end.
Fixpoint strip_empty_floating_fastmath attrs := match attrs with
  | []=>Some []
  | (key,attribute)::rest=>match strip_empty_floating_fastmath rest with
    | None=>None | Some tail=>if String.eqb key "fastmath" then
        match attribute with FloatingFastMath []=>Some tail | _=>None end
      else Some ((key,attribute)::tail) end end.
Inductive floating_attributes_stripped : list (string*normalized_floating_attribute)->list (string*normalized_floating_attribute)->Prop :=
  | FloatingAttributesNil : floating_attributes_stripped [] []
  | FloatingAttributesKeep : forall key attribute rest tail,key<>"fastmath" ->
      floating_attributes_stripped rest tail -> floating_attributes_stripped ((key,attribute)::rest) ((key,attribute)::tail)
  | FloatingAttributesEmpty : forall rest tail,floating_attributes_stripped rest tail ->
      floating_attributes_stripped (("fastmath",FloatingFastMath [])::rest) tail.
Lemma strip_empty_floating_fastmath_sound : forall attrs core,
  strip_empty_floating_fastmath attrs=Some core -> floating_attributes_stripped attrs core.
Proof.
  induction attrs as [|[key attribute] rest IH];intros core H;cbn in H.
  - inversion H;constructor.
  - destruct (strip_empty_floating_fastmath rest) as [tail|] eqn:E;[|discriminate].
    destruct (String.eqb key "fastmath") eqn:Ek.
    + apply String.eqb_eq in Ek;subst key;destruct attribute;try discriminate.
      destruct flags;[|discriminate];inversion H;subst;constructor;apply IH;reflexivity.
    + inversion H;subst;constructor;[apply String.eqb_neq;exact Ek|apply IH;reflexivity].
Qed.
Definition decode_floating_attributes code attrs :=
  if floating_attribute_names_distinctb (map fst attrs) then
    if floating_code_fastmath code then strip_empty_floating_fastmath attrs else Some attrs
  else None.
Definition floating_attributes_correspond code attrs core : Prop :=
  NoDup (map fst attrs) /\
  ((floating_code_fastmath code=true /\ floating_attributes_stripped attrs core) \/
   (floating_code_fastmath code=false /\ attrs=core)).
Lemma decode_floating_attributes_sound : forall code attrs core,
  decode_floating_attributes code attrs=Some core -> floating_attributes_correspond code attrs core.
Proof.
  intros code attrs core H;unfold decode_floating_attributes in H.
  destruct (floating_attribute_names_distinctb _) eqn:Ed;[|discriminate].
  split;[apply floating_attribute_names_distinctb_spec;exact Ed|].
  destruct (floating_code_fastmath code) eqn:Ef.
  - left;split;[reflexivity|apply strip_empty_floating_fastmath_sound;exact H].
  - inversion H;subst;right;split;reflexivity.
Qed.
Definition decode_floating_rounding attrs := match attrs with
  | []=>Some NearestEven | [(key,FloatingRounding mode)]=>if String.eqb key "roundingmode" then Some mode else None
  | _=>None end.
Definition floating_rounding_corresponds attrs mode : Prop :=
  (attrs=[] /\ mode=NearestEven) \/ attrs=[("roundingmode",FloatingRounding mode)].
Lemma decode_floating_rounding_sound : forall attrs mode,
  decode_floating_rounding attrs=Some mode -> floating_rounding_corresponds attrs mode.
Proof.
  intros [|[key attribute] [|extra rest]] mode H;cbn in H;try discriminate.
  - inversion H;left;split;reflexivity.
  - destruct attribute;try discriminate;destruct (String.eqb key "roundingmode") eqn:E;[|discriminate].
    apply String.eqb_eq in E;inversion H;subst;right;reflexivity.
  - destruct attribute;discriminate.
Qed.
(** FP8 conversions (#1549). Widening from FP8 is exact. Narrowing to FP8
    must name the saturating profile, the only mode [cvt] provides. *)
Definition floating_fp8_satfinite_profile := "fp8-satfinite/v1".
Definition construct_fp8_extend (attrs:list (string*normalized_floating_attribute)) inputs result :=
  match attrs,inputs,result with
  | [],[FloatingType source],FloatingType destination=>
      if floating_format_fp8b source then Some (FloatConvert source destination NearestEven false) else None
  | _,_,_=>None end.
Definition construct_fp8_truncate (attrs:list (string*normalized_floating_attribute)) inputs result :=
  match attrs,inputs,result with
  | [(key,FloatingSoftwareProfile name)],[FloatingType source],FloatingType destination=>
      if floating_format_fp8b destination && String.eqb key "kcert.arithmetic" &&
         String.eqb name floating_fp8_satfinite_profile
      then Some (FloatConvert source destination NearestEven true) else None
  | _,_,_=>None end.
Definition construct_floating_core iw code attrs inputs result : option floating_operation :=
  match code with
  | FloatingConstantCode=>match result,attrs with FloatingType format,[(key,FloatingLiteral raw ty)]=>
      if String.eqb key "value" then match decode_normalized_type iw ty with Some (FloatingType actual)=>
        if floating_format_eqb actual format && floating_raw_validb format raw then Some (FloatConstant format raw) else None
        | _=>None end else None | _,_=>None end
  | FloatingBinaryCode operation=>match result,attrs with FloatingType format,[]=>if floating_compute_binary_supported format operation then Some (FloatBinary format NearestEven operation) else None
    | FloatingType Binary32,[(key,FloatingSoftwareProfile name)]=>match operation with
       | ComputeDivide=>if String.eqb key "kcert.arithmetic" &&
          String.eqb name (floating_software_binary_profile SoftwareFP32DivApproxV1)
         then Some (FloatSoftwareBinary SoftwareFP32DivApproxV1) else
         if String.eqb key "kcert.arithmetic" &&
          String.eqb name (floating_hardware_binary_profile HardwareFP32DivV1)
         then Some (FloatHardwareBinary HardwareFP32DivV1) else None
       | _=>None end
    | _,_=>None end
  | FloatingUnaryCode operation=>match result,attrs with FloatingType format,[]=>if floating_compute_unary_supported format operation then Some (FloatUnary format NearestEven operation) else None | _,_=>None end
  | FloatingFMACode=>match result,attrs with FloatingType format,[]=>Some (FloatFMA format NearestEven) | _,_=>None end
  | FloatingCompareCode=>match inputs,attrs with FloatingType format::_,[(key,FloatingPredicate predicate)]=>
      if String.eqb key "predicate" then Some (FloatCompare format predicate) else None | _,_=>None end
  | FloatingExtendCode=>match construct_fp8_extend attrs inputs result with
    | Some operation=>Some operation
    | None=>match attrs with
    | []=>match inputs,result with
      | [FloatingType BFloat16],FloatingType Binary32=>Some (FloatConvert BFloat16 Binary32 NearestEven false)
      | _,_=>Some FloatExtend end
    | _=>None end end
  | FloatingTruncateCode=>match construct_fp8_truncate attrs inputs result with
    | Some operation=>Some operation
    | None=>match decode_floating_rounding attrs with
    | Some mode=>match inputs,result with
      | [FloatingType Binary32],FloatingType BFloat16=>Some (FloatConvert Binary32 BFloat16 mode false)
      | _,_=>Some (FloatTruncate mode) end
    | None=>None end end
  | FloatingFromIntegerCode signed=>match inputs,result,attrs with ScalarType (Integer width)::_,FloatingType format,[]=>
      Some (FloatFromInteger signed width format NearestEven) | _,_,_=>None end
  | FloatingToIntegerCode signed=>match inputs,result,attrs with FloatingType format::_,ScalarType (Integer width),[]=>
      Some (FloatToInteger format signed width) | _,_,_=>None end
  | FloatingSelectCode=>match result,attrs with FloatingType format,[]=>Some (FloatSelect format) | _,_=>None end
  | FloatingBitcastCode=>match attrs with []=>match inputs,result with
    | [FloatingType format],ScalarType (Integer width)=>
        if integer_width_eqb width (floating_bitcast_width format) then Some (FloatBitcast false format) else None
    | [ScalarType (Integer width)],FloatingType format=>
        if integer_width_eqb width (floating_bitcast_width format) then Some (FloatBitcast true format) else None
    | _,_=>None end | _=>None end
  | FloatingSoftwareUnaryCode=>match inputs with [FloatingType Binary32]=>
    match result with FloatingType Binary32=>match attrs with [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32ExpV2)
       then Some (FloatSoftwareUnary SoftwareFP32ExpV2) else
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32ExpApproxV1)
       then Some (FloatSoftwareUnary SoftwareFP32ExpApproxV1) else
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_hardware_profile HardwareFP32ExpV1)
       then Some (FloatHardwareUnary HardwareFP32ExpV1) else None
    | _=>None end | _=>None end | _=>None end
  | FloatingSoftwareLogCode=>match inputs with [FloatingType Binary32]=>
    match result with FloatingType Binary32=>match attrs with [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32LogApproxV1)
       then Some (FloatSoftwareUnary SoftwareFP32LogApproxV1) else
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_hardware_profile HardwareFP32LogV1)
       then Some (FloatHardwareUnary HardwareFP32LogV1) else None
    | _=>None end | _=>None end | _=>None end
  | FloatingSoftwareLog1pCode=>match inputs with [FloatingType Binary32]=>
    match result with FloatingType Binary32=>match attrs with [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32Log1pApproxV1)
       then Some (FloatSoftwareUnary SoftwareFP32Log1pApproxV1) else None
    | _=>None end | _=>None end | _=>None end
  | FloatingSoftwareErfCode=>match inputs with [FloatingType Binary32]=>
    match result with FloatingType Binary32=>match attrs with [(key,FloatingSoftwareProfile name)]=>
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_software_profile SoftwareFP32ErfApproxV1)
       then Some (FloatSoftwareUnary SoftwareFP32ErfApproxV1) else
       if String.eqb key "kcert.arithmetic" && String.eqb name (floating_hardware_profile HardwareFP32ErfV1)
       then Some (FloatHardwareUnary HardwareFP32ErfV1) else None
    | _=>None end | _=>None end | _=>None end
  | FloatingHopperUnaryCode instruction=>match inputs,result,attrs with
    | [FloatingType Binary32],FloatingType Binary32,[(key,FloatingSoftwareProfile name)]=>
      if String.eqb key "kcert.arithmetic" && String.eqb name (fp32_hopper_unary_profile instruction)
      then Some (FloatHardwareUnary (HardwareFP32HopperUnary instruction)) else None
    | _,_,_=>None end end.
Inductive floating_core_corresponds (iw:index_width) : normalized_floating_code->list (string*normalized_floating_attribute)->floating_operation->Prop :=
  | FloatingLiteralCorresponds : forall format raw ty,normalized_type_corresponds iw ty (FloatingType format) -> floating_raw_valid format raw ->
      floating_core_corresponds iw FloatingConstantCode [("value",FloatingLiteral raw ty)] (FloatConstant format raw)
  | FloatingBinaryCorresponds : forall format operation,
      floating_core_corresponds iw (FloatingBinaryCode operation) [] (FloatBinary format NearestEven operation)
  | FloatingUnaryCorresponds : forall format operation,
      floating_core_corresponds iw (FloatingUnaryCode operation) [] (FloatUnary format NearestEven operation)
  | FloatingFMACorresponds : forall format,floating_core_corresponds iw FloatingFMACode [] (FloatFMA format NearestEven)
  | FloatingCompareCorresponds : forall format predicate,
      floating_core_corresponds iw FloatingCompareCode [("predicate",FloatingPredicate predicate)] (FloatCompare format predicate)
  | FloatingExtendCorresponds : floating_core_corresponds iw FloatingExtendCode [] FloatExtend
  | FloatingTruncateCorresponds : forall attrs mode,floating_rounding_corresponds attrs mode ->
      floating_core_corresponds iw FloatingTruncateCode attrs (FloatTruncate mode)
  | FloatingBFloatExtendCorresponds :
      floating_core_corresponds iw FloatingExtendCode [] (FloatConvert BFloat16 Binary32 NearestEven false)
  | FloatingBFloatTruncateCorresponds : forall attrs mode,
      floating_rounding_corresponds attrs mode ->
      floating_core_corresponds iw FloatingTruncateCode attrs (FloatConvert Binary32 BFloat16 mode false)
  | FloatingFp8ExtendCorresponds : forall source destination,
      floating_format_fp8b source=true ->
      floating_core_corresponds iw FloatingExtendCode [] (FloatConvert source destination NearestEven false)
  | FloatingFp8TruncateCorresponds : forall source destination,
      floating_format_fp8b destination=true ->
      floating_core_corresponds iw FloatingTruncateCode
        [("kcert.arithmetic",FloatingSoftwareProfile floating_fp8_satfinite_profile)]
        (FloatConvert source destination NearestEven true)
  | FloatingFromIntegerCorresponds : forall signed width format,
      floating_core_corresponds iw (FloatingFromIntegerCode signed) [] (FloatFromInteger signed width format NearestEven)
  | FloatingToIntegerCorresponds : forall signed width format,
      floating_core_corresponds iw (FloatingToIntegerCode signed) [] (FloatToInteger format signed width)
  | FloatingSelectCorresponds : forall format,floating_core_corresponds iw FloatingSelectCode [] (FloatSelect format)
  | FloatingBitcastCorresponds : forall direction format,
      floating_core_corresponds iw FloatingBitcastCode [] (FloatBitcast direction format)
  | FloatingSoftwareUnaryCorresponds :
      floating_core_corresponds iw FloatingSoftwareUnaryCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ExpV2))]
       (FloatSoftwareUnary SoftwareFP32ExpV2)
  | FloatingSoftwareApproxUnaryCorresponds :
      floating_core_corresponds iw FloatingSoftwareUnaryCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ExpApproxV1))]
       (FloatSoftwareUnary SoftwareFP32ExpApproxV1)
  | FloatingSoftwareLogCorresponds :
      floating_core_corresponds iw FloatingSoftwareLogCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32LogApproxV1))]
       (FloatSoftwareUnary SoftwareFP32LogApproxV1)
  | FloatingSoftwareLog1pCorresponds :
      floating_core_corresponds iw FloatingSoftwareLog1pCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32Log1pApproxV1))]
       (FloatSoftwareUnary SoftwareFP32Log1pApproxV1)
  | FloatingSoftwareErfCorresponds :
      floating_core_corresponds iw FloatingSoftwareErfCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_profile SoftwareFP32ErfApproxV1))]
       (FloatSoftwareUnary SoftwareFP32ErfApproxV1)
  | FloatingSoftwareBinaryCorresponds :
      floating_core_corresponds iw (FloatingBinaryCode ComputeDivide)
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_software_binary_profile SoftwareFP32DivApproxV1))]
       (FloatSoftwareBinary SoftwareFP32DivApproxV1)
  | FloatingHardwareUnaryCorresponds :
      floating_core_corresponds iw FloatingSoftwareUnaryCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_hardware_profile HardwareFP32ExpV1))]
       (FloatHardwareUnary HardwareFP32ExpV1)
  | FloatingHardwareLogCorresponds :
      floating_core_corresponds iw FloatingSoftwareLogCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_hardware_profile HardwareFP32LogV1))]
       (FloatHardwareUnary HardwareFP32LogV1)
  | FloatingHardwareErfCorresponds :
      floating_core_corresponds iw FloatingSoftwareErfCode
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_hardware_profile HardwareFP32ErfV1))]
       (FloatHardwareUnary HardwareFP32ErfV1)
  | FloatingHardwareBinaryCorresponds :
      floating_core_corresponds iw (FloatingBinaryCode ComputeDivide)
       [("kcert.arithmetic",FloatingSoftwareProfile (floating_hardware_binary_profile HardwareFP32DivV1))]
       (FloatHardwareBinary HardwareFP32DivV1)
  | FloatingHopperUnaryCorresponds : forall instruction,
      floating_core_corresponds iw (FloatingHopperUnaryCode instruction)
        [("kcert.arithmetic",FloatingSoftwareProfile (fp32_hopper_unary_profile instruction))]
        (FloatHardwareUnary (HardwareFP32HopperUnary instruction)).
Lemma construct_fp8_extend_sound : forall iw attrs inputs result operation,
  construct_fp8_extend attrs inputs result=Some operation ->
  floating_core_corresponds iw FloatingExtendCode attrs operation.
Proof.
  intros iw attrs inputs result operation H.
  destruct attrs;[|discriminate].
  destruct inputs as [|[t|t|source|t t'] [|extra rest]];try discriminate.
  destruct result as [t|t|destination|t t'];try discriminate.
  cbn in H;destruct (floating_format_fp8b source) eqn:E;[|discriminate].
  inversion H;subst;constructor;exact E.
Qed.
Lemma construct_fp8_truncate_sound : forall iw attrs inputs result operation,
  construct_fp8_truncate attrs inputs result=Some operation ->
  floating_core_corresponds iw FloatingTruncateCode attrs operation.
Proof.
  intros iw attrs inputs result operation H.
  destruct attrs as [|[key [| | | |name]] [|extra tail]];try discriminate.
  destruct inputs as [|[t|t|source|t t'] [|extra rest]];try discriminate.
  destruct result as [t|t|destination|t t'];try discriminate.
  cbn [construct_fp8_truncate] in H.
  destruct (floating_format_fp8b destination && String.eqb key "kcert.arithmetic" &&
    String.eqb name floating_fp8_satfinite_profile) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [E Name];apply Bool.andb_true_iff in E as [Fp8 Key].
  apply String.eqb_eq in Key,Name;subst.
  inversion H;subst;constructor;exact Fp8.
Qed.
Lemma construct_floating_core_sound : forall iw code attrs inputs result operation,
  construct_floating_core iw code attrs inputs result=Some operation -> floating_core_corresponds iw code attrs operation.
Proof.
  intros iw code attrs inputs result operation H;destruct code;
    cbn -[decode_floating_rounding decode_normalized_type construct_fp8_extend construct_fp8_truncate] in H.
  - destruct result;try discriminate;destruct attrs as [|[key attribute] [|extra rest]];try discriminate;destruct attribute;try discriminate.
    destruct (String.eqb key "value") eqn:Ek;[|discriminate];apply String.eqb_eq in Ek;subst key.
    destruct (decode_normalized_type iw ty) as [[integer|view|actual|vf view]|] eqn:Et;try discriminate.
    destruct (floating_format_eqb actual format && floating_raw_validb format raw) eqn:E;[|discriminate].
    apply Bool.andb_true_iff in E as [Ef Ev];apply floating_format_eqb_spec in Ef;subst actual.
    inversion H;subst;constructor;[apply decode_normalized_type_sound;exact Et|apply floating_raw_validb_spec;exact Ev].
  - destruct result;try discriminate;destruct attrs as [|[key attribute] [|extra rest]].
    + destruct format,operation0;cbn in H;try discriminate;inversion H;constructor.
    + destruct format;try discriminate;destruct attribute;try discriminate.
      destruct operation0;try discriminate.
      destruct (String.eqb key "kcert.arithmetic" &&
        String.eqb name (floating_software_binary_profile SoftwareFP32DivApproxV1)) eqn:Profile.
      * apply Bool.andb_true_iff in Profile as [Key Name].
        apply String.eqb_eq in Key,Name;subst.
        inversion H;constructor.
      * unfold floating_hardware_binary_profile in H|-*.
        destruct (String.eqb key "kcert.arithmetic") eqn:Key;[|discriminate].
        destruct (String.eqb name "fp32-div-hw/v1") eqn:Name;cbn [andb] in H;[|discriminate].
        apply String.eqb_eq in Key,Name;subst.
        inversion H;constructor.
    + destruct format;destruct attribute;cbn in H;discriminate.
  - destruct result,attrs;try discriminate.
    destruct (floating_compute_unary_supported format operation0);try discriminate;inversion H;constructor.
  - destruct result,attrs;try discriminate;inversion H;constructor.
  - destruct inputs as [|[integer|view|format|vf view] rest];try discriminate.
    destruct attrs as [|[key attribute] [|extra tail]];try discriminate;destruct attribute;try discriminate.
    destruct (String.eqb key "predicate") eqn:E;[|discriminate];apply String.eqb_eq in E;subst;inversion H;constructor.
  - destruct (construct_fp8_extend attrs inputs result) as [fp8|] eqn:Fp8.
    { inversion H;subst;eapply construct_fp8_extend_sound;exact Fp8. }
    cbv beta iota in H.
    destruct attrs;try discriminate.
    destruct inputs as [|[input|input_view|[]|input_format input_memref] [|extra rest]];
      destruct result as [output|output_view|[]|output_format output_memref]; inversion H; constructor.
  - destruct (construct_fp8_truncate attrs inputs result) as [fp8|] eqn:Fp8.
    { inversion H;subst;eapply construct_fp8_truncate_sound;exact Fp8. }
    cbv beta iota in H.
    destruct (decode_floating_rounding attrs) as [mode|] eqn:E;[|discriminate].
    destruct inputs as [|[input|input_view|[]|input_format input_memref] [|extra rest]];
      destruct result as [output|output_view|[]|output_format output_memref]; inversion H; subst; constructor;
      apply decode_floating_rounding_sound;exact E.
  - destruct inputs as [|[integer|view|format|vf view] rest];try discriminate;destruct integer;try discriminate.
    destruct result,attrs;try discriminate;inversion H;constructor.
  - destruct inputs as [|[integer|view|format|vf view] rest];try discriminate.
    destruct result;try discriminate;destruct ty;try discriminate;destruct attrs;try discriminate;inversion H;constructor.
  - destruct result,attrs;try discriminate;inversion H;constructor.
  - destruct attrs;try discriminate.
    destruct inputs as [|[input|view|format|f view] [|extra rest]];try discriminate;
    destruct result as [output|view|fresult|f view];try discriminate;
    try destruct input;try destruct output;try discriminate;
    destruct (integer_width_eqb _ _) eqn:Width;try discriminate;inversion H;constructor.
  - destruct inputs as [|input rest];[discriminate|].
    destruct input as [input|view|format|f view];try discriminate.
    destruct format;try discriminate.
    destruct rest as [|extra rest];[|discriminate].
    destruct result as [output|view|fresult|f view];try discriminate.
    destruct fresult;try discriminate.
    destruct attrs as [|[key attribute] rest];[discriminate|].
    destruct attribute;try discriminate.
    destruct rest as [|extra rest];[|discriminate].
    cbn [floating_software_profile] in *.
    destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-exp-software/v2") eqn:Profile.
    + apply Bool.andb_true_iff in Profile as [Key Name];apply String.eqb_eq in Key,Name;subst.
      inversion H;constructor.
    + destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-exp-approx/v1")
        eqn:Approx.
      * apply Bool.andb_true_iff in Approx as [Key Name];apply String.eqb_eq in Key,Name;subst.
        inversion H;constructor.
      * unfold floating_hardware_profile in H|-*.
        destruct (String.eqb key "kcert.arithmetic") eqn:Key;[|discriminate].
        destruct (String.eqb name "fp32-exp-hw/v1") eqn:Name;cbn [andb] in H;[|discriminate].
        apply String.eqb_eq in Key,Name;subst.
        inversion H;constructor.
  - destruct inputs as [|[input|view|[]|f view] [|extra rest]];try discriminate.
    destruct result as [output|view|[]|f view];try discriminate.
    destruct attrs as [|[key [| | | |name]] [|extra rest]];try discriminate.
    cbn [floating_software_profile] in *.
    destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-log-approx/v1") eqn:Profile.
    + apply Bool.andb_true_iff in Profile as [Key Name];apply String.eqb_eq in Key,Name;subst.
      inversion H;constructor.
    + unfold floating_hardware_profile in H|-*.
      destruct (String.eqb key "kcert.arithmetic") eqn:Key;[|discriminate].
      destruct (String.eqb name "fp32-log-hw/v1") eqn:Name;cbn [andb] in H;[|discriminate].
      apply String.eqb_eq in Key,Name;subst.
      inversion H;constructor.
  - destruct inputs as [|[input|view|[]|f view] [|extra rest]];try discriminate.
    destruct result as [output|view|[]|f view];try discriminate.
    destruct attrs as [|[key [| | | |name]] [|extra rest]];try discriminate.
    cbn [floating_software_profile] in *.
    destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-log1p-approx/v1") eqn:Profile;try discriminate.
    apply Bool.andb_true_iff in Profile as [Key Name];apply String.eqb_eq in Key,Name;subst.
    inversion H;constructor.
  - destruct inputs as [|[input|view|[]|f view] [|extra rest]];try discriminate.
    destruct result as [output|view|[]|f view];try discriminate.
    destruct attrs as [|[key [| | | |name]] [|extra rest]];try discriminate.
    cbn [floating_software_profile] in *.
    destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-erf-approx/v1") eqn:Profile.
    + apply Bool.andb_true_iff in Profile as [Key Name];apply String.eqb_eq in Key,Name;subst;inversion H;constructor.
    + change ((if String.eqb key "kcert.arithmetic" && String.eqb name "fp32-erf-hw/v1"
              then Some (FloatHardwareUnary HardwareFP32ErfV1) else None) = Some operation) in H.
      destruct (String.eqb key "kcert.arithmetic" && String.eqb name "fp32-erf-hw/v1") eqn:HW;try discriminate.
      apply Bool.andb_true_iff in HW as [Key Name];apply String.eqb_eq in Key,Name;subst;inversion H;constructor.
  - destruct inputs as [|[input|view|[]|f view] [|extra rest]];try discriminate.
    destruct result as [output|view|[]|f view];try discriminate.
    destruct attrs as [|[key [| | | |name]] [|extra rest]];try discriminate.
    destruct (String.eqb key "kcert.arithmetic" && String.eqb name (fp32_hopper_unary_profile instruction))
      eqn:Profile;try discriminate.
    apply Bool.andb_true_iff in Profile as [Key Name];apply String.eqb_eq in Key,Name;subst.
    inversion H;constructor.
Qed.
Definition construct_normalized_floating iw code attrs inputs result :=
  match decode_floating_attributes code attrs with Some core=>
    match construct_floating_core iw code core inputs result with Some operation=>
      if list_equalb runtime_type_eqb inputs (floating_operation_operands operation) &&
         runtime_type_eqb result (floating_operation_result operation) then Some operation else None
    | None=>None end | None=>None end.
Definition normalized_floating_corresponds iw code attrs inputs result operation : Prop :=
  exists core,floating_attributes_correspond code attrs core /\ floating_core_corresponds iw code core operation /\
    inputs=floating_operation_operands operation /\ result=floating_operation_result operation.
Theorem construct_normalized_floating_sound : forall iw code attrs inputs result operation,
  construct_normalized_floating iw code attrs inputs result=Some operation ->
  normalized_floating_corresponds iw code attrs inputs result operation.
Proof.
  intros iw code attrs inputs result operation H;unfold construct_normalized_floating in H.
  destruct (decode_floating_attributes code attrs) as [core|] eqn:Ea;[|discriminate].
  destruct (construct_floating_core iw code core inputs result) as [value|] eqn:Ev;[|discriminate].
  destruct (list_equalb runtime_type_eqb inputs (floating_operation_operands value) && runtime_type_eqb result (floating_operation_result value)) eqn:Et;[|discriminate].
  inversion H;subst;apply Bool.andb_true_iff in Et as [Ei Er].
  exists core;split;[apply decode_floating_attributes_sound;exact Ea|].
  split;[apply construct_floating_core_sound with (inputs:=inputs) (result:=result);exact Ev|].
  split;[apply (proj1 (list_equalb_spec runtime_type runtime_type_eqb runtime_type_eqb_spec _ _));exact Ei|apply runtime_type_eqb_spec;exact Er].
Qed.

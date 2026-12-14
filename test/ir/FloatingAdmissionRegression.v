(** * Scalar floating-point admission, target separation, and scratch interpretation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingConversions FloatingOps
  RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage StaticAttributions.
From Kcert.Spec.target Require Import Floating Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Floating Baseline.
From Kcert.Test.ir Require Import BarrierRegression StaticScratchRegression StaticAttributionRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition fpview format space := NormalizedFloatingMemref format space [Some 4] NormalizedIdentity.
Definition fpconstraints format space : memref_constraints :=
  {|constraint_element:=storage_representation (FloatingStorage format);constraint_space:=space;constraint_offset:=Some 0;
    constraint_extents:=[Some 4];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition fp_env format : type_environment := fun id=>match id with
  | 0%nat | 1%nat | 2%nat=>Some (FloatingType format)
  | 3%nat=>Some (ScalarType Index) | 4%nat=>Some (ScalarType (Integer W32)) | 5%nat=>Some (ScalarType (Integer W1))
  | 6%nat=>Some (FloatingType Binary32) | 7%nat=>Some (FloatingType Binary16)
  | 8%nat=>Some (FloatingMemrefType format (fpconstraints format GlobalSpace))
  | 9%nat=>Some (FloatingType BFloat16)
  | _=>None end.
Definition fp_source name operands results attrs : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attrs;
    primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition fp_admitted format source := match decode_normalized_primitive Index64 (fp_env format) source with Some _=>true | None=>false end.
Definition fp_inputs format := [(0%nat,NormalizedFloating format);(1%nat,NormalizedFloating format)].
Definition fp_result format := [(100%nat,NormalizedFloating format)].
Definition fp_attr (key:string) value := (key,FloatingAttribute value).
Definition rounding_attr mode := fp_attr "roundingmode" (FloatingRounding mode).
Definition empty_fastmath := fp_attr "fastmath" (FloatingFastMath []).
Example all_formats_and_arithmetic_names : forallb (fun format=>forallb (fun name=>
  fp_admitted format (fp_source name (fp_inputs format) (fp_result format) [])) ["arith.addf";"arith.mulf"])
  [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example all_formats_fmas : forallb (fun format=>fp_admitted format (fp_source "math.fma"
  (fp_inputs format++[(2%nat,NormalizedFloating format)]) (fp_result format) [])) [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example all_comparison_predicates : forallb (fun format=>forallb (fun predicate=>fp_admitted format
  (fp_source "arith.cmpf" (fp_inputs format) [(100%nat,NormalizedInteger 1 Signless)] [fp_attr "predicate" (FloatingPredicate predicate)]))
  [FloatAlwaysFalse;FloatOrderedEqual;FloatOrderedGreater;FloatOrderedGreaterEqual;FloatOrderedLess;FloatOrderedLessEqual;FloatOrderedNotEqual;FloatOrdered;
   FloatUnorderedEqual;FloatUnorderedGreater;FloatUnorderedGreaterEqual;FloatUnorderedLess;FloatUnorderedLessEqual;FloatUnorderedNotEqual;FloatUnordered;FloatAlwaysTrue])
  [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example raw_constants_retain_format : forallb (fun format=>fp_admitted format
  (fp_source "arith.constant" [] (fp_result format) [fp_attr "value" (FloatingLiteral 1 (NormalizedFloating format))])) [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example negative_raw_constant_rejected : fp_admitted Binary16 (fp_source "arith.constant" [] (fp_result Binary16)
  [fp_attr "value" (FloatingLiteral (-1) (NormalizedFloating Binary16))])=false.
Proof. vm_compute;reflexivity. Qed.
Example oversized_raw_constant_rejected : fp_admitted Binary16 (fp_source "arith.constant" [] (fp_result Binary16)
  [fp_attr "value" (FloatingLiteral 65536 (NormalizedFloating Binary16))])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_constant_format_rejected : fp_admitted Binary16 (fp_source "arith.constant" [] (fp_result Binary16)
  [fp_attr "value" (FloatingLiteral 1 (NormalizedFloating Binary32))])=false.
Proof. vm_compute;reflexivity. Qed.
Example extend_half_to_single : fp_admitted Binary16 (fp_source "arith.extf" [(7%nat,NormalizedFloating Binary16)] (fp_result Binary32) [])=true.
Proof. vm_compute;reflexivity. Qed.
Example extension_reverse_rejected : fp_admitted Binary32 (fp_source "arith.extf" [(6%nat,NormalizedFloating Binary32)] (fp_result Binary16) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example all_retained_narrowing_modes : forallb (fun mode=>fp_admitted Binary32 (fp_source "arith.truncf"
  [(6%nat,NormalizedFloating Binary32)] (fp_result Binary16) [rounding_attr mode]))
  [NearestEven;TowardZero;TowardNegative;TowardPositive;NearestAway]=true.
Proof. vm_compute;reflexivity. Qed.
Example optional_narrowing_attributes_either_order : forallb (fun attrs=>fp_admitted Binary32 (fp_source "arith.truncf"
  [(6%nat,NormalizedFloating Binary32)] (fp_result Binary16) attrs))
  [[empty_fastmath;rounding_attr TowardZero];[rounding_attr TowardZero;empty_fastmath]]=true.
Proof. vm_compute;reflexivity. Qed.
Example conversions_both_signednesses_formats : forallb (fun format=>forallb (fun pair=>fp_admitted format
  (fp_source (fst pair) [(4%nat,NormalizedInteger 32 Signless)] (fp_result format) []) &&
  fp_admitted format (fp_source (snd pair) [(0%nat,NormalizedFloating format)] [(100%nat,NormalizedInteger 32 Signless)] []))
  [("arith.sitofp","arith.fptosi");("arith.uitofp","arith.fptoui")]) [Binary16;Binary32]=true.
Proof. vm_compute;reflexivity. Qed.
Example floating_select : forallb (fun format=>fp_admitted format (fp_source "arith.select"
  ((5%nat,NormalizedInteger 1 Signless)::fp_inputs format) (fp_result format) [])) [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example empty_fastmath_admitted : fp_admitted Binary32 (fp_source "arith.addf" (fp_inputs Binary32) (fp_result Binary32) [empty_fastmath])=true.
Proof. vm_compute;reflexivity. Qed.
Example every_nonempty_fastmath_flag_rejected : forallb (fun flag=>negb (fp_admitted Binary32
  (fp_source "arith.addf" (fp_inputs Binary32) (fp_result Binary32) [fp_attr "fastmath" (FloatingFastMath [flag])])))
  [FastReassociate;FastNoNaNs;FastNoInfinities;FastNoSignedZeros;FastReciprocal;FastContract;FastApproximate]=true.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_rounding_attribute_rejected : fp_admitted Binary32 (fp_source "arith.addf" (fp_inputs Binary32) (fp_result Binary32) [rounding_attr TowardZero])=false.
Proof. vm_compute;reflexivity. Qed.
Example repeated_empty_fastmath_rejected : fp_admitted Binary32 (fp_source "arith.addf" (fp_inputs Binary32) (fp_result Binary32) [empty_fastmath;empty_fastmath])=false.
Proof. vm_compute;reflexivity. Qed.
Example repeated_rounding_rejected : fp_admitted Binary32 (fp_source "arith.truncf" [(6%nat,NormalizedFloating Binary32)]
  (fp_result Binary16) [rounding_attr TowardZero;rounding_attr TowardZero])=false.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_flush_mode_rejected : fp_admitted Binary32 (fp_source "arith.addf" (fp_inputs Binary32) (fp_result Binary32)
  [("ftz",UnsupportedAttribute "true")])=false.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_fma_rejected : fp_admitted Binary32 (fp_source "math.fma" (fp_inputs Binary32) (fp_result Binary32) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example mixed_format_operand_rejected : fp_admitted Binary32 (fp_source "arith.addf"
  [(0%nat,NormalizedFloating Binary32);(7%nat,NormalizedFloating Binary16)] (fp_result Binary32) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_formats_remain_excluded : forallb (fun name=>match decode_normalized_type Index64 (UnsupportedType name) with None=>true | _=>false end)
  ["f64";"vector<2xf16>";"tf32"]=true.
Proof. vm_compute;reflexivity. Qed.
Example loads_stores_dim_casts : forallb (fun format=>forallb (fp_admitted format)
  [fp_source "memref.load" [(8%nat,fpview format GlobalSpace);(3%nat,NormalizedIndex)] (fp_result format) [];
   fp_source "memref.store" [(0%nat,NormalizedFloating format);(8%nat,fpview format GlobalSpace);(3%nat,NormalizedIndex)] [] [];
   fp_source "memref.dim" [(8%nat,fpview format GlobalSpace);(3%nat,NormalizedIndex)] [(100%nat,NormalizedIndex)] [];
   fp_source "memref.cast" [(8%nat,fpview format GlobalSpace)] [(100%nat,NormalizedFloatingMemref format GlobalSpace [None] (NormalizedStrided None [None]))] []])
  [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example floating_subview : forallb (fun format=>fp_admitted format (fp_source "memref.subview" [(8%nat,fpview format GlobalSpace)]
  [(100%nat,NormalizedFloatingMemref format GlobalSpace [Some 2] (NormalizedStrided (Some 1) [Some 1]))]
  [("static_offsets",StaticIndexArray [Some 1]);("static_sizes",StaticIndexArray [Some 2]);("static_strides",StaticIndexArray [Some 1])])) [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_reinterpretation_rejected : fp_admitted Binary32 (fp_source "memref.cast" [(8%nat,fpview Binary32 GlobalSpace)]
  [(100%nat,NormalizedMemref 32 GlobalSpace [Some 4] NormalizedIdentity)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example integer_target_rejects_floating_body : check_target_program (a100_default_target "test")
  (RegionDo (FloatingInstruction 100 (FloatFMA Binary32 NearestEven) [0;1;2]%nat) (RegionEnd ReturnExit [])) [] []=false.
Proof. reflexivity. Qed.
Example integer_target_rejects_unused_floating_parameter : check_target_program (a100_default_target "test")
  (RegionEnd ReturnExit []) [(0%nat,FloatingType Binary16)] []=false.
Proof. reflexivity. Qed.
Example floating_target_admits_strict_fma : check_target_program (a100_floating_default_target "test")
  (RegionDo (FloatingInstruction 100 (FloatFMA Binary32 NearestEven) [0;1;2]%nat) (RegionEnd ReturnExit [])) [] []=true.
Proof. reflexivity. Qed.
Example half_arithmetic_modes : map (floating_operation_supported a100_floating_capabilities)
  (map (fun mode=>FloatFMA Binary16 mode) [NearestEven;TowardZero;TowardNegative;TowardPositive;NearestAway])=[true;false;false;false;false].
Proof. reflexivity. Qed.
Example single_arithmetic_modes : map (floating_operation_supported a100_floating_capabilities)
  (map (fun mode=>FloatFMA Binary32 mode) [NearestEven;TowardZero;TowardNegative;TowardPositive;NearestAway])=[true;true;true;true;false].
Proof. reflexivity. Qed.
Example narrowing_target_rejects_nearest_away : floating_operation_supported a100_floating_capabilities (FloatTruncate NearestAway)=false.
Proof. reflexivity. Qed.
Example target_excludes_i1_conversion : floating_operation_supported a100_floating_capabilities (FloatToInteger Binary32 true W1)=false.
Proof. reflexivity. Qed.
Example scratch_format_retained : forallb (fun format=>forallb (fun kind=>match decode_static_attribution Index64 kind
  (10%nat,fpview format (kind_space kind)) with Some (attribution,_)=>match attribution_format attribution with Some actual=>floating_format_eqb actual format | _=>false end
  | _=>false end) [WorkgroupAttribution;PrivateAttribution]) [Binary16;Binary32;BFloat16]=true.
Proof. vm_compute;reflexivity. Qed.
Definition floating_scratch format width : static_attribution :=
  {|attribution_identity:=10;attribution_kind_id:=WorkgroupAttribution;attribution_element:=width;attribution_format:=Some format;
    attribution_offset:=0;attribution_extents:=[4];attribution_strides:=[1]|}.
Example scratch_storage_width_checked : check_attribution Index64 BarrierRegression.cfg
  (floating_scratch Binary16 Store32) StaticScratchRegression.shared=false.
Proof. vm_compute;reflexivity. Qed.
Example integer_target_rejects_floating_scratch : check_target_program (a100_default_target "test") (RegionEnd ReturnExit []) []
  [floating_scratch Binary16 Store16]=false.
Proof. reflexivity. Qed.
Example floating_target_admits_floating_scratch : check_target_program (a100_floating_default_target "test") (RegionEnd ReturnExit []) []
  [floating_scratch Binary16 Store16]=true.
Proof. reflexivity. Qed.

Example unselected_poison_does_not_require_definedness : floating_operation_defined Index64 (FloatSelect Binary16)
  [ScalarBinding (Bits (Integer W1) 1);FloatingBinding (FloatBits Binary16 0);FloatingBinding (FloatPoison Binary16)].
Proof. exists (FloatingBinding (FloatBits Binary16 0));split;[vm_compute;reflexivity|exact I]. Qed.

Example normalized_bfloat_roundtrip_admitted :
  fp_admitted BFloat16 (fp_source "arith.extf" [(9%nat,NormalizedFloating BFloat16)] (fp_result Binary32) []) &&
  fp_admitted BFloat16 (fp_source "arith.truncf" [(6%nat,NormalizedFloating Binary32)] (fp_result BFloat16) []) = true.
Proof. vm_compute; reflexivity. Qed.

Example bfloat_target_conversion_supported :
  floating_operation_supported a100_floating_capabilities (FloatConvert BFloat16 Binary32 NearestEven false) &&
  floating_operation_supported a100_floating_capabilities (FloatConvert Binary32 BFloat16 NearestEven false) = true.
Proof. reflexivity. Qed.

Example bfloat_target_unsupported_conversion_modes :
  floating_operation_supported a100_floating_capabilities (FloatConvert Binary32 BFloat16 TowardZero false) ||
  floating_operation_supported a100_floating_capabilities (FloatConvert Binary32 BFloat16 NearestEven true) = false.
Proof. reflexivity. Qed.

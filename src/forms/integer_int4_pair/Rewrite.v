(** Pair two source INT4 decodes after static source-context validation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import StructuredIR Scalar FloatingValue FloatingCompute FloatingOps NormalizedTypes NormalizedPrimitive NormalizedInt4Pair
 NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedBodyEdit rewrite.NormalizedSourceRewrite correspondence.SourceScalarState correspondence.SourcePointFacts correspondence.SourceCaptureTransfer int4.PackedInt4SourceDecode base.PairedDecodeSite int4.NormalizedInt4Validation.
Import ListNotations.
Open Scope string_scope.
Definition decode_strict_int4_cast source:=match primitive_attributes source with
 |[]=>match primitive_operands source,primitive_results source with
 |[(input,NormalizedInteger 32 Signless)],[(result,NormalizedFloating Binary16)]=>
 if String.eqb(primitive_name source)"arith.sitofp"&&Nat.eqb(primitive_region_count source)0 then Some(input,result)else None
 |_,_=>None end|_=>None end.
Definition int4_pair_body_edit packet body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction first)(NormalizedDo(NormalizedPrimitiveInstruction second)following)=>
 match decode_strict_int4_cast first,decode_strict_int4_cast second with
 |Some(first_source,low),Some(second_source,high)=>
 if Nat.eqb first_source(int4_pair_low_source packet)&&Nat.eqb second_source(int4_pair_high_source packet)&&
 Nat.eqb low(int4_pair_low_result packet)&&Nat.eqb high(int4_pair_high_result packet)&&int4_pair_shapeb packet
 then Some(NormalizedMacroDo(NormalizedInt4PairMacro packet)following)else None
 |_,_=>None end|_=>None end.
Definition propose_int4_pair_packet fresh state source:=match source with
 |RegionDo(FloatingInstruction low(FloatFromInteger true W32 Binary16 NearestEven)[first_source])
 (RegionDo(FloatingInstruction high(FloatFromInteger true W32 Binary16 NearestEven)[second_source])_)=>
 match decode_source_int4_lane(source_scalars state)first_source with
 |Some lane=>Some{|int4_pair_low_source:=first_source;int4_pair_high_source:=second_source;
 int4_pair_low_result:=low;int4_pair_high_result:=high;int4_pair_word:=source_int4_word lane;
 int4_pair_zero:=source_int4_zero lane;int4_pair_shift:=source_int4_shift lane;int4_pair_fresh_base:=fresh|}
 |None=>None end|_=>None end.
Definition int4_pair_source parameters source:option normalized_module:=match parameter_integers parameters,parameter_strings parameters,module_items source with
 |[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match decode_normalized_function Index64 function with
 |Some decoded=>match decoded_int4_shape decoded with
 |Some shape=>match certify_source_scalar_point Index64 shape 0(parameter_sites parameters)(decoded_body(decoded_function_region decoded))with
 |Some point=>match propose_int4_pair_packet(normalized_rewrite_fresh_base function)(point_output _ _ _ _ _ _ point)(point_subject _ _ _ _ _ _ point)with
 |Some packet=>match normalized_edit_source(fun _=>int4_pair_body_edit packet)(parameter_sites parameters)source with
 |Some next=>if int4_site_checkedb Index64 shape(parameter_sites parameters)(decoded_body(decoded_function_region decoded))packet then Some next else None
 |None=>None end|None=>None end|None=>None end|None=>None end|None=>None end|_=>None end
 |_,_,_=>None end.
Theorem strict_int4_cast_has_no_attributes:forall source input result,
 decode_strict_int4_cast source=Some(input,result)->primitive_attributes source=[].
Proof.
 intros source input result Decode;unfold decode_strict_int4_cast in Decode.
 destruct(primitive_attributes source);reflexivity||discriminate.
Qed.

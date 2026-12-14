(** Finite native macro descriptions with typed scalar reference expansions. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPackedHalf NormalizedInt4Pair NormalizedInt4RawPair NormalizedFp16LoadRun NormalizedTernaryDot NormalizedConstantLookup NormalizedPackedDot4 NormalizedOrderedJoin NormalizedReadonlyCache NormalizedBFloatFma.
Inductive normalized_macro:=NormalizedReadonlyCacheMacro(macro_value:normalized_readonly_cache)
 |NormalizedHalfPairMacro(macro_value:normalized_half_pair)
 |NormalizedInt4PairMacro(macro_value:normalized_int4_pair)
 |NormalizedInt4RawPairMacro(macro_value:normalized_int4_raw_pair)
 |NormalizedFp16LoadRunMacro(macro_value:normalized_fp16_load_run)
 |NormalizedTernaryDotMacro(macro_value:normalized_ternary_dot)
 |NormalizedConstantLookupMacro(macro_value:normalized_constant_lookup)
 |NormalizedPackedDot4Macro(macro_value:normalized_packed_dot4)
 |NormalizedOrderedJoinMacro(side:ordered_join_side)(macro_value:normalized_ordered_join)
 |NormalizedBFloatFmaMacro(macro_value:normalized_bfloat_fma).
Definition normalized_macro_expansion macro:=match macro with
 |NormalizedReadonlyCacheMacro cache=>readonly_cache_expansion cache
 |NormalizedHalfPairMacro macro_value=>half_pair_expansion macro_value|NormalizedInt4PairMacro macro_value=>int4_pair_expansion macro_value
 |NormalizedInt4RawPairMacro macro_value=>raw_int4_expansion macro_value
 |NormalizedFp16LoadRunMacro macro_value=>load_run_expansion macro_value
 |NormalizedTernaryDotMacro macro_value=>ternary_dot_expansion macro_value
 |NormalizedConstantLookupMacro macro_value=>constant_lookup_expansion macro_value
 |NormalizedPackedDot4Macro macro_value=>packed_dot4_expansion macro_value
 |NormalizedOrderedJoinMacro side join=>ordered_join_expansion side join
 |NormalizedBFloatFmaMacro macro_value=>bfloat_fma_expansion macro_value end.
Definition normalized_macro_shapeb macro:=match macro with
 |NormalizedReadonlyCacheMacro cache=>readonly_cache_shapeb cache
 |NormalizedHalfPairMacro macro_value=>half_pair_shapeb macro_value|NormalizedInt4PairMacro macro_value=>int4_pair_shapeb macro_value
 |NormalizedInt4RawPairMacro macro_value=>raw_int4_shapeb macro_value
 |NormalizedFp16LoadRunMacro macro_value=>load_run_shapeb macro_value
 |NormalizedTernaryDotMacro macro_value=>ternary_dot_shapeb macro_value
 |NormalizedConstantLookupMacro macro_value=>constant_lookup_shapeb macro_value
 |NormalizedPackedDot4Macro macro_value=>packed_dot4_shapeb macro_value
 |NormalizedOrderedJoinMacro side join=>ordered_join_shapeb side join
 |NormalizedBFloatFmaMacro macro_value=>bfloat_fma_shapeb macro_value end.
Definition normalized_macro_fresh_base macro:=match macro with
 |NormalizedReadonlyCacheMacro cache=>readonly_cache_fresh_base cache
 |NormalizedHalfPairMacro macro_value=>half_pair_fresh_base macro_value|NormalizedInt4PairMacro macro_value=>int4_pair_fresh_base macro_value
 |NormalizedInt4RawPairMacro macro_value=>raw_int4_fresh_base macro_value
 |NormalizedFp16LoadRunMacro macro_value=>load_run_fresh_base macro_value
 |NormalizedTernaryDotMacro macro_value=>ternary_dot_fresh_base macro_value
 |NormalizedConstantLookupMacro macro_value=>constant_lookup_fresh_base macro_value
 |NormalizedPackedDot4Macro macro_value=>packed_dot4_fresh_base macro_value
 |NormalizedOrderedJoinMacro side join=>ordered_join_fresh_base side join
 |NormalizedBFloatFmaMacro macro_value=>bfloat_fma_base macro_value end.
Definition normalized_macro_inputs_typedb env macro:=match macro with
 |NormalizedReadonlyCacheMacro _=>true
 |NormalizedHalfPairMacro _=>true|NormalizedInt4PairMacro operation=>int4_pair_inputs_typedb env operation
 |NormalizedInt4RawPairMacro operation=>raw_int4_inputs_typedb env operation
 |NormalizedFp16LoadRunMacro _=>true |NormalizedTernaryDotMacro _=>true|NormalizedConstantLookupMacro _=>true|NormalizedPackedDot4Macro _=>true|NormalizedOrderedJoinMacro _ _=>true|NormalizedBFloatFmaMacro _=>true end.
Definition decode_normalized_macro iw env macro:=if normalized_macro_shapeb macro&&normalized_macro_inputs_typedb env macro then
 decode_normalized_primitive_sequence iw env(normalized_macro_expansion macro)else None.
Theorem decode_normalized_macro_sound:forall iw env macro instructions final,
 decode_normalized_macro iw env macro=Some(instructions,final)->
 normalized_macro_shapeb macro=true/\
 normalized_primitive_sequence_corresponds iw env(normalized_macro_expansion macro)instructions final.
Proof.
 intros iw env macro instructions final Decode;unfold decode_normalized_macro in Decode.
 destruct(normalized_macro_shapeb macro&&normalized_macro_inputs_typedb env macro)eqn:Shape;[|discriminate].
 apply Bool.andb_true_iff in Shape as[Shape Inputs];split;[exact Shape|apply decode_normalized_primitive_sequence_sound;exact Decode].
Qed.
Theorem decoded_native_macro_inputs_typed:forall iw env macro instructions final,
 decode_normalized_macro iw env macro=Some(instructions,final)->normalized_macro_inputs_typedb env macro=true.
Proof.
 intros iw env macro instructions final Decode;unfold decode_normalized_macro in Decode.
 destruct(normalized_macro_shapeb macro&&normalized_macro_inputs_typedb env macro)eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard;exact(proj2 Guard).
Qed.

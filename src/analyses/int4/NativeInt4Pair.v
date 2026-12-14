(** Native packed decode equals the two actual source conversion payloads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue FloatingOps FloatingCompute ExecutionOutcome RuntimeBinding NormalizedInt4Pair.
From Kcert.Analyses Require Import vector.PackedHalfArithmetic int4.PackedInt4Decode int4.PackedInt4SourceBits int4.StaticInt4PairSoundness base.PairedDecodeSite correspondence.SourcePointFacts.
From Kcert.Spec.machine Require Import LaunchContext.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Definition native_int4_pair_result packet(env:runtime_environment):option Z:=
 match env(int4_pair_word packet),env(int4_pair_zero packet),env(int4_pair_shift packet)with
 |Some(ScalarBinding(Bits(Integer W32)word)),Some(ScalarBinding(Bits(Integer W32)zero)),Some(ScalarBinding(Bits(Integer W32)shift))=>
 half2_binary NearestEven ComputeAdd(int4_biased_packet false word shift)(int4_biased_packet true zero shift)
 |_,_,_=>None end.
Definition source_int4_conversion iw(env:runtime_environment)id:=match env id with
 |Some value=>eval_floating_payload iw(FloatFromInteger true W32 Binary16 NearestEven)[value]
 |None=>Unsupported "missing INT4 conversion source" end.
Theorem native_int4_pair_matches_source:forall iw packet env,
 int4_pair_input_models iw packet env->exists low high,
 native_int4_pair_result packet env=Some(half2_pack low high)/\
 source_int4_conversion iw env(int4_pair_low_source packet)=Returned(FloatingBinding(FloatBits Binary16 low))/\
 source_int4_conversion iw env(int4_pair_high_source packet)=Returned(FloatingBinding(FloatBits Binary16 high)).
Proof.
 intros iw packet env[word[zero[shift[Word[Zero[Shift[WordValid[ZeroValid[Range[Low High]]]]]]]]]].
 exists(int4_source_signed_half iw word zero shift),(int4_source_signed_half iw word zero(shift+16)).
 split.
 - unfold native_int4_pair_result;rewrite Word,Zero,Shift;apply int4_native_pair_matches_source_conversions.
 - split;unfold source_int4_conversion;[rewrite Low|rewrite High];reflexivity.
Qed.
Theorem checked_int4_site_native_matches_source:forall iw shape path body packet cfg limits physical env memory selected local final,
 int4_site_checkedb iw shape path body packet=true->check_bound_launch_context limits shape physical=Returned tt->
 source_region_point iw cfg(PhysicalContext limits physical)path body env memory selected local final->
 int4_site_referenceb packet selected=true/\exists low high,
 native_int4_pair_result packet local=Some(half2_pack low high)/\
 source_int4_conversion iw local(int4_pair_low_source packet)=Returned(FloatingBinding(FloatBits Binary16 low))/\
 source_int4_conversion iw local(int4_pair_high_source packet)=Returned(FloatingBinding(FloatBits Binary16 high)).
Proof.
 intros iw shape path body packet cfg limits physical env memory selected local final Checked Context Reach.
 destruct(int4_site_checked_from_actual_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Context Reach)as[Reference Inputs].
 split;[exact Reference|apply native_int4_pair_matches_source;exact Inputs].
Qed.

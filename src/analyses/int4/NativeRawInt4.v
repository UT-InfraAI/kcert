(** Packed FP16 bias arithmetic followed by exact FP32 conversion agrees
    with the two actual source conversions on every checked source prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue FloatingOps FloatingCompute FloatingConversions ExecutionOutcome RuntimeBinding NormalizedInt4RawPair.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.int4 Require Import PackedInt4Decode PackedInt4Raw StaticRawInt4Layout RawInt4Site.
From Kcert.Analyses.correspondence Require Import SourcePointFacts.
Import ListNotations.
Open Scope string_scope.
Definition native_raw_int4_result packet (env:runtime_environment) : option (Z*Z) :=
 match env (raw_int4_word packet),env (raw_int4_shift packet) with
 | Some (ScalarBinding (Bits (Integer W32) word)),Some (ScalarBinding (Bits (Integer W32) shift)) => raw_int4_float_result word shift
 | _,_ => None end.
Definition source_raw_int4_conversion iw (env:runtime_environment) id :=
 match env id with Some value => eval_floating_payload iw (FloatFromInteger true W32 Binary32 NearestEven) [value]
 | None => Unsupported "missing raw INT4 source" end.
Lemma raw_int4_scalar_conversion_exact : forall iw n, (0<=n<16)%Z ->
 eval_floating_payload iw (FloatFromInteger true W32 Binary32 NearestEven) [ScalarBinding (Bits (Integer W32) n)] =
 Returned (FloatingBinding (FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n))).
Proof.
 intros iw n Range.
 change (Returned (FloatingBinding (FloatBits Binary32
  (floating_compute_from_integer Binary32 NearestEven (signed_bits iw (Integer W32) n)))) =
  Returned (FloatingBinding (FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n)))).
 rewrite raw_int4_signed_nibble by exact Range;reflexivity.
Qed.
Theorem native_raw_int4_matches_source : forall iw packet env,
 raw_int4_input_models iw packet env -> exists low high,
 native_raw_int4_result packet env=Some (low,high) /\
 source_raw_int4_conversion iw env (raw_int4_low_source packet)=Returned (FloatingBinding (FloatBits Binary32 low)) /\
 source_raw_int4_conversion iw env (raw_int4_high_source packet)=Returned (FloatingBinding (FloatBits Binary32 high)).
Proof.
 intros iw packet env [word [shift [Word [Shift [Valid [Range [Low High]]]]]]].
 exists (floating_compute_from_integer Binary32 NearestEven (int4_nibble word shift)),
        (floating_compute_from_integer Binary32 NearestEven (int4_nibble word (shift+16))).
 split;[unfold native_raw_int4_result;rewrite Word,Shift;apply raw_int4_float_exact|].
 split;unfold source_raw_int4_conversion;[rewrite Low|rewrite High];
 apply raw_int4_scalar_conversion_exact;unfold int4_nibble;apply Z.mod_pos_bound;lia.
Qed.
Theorem checked_raw_int4_native_matches_source : forall iw shape path body packet cfg limits physical env memory selected local final,
 raw_int4_site_checkedb iw shape path body packet=true -> check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path body env memory selected local final ->
 raw_int4_site_referenceb packet selected=true /\ exists low high,
 native_raw_int4_result packet local=Some (low,high) /\
 source_raw_int4_conversion iw local (raw_int4_low_source packet)=Returned (FloatingBinding (FloatBits Binary32 low)) /\
 source_raw_int4_conversion iw local (raw_int4_high_source packet)=Returned (FloatingBinding (FloatBits Binary32 high)).
Proof.
 intros iw shape path body packet cfg limits physical env memory selected local final Checked Context Reach.
 destruct (raw_int4_site_checked_from_actual_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Context Reach) as [Reference Inputs].
 split;[exact Reference|apply native_raw_int4_matches_source;exact Inputs].
Qed.

(** * Structural read and binding obligations for the guarded-dot constructor. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
Import ListNotations.
Open Scope Z_scope.

(** These are internal universal constructor obligations about read sets,
    defined raw bindings, fresh SSA names, and actual memory reads. They carry
    no numerical trace, result relation, or candidate error premise. *)
Record reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 (source_parent candidate_first:runtime_environment)(source_memory candidate_memory:byte_memory) upper := {
 reached_constructor_fast_locals:forall fast_fuel constants,
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_constants guard ids)candidate_first candidate_memory=
 Returned(S fast_fuel,(constants,candidate_memory))->
 forall index,0<=index<upper->forall source_seed half_seed valid original candidate,
 bind_runtime_values source_parent[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);source_seed]=Returned original->
 bind_runtime_values constants[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape));guarded_dot_valid_carry guard]
 [ScalarBinding(make_bits iw Index index);FloatingBinding(FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate->
 environments_agree_on(readonly_prefix_required_ids(half_dot_prefix(guarded_loop_form shape))
 [half_dot_left(half_dot_suffix(guarded_loop_form shape));half_dot_right(half_dot_suffix(guarded_loop_form shape))])original candidate /\
 prefix_results_fresh(half_dot_prefix(guarded_loop_form shape))candidate /\
 original_half_prefix_raw source_fuel iw cfg context(guarded_loop_form shape)original source_memory /\
 memory_headers_equal source_memory candidate_memory /\
 prefix_load_memory_agreement iw cfg(execution_access_context context)(half_dot_prefix(guarded_loop_form shape))original source_memory candidate_memory;
 reached_constructor_fallback_locals:forall fast_fuel constants fast_parent half wrapper,
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_constants guard ids)candidate_first candidate_memory=
 Returned(S fast_fuel,(constants,candidate_memory))->
 eval_instruction_in_context iw cfg context fast_fuel(eval_region_in_context fast_fuel iw cfg context)
 (guarded_half_dot_fast_loop shape guard ids)constants candidate_memory=Returned(fast_parent,candidate_memory)->
 bind_runtime_values fast_parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
 [ScalarBinding(make_bits iw Index 0);half]=Returned wrapper->
 forall index,0<=index<upper->forall seed original repeated,
 bind_runtime_values source_parent[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);seed]=Returned original->
 bind_runtime_values wrapper[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);seed]=Returned repeated->
 environments_agree_on(readonly_prefix_required_ids(half_dot_prefix(guarded_loop_form shape))
 [half_dot_left(half_dot_suffix(guarded_loop_form shape));half_dot_right(half_dot_suffix(guarded_loop_form shape))])original repeated /\
 prefix_results_fresh(half_dot_prefix(guarded_loop_form shape))repeated /\
 memory_headers_equal source_memory candidate_memory /\
 prefix_load_memory_agreement iw cfg(execution_access_context context)(half_dot_prefix(guarded_loop_form shape))original source_memory candidate_memory
}.

From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
Theorem unrestricted_guarded_constructor_reached:forall shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory upper,
 guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory->
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory upper.
Proof.
 intros shape guard ids source_fuel candidate_fuel iw cfg context source_parent candidate_first source_memory candidate_memory upper Coupling.
 constructor.
 - intros fast_fuel constants Prefix index Range source_seed half_seed valid original candidate Source Candidate.
   eapply constructor_fast_locals;[exact Coupling|exact Prefix|exact Source|exact Candidate].
 - intros fast_fuel constants fast_parent half wrapper Prefix Fast Bind index Range seed original repeated Source Repeated.
   eapply constructor_fallback_locals;[exact Coupling|exact Prefix|exact Fast|exact Bind|exact Source|exact Repeated].
Qed.

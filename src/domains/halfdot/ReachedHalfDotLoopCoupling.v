(** Coupling laws need admission only at iterations reached by the loop.
    Proof-only range wrappers preserve every actual unit-step execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotLoopCoupling halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
Import ListNotations.
Open Scope Z_scope.

Definition reached_half_dot_indexb upper index:=(0<=?index)&&(index<?upper).
Theorem reached_half_dot_indexb_spec:forall upper index,reached_half_dot_indexb upper index=true<->0<=index<upper.
Proof. intros;unfold reached_half_dot_indexb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto. Qed.

Definition restrict_half_dot_callback {A} upper
 (body:Z->list runtime_binding->byte_memory->execution_outcome A)index carried memory:=
 if reached_half_dot_indexb upper index then body index carried memory
 else Unsupported "unreached half-dot proof callback"%string.

Theorem runtime_half_dot_reached_only:forall fuel iw types(body:runtime_loop_body)lower upper values memory,
 0<=lower ->
 run_runtime_for fuel iw types(restrict_half_dot_callback upper body)lower upper 1 values memory=
 run_runtime_for fuel iw types body lower upper 1 values memory.
Proof.
 induction fuel as[|fuel IH];intros iw types body lower upper values memory Lower;
 unfold run_runtime_for;cbn[run_typed_for];destruct(lower<?upper)eqn:Active;try reflexivity.
 assert(Reached:reached_half_dot_indexb upper lower=true)by(apply reached_half_dot_indexb_spec;apply Z.ltb_lt in Active;lia).
 unfold restrict_half_dot_callback at 1;rewrite Reached.
 destruct(signed_index_rangeb iw(lower+1));[|reflexivity].
 destruct(check_typed_region_result(runtime_arguments_check iw types)(body lower values memory))
   as[[carried state]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply IH;lia.
Qed.

Theorem observed_half_dot_reached_only:forall fuel iw observed lower upper value memory,
 0<=lower ->
 collect_ordered_half_dot_source fuel iw(restrict_half_dot_callback upper observed)lower upper value memory=
 collect_ordered_half_dot_source fuel iw observed lower upper value memory.
Proof.
 induction fuel as[|fuel IH];intros iw observed lower upper value memory Lower;
 cbn[collect_ordered_half_dot_source];destruct(lower<?upper)eqn:Active;try reflexivity.
 assert(Reached:reached_half_dot_indexb upper lower=true)by(apply reached_half_dot_indexb_spec;apply Z.ltb_lt in Active;lia).
 unfold restrict_half_dot_callback at 1;rewrite Reached.
 destruct(signed_index_rangeb iw(lower+1));[|reflexivity].
 destruct(observed lower[value]memory)as[[[left right][values state]]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct values as[|next[|extra following]];try reflexivity.
 destruct(runtime_arguments_check iw[FloatingType Binary32][next]);[|reflexivity].
 rewrite(IH iw observed(lower+1)upper next state ltac:(lia));reflexivity.
Qed.

Definition observed_half_dot_memory_at iw tail(source_body candidate_body:runtime_loop_body)
 (observed:Z->list runtime_binding->byte_memory->execution_outcome half_dot_source_observation)
 source_memory candidate_memory index:=
 forall source_seed half_seed valid source_result source_final candidate_values candidate_final,
 source_body index[source_seed]source_memory=Returned([source_result],source_final)->
 candidate_body index[FloatingBinding(FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]candidate_memory=
   Returned(candidate_values,candidate_final)->
 exists left right half_result next_valid,
 source_final=source_memory /\candidate_final=candidate_memory /\
 candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
 half_dot_scalar_trace iw tail(FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))source_seed source_result /\
 guarded_half_dot_step_trace iw(FloatingBinding(FloatBits Binary16 half_seed))valid
   (FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))half_result next_valid /\
 observed index[source_seed]source_memory=
   Returned((FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right)),([source_result],source_memory)).

Definition observed_half_dot_memory_on_range iw tail source_body candidate_body observed source_memory candidate_memory upper:=
 forall index,0<=index<upper->observed_half_dot_memory_at iw tail source_body candidate_body observed source_memory candidate_memory index.

Theorem unrestricted_half_dot_coupling_has_reached_specialization:forall iw tail source_body candidate_body observed source_memory candidate_memory upper,
 observed_half_dot_memory_body iw tail source_body candidate_body observed source_memory candidate_memory->
 observed_half_dot_memory_on_range iw tail source_body candidate_body observed source_memory candidate_memory upper.
Proof.
 intros iw tail source_body candidate_body observed source_memory candidate_memory upper Pair index Range.
 exact(Pair index).
Qed.

Theorem restricted_half_dot_observed_body_pair:forall iw tail source_body candidate_body observed source_memory candidate_memory upper,
 observed_half_dot_memory_on_range iw tail source_body candidate_body observed source_memory candidate_memory upper->
 observed_half_dot_memory_body iw tail(restrict_half_dot_callback upper source_body)
   (restrict_half_dot_callback upper candidate_body)(restrict_half_dot_callback upper observed)source_memory candidate_memory.
Proof.
 intros iw tail source_body candidate_body observed source_memory candidate_memory upper Pair
   index source_seed half_seed valid source_result source_final candidate_values candidate_final Source Candidate.
 unfold restrict_half_dot_callback in Source,Candidate|-*.
 destruct(reached_half_dot_indexb upper index)eqn:Reached;[|discriminate].
 eapply Pair;[apply reached_half_dot_indexb_spec;exact Reached|exact Source|exact Candidate].
Qed.

Theorem paired_runtime_observed_half_dot_reached_loops:forall source_fuel candidate_fuel iw tail
 source_body candidate_body observed lower upper source_seed half_seed valid source_memory candidate_memory
 source_values source_final candidate_values candidate_final,
 0<=lower ->
 observed_half_dot_memory_on_range iw tail source_body candidate_body observed source_memory candidate_memory upper->
 run_runtime_for source_fuel iw[FloatingType Binary32]source_body lower upper 1[source_seed]source_memory=
   Returned(source_values,source_final)->
 run_runtime_for candidate_fuel iw[FloatingType Binary16;ScalarType(Integer W1)]candidate_body lower upper 1
   [FloatingBinding(FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]candidate_memory=
   Returned(candidate_values,candidate_final)->
 exists samples source_result half_result result_valid,
 source_values=[source_result] /\source_final=source_memory /\
 candidate_values=[half_result;guarded_dot_flag_binding result_valid] /\candidate_final=candidate_memory /\
 half_dot_fold_trace iw tail source_seed samples source_result /\
 guarded_half_dot_fold_trace iw(FloatingBinding(FloatBits Binary16 half_seed))valid samples half_result result_valid /\
 map fst samples=half_dot_iteration_indices lower(Z.to_nat(upper-lower)) /\
 collect_ordered_half_dot_source source_fuel iw observed lower upper source_seed source_memory=
   Returned(samples,(source_result,source_memory)).
Proof.
 intros source_fuel candidate_fuel iw tail source_body candidate_body observed lower upper source_seed half_seed valid
   source_memory candidate_memory source_values source_final candidate_values candidate_final Lower Pair Source Candidate.
 assert(RestrictedSource:run_runtime_for source_fuel iw[FloatingType Binary32](restrict_half_dot_callback upper source_body)
   lower upper 1[source_seed]source_memory=Returned(source_values,source_final))
   by(rewrite runtime_half_dot_reached_only by exact Lower;exact Source).
 assert(RestrictedCandidate:run_runtime_for candidate_fuel iw[FloatingType Binary16;ScalarType(Integer W1)]
   (restrict_half_dot_callback upper candidate_body)lower upper 1
   [FloatingBinding(FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]candidate_memory=
   Returned(candidate_values,candidate_final))by(rewrite runtime_half_dot_reached_only by exact Lower;exact Candidate).
 destruct(paired_runtime_observed_half_dot_memory_loops source_fuel candidate_fuel iw tail
   (restrict_half_dot_callback upper source_body)(restrict_half_dot_callback upper candidate_body)(restrict_half_dot_callback upper observed)
   lower upper source_seed half_seed valid source_memory candidate_memory source_values source_final candidate_values candidate_final
   (restricted_half_dot_observed_body_pair _ _ _ _ _ _ _ _ Pair)RestrictedSource RestrictedCandidate)
   as(samples&source_result&half_result&result_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices&Collected).
 rewrite observed_half_dot_reached_only in Collected by exact Lower.
 exists samples,source_result,half_result,result_valid;repeat split;assumption.
Qed.

Definition paired_original_memory_on_range(source_body repeated_body:runtime_loop_body)source_memory repeated_memory upper:=
 forall index,0<=index<upper->forall seed source_result source_final repeated_result repeated_final,
 source_body index[seed]source_memory=Returned([source_result],source_final)->
 repeated_body index[seed]repeated_memory=Returned([repeated_result],repeated_final)->
 source_result=repeated_result /\source_final=source_memory /\repeated_final=repeated_memory.

Theorem restricted_original_memory_body_pair:forall source_body repeated_body source_memory repeated_memory upper,
 paired_original_memory_on_range source_body repeated_body source_memory repeated_memory upper->
 paired_original_memory_body(restrict_half_dot_callback upper source_body)(restrict_half_dot_callback upper repeated_body)
   source_memory repeated_memory.
Proof.
 intros source_body repeated_body source_memory repeated_memory upper Pair index seed source_result source_final repeated_result repeated_final Source Repeated.
 unfold restrict_half_dot_callback in Source,Repeated.
 destruct(reached_half_dot_indexb upper index)eqn:Reached;[|discriminate].
 eapply Pair;[apply reached_half_dot_indexb_spec;exact Reached|exact Source|exact Repeated].
Qed.

Theorem paired_runtime_original_reached_recomputation:forall source_fuel repeated_fuel iw source_body repeated_body
 lower upper seed source_memory repeated_memory source_values source_final repeated_values repeated_final,
 0<=lower ->
 paired_original_memory_on_range source_body repeated_body source_memory repeated_memory upper->
 run_runtime_for source_fuel iw[FloatingType Binary32]source_body lower upper 1[seed]source_memory=Returned(source_values,source_final)->
 run_runtime_for repeated_fuel iw[FloatingType Binary32]repeated_body lower upper 1[seed]repeated_memory=Returned(repeated_values,repeated_final)->
 source_values=repeated_values /\source_final=source_memory /\repeated_final=repeated_memory.
Proof.
 intros source_fuel repeated_fuel iw source_body repeated_body lower upper seed source_memory repeated_memory source_values source_final repeated_values repeated_final
 Lower Pair Source Repeated.
 assert(RestrictedSource:run_runtime_for source_fuel iw[FloatingType Binary32](restrict_half_dot_callback upper source_body)
 lower upper 1[seed]source_memory=Returned(source_values,source_final))by(rewrite runtime_half_dot_reached_only by exact Lower;exact Source).
 assert(RestrictedRepeated:run_runtime_for repeated_fuel iw[FloatingType Binary32](restrict_half_dot_callback upper repeated_body)
 lower upper 1[seed]repeated_memory=Returned(repeated_values,repeated_final))by(rewrite runtime_half_dot_reached_only by exact Lower;exact Repeated).
 eapply paired_runtime_original_memory_recomputation;[apply restricted_original_memory_body_pair;exact Pair|exact RestrictedSource|exact RestrictedRepeated].
Qed.

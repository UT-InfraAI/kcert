(** Observe the first result of a completed typed region without changing its
    executed prefix. Additional bookkeeping carries do not change that value. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Analyses.halfdot Require Import GuardedHalfDotTailExecution.
Import ListNotations.

Theorem completed_first_yield_projection:forall instructions fuel iw cfg context ty types result results
 environment memory values final,
 eval_region_in_context fuel iw cfg context YieldExit(ty::types)
   (fold_right RegionDo(RegionEnd YieldExit(result::results))instructions)environment memory=Returned(values,final)->
 exists value following,
 values=value::following/\
 eval_region_in_context fuel iw cfg context YieldExit[ty]
   (fold_right RegionDo(RegionEnd YieldExit[result])instructions)environment memory=Returned([value],final).
Proof.
 intros instructions fuel iw cfg context ty types result results environment memory values final Run.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run)as Types.
 destruct values as[|value following];cbn[runtime_arguments_check]in Types;[discriminate|].
 apply Bool.andb_true_iff in Types as[ValueType RestTypes].
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)
   as[remaining[after[written[Prefix End]]]].
 destruct(completed_yield_lookup _ _ _ _ _ _ _ _ _ _ End)as[Positive[Bindings Final]];subst written.
 destruct(lookup_bindings_at_index _ _ _ 0%nat result Bindings eq_refl)as[selected[Selected Known]].
 cbn[nth_error]in Selected;injection Selected as <-.
 assert(Context:check_execution_context iw context=Returned tt).
 { destruct remaining as[|remaining];[lia|];cbn[eval_region_in_context]in End.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Checked;
   cbn[bind_execution]in End;try discriminate;reflexivity. }
 exists value,following;split;[reflexivity|].
 rewrite region_prefix_execution,Prefix;cbn[bind_execution].
 eapply typed_singleton_yield;[exact Positive|exact Context|exact Known|].
 cbn[runtime_arguments_check];rewrite ValueType;reflexivity.
Qed.

Theorem completed_bookkeeping_yield:forall instructions fuel iw cfg context ty bookkeeping_type result bookkeeping
 environment memory values final held,
 environment bookkeeping=Some held->
 eval_region_in_context fuel iw cfg context YieldExit[ty;bookkeeping_type]
   (fold_right RegionDo(RegionEnd YieldExit[result;bookkeeping])instructions)environment memory=Returned(values,final)->
 exists value,
 values=[value;held]/\
 eval_region_in_context fuel iw cfg context YieldExit[ty]
   (fold_right RegionDo(RegionEnd YieldExit[result])instructions)environment memory=Returned([value],final).
Proof.
 intros instructions fuel iw cfg context ty bookkeeping_type result bookkeeping environment memory values final held Known Run.
 destruct(completed_first_yield_projection instructions fuel iw cfg context ty[bookkeeping_type]result[bookkeeping]
   environment memory values final Run)as[value[following[Values Projected]]].
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[after[written[Prefix End]]]].
 destruct(yield_two_returned remaining iw cfg context[ty;bookkeeping_type]result bookkeeping after written values final End)
   as[one[two[One[Two[Returned Memory]]]]].
 assert(Kept:after bookkeeping=Some held)by(eapply instruction_prefix_preserves_existing;[exact Prefix|exact Known]).
 assert(two=held)by congruence;subst two.
 rewrite Values in Returned;injection Returned as Head Tail;subst one following.
 exists value;auto.
Qed.

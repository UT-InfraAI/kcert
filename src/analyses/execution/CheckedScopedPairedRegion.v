(** Finite scope facts construct the bindings used by paired original regions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence readonly.ReadonlyRegion execution.ScopedRegionChecks execution.ScopedPairedRegion execution.RuntimeResultReadFrames.
Import ListNotations.
Open Scope Z_scope.
Definition scoped_pair_checksb bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body:=
 scoped_application_checksb bound condition first_arguments first_input_types first_results first_types first_body&&
 scoped_application_checksb bound condition second_arguments second_input_types second_results second_types second_body&&
 result_ids_disjointb second_results first_results.
Record checked_scoped_pair bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body:={
 scoped_pair_checked:scoped_pair_checksb bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body=true
}.
Definition certify_scoped_pair bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body:
 option(checked_scoped_pair bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body).
Proof.
 destruct(scoped_pair_checksb bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body)eqn:Checked;
 [exact(Some{|scoped_pair_checked:=Checked|})|exact None].
Defined.
Theorem checked_scoped_pair_complete:forall fuel bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 first_parent first_local second_parent second_local candidate_parent memory
 first_values first_output first_final second_values second_output second_final,
 scoped_pair_checksb bound condition
 first_arguments first_input_types first_results first_types first_body
 second_arguments second_input_types second_results second_types second_body=true->
 check_execution_context iw context=Returned tt->
 environments_agree_below bound first_parent candidate_parent->environments_agree_below bound second_parent candidate_parent->
 bind_runtime_values first_parent first_arguments first_values=Returned first_local->
 bind_runtime_values second_parent second_arguments second_values=Returned second_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1)->
 lookup_bindings candidate_parent first_operands=Returned first_values->lookup_bindings candidate_parent second_operands=Returned second_values->
 runtime_arguments_check iw first_input_types first_values=true->runtime_arguments_check iw second_input_types second_values=true->
 (forall id,In id(first_results++second_results)->candidate_parent id=None)->
 eval_region_in_context fuel iw cfg context YieldExit first_types first_body first_local memory=Returned(first_output,first_final)->
 eval_region_in_context fuel iw cfg context YieldExit second_types second_body second_local memory=Returned(second_output,second_final)->
 eval_region_in_context(S(S(S fuel)))iw cfg context YieldExit(first_types++second_types)
 (scoped_paired_region condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback)
 candidate_parent memory=Returned(first_output++second_output,memory).
Proof.
 intros fuel bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 first_parent first_local second_parent second_local candidate_parent memory first_values first_output first_final second_values second_output second_final
 Checked Context FirstAgree SecondAgree FirstBind SecondBind Condition FirstLookup SecondLookup FirstTypes SecondTypes Fresh FirstRun SecondRun.
 unfold scoped_pair_checksb in Checked;apply Bool.andb_true_iff in Checked as[Both Disjoint];apply Bool.andb_true_iff in Both as[FirstCheck SecondCheck].
 destruct(scoped_application_checks_sound _ _ _ _ _ _ _ FirstCheck)
 as[FirstIds[FirstArity[FirstUnique[FirstBody[FirstReadonly[FirstCondition[FirstFresh[FirstResultsUnique[FirstResultArity FirstExcluded]]]]]]]]].
 destruct(scoped_application_checks_sound _ _ _ _ _ _ _ SecondCheck)
 as[SecondIds[SecondArity[SecondUnique[SecondBody[SecondReadonly[SecondCondition[SecondFresh[SecondResultsUnique[SecondResultArity SecondExcluded]]]]]]]]].
 assert(FirstMemory:first_final=memory)by(eapply readonly_region_memory;[exact FirstReadonly|exact FirstRun]).
 assert(SecondMemory:second_final=memory)by(eapply readonly_region_memory;[exact SecondReadonly|exact SecondRun]).
 subst first_final second_final.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ FirstRun)as FirstOutputTypes.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ SecondRun)as SecondOutputTypes.
 assert(FirstLength:length first_results=length first_output).
 { rewrite FirstResultArity;eapply runtime_arguments_length;exact FirstOutputTypes. }
 destruct(runtime_fresh_results_complete first_results candidate_parent first_output FirstResultsUnique
 ltac:(intros id Member;apply Fresh;apply in_or_app;left;exact Member)FirstLength)as[middle FirstResults].
 assert(SecondLength:length second_results=length second_output).
 { rewrite SecondResultArity;eapply runtime_arguments_length;exact SecondOutputTypes. }
 assert(SecondAbsent:forall id,In id second_results->middle id=None).
 { intros id Member;rewrite(bind_runtime_values_frame _ _ _ _ _ FirstResults
    ltac:(eapply result_ids_disjointb_sound;[exact Disjoint|exact Member])).
   apply Fresh;apply in_or_app;right;exact Member. }
 destruct(runtime_fresh_results_complete second_results middle second_output SecondResultsUnique SecondAbsent SecondLength)as[after SecondResults].
 exact(scoped_pair_actual_execution fuel bound iw cfg context condition
 first_arguments first_input_types first_operands first_results first_types first_body first_fallback
 second_arguments second_input_types second_operands second_results second_types second_body second_fallback
 first_parent first_local second_parent second_local candidate_parent middle after memory
 first_values first_output second_values second_output
 Context FirstAgree SecondAgree FirstIds SecondIds FirstBody SecondBody FirstBind SecondBind
 Condition FirstLookup SecondLookup FirstTypes SecondTypes FirstRun SecondRun FirstFresh FirstResults SecondResults).
Qed.

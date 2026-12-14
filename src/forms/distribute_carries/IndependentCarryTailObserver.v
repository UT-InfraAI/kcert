(** The actual static tail yields its typed partial vector. Checked prefix
    facts are transported to the completed original run, including its nested
    word loops. Neither results nor an equivalent execution are supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValuePrefix.
From Kcert.Analyses.prefix Require Import StructuredPrefixSuccessfulFacts.
From Kcert.Forms.distribute_carries Require Import ActualCarryTailProjection.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution CarryOutputSource CarryOutputDecode.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualTailObserver.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable facts:admission_facts.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let types:=repeat(FloatingType Binary32)(List.length ids).
Record checked_independent_tail_observer:={
 independent_tail_prefix:checked_contextual_value_prefix(source_contract_index target)serial_launch_shape facts(carry_column_tail column);
 independent_tail_result_check:admission_runtime_operands_check(contextual_prefix_facts _ _ _ _ independent_tail_prefix)ids types=true
}.
Definition certify_independent_tail_observer:option checked_independent_tail_observer.
Proof.
 destruct(certify_contextual_value_prefix(source_contract_index target)serial_launch_shape facts(carry_column_tail column))as[Prefix|];[|exact None].
 destruct(admission_runtime_operands_check(contextual_prefix_facts _ _ _ _ Prefix)ids types)eqn:Results;[|exact None].
 exact(Some{|independent_tail_prefix:=Prefix;independent_tail_result_check:=Results|}).
Defined.
Theorem checked_actual_independent_tail_observer:forall(checked:checked_independent_tail_observer)
 cfg base environment memory fuel remaining after final,
 check_execution_context(source_contract_index target)(carry_serial_context target)=Returned tt->
 admission_environment_models(source_contract_index target)cfg(execution_access_context(carry_serial_context target))base facts environment->
 memory_initialized_extension base memory->(0<remaining)%nat->
 eval_instruction_prefix fuel(source_contract_index target)cfg(carry_serial_context target)(carry_column_tail column)environment memory=
   Returned(remaining,(after,final))->
 exists values,lookup_bindings after ids=Returned values/\runtime_arguments_check(source_contract_index target)types values=true/\
 eval_region_in_context fuel(source_contract_index target)cfg(carry_serial_context target)YieldExit types
   (fold_right RegionDo(RegionEnd YieldExit ids)(carry_column_tail column))environment memory=Returned(values,final).
Proof.
 intros checked cfg base environment memory fuel remaining after final Context Models Initialized Positive Actual.
 assert(Scope:launch_context_scope serial_launch_shape(carry_serial_context target)).
 { unfold launch_context_scope,carry_serial_context;do 2 eexists;split;reflexivity. }
 destruct(contextual_value_prefix_facts_after_success _ _ _ _(independent_tail_prefix checked)
   cfg(carry_serial_context target)base environment memory fuel remaining after final Scope Context Models Initialized Actual)
   as[After Extension].
 eapply admitted_actual_tail_yield;[exact Context|exact Positive|exact Actual|exact(independent_tail_result_check checked)|exact After].
Qed.
End ActualTailObserver.

End OutputProfile.

(** The compiler's finite source reference and input separation recover the
    immutable operand observer when the lazy original fallback executes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts execution.RuntimeResultReadFrames execution.StructuredBindingFrame correspondence.OriginalPrefixCallerProjection memory.DirectParameterReadFraming execution.IterationControl readonly.ReadonlyRegion admission.AdmissionCertificate.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory OriginalOperandLocalStep.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Record checked_original_fallback_transport iw facts induction carry upper form parameters schema output:={
 fallback_operand_reference:checked_half_dot_reference iw facts induction carry upper form;
 fallback_operand_carry_excluded:result_ids_disjointb(original_operand_entry_ids form)[carry;carry]=true;
 fallback_operand_separated:direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form)=true
}.
Definition certify_original_fallback_transport(rules:list admission_rule)iw facts induction carry upper form parameters schema output:
 option(checked_original_fallback_transport iw facts induction carry upper form parameters schema output).
Proof.
 destruct(certify_half_dot_reference rules iw facts induction carry upper form)as[reference|];[|exact None].
 destruct(result_ids_disjointb(original_operand_entry_ids form)[carry;carry])eqn:Excluded;[|exact None].
 destruct(direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form))eqn:Separated;[|exact None].
 exact(Some{|fallback_operand_reference:=reference;fallback_operand_carry_excluded:=Excluded;fallback_operand_separated:=Separated|}).
Defined.
Theorem actual_checked_fallback_operand_observer_identity_from_admitted_memory:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)admitted_memory facts source_parent->0<=index<upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction carry index source_memory=Returned source_pair->
 observe_original_half_dot_operands form candidate_fuel iw cfg candidate_context candidate_parent induction carry index candidate_memory=Returned candidate_pair->
 candidate_pair=source_pair.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots
 Caller Parameters SourceContext CandidateContext Models Range Agree Output Slots Headers Frame Source Candidate.
 set(reference:=fallback_operand_reference _ _ _ _ _ _ _ _ _ checked).
 destruct(admitted_half_dot_reference_state _ _ _ _ _ _ reference cfg source_context admitted_memory source_parent index Models Range)
 as[source_iter[SourceBind SourceModels]].
 change(bind_runtime_values source_parent[induction;carry][ScalarBinding(make_bits iw Index index);source_half_dot_zero]=Returned source_iter)in SourceBind.
 unfold observe_original_half_dot_operands in Source,Candidate;rewrite SourceBind in Source;cbn[bind_execution]in Source.
 destruct(bind_runtime_values candidate_parent[induction;carry][ScalarBinding(make_bits iw Index index);source_half_dot_zero])
 as[candidate_iter|reason| |reason|reason]eqn:CandidateBind;cbn[bind_execution]in Candidate;try discriminate.
 assert(Iteration:environments_agree_on(original_operand_entry_ids form)source_iter candidate_iter).
 { eapply paired_runtime_head_readset with(head:=induction)(first_ids:=[carry])(second_ids:=[carry]);
   [exact Agree|intros id Member;eapply result_ids_disjointb_sound;[exact(fallback_operand_carry_excluded _ _ _ _ _ _ _ _ _ checked)|exact Member]|exact SourceBind|exact CandidateBind]. }
 assert(Live:environments_agree_on(original_operand_live_ids form)source_iter candidate_iter).
 { intros id Member;apply Iteration;apply in_or_app;left;exact Member. }
 assert(Fresh:prefix_results_fresh(half_dot_prefix form)candidate_iter).
 { intros id Member;rewrite <-(Iteration id ltac:(apply in_or_app;right;exact Member)).
   eapply admitted_readonly_prefix_results_fresh;
   [exact SourceModels|exact(reference_results_absent _ _ _ _ _ _ reference)|exact Member]. }
 assert(IterParameters:parameter_environment parameters values source_iter).
 { eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact SourceBind|exact Parameters]. }
 unfold observe_half_dot_operand_region in Source,Candidate.
 destruct(eval_instruction_prefix source_fuel iw cfg source_context(half_dot_prefix form)source_iter source_memory)
 as[[remaining[operands state]]|reason| |reason|reason]eqn:SourcePrefix;cbn[bind_execution]in Source;try discriminate.
 destruct(operands(half_dot_left(half_dot_suffix form)))as[left|]eqn:Left;[|discriminate].
 destruct(operands(half_dot_right(half_dot_suffix form)))as[right|]eqn:Right;[|discriminate].
 inversion Source;subst source_pair.
 destruct(checked_original_prefix_owned_projection_transport iw cfg signature schema values entries parameters
 (half_dot_prefix form)source_iter candidate_iter source_memory candidate_memory
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]source_fuel source_context candidate_context remaining operands state
 output output_view slots Caller IterParameters(reference_prefix_supported _ _ _ _ _ _ reference)SourceContext CandidateContext Live Fresh Output
 (fallback_operand_separated _ _ _ _ _ _ _ _ _ checked)Slots Headers Frame SourcePrefix)
 as[SourceFrame[after[Replayed After]]].
 destruct(eval_instruction_prefix candidate_fuel iw cfg candidate_context(half_dot_prefix form)candidate_iter candidate_memory)
 as[[actual_remaining[actual_operands actual_state]]|reason| |reason|reason]eqn:ActualPrefix;cbn[bind_execution]in Candidate;try discriminate.
 destruct(readonly_prefix_checkb_sound _ (reference_prefix_supported _ _ _ _ _ _ reference))as[Supported Rest].
 destruct(readonly_prefix_success_distinct_fuel(half_dot_prefix form)source_fuel candidate_fuel iw cfg candidate_context candidate_iter candidate_memory
 remaining after candidate_memory actual_remaining actual_operands actual_state Supported Replayed ActualPrefix)as[Same State].
 subst actual_operands actual_state.
 assert(ActualLeft:after(half_dot_left(half_dot_suffix form))=Some left).
 { rewrite <-(After (half_dot_left(half_dot_suffix form)) ltac:(left;reflexivity));exact Left. }
 assert(ActualRight:after(half_dot_right(half_dot_suffix form))=Some right).
 { rewrite <-(After (half_dot_right(half_dot_suffix form)) ltac:(right;left;reflexivity));exact Right. }
 rewrite ActualLeft,ActualRight in Candidate;inversion Candidate;reflexivity.
Qed.
Theorem actual_checked_fallback_collector_identity_from_admitted_memory:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)admitted_memory facts source_parent->0<=lower->lower+Z.of_nat count<=upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes count form source_fuel iw cfg source_context source_parent induction carry lower source_memory=Returned source_samples->
 collect_original_half_dot_operand_prefixes count form candidate_fuel iw cfg candidate_context candidate_parent induction carry lower candidate_memory=Returned candidate_samples->
 candidate_samples=source_samples.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context lower count.
 revert lower;induction count as[|count IH];intros lower source_fuel candidate_fuel source_samples candidate_samples output_view slots
 Caller Parameters SourceContext CandidateContext Models Lower Upper Agree Output Slots Headers Frame Source Candidate.
 - cbn[collect_original_half_dot_operand_prefixes]in Source,Candidate;inversion Source;inversion Candidate;reflexivity.
 - cbn[collect_original_half_dot_operand_prefixes]in Source,Candidate.
   destruct(observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction carry lower source_memory)
   as[source_pair|reason| |reason|reason]eqn:SourcePair;cbn[bind_execution]in Source;try discriminate.
   destruct(observe_original_half_dot_operands form candidate_fuel iw cfg candidate_context candidate_parent induction carry lower candidate_memory)
   as[candidate_pair|reason| |reason|reason]eqn:CandidatePair;cbn[bind_execution]in Candidate;try discriminate.
   assert(Pair:candidate_pair=source_pair).
   { eapply actual_checked_fallback_operand_observer_identity_from_admitted_memory;
     [exact checked|exact Caller|exact Parameters|exact SourceContext|exact CandidateContext|exact Models| |exact Agree|exact Output|exact Slots|exact Headers|exact Frame|exact SourcePair|exact CandidatePair].
     rewrite Nat2Z.inj_succ in Upper;lia. }
   destruct(collect_original_half_dot_operand_prefixes count form source_fuel iw cfg source_context source_parent induction carry(lower+1)source_memory)
   as[source_tail|reason| |reason|reason]eqn:SourceTail;cbn[bind_execution]in Source;try discriminate.
   destruct(collect_original_half_dot_operand_prefixes count form candidate_fuel iw cfg candidate_context candidate_parent induction carry(lower+1)candidate_memory)
   as[candidate_tail|reason| |reason|reason]eqn:CandidateTail;cbn[bind_execution]in Candidate;try discriminate.
   assert(Tail:candidate_tail=source_tail).
   { eapply(IH(lower+1)source_fuel candidate_fuel source_tail candidate_tail output_view slots);[exact Caller|exact Parameters|exact SourceContext|exact CandidateContext|exact Models|lia| |exact Agree|exact Output|exact Slots|exact Headers|exact Frame|exact SourceTail|exact CandidateTail].
     rewrite Nat2Z.inj_succ in Upper;lia. }
   inversion Source;inversion Candidate;subst;reflexivity.
Qed.

(** The admission facts may model the source memory or the caller allocation listing. *)
Theorem actual_checked_fallback_operand_observer_identity:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)source_memory facts source_parent->0<=index<upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction carry index source_memory=Returned source_pair->
 observe_original_half_dot_operands form candidate_fuel iw cfg candidate_context candidate_parent induction carry index candidate_memory=Returned candidate_pair->
 candidate_pair=source_pair.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots.
 exact(actual_checked_fallback_operand_observer_identity_from_admitted_memory iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots).
Qed.
Theorem actual_checked_fallback_collector_identity:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)source_memory facts source_parent->0<=lower->lower+Z.of_nat count<=upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes count form source_fuel iw cfg source_context source_parent induction carry lower source_memory=Returned source_samples->
 collect_original_half_dot_operand_prefixes count form candidate_fuel iw cfg candidate_context candidate_parent induction carry lower candidate_memory=Returned candidate_samples->
 candidate_samples=source_samples.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots.
 exact(actual_checked_fallback_collector_identity_from_admitted_memory iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots).
Qed.
Theorem actual_checked_fallback_operand_observer_identity_from_initial_base:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->0<=index<upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction carry index source_memory=Returned source_pair->
 observe_original_half_dot_operands form candidate_fuel iw cfg candidate_context candidate_parent induction carry index candidate_memory=Returned candidate_pair->
 candidate_pair=source_pair.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots.
 exact(actual_checked_fallback_operand_observer_identity_from_admitted_memory iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent (listed_memory entries) source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel source_pair candidate_pair output_view slots).
Qed.
Theorem actual_checked_fallback_collector_identity_from_initial_base:forall iw cfg signature schema values entries parameters facts induction carry upper form output
 (checked:checked_original_fallback_transport iw facts induction carry upper form parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->0<=lower->lower+Z.of_nat count<=upper->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes count form source_fuel iw cfg source_context source_parent induction carry lower source_memory=Returned source_samples->
 collect_original_half_dot_operand_prefixes count form candidate_fuel iw cfg candidate_context candidate_parent induction carry lower candidate_memory=Returned candidate_samples->
 candidate_samples=source_samples.
Proof.
 intros iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots.
 exact(actual_checked_fallback_collector_identity_from_admitted_memory iw cfg signature schema values entries parameters facts induction carry upper form output checked
 source_parent candidate_parent (listed_memory entries) source_memory candidate_memory source_context candidate_context lower count source_fuel candidate_fuel source_samples candidate_samples output_view slots).
Qed.

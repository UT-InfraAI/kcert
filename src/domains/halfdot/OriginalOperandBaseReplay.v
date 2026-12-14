(** Initial source admission and actual source input framing recover raw half
    operands after earlier output stores. The proof replays only the checked
    readonly prefix; output initialization can change between iterations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import HalfDotPrefixAdmission.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames execution.StructuredBindingFrame correspondence.OriginalPrefixCallerProjection memory.DirectParameterReadFraming execution.IterationControl readonly.ReadonlyRegion admission.AdmissionCertificate.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_original_operand_pair_raw_from_initial_base:forall iw cfg signature schema values entries parameters
 facts induction upper form ids output(checked:checked_original_operand_local_transport iw facts induction upper form ids parameters schema output)
 source_parent source_memory source_context index source_fuel pair output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->0<=index<upper->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries(listed_memory entries))->
 memory_framing slots source_memory(owned_caller_projection entries(listed_memory entries))->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))index source_memory=Returned pair->
 exists left right,pair=(FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right)).
Proof.
 intros iw cfg signature schema values entries parameters facts induction upper form ids output checked source_parent source_memory source_context index source_fuel pair output_view slots
 Caller Parameters Context Models Range Output Slots Headers Frame Observed.
 set(reference:=original_operand_reference _ _ _ _ _ _ _ _ _ checked).
 destruct(admitted_half_dot_reference_state _ _ _ _ _ _ reference cfg source_context(listed_memory entries)source_parent index Models Range)
 as[source_iter[Bound IterModels]].
 change(bind_runtime_values source_parent[induction;half_dot_carry(half_dot_suffix form)]
 [ScalarBinding(make_bits iw Index index);source_half_dot_zero]=Returned source_iter)in Bound.
 assert(IterParameters:parameter_environment parameters values source_iter).
 { eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Bound|exact Parameters]. }
 assert(Fresh:prefix_results_fresh(half_dot_prefix form)source_iter).
 { eapply admitted_readonly_prefix_results_fresh;
 [exact IterModels|exact(reference_results_absent _ _ _ _ _ _ reference)]. }
 unfold observe_original_half_dot_operands in Observed;rewrite Bound in Observed;cbn[bind_execution]in Observed.
 unfold observe_half_dot_operand_region in Observed.
 destruct(eval_instruction_prefix source_fuel iw cfg source_context(half_dot_prefix form)source_iter source_memory)
 as[[remaining[operands state]]|reason| |reason|reason]eqn:Prefix;cbn[bind_execution]in Observed;try discriminate.
 destruct(operands(half_dot_left(half_dot_suffix form)))as[lhs|]eqn:Left;[|discriminate].
 destruct(operands(half_dot_right(half_dot_suffix form)))as[rhs|]eqn:Right;[|discriminate].
 inversion Observed;subst pair.
 destruct(checked_original_prefix_owned_projection_transport iw cfg signature schema values entries parameters
 (half_dot_prefix form)source_iter source_iter source_memory(listed_memory entries)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]source_fuel source_context source_context remaining operands state
 output output_view slots Caller IterParameters(reference_prefix_supported _ _ _ _ _ _ reference)Context Context
 ltac:(intros id Member;reflexivity)Fresh Output(original_operand_separated _ _ _ _ _ _ _ _ _ checked)Slots Headers Frame Prefix)
 as[Unchanged[replayed[Replay Agree]]].
 pose proof(admitted_readonly_half_prefix_raw iw(reference_body_facts _ _ _ _ _ _ reference)form
 (reference_prefix _ _ _ _ _ _ reference)source_fuel cfg source_context(listed_memory entries)source_iter(listed_memory entries)
 (reference_left_half _ _ _ _ _ _ reference)(reference_right_half _ _ _ _ _ _ reference)Context IterModels
 (memory_initialized_extension_refl(listed_memory entries)))as Raw.
 destruct(Raw remaining replayed Replay)as[left[right[ReplayLeft ReplayRight]]].
 assert(ActualLeft:lhs=FloatingBinding(FloatBits Binary16 left)).
 { pose proof(Agree(half_dot_left(half_dot_suffix form))ltac:(left;reflexivity))as Same;rewrite Left,ReplayLeft in Same;inversion Same;reflexivity. }
 assert(ActualRight:rhs=FloatingBinding(FloatBits Binary16 right)).
 { pose proof(Agree(half_dot_right(half_dot_suffix form))ltac:(right;left;reflexivity))as Same;rewrite Right,ReplayRight in Same;inversion Same;reflexivity. }
 subst lhs rhs;exists left,right;reflexivity.
Qed.

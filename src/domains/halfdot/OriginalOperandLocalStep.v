(** Candidate local arithmetic uses operand bits from the actual immutable
    source observation. Original input separation and caller projection derive
    the owned-memory read frame. Candidate and source fuel may differ. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref FiniteMemory AddressBinding MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotSourceContextTrace prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts execution.RuntimeResultReadFrames execution.StructuredBindingFrame correspondence.OriginalPrefixCallerProjection memory.DirectParameterReadFraming readonly.ReadonlyGlobalPrefixContext halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotLoopCoupling halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import execution.IterationControl.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
(** Readonly prefix replay from the source to the candidate context. Each caller
    derives it from its own memory relation. *)
Definition readonly_operand_prefix_transport fuel iw cfg source_context candidate_context instructions
 first second source candidate observations:=
 forall remaining local final,
 eval_instruction_prefix fuel iw cfg source_context instructions first source=Returned(remaining,(local,final))->
 final=source/\exists after,
 eval_instruction_prefix fuel iw cfg candidate_context instructions second candidate=Returned(remaining,(after,candidate))/\
 environments_agree_on observations local after.
Definition original_operand_live_ids form:=readonly_prefix_required_ids(half_dot_prefix form)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)].
(** Transport for every iteration environment admitted by the operand reference. *)
Definition operand_prefix_transport_provider parameters values form fuel iw cfg source_context candidate_context source_memory candidate_memory:=
 forall source_iter candidate_iter,
 parameter_environment parameters values source_iter->
 environments_agree_on(original_operand_live_ids form)source_iter candidate_iter->
 prefix_results_fresh(half_dot_prefix form)candidate_iter->
 readonly_operand_prefix_transport fuel iw cfg source_context candidate_context(half_dot_prefix form)source_iter candidate_iter
 source_memory candidate_memory[half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)].
Theorem owned_projection_operand_prefix_transport:forall iw cfg signature schema values entries parameters
 form fuel source_context candidate_context source_memory candidate_memory output output_view slots,
 input_contract_valid iw cfg signature schema values entries->readonly_prefix_checkb(half_dot_prefix form)=true->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 argument_view values output=Some output_view->direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form)=true->
 (forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 operand_prefix_transport_provider parameters values form fuel iw cfg source_context candidate_context source_memory candidate_memory.
Proof.
 intros iw cfg signature schema values entries parameters form fuel source_context candidate_context source_memory candidate_memory output output_view slots
 Caller PrefixChecked SourceContext CandidateContext Output Separated Slots Headers Memory
 source_iter candidate_iter Parameters Agree Fresh remaining local final SourcePrefix.
 exact(checked_original_prefix_owned_projection_transport iw cfg signature schema values entries parameters
 (half_dot_prefix form)source_iter candidate_iter source_memory candidate_memory
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]fuel source_context candidate_context remaining local final
 output output_view slots Caller Parameters PrefixChecked SourceContext CandidateContext Agree Fresh Output Separated Slots Headers Memory SourcePrefix).
Qed.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=product_cap)).
Local Notation local_fp32_tail_execution_step := (local_fp32_tail_execution_step (product_cap:=product_cap)).
Theorem actual_original_candidate_iteration_readset:forall iw form ids original candidate induction index seed valid source_iter candidate_iter,
 environments_agree_on(original_operand_live_ids form)original candidate->
 result_ids_disjointb(original_operand_live_ids form)
 [half_dot_carry(half_dot_suffix form);half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]=true->
 bind_runtime_values original[induction;half_dot_carry(half_dot_suffix form)]
 [ScalarBinding(make_bits iw Index index);source_half_dot_zero]=Returned source_iter->
 bind_runtime_values candidate[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding valid]=Returned candidate_iter->
 environments_agree_on(original_operand_live_ids form)source_iter candidate_iter.
Proof.
 intros iw form ids original candidate induction index seed valid source_iter candidate_iter Agree Excluded Source Candidate.
 eapply paired_runtime_head_readset with(head:=induction)(first_ids:=[half_dot_carry(half_dot_suffix form)])
 (second_ids:=[half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]);
 [exact Agree|intros id Member;eapply result_ids_disjointb_sound;[exact Excluded|exact Member]|exact Source|exact Candidate].
Qed.
Theorem actual_original_operands_local_fp32_step_from_transport:forall iw cfg
 form ids source_parent candidate_iter source_fuel candidate_fuel source_context candidate_context source_memory candidate_memory
 induction index source_iter left right seed valid returned final,
 readonly_prefix_checkb(half_dot_prefix form)=true->
 readonly_operand_prefix_transport source_fuel iw cfg source_context candidate_context(half_dot_prefix form)source_iter candidate_iter
 source_memory candidate_memory[half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]->
 bind_runtime_values source_parent[induction;half_dot_carry(half_dot_suffix form)]
 [ScalarBinding(make_bits iw Index index);source_half_dot_zero]=Returned source_iter->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))index source_memory=
 Returned(FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right))->
 half_dot_tail_check(half_dot_suffix form)=true->
 candidate_iter(half_dot_carry(half_dot_suffix form))=Some seed->
 candidate_iter(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid)->
 candidate_iter(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 candidate_iter(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit local_fp32_types(local_fp32_form_region form ids)candidate_iter candidate_memory=Returned(returned,final)->
 exists product result next_valid,returned=[result;guarded_dot_flag_binding next_valid]/\final=candidate_memory/\
 local_fp32_step_trace iw seed valid(FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))product result next_valid.
Proof.
 intros iw cfg form ids source_parent candidate_iter source_fuel candidate_fuel
 source_context candidate_context source_memory candidate_memory induction index source_iter left right seed valid returned final
 PrefixChecked Transport SourceBind Observed Checked Carry Valid Negative Positive Candidate.
 unfold observe_original_half_dot_operands in Observed;rewrite SourceBind in Observed;cbn[bind_execution]in Observed.
 unfold observe_half_dot_operand_region in Observed.
 destruct(eval_instruction_prefix source_fuel iw cfg source_context(half_dot_prefix form)source_iter source_memory)
 as[[remaining[operands state]]|reason| |reason|reason]eqn:SourcePrefix;cbn[bind_execution]in Observed;try discriminate.
 destruct(operands(half_dot_left(half_dot_suffix form)))as[lhs|]eqn:Left;[|discriminate].
 destruct(operands(half_dot_right(half_dot_suffix form)))as[rhs|]eqn:Right;[|discriminate].
 inversion Observed;subst lhs rhs.
 destruct(Transport remaining operands state SourcePrefix)as[SourceFrame[after[Replayed After]]].
 assert(ActualLeft:after(half_dot_left(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 left))).
 { rewrite <-(After (half_dot_left(half_dot_suffix form)) ltac:(left;reflexivity));exact Left. }
 assert(ActualRight:after(half_dot_right(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 right))).
 { rewrite <-(After (half_dot_right(half_dot_suffix form)) ltac:(right;left;reflexivity));exact Right. }
 unfold local_fp32_form_region in Candidate.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Candidate)as(actual_remaining&actual_operands&actual_state&ActualPrefix&Tail).
 destruct(readonly_prefix_checkb_sound _ PrefixChecked)as[Supported Rest].
 destruct(readonly_prefix_success_distinct_fuel(half_dot_prefix form)source_fuel candidate_fuel iw cfg candidate_context candidate_iter candidate_memory
 remaining after candidate_memory actual_remaining actual_operands actual_state Supported Replayed ActualPrefix)as[Same State].
 subst actual_operands actual_state.
 eapply local_fp32_tail_execution_step;
 [exact Checked|exact ActualLeft|exact ActualRight|eapply instruction_prefix_preserves_existing;[exact Replayed|exact Carry]|
 eapply instruction_prefix_preserves_existing;[exact Replayed|exact Valid]|
 eapply instruction_prefix_preserves_existing;[exact Replayed|exact Negative]|
 eapply instruction_prefix_preserves_existing;[exact Replayed|exact Positive]|exact Tail].
Qed.
Theorem actual_original_operands_local_fp32_step:forall iw cfg signature schema values entries parameters
 form ids source_parent candidate_iter source_fuel candidate_fuel source_context candidate_context source_memory candidate_memory
 induction index source_iter left right seed valid returned final output output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_iter->
 readonly_prefix_checkb(half_dot_prefix form)=true->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 environments_agree_on(original_operand_live_ids form)source_iter candidate_iter->prefix_results_fresh(half_dot_prefix form)candidate_iter->
 argument_view values output=Some output_view->direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form)=true->
 (forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 bind_runtime_values source_parent[induction;half_dot_carry(half_dot_suffix form)]
 [ScalarBinding(make_bits iw Index index);source_half_dot_zero]=Returned source_iter->
 observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))index source_memory=
 Returned(FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right))->
 half_dot_tail_check(half_dot_suffix form)=true->
 candidate_iter(half_dot_carry(half_dot_suffix form))=Some seed->
 candidate_iter(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid)->
 candidate_iter(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 candidate_iter(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit local_fp32_types(local_fp32_form_region form ids)candidate_iter candidate_memory=Returned(returned,final)->
 exists product result next_valid,returned=[result;guarded_dot_flag_binding next_valid]/\final=candidate_memory/\
 local_fp32_step_trace iw seed valid(FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))product result next_valid.
Proof.
 intros iw cfg signature schema values entries parameters form ids source_parent candidate_iter source_fuel candidate_fuel
 source_context candidate_context source_memory candidate_memory induction index source_iter left right seed valid returned final output output_view slots
 Caller Parameters PrefixChecked SourceContext CandidateContext Agree Fresh Output Separated Slots Headers Memory.
 apply actual_original_operands_local_fp32_step_from_transport;[exact PrefixChecked|].
 exact(owned_projection_operand_prefix_transport iw cfg signature schema values entries parameters form source_fuel source_context candidate_context
 source_memory candidate_memory output output_view slots Caller PrefixChecked SourceContext CandidateContext Output Separated Slots Headers Memory
 source_iter candidate_iter Parameters Agree Fresh).
Qed.

End CapacityProductCap.

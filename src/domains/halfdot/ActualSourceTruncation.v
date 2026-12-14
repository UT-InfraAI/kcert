(** Actual source truncation comes from the reached instruction prefix.
    The Store16 value is the value this exact prefix produced. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_truncation_prefix_matches_existing_store_binding:forall iw cfg context fuel env memory truncated result postfix remaining local final value raw,
 env result=Some value->
 eval_instruction_prefix fuel iw cfg context(FloatingInstruction truncated(FloatTruncate NearestEven)[result]::postfix)
 env memory=Returned(remaining,(local,final))->
 local truncated=Some(FloatingBinding(FloatBits Binary16 raw))->
 eval_floating iw(FloatTruncate NearestEven)[value]=Returned(FloatingBinding(FloatBits Binary16 raw)).
Proof.
 intros iw cfg context fuel env memory truncated result postfix remaining local final value raw Source Prefix StoreValue.
 cbn[eval_instruction_prefix]in Prefix.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Prefix;try discriminate.
 destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (FloatingInstruction truncated(FloatTruncate NearestEven)[result])env memory)
 as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Prefix;try discriminate.
 destruct(floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step)
 as[Unchanged[args[half[Lookup[Truncate[Bound[Known Typed]]]]]]].
 cbn[lookup_bindings]in Lookup;rewrite Source in Lookup;inversion Lookup;subst args.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix truncated half Known)as Stored.
 rewrite StoreValue in Stored;inversion Stored;subst half;exact Truncate.
Qed.
Theorem actual_focused_original_fold_prefix_and_truncation:forall iw cfg context prefix lower upper step induction carry seed result body form truncated postfix view indices
 fuel first memory final(frame:focused_half_dot_execution iw cfg context prefix lower upper step induction carry seed result body form truncated postfix view indices fuel first memory final)raw,
 describe_half_dot_body carry body=Some form->half_dot_left(half_dot_suffix form)<>carry->half_dot_right(half_dot_suffix form)<>carry->
 focused_dot_store_environment frame truncated=Some(FloatingBinding(FloatBits Binary16 raw))->
 exists samples,
 collect_original_half_dot_operand_prefixes(Z.to_nat(focused_dot_upper frame))form(focused_dot_fuel frame)iw cfg context
 (focused_dot_parent frame)induction carry 0 memory=Returned samples/\
 half_dot_fold_trace iw(half_dot_suffix form)source_half_dot_zero samples(focused_dot_value frame)/\
 map fst samples=half_dot_iteration_indices 0(Z.to_nat(focused_dot_upper frame))/\
 source_half_dot_count samples=Z.to_nat(focused_dot_upper frame)/\
 eval_floating iw(FloatTruncate NearestEven)[focused_dot_value frame]=Returned(FloatingBinding(FloatBits Binary16 raw)).
Proof.
 intros iw cfg context prefix lower upper step induction carry seed result body form truncated postfix view indices fuel first memory final frame raw Form Left Right StoreValue.
 destruct(collect_original_half_dot_complete body carry form(focused_dot_fuel frame)(focused_dot_fuel frame)iw cfg context
 (focused_dot_parent frame)induction 0(focused_dot_upper frame)source_half_dot_zero memory[focused_dot_value frame]memory
 Form(focused_dot_loop_run frame))as[samples[value[Values Collected]]].
 inversion Values;subst value.
 destruct(collect_original_half_dot_sound body carry form(focused_dot_fuel frame)(focused_dot_fuel frame)iw cfg context
 (focused_dot_parent frame)induction 0(focused_dot_upper frame)source_half_dot_zero memory samples(focused_dot_value frame)memory Form Collected)
 as[Unchanged[Run[Trace[Indices Count]]]].
 pose proof(original_half_dot_prefixes_match_trace(focused_dot_fuel frame)body carry form(focused_dot_fuel frame)iw cfg context
 (focused_dot_parent frame)induction 0(focused_dot_upper frame)source_half_dot_zero memory samples(focused_dot_value frame)memory
 Form Left Right Collected)as PrefixSamples.
 rewrite Z.sub_0_r in PrefixSamples,Indices,Count.
 exists samples;split;[exact PrefixSamples|]. split;[exact Trace|]. split;[exact Indices|]. split;[exact Count|].
 eapply actual_truncation_prefix_matches_existing_store_binding;
 [exact(focused_dot_loop_result frame)|exact(focused_dot_truncate_postfix frame)|exact StoreValue].
Qed.

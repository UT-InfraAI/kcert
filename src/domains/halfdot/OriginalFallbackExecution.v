(** The lazy fallback executes the complete checked original ordered source loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotSourceContextTrace memory.RankOneAccess.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_original_output_for_invocation:forall original result(checked:checked_output_original_loop original result)
 iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial local final,
 lookup_scalar parent(output_original_lower _ _ checked)=Returned(Bits Index lower_raw)->
 lookup_scalar parent(output_original_upper _ _ checked)=Returned(Bits Index upper_raw)->
 lookup_scalar parent(output_original_stride _ _ checked)=Returned(Bits Index stride_raw)->
 lookup_bindings parent[output_original_seed _ _ checked]=Returned[initial]->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)original parent memory=Returned(local,final)->
 (0<signed_bits iw Index stride_raw) /\exists values,
 run_runtime_for fuel iw[FloatingType Binary32]
  (half_dot_source_loop_body fuel iw cfg context parent(output_original_induction _ _ checked)(output_original_carry _ _ checked)(output_original_body _ _ checked))
  (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)[initial]memory=Returned(values,final) /\
 bind_runtime_values parent[result]values=Returned local.
Proof.
 intros original result checked iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial local final Lower Upper Stride Initial Execute.
 rewrite(output_original_syntax _ _ checked)in Execute;unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 rewrite Lower,Upper,Stride,Initial in Execute;cbn[bind_execution]in Execute.
 cbn[List.length Nat.eqb andb]in Execute;unfold eval_runtime_for,eval_typed_for in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index lower_raw;Bits Index upper_raw;Bits Index stride_raw]&&
  runtime_arguments_check iw[FloatingType Binary32][initial]);cbn[bind_execution]in Execute;try discriminate.
 destruct(0<?signed_bits iw Index stride_raw)eqn:Positive;[|discriminate].
 change(bind_instruction_results parent[result]
 (run_runtime_for fuel iw[FloatingType Binary32]
  (half_dot_source_loop_body fuel iw cfg context parent(output_original_induction _ _ checked)(output_original_carry _ _ checked)(output_original_body _ _ checked))
  (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)[initial]memory)=Returned(local,final))in Execute.
 unfold bind_instruction_results in Execute.
 destruct(run_runtime_for fuel iw[FloatingType Binary32]
  (half_dot_source_loop_body fuel iw cfg context parent(output_original_induction _ _ checked)(output_original_carry _ _ checked)(output_original_body _ _ checked))
  (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)[initial]memory)
 as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values parent[result]values)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst bound state;split;[apply Z.ltb_lt;exact Positive|exists values;split;[reflexivity|exact Bind]].
Qed.
Theorem actual_original_output_for_fold:forall original result(checked:checked_output_original_loop original result)
 iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial local final,
 lookup_scalar parent(output_original_lower _ _ checked)=Returned(Bits Index lower_raw)->
 lookup_scalar parent(output_original_upper _ _ checked)=Returned(Bits Index upper_raw)->
 lookup_scalar parent(output_original_stride _ _ checked)=Returned(Bits Index stride_raw)->
 lookup_bindings parent[output_original_seed _ _ checked]=Returned[initial]->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)original parent memory=Returned(local,final)->
 exists samples sum,final=memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ checked))initial samples sum /\local result=Some sum.
Proof.
 intros original result checked iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial local final Lower Upper Stride Initial Execute.
 destruct(actual_original_output_for_invocation _ _ checked _ _ _ _ _ _ _ _ _ _ _ _ Lower Upper Stride Initial Execute)as[Positive[values[Run Bind]]].
 destruct(source_ordered_half_dot_trace(output_original_body _ _ checked)(output_original_carry _ _ checked)(output_original_form _ _ checked)
 fuel fuel iw cfg context parent(output_original_induction _ _ checked)(signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)
 initial memory values final(output_original_described _ _ checked)Run)as(samples&sum&Values&Memory&Trace).
 subst values;exists samples,sum;split;[exact Memory|];split;[exact Trace|eapply actual_bind_runtime_single_lookup;exact Bind].
Qed.
Theorem actual_canonical_fallback_original_fold_and_truncation:forall ids original(checked:checked_output_original_loop original(output_original_sum_id ids))
 iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial values final,
 lookup_scalar parent(output_original_lower _ _ checked)=Returned(Bits Index lower_raw)->
 lookup_scalar parent(output_original_upper _ _ checked)=Returned(Bits Index upper_raw)->
 lookup_scalar parent(output_original_stride _ _ checked)=Returned(Bits Index stride_raw)->
 lookup_bindings parent[output_original_seed _ _ checked]=Returned[initial]->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16](canonical_output_fallback ids original)parent memory=Returned(values,final)->
 exists samples sum half,values=[half] /\final=memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ checked))initial samples sum /\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros ids original checked iw cfg context fuel parent memory lower_raw upper_raw stride_raw initial values final Lower Upper Stride Initial Run.
 unfold canonical_output_fallback in Run.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Run)as(rest&local&middle&Fuel&For&Tail).
 destruct(actual_original_output_for_fold _ _ checked _ _ _ _ _ _ _ _ _ _ _ _ Lower Upper Stride Initial For)as(samples&sum&Memory&Trace&Sum).
 subst middle;destruct(actual_truncate_yield_one _ _ _ _ _ _ _ _ _ _ _ Sum Tail)as(half&Values&Final&Truncate).
 exists samples,sum,half;repeat split;assumption.
Qed.

(** The fallback's actual source recurrence produces the fixed-zero operand
    observer used by the immutable source context. *)
Theorem actual_original_output_for_operand_collector:forall original result(checked:checked_output_original_loop original result)
 iw cfg context fuel parent memory count initial local final,
 0<=count<scalar_half iw Index->
 lookup_scalar parent(output_original_lower _ _ checked)=Returned(Bits Index 0)->
 lookup_scalar parent(output_original_upper _ _ checked)=Returned(Bits Index count)->
 lookup_scalar parent(output_original_stride _ _ checked)=Returned(Bits Index 1)->
 lookup_bindings parent[output_original_seed _ _ checked]=Returned[initial]->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)original parent memory=Returned(local,final)->
 exists samples sum,final=memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ checked))initial samples sum /\local result=Some sum /\
 collect_original_half_dot_operand_prefixes(Z.to_nat count)(output_original_form _ _ checked)fuel iw cfg context parent
 (output_original_induction _ _ checked)(output_original_carry _ _ checked)0 memory=Returned samples /\
 length samples=Z.to_nat count.
Proof.
 intros original result checked iw cfg context fuel parent memory count initial local final Range Lower Upper Stride Initial Execute.
 destruct(actual_original_output_for_invocation _ _ checked _ _ _ _ _ _ _ _ _ _ _ _ Lower Upper Stride Initial Execute)as[Positive[values[Run Bind]]].
 assert(Zero:signed_bits iw Index 0=0)by(destruct iw;reflexivity).
 assert(One:signed_bits iw Index 1=1)by(destruct iw;reflexivity).
 assert(Count:signed_bits iw Index count=count)by(apply signed_nonnegative_index;exact Range).
 rewrite Zero,One,Count in Run.
 destruct(collect_original_half_dot_complete(output_original_body _ _ checked)(output_original_carry _ _ checked)(output_original_form _ _ checked)
 fuel fuel iw cfg context parent(output_original_induction _ _ checked)0 count initial memory values final(output_original_described _ _ checked)Run)
 as(samples&sum&Values&Collected).
 destruct(collect_original_half_dot_sound(output_original_body _ _ checked)(output_original_carry _ _ checked)(output_original_form _ _ checked)
 fuel fuel iw cfg context parent(output_original_induction _ _ checked)0 count initial memory samples sum final(output_original_described _ _ checked)Collected)
 as(Memory&Actual&Fold&Indices&Length).
 pose proof(original_half_dot_prefixes_match_trace fuel(output_original_body _ _ checked)(output_original_carry _ _ checked)(output_original_form _ _ checked)
 fuel iw cfg context parent(output_original_induction _ _ checked)0 count initial memory samples sum final
 (output_original_described _ _ checked)(output_original_left_not_carry _ _ checked)(output_original_right_not_carry _ _ checked)Collected)as Prefixes.
 rewrite Z.sub_0_r in Prefixes,Length;subst values.
 exists samples,sum;split;[exact Memory|];split;[exact Fold|];split;[eapply actual_bind_runtime_single_lookup;exact Bind|].
 split;assumption.
Qed.
Theorem actual_canonical_fallback_operand_collector_and_truncation:forall ids original(checked:checked_output_original_loop original(output_original_sum_id ids))
 iw cfg context fuel parent memory count initial values final,
 0<=count<scalar_half iw Index->
 lookup_scalar parent(output_original_lower _ _ checked)=Returned(Bits Index 0)->
 lookup_scalar parent(output_original_upper _ _ checked)=Returned(Bits Index count)->
 lookup_scalar parent(output_original_stride _ _ checked)=Returned(Bits Index 1)->
 lookup_bindings parent[output_original_seed _ _ checked]=Returned[initial]->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16](canonical_output_fallback ids original)parent memory=Returned(values,final)->
 exists samples sum half operand_fuel,values=[half] /\final=memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ checked))initial samples sum /\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half /\
 collect_original_half_dot_operand_prefixes(Z.to_nat count)(output_original_form _ _ checked)operand_fuel iw cfg context parent
 (output_original_induction _ _ checked)(output_original_carry _ _ checked)0 memory=Returned samples /\
 length samples=Z.to_nat count.
Proof.
 intros ids original checked iw cfg context fuel parent memory count initial values final Range Lower Upper Stride Initial Run.
 unfold canonical_output_fallback in Run.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Run)as(rest&local&middle&Fuel&For&Tail).
 destruct(actual_original_output_for_operand_collector _ _ checked _ _ _ _ _ _ _ _ _ _ Range Lower Upper Stride Initial For)
 as(samples&sum&Memory&Trace&Sum&Collected&Length).
 subst middle;destruct(actual_truncate_yield_one _ _ _ _ _ _ _ _ _ _ _ Sum Tail)as(half&Values&Final&Truncate).
 exists samples,sum,half,rest;repeat split;assumption.
Qed.

(** An actual structured For uses the proved generated runtime body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax readonly.ReadonlyRegion.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
Import ListNotations.
Open Scope Z_scope.
Definition local_fp32_for_instruction lower upper stride induction zero_id true_id result_id flag_id form ids :=
 ForInstruction lower upper stride induction
 [half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [zero_id;true_id][result_id;flag_id]local_fp32_types(local_fp32_form_region form ids).
Theorem local_fp32_for_readonly : forall lower upper stride induction zero_id true_id result_id flag_id form ids,
 forallb readonly_primitiveb(half_dot_prefix form)=true ->
 readonly_regionb(RegionDo(local_fp32_for_instruction lower upper stride induction zero_id true_id result_id flag_id form ids)
 (RegionEnd YieldExit[result_id;flag_id]))=true.
Proof. intros;cbn[local_fp32_for_instruction readonly_regionb readonly_instructionb];rewrite andb_true_r;eapply local_fp32_form_readonly;exact H. Qed.
Theorem local_fp32_for_actual_runtime : forall iw cfg context fuel parent memory lower_id upper_id stride_id induction zero_id true_id result_id flag_id
 form ids lower_raw upper_raw stride_raw initial local final,
 lookup_scalar parent lower_id=Returned(Bits Index lower_raw)->
 lookup_scalar parent upper_id=Returned(Bits Index upper_raw)->
 lookup_scalar parent stride_id=Returned(Bits Index stride_raw)->
 lookup_bindings parent[zero_id;true_id]=Returned initial ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (local_fp32_for_instruction lower_id upper_id stride_id induction zero_id true_id result_id flag_id form ids)
 parent memory=Returned(local,final)->
 (0<signed_bits iw Index stride_raw) /\exists values,
 run_runtime_for fuel iw local_fp32_types(local_fp32_loop_body fuel iw cfg context parent induction form ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory=Returned(values,final) /\
 bind_runtime_values parent[result_id;flag_id]values=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id stride_id induction zero_id true_id result_id flag_id form ids
 lower_raw upper_raw stride_raw initial local final Lower Upper Stride Initial Execute.
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 cbn[local_fp32_for_instruction]in Execute;rewrite Lower,Upper,Stride,Initial in Execute;cbn[bind_execution local_fp32_types]in Execute.
 unfold local_fp32_types in Execute;cbn[List.length Nat.eqb andb]in Execute.
 unfold eval_runtime_for,eval_typed_for in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index lower_raw;Bits Index upper_raw;Bits Index stride_raw]&&
 runtime_arguments_check iw[FloatingType Binary32;ScalarType(Integer W1)]initial);cbn[bind_execution]in Execute;try discriminate.
 destruct(0<?signed_bits iw Index stride_raw)eqn:Positive;[|discriminate].
 change(bind_instruction_results parent[result_id;flag_id]
 (run_runtime_for fuel iw local_fp32_types(local_fp32_loop_body fuel iw cfg context parent induction form ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory)=Returned(local,final))in Execute.
 unfold bind_instruction_results in Execute.
 destruct(run_runtime_for fuel iw local_fp32_types(local_fp32_loop_body fuel iw cfg context parent induction form ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory)
 as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values parent[result_id;flag_id]values)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst bound state;split;[apply Z.ltb_lt;exact Positive|exists values;auto].
Qed.

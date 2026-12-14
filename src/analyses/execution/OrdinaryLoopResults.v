(** Recover ordinary loop results from completed instructions and loop-yield regions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ScalarOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution.
Import ListNotations.
Theorem actual_loop_runtime_result:forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory local final_memory
 lower_bits upper_bits stride_bits values,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lower_bits))->env upper=Some(ScalarBinding(Bits Index upper_bits))->
 env stride=Some(ScalarBinding(Bits Index stride_bits))->lookup_bindings env initial=Returned values->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory=Returned(local,final_memory)->
 exists returned,
 run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory=Returned(returned,final_memory) /\
 bind_runtime_values env results returned=Returned local.
Proof.
 intros fuel iw cfg context lower upper stride induction arguments initial results types body env memory local final_memory lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 unfold lookup_scalar in Execute;rewrite Lower in Execute;cbn[bind_execution]in Execute;rewrite Upper in Execute;cbn[bind_execution]in Execute;rewrite Stride in Execute;cbn[bind_execution]in Execute.
 rewrite Initial in Execute;cbn[bind_execution]in Execute.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
 unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index lower_bits;Bits Index upper_bits;Bits Index stride_bits]&&runtime_arguments_check iw types values);[|discriminate].
 destruct(0<?signed_bits iw Index stride_bits)%Z;[|discriminate].
 change(bind_execution(run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory)
 (fun '(returned,final)=>bind_execution(bind_runtime_values env results returned)(fun local=>Returned(local,final)))=Returned(local,final_memory))in Execute.
 destruct(run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory)as[[returned final]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values env results returned)as[out|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst out final;exists returned;split;[reflexivity|exact Bind].
Qed.


Theorem actual_loop_yield_runtime_result : forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory out final
 lower_bits upper_bits stride_bits values,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lower_bits))->env upper=Some(ScalarBinding(Bits Index upper_bits))->
 env stride=Some(ScalarBinding(Bits Index stride_bits))->lookup_bindings env initial=Returned values->
 eval_region_in_context fuel iw cfg context YieldExit types
 (RegionDo(ForInstruction lower upper stride induction arguments initial results types body)(RegionEnd YieldExit results))env memory=Returned(out,final)->
 exists remaining,
 run_runtime_for remaining iw types(ordinary_terminal_loop_body remaining iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory=Returned(out,final).
Proof.
 intros [|fuel]iw cfg context lower upper stride induction arguments initial results types body env memory out final
 lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Run;
 cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory)
 as[[local middle]|reason| |reason|reason]eqn:Instruction;cbn[bind_execution]in Run;try discriminate.
 destruct(actual_loop_runtime_result fuel iw cfg context lower upper stride induction arguments initial results types body env memory local middle
 lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Instruction)as[returned[Loop Bind]].
 pose proof(successful_runtime_results_readback _ _ _ _ Bind)as Lookup.
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 unfold check_runtime_region_result,check_typed_region_result in Run;cbn[exit_eqb]in Run;rewrite Lookup in Run;cbn[bind_execution]in Run.
 destruct(runtime_arguments_check iw types returned);cbn[bind_execution]in Run;[|discriminate].
 inversion Run;subst out middle;exists(S fuel);exact Loop.
Qed.

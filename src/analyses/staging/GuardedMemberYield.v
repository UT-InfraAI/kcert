(** * Actual SSA result readback for a guarded member callback.
    This is an ordinary For followed by its ordinary yield. The selected
    callback may change arbitrary memory; no output value is supplied by the
    checker. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution staging.GuardedMemberSource.
Import ListNotations.
Open Scope Z_scope.
Theorem selected_member_constructs_actual_yield : forall fuel iw cfg context lower upper step induction arguments initial results types body
 env memory local final maximum active start values out,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index start))->env upper=Some(ScalarBinding(Bits Index active))->
 env step=Some(ScalarBinding(Bits Index(maximum+1)))->lookup_bindings env initial=Returned values->
 0<=start<scalar_half iw Index->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 length arguments=length types->length results=length types->runtime_arguments_check iw types values=true->
 runtime_arguments_check iw types out=true->
 (if start<?active then check_typed_region_result(runtime_arguments_check iw types)
   (ordinary_terminal_loop_body(S fuel)iw cfg context env induction arguments types body start values memory)
  else Returned(values,memory))=Returned(out,final)->bind_runtime_values env results out=Returned local->
 eval_region_in_context(S(S fuel))iw cfg context YieldExit types
  (RegionDo(ForInstruction lower upper step induction arguments initial results types body)(RegionEnd YieldExit results))
  env memory=Returned(out,final).
Proof.
 intros fuel iw cfg context lower upper step induction arguments initial results types body env memory local final maximum active start values out
 Context Lower Upper Step Initial Start Active Capacity Arguments Results Types Out Selected Bind.
 pose proof(selected_source_body_constructs_actual_member_loop fuel iw cfg context lower upper step induction arguments initial results types body
  env memory local final maximum active start values out Context Lower Upper Step Initial Start Active Capacity Arguments Results Types Selected Bind)as Loop.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
   (ForInstruction lower upper step induction arguments initial results types body)env memory)
   (fun '(next,written)=>eval_region_in_context(S fuel)iw cfg context YieldExit types(RegionEnd YieldExit results)next written))=Returned(out,final)).
 rewrite Context;cbn[bind_execution];rewrite Loop;cbn[bind_execution].
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution];unfold check_runtime_region_result,check_typed_region_result;cbn[exit_eqb].
 rewrite(successful_runtime_results_readback _ _ _ _ Bind);cbn[bind_execution];rewrite Out;reflexivity.
Qed.

Theorem actual_member_yield_has_selected_body : forall fuel iw cfg context lower upper step induction arguments initial results types body
 env memory final maximum active start values out,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index start))->env upper=Some(ScalarBinding(Bits Index active))->
 env step=Some(ScalarBinding(Bits Index(maximum+1)))->lookup_bindings env initial=Returned values->
 0<=start<scalar_half iw Index->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 eval_region_in_context(S(S fuel))iw cfg context YieldExit types
  (RegionDo(ForInstruction lower upper step induction arguments initial results types body)(RegionEnd YieldExit results))
  env memory=Returned(out,final)->
 (if start<?active then check_typed_region_result(runtime_arguments_check iw types)
   (ordinary_terminal_loop_body(S fuel)iw cfg context env induction arguments types body start values memory)
  else Returned(values,memory))=Returned(out,final).
Proof.
 intros fuel iw cfg context lower upper step induction arguments initial results types body env memory final maximum active start values out
 Context Lower Upper Step Initial Start Active Capacity Run.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
   (ForInstruction lower upper step induction arguments initial results types body)env memory)
   (fun '(next,written)=>eval_region_in_context(S fuel)iw cfg context YieldExit types(RegionEnd YieldExit results)next written))=Returned(out,final))in Run.
 rewrite Context in Run;cbn[bind_execution]in Run.
 destruct(eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
  (ForInstruction lower upper step induction arguments initial results types body)env memory)
 as[[local middle]|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Run;try discriminate.
 destruct(actual_member_loop_has_selected_source_body fuel iw cfg context lower upper step induction arguments initial results types body
  env memory local middle maximum active start values Context Lower Upper Step Initial Start Active Capacity Loop)as[returned[Selected Bind]].
 cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;unfold check_runtime_region_result,check_typed_region_result in Run;cbn[exit_eqb]in Run.
 rewrite(successful_runtime_results_readback _ _ _ _ Bind)in Run;cbn[bind_execution]in Run.
 destruct(runtime_arguments_check iw types returned);cbn[bind_execution]in Run;try discriminate.
 injection Run as <- <-;exact Selected.
Qed.

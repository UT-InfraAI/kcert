(** * Zero-or-one member selection bound to an actual SSA For instruction.
    The caller supplies actual environment lookups and instruction execution,
    not an assumed output function or witnessed answer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess execution.OrdinaryLoopResults
 execution.TerminalValueLoopExecution execution.TerminalLoopResultConstruction.
From Kcert.Analyses.staging Require Import GuardedMemberLoop.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_member_loop_has_selected_source_body : forall fuel iw cfg context lower upper step induction arguments initial results types body
 env memory local final maximum active start values,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index start))->env upper=Some(ScalarBinding(Bits Index active))->
 env step=Some(ScalarBinding(Bits Index(maximum+1)))->lookup_bindings env initial=Returned values->
 0<=start<scalar_half iw Index->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
  (ForInstruction lower upper step induction arguments initial results types body)env memory=Returned(local,final)->
 exists out,
 (if start<?active then check_typed_region_result(runtime_arguments_check iw types)
   (ordinary_terminal_loop_body(S fuel)iw cfg context env induction arguments types body start values memory)
  else Returned(values,memory))=Returned(out,final) /\bind_runtime_values env results out=Returned local.
Proof.
 intros fuel iw cfg context lower upper step induction arguments initial results types body env memory local final maximum active start values
 Context Lower Upper Step Initial Start Active Capacity Execute.
 destruct(actual_loop_runtime_result(S fuel)iw cfg context lower upper step induction arguments initial results types body
  env memory local final start active(maximum+1)values Context Lower Upper Step Initial Execute)as[out[Run Bind]].
 rewrite(signed_nonnegative_index iw start Start),(signed_nonnegative_index iw active ltac:(lia)),
  (signed_nonnegative_index iw(maximum+1)ltac:(lia))in Run.
 unfold run_runtime_for in Run.
 rewrite(carried_loop_selects_single_member fuel iw(runtime_arguments_check iw types)_ start active(maximum+1)values memory
  ltac:(lia)ltac:(apply axis_member_update_representable;lia))in Run.
 exists out;split;assumption.
Qed.
Theorem selected_source_body_constructs_actual_member_loop : forall fuel iw cfg context lower upper step induction arguments initial results types body
 env memory local final maximum active start values out,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index start))->env upper=Some(ScalarBinding(Bits Index active))->
 env step=Some(ScalarBinding(Bits Index(maximum+1)))->lookup_bindings env initial=Returned values->
 0<=start<scalar_half iw Index->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 length arguments=length types->length results=length types->runtime_arguments_check iw types values=true->
 (if start<?active then check_typed_region_result(runtime_arguments_check iw types)
   (ordinary_terminal_loop_body(S fuel)iw cfg context env induction arguments types body start values memory)
  else Returned(values,memory))=Returned(out,final)->bind_runtime_values env results out=Returned local->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
  (ForInstruction lower upper step induction arguments initial results types body)env memory=Returned(local,final).
Proof.
 intros fuel iw cfg context lower upper step induction arguments initial results types body env memory local final maximum active start values out
 Context Lower Upper Step Initial Start Active Capacity Arguments Results Types Selected Bind.
 eapply ordinary_terminal_result_constructs_evaluation with(lower_bits:=start)(upper_bits:=active)(stride_bits:=maximum+1)
  (values:=values)(returned:=out);try eassumption;try lia.
 unfold run_runtime_for;rewrite(carried_loop_selects_single_member fuel iw(runtime_arguments_check iw types)_ start active(maximum+1)values memory
  ltac:(lia)ltac:(apply axis_member_update_representable;lia));exact Selected.
Qed.

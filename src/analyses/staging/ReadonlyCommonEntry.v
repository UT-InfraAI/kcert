(** The actual common For step enters a readonly suffix; no completed-memory
    equality is used as a replacement for the residual controller. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import readonly.ReadonlySuffixEffects readonly.ReadonlyTerminalLoopSafety.
Import ListNotations.
Theorem actual_readonly_common_entry : forall iw cfg context lower upper stride induction arguments initial results types body
 following environment memory next final,
 readonly.ReadonlyRegion.readonly_regionb body=true->
 step_thread iw cfg context
  (ThreadRunning ReturnExit[](RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following)environment FinishThread)
  memory=Returned(next,final)->
 final=memory/\readonly_suffix_control results following environment next.
Proof.
 intros iw cfg context lower upper stride induction arguments initial results types body following environment memory next final Read Step.
 unfold step_thread in Step.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_scalar environment lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_scalar environment upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_scalar environment stride)as[delta|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_bindings environment initial)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(begin_loop iw _ _ _ _ _ _ _ _ _ _)as[active|reason| |reason|reason]eqn:Loop;
 cbn[bind_execution]in Step;try discriminate.
 injection Step as <- <-;split;[reflexivity|].
 eapply readonly_suffix_begin_terminal_loop;[exact Read|exact Loop].
Qed.

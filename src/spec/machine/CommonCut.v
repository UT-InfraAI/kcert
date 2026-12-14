(** Two admitted programs can share a reachable phase boundary. Completion
    and confluence then give the same finished machine observations. *)
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import Barrier Trace Progress OperationalConfluence BlockCommutation.
Theorem admitted_common_cut_finished_results : forall first second
 (before:operational_source_certificate first)(after:operational_source_certificate second)cut left right,
 reachable_collective first cut->reachable_collective second cut->
 reachable_collective first left->collective_finished left->
 reachable_collective second right->collective_finished right->block_state_equiv left right.
Proof.
 intros first second before after cut left right FirstCut SecondCut Left LeftFinished Right RightFinished.
 destruct(progress_complete_run_exists first(operational_progress_certificate first before)cut FirstCut)
 as[schedule[final[events[Run[Finished Bound]]]]].
 assert(FirstFinal:reachable_collective first final)by(eapply run_trace_reachable;[exact FirstCut|exact Run]).
 assert(SecondFinal:reachable_collective second final)by(eapply run_trace_reachable;[exact SecondCut|exact Run]).
 eapply block_state_equiv_trans.
 - eapply admitted_finished_prefixes_equivalent;[exact before|exact Left|exact LeftFinished|exact FirstFinal|exact Finished].
 - eapply admitted_finished_prefixes_equivalent;[exact after|exact SecondFinal|exact Finished|exact Right|exact RightFinished].
Qed.

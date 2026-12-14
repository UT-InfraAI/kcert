(** * Canonical participants execute their actual final return.
    Empty returns preserve every allocation and byte cell.
    The result is a finished collective execution. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread Progress.
From Kcert.Analyses Require Import correspondence.CanonicalIterationParent collective.CollectivePoolExecution admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem vector_canonical_return_finished : forall bound settings P Q R first owner owners stride state,
  canonical_parent_resumed bound settings P Q R first (RegionEnd ReturnExit []) FinishThread owner owners stride state ->
  exists schedule events final,run_trace schedule state=Returned (final,events) /\ collective_finished final /\
    collective_memory final=collective_memory state.
Proof.
  intros bound settings P Q R first owner owners stride state [Es [Hglobal [HR [Eowners Hthreads]]]].
  assert (Hpool:Forall2 (memory_preserving_participant settings (collective_memory state) P) (collective_threads state)
    (map (fun thread=>single_thread (thread_context (collective_thread thread)) ThreadFinished) (collective_threads state))).
  { clear Eowners;induction Hthreads as [|thread threads Hthread Hthreads IH];cbn.
    - apply Forall2_nil.
    - apply Forall2_cons;[|exact IH].
    destruct Hthread as [context [parent [-> [Hcontext [Howner [Hagree [HQ Hviews]]]]]]].
    exists context,(ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) parent FinishThread),ThreadFinished;
      split;[reflexivity|];split;[reflexivity|];split;[exact Hcontext|];split;[exact Hviews|].
    apply thread_execution_once;unfold step_thread;rewrite (bound_context_execution _ _ _ Hcontext);reflexivity. }
  destruct (collective_pool_memory_preserving settings (collective_memory state) P _ _ Hpool state [] [] Es (eq_refl _)
    ltac:(cbn;rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
  exists schedule,events,(with_collective state
    (map (fun thread=>single_thread (thread_context (collective_thread thread)) ThreadFinished) (collective_threads state))
    (collective_memory state) (collective_publications state));split;[rewrite app_nil_r in Erun;exact Erun|];split;[|reflexivity].
  unfold collective_finished;cbn [with_collective collective_threads];apply Forall_forall;intros thread Hin.
  apply in_map_iff in Hin as [original [<- Hin]];split;reflexivity.
Qed.

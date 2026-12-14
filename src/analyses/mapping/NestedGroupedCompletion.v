(** * Finish all participants after the source row schedule completes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission execution.ParametricIterationContinuation execution.IterationControl execution.IterationFrontier correspondence.CanonicalGroupedIteration collective.CollectivePoolExecution mapping.NestedRowResumption mapping.NestedGroupedExecution.
Import ListNotations.
Open Scope Z_scope.
Definition completed_participant thread := thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None.
Theorem outer_row_entered_finish : forall settings P parents induction body index upper stride memory thread,
  upper<=index -> outer_row_entered settings P parents induction body index upper stride thread ->
  exists next,memory_preserving_participant settings memory P thread next /\ completed_participant next /\
    thread_context (collective_thread thread)=thread_context (collective_thread next).
Proof.
  intros settings P parents induction body index upper stride memory thread Hdone [context [control [Ethread [Hcontext [Hviews Eenter]]]]].
  pose proof (parametric_enter_loop_boundary (launch_index_width (settings_limits settings)) ReturnExit (parents context) (RegionEnd ReturnExit [])
    FinishThread induction body index upper stride control Hdone Eenter) as Econtrol;subst control.
  assert (Hrun:thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context)
    (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) (parents context) FinishThread) memory ThreadFinished memory).
  { apply thread_execution_once;unfold step_thread;rewrite (bound_context_execution _ _ _ Hcontext);reflexivity. }
  exists (single_thread context ThreadFinished);split.
  - exists context,(ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) (parents context) FinishThread),ThreadFinished;auto.
  - split;[split;reflexivity|rewrite Ethread;reflexivity].
Qed.
Theorem nested_group_finish : forall settings P parents row_induction row_body owner columns_stride rows row_stride cutoff groups state,
  0<row_stride -> rows<=cutoff ->
  grouped_iteration_frontier settings (nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride) cutoff groups state ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\
    collective_memory next=collective_memory state.
Proof.
  intros settings P parents row_induction row_body owner columns_stride rows row_stride cutoff groups state Hstride Hdone [Es [Hglobal [Et Hgroups]]].
  destruct (finite_participant_choices launch_context (fun thread=>thread_context (collective_thread thread))
    (memory_preserving_participant settings (collective_memory state) P) completed_participant (collective_threads state))
    as [threads [Hrun [Hfinished Hcontexts]]].
  - intros thread Hin;rewrite Et in Hin;unfold iteration_group_pool in Hin.
    apply in_concat in Hin as [pool [Hpool Hin]].
    apply in_map_iff in Hpool as [group [Epool Hgroup]];subst pool.
    destruct ((proj1 (Forall_forall _ _) Hgroups) group Hgroup) as [Howner [Hunique [Hcomplete Hthreads]]].
    eapply outer_row_entered_finish with (index:=iteration_frontier cutoff (iteration_group_owner group) row_stride) (upper:=rows).
    + eapply iteration_frontier_complete;[exact Hstride|exact Hdone].
    + apply (proj1 (Forall_forall _ _) Hthreads);exact Hin.
  - destruct (collective_pool_memory_preserving settings (collective_memory state) P (collective_threads state) threads Hrun state [] [] Es (eq_refl _)
      ltac:(cbn;rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
    cbn [app] in Erun;rewrite app_nil_r in Erun.
    exists schedule,events,(with_collective state threads (collective_memory state) (collective_publications state));split;[exact Erun|];split.
    + exact Hfinished.
    + reflexivity.
Qed.
Theorem nested_grouped_reference_complete : forall iterations settings P parents row_induction row_body owner columns_stride rows row_stride reference_body groups state final,
  0<row_stride -> NoDup (map iteration_group_owner groups) ->
  (forall value,0<=value<row_stride -> In value (map iteration_group_owner groups)) ->
  grouped_iteration_executor settings rows row_stride
    (nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride) reference_body ->
  grouped_iteration_frontier settings (nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride) 0 groups state ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) [] reference_body 0 rows 1 []
    (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros iterations settings P parents row_induction row_body owner columns_stride rows row_stride reference_body groups state final
    Hstride Hunique Hcomplete Hexecute Hfrontier Esource.
  destruct (reference_loop_canonical_grouped iterations settings rows row_stride
    (nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride) reference_body 0 groups state final
    Hstride ltac:(lia) Hunique Hcomplete (nested_group_waiting _ _ _ _ _ _ _ _ _) Hexecute Hfrontier Esource)
    as [prefix [first_events [next_groups [middle [Eprefix [Ememory [Hbound [Eowners [done [Hdone Hmiddle]]]]]]]]]].
  destruct (nested_group_finish settings P parents row_induction row_body owner columns_stride rows row_stride done next_groups middle
    Hstride Hdone Hmiddle) as [suffix [last_events [next [Esuffix [Hfinished Efinal]]]]].
  exists (prefix++suffix),(first_events++last_events),next;split.
  - rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
  - split;[exact Hfinished|rewrite Efinal;exact Ememory].
Qed.

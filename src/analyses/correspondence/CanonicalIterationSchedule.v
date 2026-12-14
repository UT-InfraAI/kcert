(** * Serial-order iteration effects form an actual complete collective run.
    All body computations and complete storage effects retain their source values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier correspondence.SerialIterationCorrespondence collective.CollectiveThreadExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition participant_iteration_owner (owner:launch_context->Z) thread := owner (thread_context (collective_thread thread)).
Definition canonical_iteration_participant bound settings (P:memref_descriptor->Prop) first induction body owner upper stride cutoff thread :=
  exists context parent control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\ control_views P control /\
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent parent) induction [] [] body
      (iteration_frontier cutoff (owner context) stride) upper stride [] FinishThread=Returned control.
Definition canonical_iteration_frontier bound settings P first induction body owner owners upper stride cutoff state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\
  map (participant_iteration_owner owner) (collective_threads state)=owners /\
  Forall (canonical_iteration_participant bound settings P first induction body owner upper stride cutoff) (collective_threads state).

Lemma canonical_iteration_waiting : forall bound settings P first induction body owner upper stride cutoff thread,
  0<stride -> canonical_iteration_participant bound settings P first induction body owner upper stride cutoff thread ->
  participant_iteration_owner owner thread<>cutoff mod stride ->
  canonical_iteration_participant bound settings P first induction body owner upper stride (cutoff+1) thread.
Proof.
  intros bound settings P first induction body owner upper stride cutoff thread Hstride
    [context [parent [control [-> [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]] Hother.
  exists context,parent,control;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
    split;[exact Hparent|];split;[exact Hviews|].
  change (owner context<>cutoff mod stride) in Hother.
  rewrite (iteration_frontier_waiting cutoff (owner context) stride Hstride Howner ltac:(congruence));exact Eenter.
Qed.

Theorem canonical_iteration_advance : forall bound settings P first induction body owner owners upper stride cutoff state serial_context fuel final,
  0<stride -> 0<=cutoff<upper -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (induction<bound)%nat -> bounded_elementwise_region bound body ->
  canonical_iteration_frontier bound settings P first induction body owner owners upper stride cutoff state ->
  loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
    (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)
    cutoff [] (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\
    canonical_iteration_frontier bound settings P first induction body owner owners upper stride (cutoff+1) next.
Proof.
  intros bound settings P first induction body owner owners upper stride cutoff state serial_context fuel final
    Hstride Hcutoff Hlast Hunique Hcomplete Hserial Hid Hbody [Es [Hglobal [Eowners Hfrontier]]] Ebody.
  assert (Hresidue:0<=cutoff mod stride<stride) by (apply Z.mod_pos_bound;exact Hstride).
  pose proof (Hcomplete _ Hresidue) as Hin;rewrite <-Eowners in Hin.
  apply in_map_iff in Hin as [thread [Eowner Hin]];apply In_nth_error in Hin as [index Et].
  assert (Hthread:canonical_iteration_participant bound settings P first induction body owner upper stride cutoff thread).
  { apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [parent [control [Ethread [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
  subst thread;change (owner context=cutoff mod stride) in Eowner.
  rewrite (iteration_frontier_selected cutoff (owner context) stride Hstride Howner (eq_sym Eowner)) in Eenter.
  destruct (serial_body_mapped_iteration bound fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    serial_context (PhysicalContext (settings_limits settings) context) first parent induction body cutoff upper stride control
    (collective_memory state) final Hserial (bound_context_execution _ _ _ Hcontext) Hglobal Hparent Hid Hbody
    (proj2 Hcutoff) ltac:(intros next Hnext;unfold signed_index_range;pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia)
    Hstride Eenter Ebody) as [active [Eactive [Hrun Hfinal]]].
  destruct (thread_execution_collective_embed settings (collective_capabilities state) context control (collective_memory state) active final
    Hrun P Hcontext Hviews state index Es (eq_refl _) (eq_refl _) Et) as [schedule [events Erun]].
  set (next:=with_collective state (replace_collective index (single_thread context active) (collective_threads state))
    final (collective_publications state)).
  exists schedule,events,next;split;[exact Erun|];split;[reflexivity|];unfold canonical_iteration_frontier,next;
    cbn [with_collective collective_settings collective_memory collective_threads];split;[exact Es|];split;[exact Hfinal|];split.
  - rewrite (replace_collective_map_same Z (participant_iteration_owner owner) (collective_threads state) index
      (single_thread context control) (single_thread context active) Et ltac:(reflexivity));exact Eowners.
  - apply replace_collective_Forall_except.
    + exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
        split;[exact Hparent|];split.
      * eapply thread_execution_views;[exact Hrun|exact Hviews].
      * rewrite (iteration_frontier_advance cutoff (owner context) stride Hstride Howner (eq_sym Eowner));exact Eactive.
    + intros position other Hdifferent Eother;apply canonical_iteration_waiting;[exact Hstride| |].
      * apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Eother.
      * intros Eequal;apply Hdifferent.
        apply (nodup_nth_error_unique Z owners position index (cutoff mod stride) Hunique).
        -- rewrite <-Eowners,nth_error_map,Eother;cbn;rewrite Eequal;reflexivity.
        -- rewrite <-Eowners,nth_error_map,Et;change (Some (owner context)=Some (cutoff mod stride));rewrite Eowner;reflexivity.
Qed.

Theorem canonical_iteration_finish : forall bound settings P first induction body owner owners upper stride cutoff state,
  0<stride -> upper<=cutoff ->
  canonical_iteration_frontier bound settings P first induction body owner owners upper stride cutoff state ->
  exists schedule events final,run_trace schedule state=Returned (final,events) /\ collective_finished final /\
    collective_memory final=collective_memory state.
Proof.
  intros bound settings P first induction body owner owners upper stride cutoff state Hstride Hdone [Es [Hglobal [Eowners Hfrontier]]].
  assert (Hpool:Forall2 (memory_preserving_participant settings (collective_memory state) P) (collective_threads state)
    (map (fun thread=>single_thread (thread_context (collective_thread thread)) ThreadFinished) (collective_threads state))).
  { clear Eowners;induction Hfrontier as [|thread threads Hthread Hthreads IH];cbn;[constructor|constructor 2;[|exact IH]].
    destruct Hthread as [context [parent [control [-> [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
    assert (Hbound:upper<=iteration_frontier cutoff (owner context) stride) by
      (apply iteration_frontier_complete;assumption).
    rewrite (enter_loop_zero_iterations (launch_index_width (settings_limits settings)) (iteration_parent parent)
      induction [] [] body (iteration_frontier cutoff (owner context) stride) upper stride [] FinishThread eq_refl Hbound) in Eenter.
    cbn [resume_parent iteration_parent resume_environment resume_results resume_exit resume_types resume_region bind_runtime_values bind_execution] in Eenter.
    inversion Eenter;subst control;exists context,(ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) parent FinishThread),ThreadFinished;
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

Theorem serial_loop_canonical_collective : forall iterations bound settings P first induction body owner owners upper stride
    serial_context body_fuel cutoff state final,
  0<stride -> 0<=cutoff -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (induction<bound)%nat -> bounded_elementwise_region bound body ->
  canonical_iteration_frontier bound settings P first induction body owner owners upper stride cutoff state ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) []
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context body_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context))
    cutoff upper 1 [] (collective_memory state)=Returned ([],final) ->
  exists schedule events finished,run_trace schedule state=Returned (finished,events) /\ collective_finished finished /\ collective_memory finished=final.
Proof.
  induction iterations as [|iterations IH];intros bound settings P first induction body owner owners upper stride serial_context body_fuel cutoff state final
    Hstride Hcutoff Hlast Hunique Hcomplete Hserial Hid Hbody Hfrontier E;
    cbn [run_runtime_for run_typed_for] in E;destruct (cutoff <? upper) eqn:Eactive.
  - discriminate.
  - apply Z.ltb_ge in Eactive;inversion E;subst final;apply (canonical_iteration_finish bound settings P first induction body owner owners upper stride cutoff state);assumption.
  - apply Z.ltb_lt in Eactive;destruct (signed_index_rangeb (launch_index_width (settings_limits settings)) (cutoff+1));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context body_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)
      cutoff [] (collective_memory state)) as [[values middle]|r| |r|r] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (canonical_iteration_advance bound settings P first induction body owner owners upper stride cutoff state serial_context body_fuel middle
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hserial Hid Hbody Hfrontier Ebody) as [prefix [first_events [next [Eprefix [Ememory Hnext]]]]].
    rewrite <-Ememory in E.
    destruct (IH bound settings P first induction body owner owners upper stride serial_context body_fuel (cutoff+1) next final
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hserial Hid Hbody Hnext E) as [suffix [last_events [finished [Esuffix [Hfinished Hmemory]]]]].
    exists (prefix++suffix),(first_events++last_events),finished;split;[|auto].
    rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
  - apply Z.ltb_ge in Eactive;inversion E;subst final;apply (canonical_iteration_finish bound settings P first induction body owner owners upper stride cutoff state);assumption.
Qed.

(** * Canonical loops with per-context saved continuations.
    Inner-loop participants retain their own outer frames. A reference loop
    executes each element in serial order. The actual collective schedule
    returns to the saved following regions with exactly the reference memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier execution.ParametricIterationContinuation correspondence.CanonicalIterationSchedule collective.CollectiveThreadExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition canonical_parametric_participant bound settings (P:memref_descriptor->Prop) expected first following rest induction body owner upper stride cutoff thread :=
  exists context parent control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\ control_views P control /\
    enter_loop (launch_index_width (settings_limits settings)) (empty_iteration_parent expected parent (following context)) induction [] [] body
      (iteration_frontier cutoff (owner context) stride) upper stride [] (rest context)=Returned control.
Definition canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\
  map (participant_iteration_owner owner) (collective_threads state)=owners /\
  Forall (canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride cutoff) (collective_threads state).

Lemma canonical_parametric_waiting : forall bound settings P expected first following rest induction body owner upper stride cutoff thread,
  0<stride -> canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride cutoff thread ->
  participant_iteration_owner owner thread<>cutoff mod stride ->
  canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride (cutoff+1) thread.
Proof.
  intros bound settings P expected first following rest induction body owner upper stride cutoff thread Hstride
    [context [parent [control [-> [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]] Hother.
  exists context,parent,control;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
    split;[exact Hparent|];split;[exact Hviews|].
  change (owner context<>cutoff mod stride) in Hother.
  rewrite (iteration_frontier_waiting cutoff (owner context) stride Hstride Howner ltac:(congruence));exact Eenter.
Qed.

Definition canonical_parametric_executor bound settings (P:memref_descriptor->Prop) expected first following rest
    induction body owner upper stride (reference_body:runtime_loop_body) :=
  forall context parent control memory index final,
    0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
    0<=index<upper ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride -> environments_agree_below bound first parent ->
    control_views P control -> memory_global_domains memory ->
    enter_loop (launch_index_width (settings_limits settings)) (empty_iteration_parent expected parent (following context))
      induction [] [] body index upper stride [] (rest context)=Returned control ->
    reference_body index [] memory=Returned ([],final) ->
    exists active,
      enter_loop (launch_index_width (settings_limits settings)) (empty_iteration_parent expected parent (following context))
        induction [] [] body (index+stride) upper stride [] (rest context)=Returned active /\
      thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) context) control memory active final /\
      memory_global_domains final.

Theorem canonical_parametric_scalar_executor : forall bound settings P expected first following rest induction body owner upper stride
    serial_context fuel,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (induction<bound)%nat -> bounded_elementwise_region bound body ->
  canonical_parametric_executor bound settings P expected first following rest induction body owner upper stride
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)).
Proof.
  intros bound settings P expected first following rest induction body owner upper stride serial_context fuel Hserial Hid Hbody
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Eenter Ebody.
  eapply serial_body_parametric_iteration;
    [exact Hserial|eapply bound_context_execution;exact Hcontext|exact Hglobal|exact Hparent|
     exact Hid|exact Hbody|exact (proj2 Hindex)| |exact Hstride|exact Eenter|exact Ebody].
  intros next Hnext;unfold signed_index_range.
  pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia.
Qed.

Theorem canonical_parametric_advance_with_executor : forall bound settings P expected first following rest induction body owner owners upper stride cutoff state reference_body final,
  0<stride -> 0<=cutoff<upper -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  canonical_parametric_executor bound settings P expected first following rest induction body owner upper stride reference_body ->
  canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff state ->
  reference_body cutoff [] (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\
    canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride (cutoff+1) next.
Proof.
  intros bound settings P expected first following rest induction body owner owners upper stride cutoff state reference_body final
    Hstride Hcutoff Hlast Hunique Hcomplete Hexecute [Es [Hglobal [Eowners Hfrontier]]] Ebody.
  assert (Hresidue:0<=cutoff mod stride<stride) by (apply Z.mod_pos_bound;exact Hstride).
  pose proof (Hcomplete _ Hresidue) as Hin;rewrite <-Eowners in Hin.
  apply in_map_iff in Hin as [thread [Eowner Hin]];apply In_nth_error in Hin as [index Et].
  assert (Hthread:canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride cutoff thread).
  { apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [parent [control [Ethread [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
  subst thread;change (owner context=cutoff mod stride) in Eowner.
  rewrite (iteration_frontier_selected cutoff (owner context) stride Hstride Howner (eq_sym Eowner)) in Eenter.
  destruct (Hexecute context parent control (collective_memory state) cutoff final
    Hstride Hlast Hcutoff Hcontext Howner Hparent Hviews Hglobal Eenter Ebody)
    as [active [Eactive [Hrun Hfinal]]].
  destruct (thread_execution_collective_embed settings (collective_capabilities state) context control (collective_memory state) active final
    Hrun P Hcontext Hviews state index Es (eq_refl _) (eq_refl _) Et) as [schedule [events Erun]].
  set (next:=with_collective state (replace_collective index (single_thread context active) (collective_threads state))
    final (collective_publications state)).
  exists schedule,events,next;split;[exact Erun|];split;[reflexivity|];unfold canonical_parametric_frontier,next;
    cbn [with_collective collective_settings collective_memory collective_threads];split;[exact Es|];split;[exact Hfinal|];split.
  - rewrite (replace_collective_map_same Z (participant_iteration_owner owner) (collective_threads state) index
      (single_thread context control) (single_thread context active) Et ltac:(reflexivity));exact Eowners.
  - apply replace_collective_Forall_except.
    + exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
        split;[exact Hparent|];split.
      * eapply thread_execution_views;[exact Hrun|exact Hviews].
      * rewrite (iteration_frontier_advance cutoff (owner context) stride Hstride Howner (eq_sym Eowner));exact Eactive.
    + intros position other Hdifferent Eother;apply canonical_parametric_waiting;[exact Hstride| |].
      * apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Eother.
      * intros Eequal;apply Hdifferent.
        apply (nodup_nth_error_unique Z owners position index (cutoff mod stride) Hunique).
        -- rewrite <-Eowners,nth_error_map,Eother;cbn;rewrite Eequal;reflexivity.
        -- rewrite <-Eowners,nth_error_map,Et;change (Some (owner context)=Some (cutoff mod stride));rewrite Eowner;reflexivity.
Qed.

Definition canonical_parametric_resumed bound settings P expected first following rest owner owners stride state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\
  map (participant_iteration_owner owner) (collective_threads state)=owners /\
  Forall (fun thread=>exists context parent,
    thread=single_thread context (ThreadRunning expected [] (following context) parent (rest context)) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\
    control_views P (ThreadRunning expected [] (following context) parent (rest context))) (collective_threads state).

Theorem canonical_parametric_finish : forall bound settings P expected first following rest induction body owner owners upper stride cutoff state,
  0<stride -> upper<=cutoff ->
  canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff state ->
  exists schedule events final,run_trace schedule state=Returned (final,events) /\
    canonical_parametric_resumed bound settings P expected first following rest owner owners stride final /\
    collective_memory final=collective_memory state.
Proof.
  intros bound settings P expected first following rest induction body owner owners upper stride cutoff state
    Hstride Hdone [Es [Hglobal [Eowners Hfrontier]]].
  exists [],[],state;split;[reflexivity|];split;[|reflexivity].
  unfold canonical_parametric_resumed;split;[exact Es|];split;[exact Hglobal|];split;[exact Eowners|].
  apply Forall_forall;intros thread Hin.
  destruct (proj1 (Forall_forall _ _) Hfrontier thread Hin)
    as [context [parent [control [Ethread [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
  assert (Hbound:upper<=iteration_frontier cutoff (owner context) stride)
    by (apply iteration_frontier_complete;assumption).
  pose proof (parametric_enter_loop_boundary (launch_index_width (settings_limits settings))
    expected parent (following context) (rest context) induction body (iteration_frontier cutoff (owner context) stride) upper stride
    control Hbound Eenter) as Econtrol.
  subst control;exists context,parent;split;[exact Ethread|];split;[exact Hcontext|];
    split;[exact Howner|];split;assumption.
Qed.

Theorem reference_loop_canonical_parametric : forall iterations bound settings P expected first following rest induction body owner owners upper stride
    reference_body cutoff state final,
  0<stride -> 0<=cutoff -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  canonical_parametric_executor bound settings P expected first following rest induction body owner upper stride reference_body ->
  canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff state ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) []
    reference_body
    cutoff upper 1 [] (collective_memory state)=Returned ([],final) ->
  exists schedule events finished,run_trace schedule state=Returned (finished,events) /\ canonical_parametric_resumed bound settings P expected first following rest owner owners stride finished /\ collective_memory finished=final.
Proof.
  induction iterations as [|iterations IH];intros bound settings P expected first following rest induction body owner owners upper stride reference_body cutoff state final
    Hstride Hcutoff Hlast Hunique Hcomplete Hexecute Hfrontier E;
    cbn [run_runtime_for run_typed_for] in E;destruct (cutoff <? upper) eqn:Eactive.
  - discriminate.
  - apply Z.ltb_ge in Eactive;inversion E;subst final;apply (canonical_parametric_finish bound settings P expected first following rest induction body owner owners upper stride cutoff state);assumption.
  - apply Z.ltb_lt in Eactive;destruct (signed_index_rangeb (launch_index_width (settings_limits settings)) (cutoff+1));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (reference_body cutoff [] (collective_memory state)) as [[values middle]|r| |r|r] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (canonical_parametric_advance_with_executor bound settings P expected first following rest induction body owner owners upper stride cutoff state reference_body middle
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hexecute Hfrontier Ebody) as [prefix [first_events [next [Eprefix [Ememory Hnext]]]]].
    rewrite <-Ememory in E.
    destruct (IH bound settings P expected first following rest induction body owner owners upper stride reference_body (cutoff+1) next final
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hexecute Hnext E) as [suffix [last_events [finished [Esuffix [Hfinished Hmemory]]]]].
    exists (prefix++suffix),(first_events++last_events),finished;split;[|auto].
    rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
  - apply Z.ltb_ge in Eactive;inversion E;subst final;apply (canonical_parametric_finish bound settings P expected first following rest induction body owner owners upper stride cutoff state);assumption.
Qed.

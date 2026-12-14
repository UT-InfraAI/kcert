(** * Canonical schedules retain a checked per-context parent predicate.
    The predicate describes actual saved parent bindings and freshness.
    Each successful iteration resumes with that same parent environment.
    A pass proves the predicate from its generated prefix and scope checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread Progress OperationalMemory MemoryEquivalence AddressBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier correspondence.SerialIterationContinuation correspondence.CanonicalIterationSchedule correspondence.CanonicalIterationContinuation correspondence.CanonicalIterationExecutor correspondence.CanonicalIterationEquivalence collective.CollectiveThreadExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition memory_predicate_equiv (R:byte_memory->Prop) :=
  forall first second,byte_memory_equiv first second -> R first -> R second.

Theorem memory_headers_predicate_equiv : forall original,
  memory_predicate_equiv (memory_headers_equal original).
Proof.
  intros original first second Hequiv Hheaders id.
  rewrite <-(byte_memory_equiv_headers first second Hequiv id);apply Hheaders.
Qed.

Definition canonical_parent_participant bound settings (P:memref_descriptor->Prop) (Q:launch_context->runtime_environment->Prop) first following rest induction body owner upper stride cutoff thread :=
  exists context parent control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\ Q context parent /\ control_views P control /\
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following) induction [] [] body
      (iteration_frontier cutoff (owner context) stride) upper stride [] rest=Returned control.
Definition canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride cutoff state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\ R (collective_memory state) /\
  map (participant_iteration_owner owner) (collective_threads state)=owners /\
  Forall (canonical_parent_participant bound settings P Q first following rest induction body owner upper stride cutoff) (collective_threads state).

Theorem canonical_parent_participant_forget : forall bound settings P Q first following rest induction body owner upper stride cutoff thread,
  canonical_parent_participant bound settings P Q first following rest induction body owner upper stride cutoff thread ->
  canonical_continuation_participant bound settings P first following rest induction body owner upper stride cutoff thread.
Proof.
  intros bound settings P Q first following rest induction body owner upper stride cutoff thread
    [context [parent [control [Ethread [Hcontext [Howner [Hparent [HQ [Hviews Eenter]]]]]]]]].
  exists context,parent,control;split;[exact Ethread|];split;[exact Hcontext|];split;[exact Howner|];
    split;[exact Hparent|];split;assumption.
Qed.

Theorem canonical_parent_frontier_forget : forall bound settings P Q R first following rest induction body owner owners upper stride cutoff state,
  canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride cutoff state ->
  canonical_continuation_frontier bound settings P first following rest induction body owner owners upper stride cutoff state.
Proof.
  intros bound settings P Q R first following rest induction body owner owners upper stride cutoff state [Es [Hglobal [HR [Eowners Hthreads]]]].
  split;[exact Es|];split;[exact Hglobal|];split;[exact Eowners|].
  apply Forall_forall;intros thread Hin;eapply canonical_parent_participant_forget.
  apply (proj1 (Forall_forall _ _) Hthreads);exact Hin.
Qed.

Lemma canonical_parent_waiting : forall bound settings P Q first following rest induction body owner upper stride cutoff thread,
  0<stride -> canonical_parent_participant bound settings P Q first following rest induction body owner upper stride cutoff thread ->
  participant_iteration_owner owner thread<>cutoff mod stride ->
  canonical_parent_participant bound settings P Q first following rest induction body owner upper stride (cutoff+1) thread.
Proof.
  intros bound settings P Q first following rest induction body owner upper stride cutoff thread Hstride
    [context [parent [control [-> [Hcontext [Howner [Hparent [HQ [Hviews Eenter]]]]]]]]] Hother.
  exists context,parent,control;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
    split;[exact Hparent|];split;[exact HQ|];split;[exact Hviews|].
  change (owner context<>cutoff mod stride) in Hother.
  rewrite (iteration_frontier_waiting cutoff (owner context) stride Hstride Howner ltac:(congruence));exact Eenter.
Qed.

Definition canonical_parent_executor_equiv bound settings (P:memref_descriptor->Prop) (Q:launch_context->runtime_environment->Prop) (R:byte_memory->Prop) first following rest
    induction body owner upper stride (reference_body:runtime_loop_body) :=
  forall context parent control memory index final,
    0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
    0<=index<upper ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride -> environments_agree_below bound first parent -> Q context parent ->
    control_views P control -> memory_global_domains memory -> R memory ->
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
      induction [] [] body index upper stride [] rest=Returned control ->
    reference_body index [] memory=Returned ([],final) ->
    exists active actual,
      enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
        induction [] [] body (index+stride) upper stride [] rest=Returned active /\
      thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) context) control memory active actual /\
      byte_memory_equiv final actual /\ memory_global_domains actual /\ R actual.

Theorem canonical_parent_executor_strengthen : forall bound settings P Q stronger R first following rest induction body owner upper stride reference_body,
  (forall context parent,stronger context parent -> Q context parent) ->
  canonical_parent_executor_equiv bound settings P Q R first following rest induction body owner upper stride reference_body ->
  canonical_parent_executor_equiv bound settings P stronger R first following rest induction body owner upper stride reference_body.
Proof.
  intros bound settings P Q stronger R first following rest induction body owner upper stride reference_body Hstrong Hexecute
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent HQ Hviews Hglobal HR Eenter Ebody.
  eapply Hexecute;[exact Hstride|exact Hlast|exact Hindex|exact Hcontext|exact Howner|exact Hparent|
    apply Hstrong;exact HQ|exact Hviews|exact Hglobal|exact HR|exact Eenter|exact Ebody].
Qed.

Theorem canonical_parent_executor_transport : forall bound settings P Q R first following rest induction body owner upper stride reference_body
    context parent control reference actual index final,
  memory_predicate_equiv R ->
  canonical_parent_executor_equiv bound settings P Q R first following rest induction body owner upper stride reference_body ->
  0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index -> 0<=index<upper ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  0<=owner context<stride -> environments_agree_below bound first parent -> Q context parent -> control_views P control ->
  memory_global_domains actual -> R actual -> byte_memory_equiv reference actual ->
  enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
    induction [] [] body index upper stride [] rest=Returned control ->
  reference_body index [] reference=Returned ([],final) ->
  exists active written,
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
      induction [] [] body (index+stride) upper stride [] rest=Returned active /\
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) control actual active written /\
    byte_memory_equiv final written /\ memory_global_domains written /\ R written.
Proof.
  intros bound settings P Q R first following rest induction body owner upper stride reference_body context parent control reference actual
    index final Hstable Hexecute Hstride Hlast Hindex Hcontext Howner Hparent HQ Hviews Hglobal HR Hequiv Eenter Ebody.
  assert (Hreference:memory_global_domains reference).
  { eapply headers_preserve_global_domains;[apply byte_memory_equiv_headers;apply byte_memory_equiv_sym;exact Hequiv|exact Hglobal]. }
  assert (HRreference:R reference) by (eapply Hstable;[apply byte_memory_equiv_sym;exact Hequiv|exact HR]).
  destruct (Hexecute context parent control reference index final Hstride Hlast Hindex Hcontext Howner Hparent HQ Hviews Hreference HRreference Eenter Ebody)
    as [active [middle [Eactive [Hrun [Hmiddle [Hdomains HmiddleR]]]]]].
  destruct (thread_execution_equiv _ _ _ _ _ _ _ _ Hrun Hequiv) as [written [Hwritten Hafter]].
  exists active,written;split;[exact Eactive|];split;[exact Hwritten|];split.
  - eapply byte_memory_equiv_trans;eassumption.
  - split.
    + eapply headers_preserve_global_domains;[apply byte_memory_equiv_headers;exact Hafter|exact Hdomains].
    + eapply Hstable;[exact Hafter|exact HmiddleR].
Qed.

Theorem canonical_parent_advance : forall bound settings P Q R first following rest induction body owner owners upper stride
    cutoff state reference_body reference final,
  0<stride -> 0<=cutoff<upper -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  memory_predicate_equiv R ->
  canonical_parent_executor_equiv bound settings P Q R first following rest induction body owner upper stride reference_body ->
  canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride cutoff state ->
  byte_memory_equiv reference (collective_memory state) -> reference_body cutoff [] reference=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ byte_memory_equiv final (collective_memory next) /\
    canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride (cutoff+1) next.
Proof.
  intros bound settings P Q R first following rest induction body owner owners upper stride cutoff state reference_body reference final
    Hstride Hcutoff Hlast Hunique Hcomplete Hstable Hexecute [Es [Hglobal [HR [Eowners Hfrontier]]]] Hequiv Ebody.
  assert (Hresidue:0<=cutoff mod stride<stride) by (apply Z.mod_pos_bound;exact Hstride).
  pose proof (Hcomplete _ Hresidue) as Hin;rewrite <-Eowners in Hin.
  apply in_map_iff in Hin as [thread [Eowner Hin]];apply In_nth_error in Hin as [index Et].
  assert (Hthread:canonical_parent_participant bound settings P Q first following rest induction body owner upper stride cutoff thread).
  { apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [parent [control [Ethread [Hcontext [Howner [Hparent [HQ [Hviews Eenter]]]]]]]]].
  subst thread;change (owner context=cutoff mod stride) in Eowner.
  rewrite (iteration_frontier_selected cutoff (owner context) stride Hstride Howner (eq_sym Eowner)) in Eenter.
  destruct (canonical_parent_executor_transport bound settings P Q R first following rest induction body owner upper stride reference_body
    context parent control reference (collective_memory state) cutoff final Hstable Hexecute
    Hstride Hlast Hcutoff Hcontext Howner Hparent HQ Hviews Hglobal HR Hequiv Eenter Ebody)
    as [active [written [Eactive [Hrun [Hfinal [Hdomains Hretained]]]]]].
  destruct (thread_execution_collective_embed settings (collective_capabilities state) context control (collective_memory state) active written
    Hrun P Hcontext Hviews state index Es (eq_refl _) (eq_refl _) Et) as [schedule [events Erun]].
  set (next:=with_collective state (replace_collective index (single_thread context active) (collective_threads state))
    written (collective_publications state)).
  exists schedule,events,next;split;[exact Erun|];split;[exact Hfinal|];unfold canonical_parent_frontier,next;
    cbn [with_collective collective_settings collective_memory collective_threads];split;[exact Es|];split;[exact Hdomains|];split;[exact Hretained|];split.
  - rewrite (replace_collective_map_same Z (participant_iteration_owner owner) (collective_threads state) index
      (single_thread context control) (single_thread context active) Et ltac:(reflexivity));exact Eowners.
  - apply replace_collective_Forall_except.
    + exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
        split;[exact Hparent|];split;[exact HQ|];split.
      * eapply thread_execution_views;[exact Hrun|exact Hviews].
      * rewrite (iteration_frontier_advance cutoff (owner context) stride Hstride Howner (eq_sym Eowner));exact Eactive.
    + intros position other Hdifferent Eother;apply canonical_parent_waiting;[exact Hstride| |].
      * apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Eother.
      * intros Eequal;apply Hdifferent.
        apply (nodup_nth_error_unique Z owners position index (cutoff mod stride) Hunique).
        -- rewrite <-Eowners,nth_error_map,Eother;cbn;rewrite Eequal;reflexivity.
        -- rewrite <-Eowners,nth_error_map,Et;change (Some (owner context)=Some (cutoff mod stride));rewrite Eowner;reflexivity.
Qed.

Definition canonical_parent_resumed bound settings P Q R first following rest owner owners stride state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\ R (collective_memory state) /\
  map (participant_iteration_owner owner) (collective_threads state)=owners /\
  Forall (fun thread=>exists context parent,
    thread=single_thread context (ThreadRunning ReturnExit [] following parent rest) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\ Q context parent /\
    control_views P (ThreadRunning ReturnExit [] following parent rest)) (collective_threads state).

Theorem canonical_parent_resumed_forget : forall bound settings P Q R first following rest owner owners stride state,
  canonical_parent_resumed bound settings P Q R first following rest owner owners stride state ->
  canonical_continuation_resumed bound settings P first following rest owner owners stride state.
Proof.
  intros bound settings P Q R first following rest owner owners stride state [Es [Hglobal [HR [Eowners Hthreads]]]].
  split;[exact Es|];split;[exact Hglobal|];split;[exact Eowners|].
  apply Forall_forall;intros thread Hin.
  destruct (proj1 (Forall_forall _ _) Hthreads thread Hin) as [context [parent [Ethread [Hcontext [Howner [Hparent [HQ Hviews]]]]]]].
  exists context,parent;split;[exact Ethread|];split;[exact Hcontext|];split;[exact Howner|];split;assumption.
Qed.

Theorem canonical_parent_finish : forall bound settings P Q R first following rest induction body owner owners upper stride cutoff state,
  0<stride -> upper<=cutoff ->
  canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride cutoff state ->
  exists schedule events final,run_trace schedule state=Returned (final,events) /\
    canonical_parent_resumed bound settings P Q R first following rest owner owners stride final /\
    collective_memory final=collective_memory state.
Proof.
  intros bound settings P Q R first following rest induction body owner owners upper stride cutoff state
    Hstride Hdone [Es [Hglobal [HR [Eowners Hfrontier]]]].
  exists [],[],state;split;[reflexivity|];split;[|reflexivity].
  unfold canonical_parent_resumed;split;[exact Es|];split;[exact Hglobal|];split;[exact HR|];split;[exact Eowners|].
  apply Forall_forall;intros thread Hin.
  destruct (proj1 (Forall_forall _ _) Hfrontier thread Hin)
    as [context [parent [control [Ethread [Hcontext [Howner [Hparent [HQ [Hviews Eenter]]]]]]]]].
  assert (Hbound:upper<=iteration_frontier cutoff (owner context) stride)
    by (apply iteration_frontier_complete;assumption).
  pose proof (continuation_enter_loop_boundary (launch_index_width (settings_limits settings))
    parent following rest induction body (iteration_frontier cutoff (owner context) stride) upper stride
    control Hbound Eenter) as Econtrol.
  subst control;exists context,parent;split;[exact Ethread|];split;[exact Hcontext|];
    split;[exact Howner|];split;[exact Hparent|];split;assumption.
Qed.

Theorem reference_loop_canonical_parent_continuation : forall iterations bound settings P Q R first following rest induction body owner owners upper stride
    reference_body cutoff state reference final,
  0<stride -> 0<=cutoff -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  memory_predicate_equiv R ->
  canonical_parent_executor_equiv bound settings P Q R first following rest induction body owner upper stride reference_body ->
  canonical_parent_frontier bound settings P Q R first following rest induction body owner owners upper stride cutoff state ->
  byte_memory_equiv reference (collective_memory state) ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) [] reference_body
    cutoff upper 1 [] reference=Returned ([],final) ->
  exists schedule events finished,run_trace schedule state=Returned (finished,events) /\
    canonical_parent_resumed bound settings P Q R first following rest owner owners stride finished /\
    byte_memory_equiv final (collective_memory finished).
Proof.
  induction iterations as [|iterations IH];intros bound settings P Q R first following rest induction body owner owners upper stride reference_body cutoff state reference final
    Hstride Hcutoff Hlast Hunique Hcomplete Hstable Hexecute Hfrontier Hequiv E;
    cbn [run_runtime_for run_typed_for] in E;destruct (cutoff <? upper) eqn:Eactive.
  - discriminate.
  - apply Z.ltb_ge in Eactive;inversion E;subst final.
    destruct (canonical_parent_finish bound settings P Q R first following rest induction body owner owners upper stride cutoff state
      Hstride Eactive Hfrontier) as [schedule [events [finished [Erun [Hfinished Hmemory]]]]].
    exists schedule,events,finished;split;[exact Erun|];split;[exact Hfinished|];rewrite Hmemory;exact Hequiv.
  - apply Z.ltb_lt in Eactive;destruct (signed_index_rangeb (launch_index_width (settings_limits settings)) (cutoff+1));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (reference_body cutoff [] reference) as [[values middle]|r| |r|r] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (canonical_parent_advance bound settings P Q R first following rest induction body owner owners upper stride cutoff state reference_body reference middle
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hstable Hexecute Hfrontier Hequiv Ebody) as [prefix [first_events [next [Eprefix [Hmemory Hnext]]]]].
    destruct (IH bound settings P Q R first following rest induction body owner owners upper stride reference_body (cutoff+1) next middle final
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hstable Hexecute Hnext Hmemory E) as [suffix [last_events [finished [Esuffix [Hfinished Hfinal]]]]].
    exists (prefix++suffix),(first_events++last_events),finished;split;[|auto].
    rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
  - apply Z.ltb_ge in Eactive;inversion E;subst final.
    destruct (canonical_parent_finish bound settings P Q R first following rest induction body owner owners upper stride cutoff state
      Hstride Eactive Hfrontier) as [schedule [events [finished [Erun [Hfinished Hmemory]]]]].
    exists schedule,events,finished;split;[exact Erun|];split;[exact Hfinished|];rewrite Hmemory;exact Hequiv.
Qed.

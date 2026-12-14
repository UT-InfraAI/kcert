(** * Execute a source row with readonly setup and a mapped inner loop.
    The source evaluator supplies the setup and inner-loop effects. The shared
    setup, entry, and iteration proofs construct an actual collective trace. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence readonly.ReadonlySetup execution.IterationControl correspondence.SerialReadonlyLoopEvaluation correspondence.CanonicalIterationSchedule correspondence.CanonicalParametricEntry correspondence.CanonicalParametricIteration correspondence.CanonicalParametricGroup correspondence.CanonicalReadonlyLoop collective.CollectiveControlInvariant collective.CollectiveGroupExecution.
Import ListNotations.
Open Scope Z_scope.
Definition row_loop_following (_:launch_context) := RegionEnd YieldExit [].
Theorem canonical_readonly_ready_views : forall bound settings P first instructions following rest lower upper_id step induction body owner upper stride state,
  collective_settings state=settings ->
  Forall (canonical_readonly_loop_ready bound settings P YieldExit first instructions following rest lower upper_id step induction body owner upper stride)
    (collective_threads state) -> collective_control_invariant P (fun _ _ _=>True) state.
Proof.
  intros bound settings P first instructions following rest lower upper_id step induction body owner upper stride state Es Hthreads.
  apply Forall_forall;intros thread Hin.
  destruct ((proj1 (Forall_forall _ _) Hthreads) thread Hin)
    as [context [env [Ethread [Hcontext [Howner [Hagree [Hviews Hbounds]]]]]]].
  exists context,(ThreadRunning YieldExit []
    (fold_right RegionDo (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) instructions) env (rest context));
    split;[exact Ethread|];rewrite Es;auto.
Qed.
Theorem source_readonly_loop_canonical : forall bound settings P first instructions rest source_lower upper_id source_step lower step induction body owner owners upper stride
    serial_context fuel state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  collective_settings state=settings -> memory_global_domains (collective_memory state) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id induction) instructions=true -> first induction=None -> (induction<bound)%nat ->
  bounded_elementwise_region bound body ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first upper_id=Some (ScalarBinding (Bits Index upper)) ->
  first source_step=Some (ScalarBinding (Bits Index 1)) ->
  0<=upper -> 0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  map (participant_iteration_owner owner) (collective_threads state)=owners ->
  Forall (canonical_readonly_loop_ready bound settings P YieldExit first instructions row_loop_following rest lower upper_id step induction body owner upper stride)
    (collective_threads state) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context YieldExit []
    (fold_right RegionDo (RegionDo (ForInstruction source_lower upper_id source_step induction [] [] [] [] body) (RegionEnd YieldExit [])) instructions)
    first (collective_memory state)=Returned ([],final) ->
  exists schedule events next local,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\
    canonical_parametric_resumed bound settings P YieldExit local row_loop_following rest owner owners stride next /\
    collective_settings next=collective_settings state /\ collective_capabilities next=collective_capabilities state /\
    collective_publications next=collective_publications state /\
    map (fun thread=>thread_context (collective_thread thread)) (collective_threads next)=
      map (fun thread=>thread_context (collective_thread thread)) (collective_threads state).
Proof.
  intros bound settings P first instructions rest source_lower upper_id source_step lower step induction body owner owners upper stride serial_context fuel state final
    Hserial Es Hglobal Hread Hbounded Hframe Hfresh Hid Hbody Hlower Hupper Hstep Hbound Hstride Hlast Hunique Hcomplete Howners Hthreads Esource.
  destruct (serial_readonly_loop_evaluation instructions fuel _ _ serial_context YieldExit source_lower upper_id source_step induction body
    first (collective_memory state) upper final Hserial Hread Hlower Hupper Hstep ltac:(lia) Esource)
    as [local [body_fuel [Esetup Eloop]]].
  assert (Hlocal_fresh:local induction=None).
  { rewrite (readonly_setup_frame instructions induction _ _ _ _ _ _ _ Hframe Esetup);exact Hfresh. }
  destruct (canonical_readonly_loop_setup_pool bound settings P YieldExit first instructions row_loop_following rest lower upper_id step induction body owner owners upper stride
    serial_context (collective_memory state) local (collective_threads state) state
    Hserial Hglobal Hread Hbounded Esetup Howners Hthreads Es (eq_refl _) (eq_refl _))
    as [setup_schedule [setup_events [mapped [Esetup_run [Hmapped_owners Hmapped]]]]].
  set (prepared:=with_collective state mapped (collective_memory state) (collective_publications state)).
  destruct (canonical_parametric_enter_pool bound settings P YieldExit local row_loop_following rest lower upper_id step induction body owner owners upper stride
    mapped (collective_memory state) Hid Hlocal_fresh Hglobal Hbound Hstride Hlast Hmapped_owners Hmapped prepared
    ltac:(cbn [prepared with_collective collective_settings];exact Es) (eq_refl _) (eq_refl _))
    as [entry_schedule [entry_events [frontier [Eentry [Hfrontier [Ememory Epublications]]]]]].
  rewrite <-Ememory in Eloop.
  destruct (reference_loop_canonical_parametric body_fuel bound settings P YieldExit local row_loop_following rest induction body owner owners upper stride
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent local) induction [] [] body
      (eval_region_in_context body_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context))
    0 frontier final ltac:(lia) ltac:(lia) Hlast Hunique Hcomplete
    (canonical_parametric_scalar_executor bound settings P YieldExit local row_loop_following rest induction body owner upper stride serial_context body_fuel Hserial Hid Hbody)
    Hfrontier Eloop) as [inner_schedule [inner_events [next [Einner [Hresumed Efinal]]]]].
  assert (Erun:run_trace (setup_schedule++entry_schedule++inner_schedule) state=Returned (next,setup_events++entry_events++inner_events)).
  { rewrite run_trace_append,Esetup_run;cbn [bind_execution];fold prepared;rewrite run_trace_append,Eentry;cbn [bind_execution];rewrite Einner;reflexivity. }
  exists (setup_schedule++entry_schedule++inner_schedule),(setup_events++entry_events++inner_events),next,local;
    split;[exact Erun|];split;[exact Efinal|];split;[exact Hresumed|].
  eapply advance_trace_configuration;[|exact Erun].
  eapply fixed_view_trace_advances;[|exact Erun].
  eapply canonical_readonly_ready_views;[exact Es|exact Hthreads].
Qed.

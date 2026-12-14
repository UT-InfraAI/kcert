(** * Enter a mapped loop from actual controls.
    Each participant retains its own following region and continuation. The
    entry proof also covers empty loops and inactive owner residues. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext execution.ParametricIterationContinuation execution.IterationFrontier correspondence.CanonicalIterationSchedule correspondence.CanonicalParametricIteration collective.CollectivePoolExecution admission.MappedCollectiveAdmission.
Import ListNotations.
Open Scope Z_scope.
Theorem void_parametric_loop_step_entry : forall iw cfg context expected lower upper step induction body following env rest memory index bound stride,
  check_execution_context iw context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index index)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  0<=index<scalar_half iw Index -> 0<=bound<scalar_half iw Index -> 0<stride<scalar_half iw Index ->
  step_thread iw cfg context
    (ThreadRunning expected [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env rest) memory=
    bind_execution (enter_loop iw (empty_iteration_parent expected env following) induction [] [] body index bound stride [] rest)
      (fun control=>Returned (control,memory)).
Proof.
  intros iw cfg context expected lower upper step induction body following env rest memory index bound stride
    Hcontext Hlower Hupper Hstep Hindex Hbound Hstride.
  unfold step_thread;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;
    rewrite Hlower;cbn [bind_execution];rewrite Hupper;cbn [bind_execution];rewrite Hstep;cbn [bind_execution lookup_bindings].
  unfold begin_loop;cbn [length Nat.eqb andb runtime_arguments_check].
  assert (Hvalid:forall value,0<=value<scalar_half iw Index -> value_well_formed iw (Bits Index value)).
  { intros value Hvalue;unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index] [Bits Index index;Bits Index bound;Bits Index stride]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) (Hvalid _ Hindex)),
      (proj2 (value_wfb_spec _ _) (Hvalid _ Hbound)),(proj2 (value_wfb_spec _ _) (Hvalid stride ltac:(lia)));reflexivity. }
  rewrite Harguments;cbn [andb];rewrite (signed_nonnegative_index iw index Hindex),(signed_nonnegative_index iw bound Hbound),
    (signed_nonnegative_index iw stride ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstride));reflexivity.
Qed.
Definition canonical_parametric_entry bound settings (P:memref_descriptor->Prop) expected first following rest lower upper_id step induction body owner upper stride thread :=
  exists context parent,
    thread=single_thread context (ThreadRunning expected []
      (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) parent (rest context)) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first parent /\
    control_views P (ThreadRunning expected []
      (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) parent (rest context)) /\
    parent lower=Some (ScalarBinding (Bits Index (owner context))) /\
    parent upper_id=Some (ScalarBinding (Bits Index upper)) /\ parent step=Some (ScalarBinding (Bits Index stride)).
Theorem canonical_parametric_entry_execute : forall bound settings P expected first following rest lower upper_id step induction body owner upper stride memory,
  (induction<bound)%nat -> first induction=None ->
  0<=upper -> 0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  forall thread,canonical_parametric_entry bound settings P expected first following rest lower upper_id step induction body owner upper stride thread ->
  exists next,memory_preserving_participant settings memory P thread next /\
    canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride 0 next /\
    participant_iteration_owner owner thread=participant_iteration_owner owner next.
Proof.
  intros bound settings P expected first following rest lower upper_id step induction body owner upper stride memory
    Hid Hfresh Hupper Hstride Hlast thread [context [parent [Ethread [Hcontext [Howner [Hparent [Hviews [Hlower [Hhigh Hstep]]]]]]]]].
  assert (Hparent_fresh:parent induction=None) by (rewrite <-(Hparent _ Hid);exact Hfresh).
  destruct (parametric_enter_loop_total (launch_index_width (settings_limits settings)) expected parent (following context) (rest context) induction body (owner context) upper stride
    Hparent_fresh ltac:(intros Hactive;unfold signed_index_range;pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia))
    as [active Eactive].
  assert (Estep:step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context)
    (ThreadRunning expected [] (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) parent (rest context))
    memory=Returned (active,memory)).
  { rewrite (void_parametric_loop_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (bound_context_execution _ _ _ Hcontext) Hlower Hhigh Hstep ltac:(lia) ltac:(lia) Hstride),Eactive;reflexivity. }
  pose proof (thread_execution_once _ _ _ _ _ _ _ Estep) as Hrun.
  exists (single_thread context active);split.
  - exists context,(ThreadRunning expected [] (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context))
      parent (rest context)),active;auto.
  - split;[|rewrite Ethread;reflexivity].
    exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
      split;[exact Hparent|];split.
    + eapply thread_execution_views;[exact Hrun|exact Hviews].
    + rewrite (iteration_frontier_initial (owner context) stride ltac:(lia) Howner);exact Eactive.
Qed.
Theorem canonical_parametric_enter_pool : forall bound settings P expected first following rest lower upper_id step induction body owner owners upper stride threads memory,
  (induction<bound)%nat -> first induction=None -> memory_global_domains memory ->
  0<=upper -> 0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  map (participant_iteration_owner owner) threads=owners ->
  Forall (canonical_parametric_entry bound settings P expected first following rest lower upper_id step induction body owner upper stride) threads ->
  forall state,collective_settings state=settings -> collective_memory state=memory -> collective_threads state=threads ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\
    canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride 0 next /\
    collective_memory next=memory /\ collective_publications next=collective_publications state.
Proof.
  intros bound settings P expected first following rest lower upper_id step induction body owner owners upper stride threads memory
    Hid Hfresh Hglobal Hupper Hstride Hlast Howners Hthreads state Es Em Et.
  destruct (finite_participant_choices Z (participant_iteration_owner owner) (memory_preserving_participant settings memory P)
    (canonical_parametric_participant bound settings P expected first following rest induction body owner upper stride 0) threads)
    as [mapped [Hrun [Hmapped Howner_map]]].
  - intros thread Hin;eapply canonical_parametric_entry_execute;
      [exact Hid|exact Hfresh|exact Hupper|exact Hstride|exact Hlast|].
    apply (proj1 (Forall_forall _ _) Hthreads);exact Hin.
  - destruct (collective_pool_memory_preserving settings memory P threads mapped Hrun state [] [] Es Em ltac:(cbn;rewrite app_nil_r;exact Et))
      as [schedule [events Erun]].
    cbn [app] in Erun;rewrite app_nil_r in Erun.
    exists schedule,events,(with_collective state mapped memory (collective_publications state));split;[exact Erun|];split;[|auto].
    unfold canonical_parametric_frontier;cbn [with_collective collective_settings collective_memory collective_threads].
    split;[exact Es|];split;[exact Hglobal|];split;[rewrite <-Howner_map;exact Howners|exact Hmapped].
Qed.

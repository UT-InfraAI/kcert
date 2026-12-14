(** * Construct the nested outer frontier from actual prefix execution.
    Every participant executes the pure prefix and outer-loop entry. Group
    construction retains both owner lists and the complete initial memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence memory.RankOneAccess base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext execution.IterationControl execution.IterationFrontier execution.ParametricIterationContinuation correspondence.CanonicalParametricEntry correspondence.CanonicalIterationSchedule collective.CollectivePoolExecution admission.MappedCollectiveAdmission correspondence.CanonicalGroupedIteration mapping.NestedRowResumption mapping.NestedGroupedExecution.
Import ListNotations.
Open Scope Z_scope.
Theorem nested_outer_prefix_participant : forall settings P prefix initial parents lower upper step induction body row_owner rows stride memory context,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  forallb pure_prefix_instruction prefix=true ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context) prefix initial=
    Returned (parents context) ->
  parents context lower=Some (ScalarBinding (Bits Index (row_owner context))) ->
  parents context upper=Some (ScalarBinding (Bits Index rows)) -> parents context step=Some (ScalarBinding (Bits Index stride)) ->
  parents context induction=None -> 0<=row_owner context<stride -> 0<=rows ->
  0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  control_views P (initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial) ->
  exists next,
    memory_preserving_participant settings memory P
      (single_thread context (initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial)) next /\
    outer_row_entered settings P parents induction body (row_owner context) rows stride next /\
    thread_context (collective_thread next)=context.
Proof.
  intros settings P prefix initial parents lower upper step induction body row_owner rows stride memory context
    Hcontext Hpure Eprefix Hlower Hupper Hstep Hfresh Howner Hrows Hstride Hlast Hviews.
  pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
  pose proof (pure_prefix_thread_execution prefix (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) ReturnExit [] (iteration_loop_region lower upper step induction body)
    initial (parents context) memory FinishThread Hphysical Hpure Eprefix) as Hprefix.
  destruct (parametric_enter_loop_total (launch_index_width (settings_limits settings)) ReturnExit (parents context)
    (RegionEnd ReturnExit []) FinishThread induction body (row_owner context) rows stride Hfresh
    ltac:(intros Hactive;unfold signed_index_range;pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia))
    as [control Eenter].
  assert (Hrun:thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context)
    (initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial) memory control memory).
  { eapply thread_execution_trans;[exact Hprefix|apply thread_execution_once].
    unfold iteration_loop_region.
    rewrite (void_parametric_loop_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hphysical Hlower Hupper Hstep
      ltac:(lia) ltac:(lia) Hstride),Eenter;reflexivity. }
  exists (single_thread context control);split.
  - exists context,(initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial),control;auto.
  - split;[|reflexivity].
    exists context,control;split;[reflexivity|];split;[exact Hcontext|];split.
    + eapply thread_execution_views;[exact Hrun|exact Hviews].
    + exact Eenter.
Qed.
Definition nested_initial_group settings P program initial row_owner column_owner column_stride row_stride group :=
  0<=iteration_group_owner group<row_stride /\
  NoDup (map (participant_iteration_owner column_owner) (iteration_group_threads group)) /\
  (forall value,0<=value<column_stride -> In value (map (participant_iteration_owner column_owner) (iteration_group_threads group))) /\
  Forall (fun thread=>exists context,
    thread=single_thread context (initial_thread_control program initial) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    row_owner context=iteration_group_owner group /\ control_views P (initial_thread_control program initial)) (iteration_group_threads group).
Theorem nested_initial_group_execute : forall settings P prefix initial parents lower upper step induction body row_owner column_owner
    column_stride rows row_stride memory group,
  forallb pure_prefix_instruction prefix=true ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context) prefix initial=
      Returned (parents context) /\
    parents context lower=Some (ScalarBinding (Bits Index (row_owner context))) /\
    parents context upper=Some (ScalarBinding (Bits Index rows)) /\ parents context step=Some (ScalarBinding (Bits Index row_stride)) /\
    parents context induction=None) ->
  0<=rows -> 0<row_stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+row_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  nested_initial_group settings P (iteration_prefix_region prefix lower upper step induction body) initial row_owner column_owner column_stride row_stride group ->
  exists next,
    Forall2 (memory_preserving_participant settings memory P) (iteration_group_threads group) (iteration_group_threads next) /\
    nested_group_phase settings P parents induction body column_owner column_stride rows row_stride 0 next /\
    iteration_group_owner next=iteration_group_owner group.
Proof.
  intros settings P prefix initial parents lower upper step induction body row_owner column_owner column_stride rows row_stride memory group
    Hpure Hparents Hrows Hstride Hlast [Howner [Hunique [Hcomplete Hthreads]]].
  destruct (finite_participant_choices Z (participant_iteration_owner column_owner) (memory_preserving_participant settings memory P)
    (outer_row_entered settings P parents induction body (iteration_group_owner group) rows row_stride) (iteration_group_threads group))
    as [threads [Hrun [Hentered Howners]]].
  - intros old Hin;destruct ((proj1 (Forall_forall _ _) Hthreads) old Hin) as [context [Eold [Hcontext [Eowner Hviews]]]].
    destruct (Hparents context Hcontext) as [Eprefix [Hlower [Hupper [Hstep Hfresh]]]].
    destruct (nested_outer_prefix_participant settings P prefix initial parents lower upper step induction body row_owner rows row_stride memory context
      Hcontext Hpure Eprefix Hlower Hupper Hstep Hfresh ltac:(rewrite Eowner;exact Howner) Hrows Hstride Hlast Hviews)
      as [next [Hrun [Hnext Econtext]]].
    exists next;split;[rewrite Eold;exact Hrun|];split;[rewrite <-Eowner;exact Hnext|].
    unfold participant_iteration_owner;rewrite Eold;cbn [single_thread collective_thread thread_context];rewrite Econtext;reflexivity.
  - exists {|iteration_group_owner:=iteration_group_owner group;iteration_group_threads:=threads|};split;[exact Hrun|];split;[|reflexivity].
    unfold nested_group_phase;cbn [iteration_group_owner iteration_group_threads];split;[exact Howner|];split.
    + rewrite <-Howners;exact Hunique.
    + split;[rewrite <-Howners;exact Hcomplete|].
      rewrite (iteration_frontier_initial _ _ (proj1 Hstride) Howner);exact Hentered.
Qed.
Definition group_thread_relation (R:barrier_thread->barrier_thread->Prop) first second :=
  Forall2 R (iteration_group_threads first) (iteration_group_threads second).
Lemma group_thread_relation_pool : forall R first second,
  Forall2 (group_thread_relation R) first second -> Forall2 R (iteration_group_pool first) (iteration_group_pool second).
Proof.
  intros R first second H;induction H;[constructor|].
  cbn [iteration_group_pool map concat];apply Forall2_app;[exact H|exact IHForall2].
Qed.
Lemma finite_iteration_group_choices : forall R phase groups,
  (forall group,In group groups -> exists next,group_thread_relation R group next /\ phase next /\ iteration_group_owner next=iteration_group_owner group) ->
  exists mapped,Forall2 (group_thread_relation R) groups mapped /\ Forall phase mapped /\ map iteration_group_owner mapped=map iteration_group_owner groups.
Proof.
  intros R phase groups;induction groups as [|group rest IH];intros H.
  - exists [];split;[constructor|];split;[constructor|reflexivity].
  - destruct (H group (or_introl eq_refl)) as [next [Hrun [Hphase Eowner]]].
    destruct (IH ltac:(intros value Hin;apply H;right;exact Hin)) as [mapped [Hpairs [Hphases Eowners]]].
    exists (next::mapped);split;[constructor;assumption|];split;[constructor;assumption|cbn;rewrite Eowner,Eowners;reflexivity].
Qed.
Theorem nested_initial_groups_execute : forall settings P prefix initial parents lower upper step induction body row_owner column_owner
    column_stride rows row_stride memory groups state,
  forallb pure_prefix_instruction prefix=true ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context) prefix initial=
      Returned (parents context) /\
    parents context lower=Some (ScalarBinding (Bits Index (row_owner context))) /\
    parents context upper=Some (ScalarBinding (Bits Index rows)) /\ parents context step=Some (ScalarBinding (Bits Index row_stride)) /\
    parents context induction=None) ->
  0<=rows -> 0<row_stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+row_stride<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains memory ->
  Forall (nested_initial_group settings P (iteration_prefix_region prefix lower upper step induction body) initial row_owner column_owner column_stride row_stride) groups ->
  collective_settings state=settings -> collective_memory state=memory -> collective_threads state=iteration_group_pool groups ->
  exists schedule events mapped next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=memory /\
    map iteration_group_owner mapped=map iteration_group_owner groups /\
    grouped_iteration_frontier settings (nested_group_phase settings P parents induction body column_owner column_stride rows row_stride) 0 mapped next.
Proof.
  intros settings P prefix initial parents lower upper step induction body row_owner column_owner column_stride rows row_stride memory groups state
    Hpure Hparents Hrows Hstride Hlast Hglobal Hgroups Es Em Et.
  destruct (finite_iteration_group_choices (memory_preserving_participant settings memory P)
    (nested_group_phase settings P parents induction body column_owner column_stride rows row_stride 0) groups)
    as [mapped [Hpairs [Hphases Eowners]]].
  - intros group Hin;eapply nested_initial_group_execute;
      [exact Hpure|exact Hparents|exact Hrows|exact Hstride|exact Hlast|].
    apply (proj1 (Forall_forall _ _) Hgroups);exact Hin.
  - destruct (collective_pool_memory_preserving settings memory P _ _ (group_thread_relation_pool _ _ _ Hpairs) state [] [] Es Em
      ltac:(cbn;rewrite app_nil_r;exact Et)) as [schedule [events Erun]].
    cbn [app] in Erun;rewrite app_nil_r in Erun.
    exists schedule,events,mapped,(with_collective state (iteration_group_pool mapped) memory (collective_publications state));
      split;[exact Erun|];split;[reflexivity|];split;[exact Eowners|].
    split;[exact Es|];split;[exact Hglobal|];split;[reflexivity|exact Hphases].
Qed.

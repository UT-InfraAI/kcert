(** * A shared executor for one nested source iteration.
    A source row supplies the effects. Actual outer-loop entry, readonly setup,
    inner mapping, and saved-frame resumption construct the mapped row trace. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFootprints execution.ParametricIterationContinuation readonly.ReadonlySetup correspondence.CanonicalIterationSchedule correspondence.CanonicalReadonlyLoop correspondence.CanonicalReadonlyLoopExecution correspondence.CanonicalParametricIteration mapping.NestedRowResumption.
Import ListNotations.
Open Scope Z_scope.
Definition readonly_row_region instructions lower upper step induction body :=
  fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd YieldExit [])) instructions.
Definition nested_parent_compatibility bound settings first parents lower step owner stride :=
  forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    environments_agree_below bound first (parents context) /\ 0<=owner context<stride /\
    parents context lower=Some (ScalarBinding (Bits Index (owner context))) /\ parents context step=Some (ScalarBinding (Bits Index stride)).
Theorem outer_row_setup_ready : forall bound settings P first parents row_induction instructions lower upper_id step column_induction body owner columns column_stride
    row rows row_stride first_row,
  (row_induction<bound)%nat -> (upper_id<bound)%nat ->
  first upper_id=Some (ScalarBinding (Bits Index columns)) ->
  bind_fresh first row_induction (ScalarBinding (make_bits (launch_index_width (settings_limits settings)) Index row))=Returned first_row ->
  nested_parent_compatibility bound settings first parents lower step owner column_stride -> row<rows ->
  forall thread,outer_row_entered settings P parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
    row rows row_stride thread ->
  canonical_readonly_loop_ready bound settings P YieldExit first_row instructions row_loop_following
    (nested_row_rest parents row_induction (readonly_row_region instructions lower upper_id step column_induction body) row rows row_stride)
    lower upper_id step column_induction body owner columns column_stride thread.
Proof.
  intros bound settings P first parents row_induction instructions lower upper_id step column_induction body owner columns column_stride row rows row_stride
    first_row Hrow_id Hupper_id Hupper Efirst Hparents Hactive thread [context [control [Ethread [Hcontext [Hviews Eenter]]]]].
  destruct (Hparents context Hcontext) as [Hagree [Howner [Hlower Hstep]]].
  destruct (parametric_enter_loop_active_origin (launch_index_width (settings_limits settings)) ReturnExit (parents context) (RegionEnd ReturnExit [])
    FinishThread row_induction (readonly_row_region instructions lower upper_id step column_induction body) row rows row_stride control Hactive Eenter)
    as [env [Eenv Econtrol]].
  destruct (bounded_bind_fresh bound first (parents context) row_induction _ first_row Hagree Hrow_id Efirst)
    as [actual [Eactual Hagree_row]].
  rewrite Eenv in Eactual;inversion Eactual;subst actual.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Eenv) as Hbindings.
  assert (Hparent_upper:parents context upper_id=Some (ScalarBinding (Bits Index columns))) by (rewrite <-(Hagree _ Hupper_id);exact Hupper).
  exists context,env;split;[rewrite Ethread,Econtrol;reflexivity|];split;[exact Hcontext|];split;[exact Howner|];split;[exact Hagree_row|];split.
  - rewrite Econtrol in Hviews;exact Hviews.
  - split;[exact (Hbindings _ _ Hlower)|];split;[exact (Hbindings _ _ Hparent_upper)|exact (Hbindings _ _ Hstep)].
Qed.
Theorem nested_source_row_execution : forall bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body
    owner owners columns column_stride rows row_stride serial_context row_fuel row state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  collective_settings state=settings -> memory_global_domains (collective_memory state) ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first upper_id=Some (ScalarBinding (Bits Index columns)) ->
  first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> bounded_elementwise_region bound body ->
  nested_parent_compatibility bound settings first parents lower step owner column_stride ->
  0<=columns -> 0<column_stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+column_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<row_stride -> rows+row_stride<=scalar_half (launch_index_width (settings_limits settings)) Index -> 0<=row<rows ->
  NoDup owners -> (forall value,0<=value<column_stride -> In value owners) ->
  map (participant_iteration_owner owner) (collective_threads state)=owners ->
  Forall (outer_row_entered settings P parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
    row rows row_stride) (collective_threads state) ->
  loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) row_induction [] []
    (readonly_row_region instructions source_lower upper_id source_step column_induction body)
    (eval_region_in_context row_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)
    row [] (collective_memory state)=Returned ([],final) ->
  exists schedule events next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\
    Forall (outer_row_entered settings P parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
      (row+row_stride) rows row_stride) (collective_threads next) /\
    collective_settings next=collective_settings state /\ collective_capabilities next=collective_capabilities state /\
    collective_publications next=collective_publications state /\
    map (fun thread=>thread_context (collective_thread thread)) (collective_threads next)=
      map (fun thread=>thread_context (collective_thread thread)) (collective_threads state) /\ memory_global_domains final.
Proof.
  intros bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body owner owners columns column_stride
    rows row_stride serial_context row_fuel row state final Hserial Es Hglobal Hrow_id Hcolumn_id Hupper_id Hdistinct Hrow_fresh Hcolumn_fresh
    Hsource_lower Hsource_upper Hsource_step Hread Hbounded Hframe Hbody Hparents Hcolumns Hcolumn_stride Hcolumn_last Hrow_stride Hrow_last Hrow
    Hunique Hcomplete Howners Hthreads Esource.
  unfold loop_region_body in Esource;cbn [iteration_parent resume_environment bind_runtime_values] in Esource.
  destruct (bind_fresh first row_induction (ScalarBinding (make_bits (launch_index_width (settings_limits settings)) Index row)))
    as [first_row|r| |r|r] eqn:Efirst;cbn [bind_execution bind_runtime_values] in Esource;try discriminate.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Efirst) as Hbindings.
  assert (Hfirst_row_column:first_row column_induction=None).
  { rewrite (bind_fresh_frame _ _ _ _ column_induction Efirst ltac:(congruence));exact Hcolumn_fresh. }
  assert (Hready:Forall (canonical_readonly_loop_ready bound settings P YieldExit first_row instructions row_loop_following
    (nested_row_rest parents row_induction (readonly_row_region instructions lower upper_id step column_induction body) row rows row_stride)
    lower upper_id step column_induction body owner columns column_stride) (collective_threads state)).
  { apply Forall_forall;intros thread Hin;eapply outer_row_setup_ready with (first:=first);
      [exact Hrow_id|exact Hupper_id|exact Hsource_upper|exact Efirst|exact Hparents|exact (proj2 Hrow)|].
    apply (proj1 (Forall_forall _ _) Hthreads);exact Hin. }
  destruct (source_readonly_loop_canonical bound settings P first_row instructions
    (nested_row_rest parents row_induction (readonly_row_region instructions lower upper_id step column_induction body) row rows row_stride)
    source_lower upper_id source_step lower step column_induction body owner owners columns column_stride serial_context row_fuel state final
    Hserial Es Hglobal Hread Hbounded Hframe Hfirst_row_column Hcolumn_id Hbody
    (Hbindings _ _ Hsource_lower) (Hbindings _ _ Hsource_upper) (Hbindings _ _ Hsource_step)
    Hcolumns Hcolumn_stride Hcolumn_last Hunique Hcomplete Howners Hready Esource)
    as [row_schedule [row_events [completed [local [Erow [Ememory [Hresumed [Esettings [Ecapabilities [Epublications Econtexts]]]]]]]]]].
  pose proof (proj1 (proj2 Hresumed)) as Hcompleted_global.
  assert (Hparents_fresh:forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    parents context row_induction=None).
  { intros context Hcontext;destruct (Hparents context Hcontext) as [Hagree Hother];rewrite <-(Hagree _ Hrow_id);exact Hrow_fresh. }
  destruct (collective_row_resumption bound settings P local parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
    row rows row_stride owner owners column_stride completed (proj1 Hrow) Hrow_stride Hrow_last Hparents_fresh Hresumed)
    as [resume_schedule [resume_events [threads [Eresume [Hnext Eresumed_contexts]]]]].
  exists (row_schedule++resume_schedule),(row_events++resume_events),
    (with_collective completed threads (collective_memory completed) (collective_publications completed));split.
  - rewrite run_trace_append,Erow;cbn [bind_execution];rewrite Eresume;reflexivity.
  - cbn [with_collective collective_memory collective_threads collective_settings collective_capabilities collective_publications];
      split;[exact Ememory|];split;[exact Hnext|];split;[exact Esettings|];split;[exact Ecapabilities|];split;[exact Epublications|].
    split;[rewrite Eresumed_contexts;exact Econtexts|rewrite <-Ememory;exact Hcompleted_global].
Qed.

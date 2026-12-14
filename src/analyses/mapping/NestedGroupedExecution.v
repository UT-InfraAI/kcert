(** * Instantiate the shared group scheduler with nested row execution.
    Ownership of an outer residue belongs to one participant group. Every
    group covers the inner residues and uses the same source-derived executor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier readonly.ReadonlySetup correspondence.CanonicalIterationSchedule correspondence.CanonicalGroupedIteration collective.CollectiveControlInvariant collective.CollectiveGroupExecution mapping.NestedRowResumption mapping.NestedRowExecution.
Import ListNotations.
Open Scope Z_scope.
Definition nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride cutoff group :=
  0<=iteration_group_owner group<row_stride /\
  NoDup (map (participant_iteration_owner owner) (iteration_group_threads group)) /\
  (forall value,0<=value<columns_stride -> In value (map (participant_iteration_owner owner) (iteration_group_threads group))) /\
  Forall (outer_row_entered settings P parents row_induction row_body
    (iteration_frontier cutoff (iteration_group_owner group) row_stride) rows row_stride) (iteration_group_threads group).
Theorem nested_group_waiting : forall settings P parents row_induction row_body owner columns_stride rows row_stride,
  grouped_iteration_waiting row_stride (nested_group_phase settings P parents row_induction row_body owner columns_stride rows row_stride).
Proof.
  intros settings P parents row_induction row_body owner columns_stride rows row_stride cutoff group Hstride
    [Howner [Hunique [Hcomplete Hthreads]]] Hother.
  unfold nested_group_phase;split;[exact Howner|];split;[exact Hunique|];split;[exact Hcomplete|].
  rewrite (iteration_frontier_waiting cutoff (iteration_group_owner group) row_stride Hstride Howner ltac:(congruence));exact Hthreads.
Qed.
Theorem outer_row_entered_views : forall settings P parents induction body index upper stride state,
  collective_settings state=settings -> Forall (outer_row_entered settings P parents induction body index upper stride) (collective_threads state) ->
  collective_control_invariant P (fun _ _ _=>True) state.
Proof.
  intros settings P parents induction body index upper stride state Es Hthreads;apply Forall_forall;intros thread Hin.
  destruct ((proj1 (Forall_forall _ _) Hthreads) thread Hin) as [context [control [Ethread [Hcontext [Hviews Eenter]]]]].
  exists context,control;split;[exact Ethread|];rewrite Es;auto.
Qed.
Theorem nested_group_executor : forall bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body
    owner columns column_stride rows row_stride serial_context row_fuel,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first upper_id=Some (ScalarBinding (Bits Index columns)) ->
  first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> bounded_elementwise_region bound body ->
  nested_parent_compatibility bound settings first parents lower step owner column_stride ->
  0<=columns -> 0<column_stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+column_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<row_stride -> rows+row_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  grouped_iteration_executor settings rows row_stride
    (nested_group_phase settings P parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
      owner column_stride rows row_stride)
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) row_induction [] []
      (readonly_row_region instructions source_lower upper_id source_step column_induction body)
      (eval_region_in_context row_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)).
Proof.
  intros bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body owner columns column_stride
    rows row_stride serial_context row_fuel Hserial Hrow_id Hcolumn_id Hupper_id Hdistinct Hrow_fresh Hcolumn_fresh
    Hsource_lower Hsource_upper Hsource_step Hread Hbounded Hframe Hbody Hparents Hcolumns Hcolumn_stride Hcolumn_last Hrow_stride Hrow_last
    cutoff group state prefix suffix final Hstride Hcutoff [Howner [Hunique [Hcomplete Hthreads]]] Eowner Es Hglobal Et Esource.
  rewrite (iteration_frontier_selected cutoff (iteration_group_owner group) row_stride Hstride Howner (eq_sym Eowner)) in Hthreads.
  set (selected:=with_collective state (iteration_group_threads group) (collective_memory state) (collective_publications state)).
  destruct (nested_source_row_execution bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body owner
    (map (participant_iteration_owner owner) (iteration_group_threads group)) columns column_stride rows row_stride serial_context row_fuel cutoff selected final
    Hserial Es Hglobal Hrow_id Hcolumn_id Hupper_id Hdistinct Hrow_fresh Hcolumn_fresh Hsource_lower Hsource_upper Hsource_step
    Hread Hbounded Hframe Hbody Hparents Hcolumns Hcolumn_stride Hcolumn_last Hrow_stride Hrow_last Hcutoff Hunique Hcomplete (eq_refl _) Hthreads Esource)
    as [schedule [events [completed [Erun [Ememory [Hnext [Esettings [Ecapabilities [Epublications [Econtexts Hfinal]]]]]]]]]].
  set (next:={|iteration_group_owner:=iteration_group_owner group;iteration_group_threads:=collective_threads completed|}).
  assert (Eowners:map (participant_iteration_owner owner) (collective_threads completed)=
    map (participant_iteration_owner owner) (iteration_group_threads group)).
  { pose proof (f_equal (map owner) Econtexts) as H;rewrite !map_map in H;exact H. }
  assert (Efull:run_trace (map (shift_group_action (length prefix)) schedule) state=Returned
    (embed_collective_group state prefix suffix completed,events)).
  { eapply advance_trace_group_embed;[|exact Erun|reflexivity|reflexivity|reflexivity|reflexivity|exact Et].
    eapply fixed_view_trace_advances;[|exact Erun].
    eapply outer_row_entered_views;[exact Es|exact Hthreads]. }
  exists (map (shift_group_action (length prefix)) schedule),events,next;split.
  - unfold embed_collective_group in Efull;rewrite Ememory,Epublications in Efull;exact Efull.
  - split;[reflexivity|];split;[|exact Hfinal].
    unfold nested_group_phase;cbn [next iteration_group_owner iteration_group_threads];split;[exact Howner|];
      split;[rewrite Eowners;exact Hunique|];split;[rewrite Eowners;exact Hcomplete|].
    rewrite (iteration_frontier_advance cutoff (iteration_group_owner group) row_stride Hstride Howner (eq_sym Eowner));exact Hnext.
Qed.

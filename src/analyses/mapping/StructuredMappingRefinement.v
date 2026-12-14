(** * Rectangular mapping from a shared body-execution capability.
    Canonical schedules use the same body and serial inner-loop order.
    The body capability is independent of the particular kernel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext CompactParticipants ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence readonly.ReadonlySetup execution.IterationControl execution.IterationFootprints execution.IterationFrontier execution.ParametricIterationContinuation correspondence.CanonicalIterationSchedule collective.CollectiveThreadExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission correspondence.CanonicalParametricEntry correspondence.CanonicalParametricIteration correspondence.CanonicalParametricGroup correspondence.SerialReadonlyLoopEvaluation correspondence.SerialLoopEvaluation correspondence.CanonicalReadonlyLoop correspondence.CanonicalReadonlyLoopExecution collective.CollectiveControlInvariant collective.CollectiveGroupExecution correspondence.CanonicalGroupedIteration mapping.NestedRowResumption mapping.NestedRowExecution mapping.NestedGroupedExecution mapping.NestedLoopMappingRefinement mapping.NestedGroupedCompletion mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings mapping.RectangularMappingInitialization mapping.RectangularMappingRefinement prefix.PurePrefix prefix.PurePrefixCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Theorem serial_body_parametric_iteration_with_body : forall bound fuel iw cfg serial_context mapped_context expected first second following rest
    induction body index upper stride control memory final,
  check_execution_context iw serial_context=Returned tt -> check_execution_context iw mapped_context=Returned tt ->
  memory_global_domains memory -> environments_agree_below bound first second -> (induction<bound)%nat ->
  context_independent_body bound body -> index<upper ->
  (forall next,index<=next<upper -> signed_index_range iw (next+stride)) -> 0<stride ->
  enter_loop iw (empty_iteration_parent expected second following) induction [] [] body index upper stride [] rest=Returned control ->
  loop_region_body iw (iteration_parent first) induction [] [] body
    (eval_region_in_context fuel iw cfg serial_context) index [] memory=Returned ([],final) ->
  exists next,enter_loop iw (empty_iteration_parent expected second following) induction [] [] body
    (index+stride) upper stride [] rest=Returned next /\
    thread_execution iw cfg mapped_context control memory next final /\ memory_global_domains final.
Proof.
  intros bound fuel iw cfg serial_context mapped_context expected first second following rest induction body index upper stride control memory final
    Hserial Hmapped Hglobal Hagree Hid Hbody Hactive Hrange Hstride Econtrol Ebody.
  unfold loop_region_body in Ebody;cbn [iteration_parent resume_environment bind_runtime_values] in Ebody.
  destruct (bind_fresh first induction (ScalarBinding (make_bits iw Index index))) as [local|r| |r|r] eqn:Ebind;
    cbn [bind_execution bind_runtime_values] in Ebody;try discriminate.
  destruct (parametric_enter_loop_active_origin _ _ _ _ _ _ _ _ _ _ _ Hactive Econtrol) as [mapped [Emapped ->]].
  destruct (bounded_bind_fresh _ _ _ _ _ _ Hagree Hid Ebind) as [actual [Eactual Hagree_local]].
  rewrite Emapped in Eactual;inversion Eactual;subst actual.
  destruct (Hbody fuel iw cfg serial_context mapped_context
    local mapped memory final Hserial Hmapped Hglobal Hagree_local Ebody) as [Eiteration Hfinal].
  assert (Hnone:first induction=None).
  { unfold bind_fresh in Ebind;destruct (first induction);[discriminate|reflexivity]. }
  assert (Hmapped_none:second induction=None) by (rewrite <-(Hagree _ Hid);exact Hnone).
  destruct (parametric_enter_loop_total iw expected second following rest induction body (index+stride) upper stride
    Hmapped_none ltac:(intros Hnext;apply Hrange;lia)) as [next Enext].
  exists next;split;[exact Enext|];split;[|exact Hfinal].
  eapply eval_region_thread_execution;[exact Eiteration|].
  cbn [resume_continuation empty_iteration_frame loop_parent loop_induction loop_arguments loop_types
    loop_region loop_next_index loop_upper loop_step];exact Enext.
Qed.

Theorem canonical_parametric_scalar_executor_with_body : forall bound settings P expected first following rest induction body owner upper stride
    serial_context fuel,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (induction<bound)%nat -> context_independent_body bound body ->
  canonical_parametric_executor bound settings P expected first following rest induction body owner upper stride
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context)).
Proof.
  intros bound settings P expected first following rest induction body owner upper stride serial_context fuel Hserial Hid Hbody
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Eenter Ebody.
  eapply serial_body_parametric_iteration_with_body;
    [exact Hserial|eapply bound_context_execution;exact Hcontext|exact Hglobal|exact Hparent|
     exact Hid|exact Hbody|exact (proj2 Hindex)| |exact Hstride|exact Eenter|exact Ebody].
  intros next Hnext;unfold signed_index_range.
  pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia.
Qed.

Theorem source_readonly_loop_canonical_with_body : forall bound settings P first instructions rest source_lower upper_id source_step lower step induction body owner owners upper stride
    serial_context fuel state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  collective_settings state=settings -> memory_global_domains (collective_memory state) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id induction) instructions=true -> first induction=None -> (induction<bound)%nat ->
  context_independent_body bound body ->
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
    (canonical_parametric_scalar_executor_with_body bound settings P YieldExit local row_loop_following rest induction body owner upper stride serial_context body_fuel Hserial Hid Hbody)
    Hfrontier Eloop) as [inner_schedule [inner_events [next [Einner [Hresumed Efinal]]]]].
  assert (Erun:run_trace (setup_schedule++entry_schedule++inner_schedule) state=Returned (next,setup_events++entry_events++inner_events)).
  { rewrite run_trace_append,Esetup_run;cbn [bind_execution];fold prepared;rewrite run_trace_append,Eentry;cbn [bind_execution];rewrite Einner;reflexivity. }
  exists (setup_schedule++entry_schedule++inner_schedule),(setup_events++entry_events++inner_events),next,local;
    split;[exact Erun|];split;[exact Efinal|];split;[exact Hresumed|].
  eapply advance_trace_configuration;[|exact Erun].
  eapply fixed_view_trace_advances;[|exact Erun].
  eapply canonical_readonly_ready_views;[exact Es|exact Hthreads].
Qed.

Theorem nested_source_row_execution_with_body : forall bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body
    owner owners columns column_stride rows row_stride serial_context row_fuel row state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  collective_settings state=settings -> memory_global_domains (collective_memory state) ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first upper_id=Some (ScalarBinding (Bits Index columns)) ->
  first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> context_independent_body bound body ->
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
  destruct (source_readonly_loop_canonical_with_body bound settings P first_row instructions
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

Theorem nested_group_executor_with_body : forall bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body
    owner columns column_stride rows row_stride serial_context row_fuel,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first upper_id=Some (ScalarBinding (Bits Index columns)) ->
  first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> context_independent_body bound body ->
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
  destruct (nested_source_row_execution_with_body bound settings P first parents row_induction column_induction instructions source_lower upper_id source_step lower step body owner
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

Theorem nested_loop_mapping_complete_with_body : forall bound settings P first parents row_induction column_induction instructions source_lower rows_id upper_id source_step lower step body
    owner columns column_stride rows row_stride serial_context fuel groups state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first rows_id=Some (ScalarBinding (Bits Index rows)) ->
  first upper_id=Some (ScalarBinding (Bits Index columns)) -> first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> context_independent_body bound body ->
  nested_parent_compatibility bound settings first parents lower step owner column_stride ->
  0<=columns -> 0<column_stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+column_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=rows -> 0<row_stride -> rows+row_stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup (map iteration_group_owner groups) -> (forall value,0<=value<row_stride -> In value (map iteration_group_owner groups)) ->
  grouped_iteration_frontier settings
    (nested_group_phase settings P parents row_induction (readonly_row_region instructions lower upper_id step column_induction body)
      owner column_stride rows row_stride) 0 groups state ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context ReturnExit []
    (iteration_loop_region source_lower rows_id source_step row_induction
      (readonly_row_region instructions source_lower upper_id source_step column_induction body)) first (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros bound settings P first parents row_induction column_induction instructions source_lower rows_id upper_id source_step lower step body
    owner columns column_stride rows row_stride serial_context fuel groups state final Hserial Hrow_id Hcolumn_id Hupper_id Hdistinct Hrow_fresh Hcolumn_fresh
    Hsource_lower Hsource_rows Hsource_upper Hsource_step Hread Hbounded Hframe Hbody Hparents Hcolumns Hcolumn_stride Hcolumn_last
    Hrows Hrow_stride Hrow_last Hunique Hcomplete Hfrontier Esource.
  destruct (serial_void_loop_evaluation fuel _ _ serial_context source_lower rows_id source_step row_induction
    (readonly_row_region instructions source_lower upper_id source_step column_induction body) first (collective_memory state) rows final
    Hserial Hsource_lower Hsource_rows Hsource_step ltac:(lia) Esource) as [row_fuel Eloop].
  eapply nested_grouped_reference_complete with (iterations:=row_fuel);[exact Hrow_stride|exact Hunique|exact Hcomplete| |exact Hfrontier|exact Eloop].
  eapply nested_group_executor_with_body;
    [exact Hserial|exact Hrow_id|exact Hcolumn_id|exact Hupper_id|exact Hdistinct|exact Hrow_fresh|exact Hcolumn_fresh|
     exact Hsource_lower|exact Hsource_upper|exact Hsource_step|exact Hread|exact Hbounded|exact Hframe|exact Hbody|
     exact Hparents|exact Hcolumns|exact Hcolumn_stride|exact Hcolumn_last|exact Hrow_stride|exact Hrow_last].
Qed.

Theorem rectangular_mapping_complete_with_body : forall base settings P prefix initial first row_induction column_induction instructions
    source_lower rows_id upper_id source_step body columns rows grid block source_context fuel state final,
  settings_shape settings=rectangular_launch grid block ->
  check_launch (settings_limits settings) (rectangular_launch grid block)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  (forall id,(base<=id<base+4)%nat -> initial id=None) ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) source_context prefix initial=Returned first ->
  (row_induction<base)%nat -> (column_induction<base)%nat -> (rows_id<base)%nat -> (upper_id<base)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first rows_id=Some (ScalarBinding (Bits Index rows)) ->
  first upper_id=Some (ScalarBinding (Bits Index columns)) -> first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb base) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> context_independent_body base body ->
  0<=columns -> 0<block<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+block<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=rows -> 0<grid<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+grid<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains (collective_memory state) ->
  control_views P (initial_thread_control
    (rectangular_mapped_region prefix base rows_id row_induction instructions upper_id column_induction body) initial) ->
  collective_settings state=settings ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control
    (rectangular_mapped_region prefix base rows_id row_induction instructions upper_id column_induction body) initial))
      (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) source_context ReturnExit []
    (iteration_loop_region source_lower rows_id source_step row_induction
      (readonly_row_region instructions source_lower upper_id source_step column_induction body)) first (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros base settings P prefix initial first row_induction column_induction instructions source_lower rows_id upper_id source_step body
    columns rows grid block source_context fuel state final Eshape Hlaunch Hsource Hprefix Hfresh Efirst Hrow_id Hcolumn_id Hrows_id Hupper_id Hdistinct
    Erow Ecolumn Ezero Erows Ecolumns Eone Hread Hbounded Hframe Hbody Hcolumns Hblock Hcolumn_last Hrows Hgrid Hrow_last Hglobal Hviews Es Et Esource.
  destruct (rectangular_mapping_initialize settings P prefix initial first base rows_id row_induction
    (readonly_row_region instructions (base+2)%nat upper_id (base+3)%nat column_induction body) grid block rows
    (collective_memory state) state source_context Eshape Hlaunch Hsource Hprefix Hfresh Efirst Hrows_id Hrow_id Erows Erow Hrows Hgrid
    Hrow_last Hglobal Hviews Es eq_refl Et) as [prefix_schedule [early [groups [middle [Eprefix [Ememory [Eowners Hfrontier]]]]]]].
  assert (Hparents:nested_parent_compatibility base settings first
    (rectangular_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base initial)
    (base+2)%nat (base+3)%nat rectangular_column_owner block).
  { intros context Hcontext;rewrite Eshape in Hcontext.
    destruct (rectangular_prefix_environment_correct prefix base (settings_limits settings) source_context context grid block initial first
      Hsource Hcontext Hprefix Hfresh Efirst) as [Eactual [Hagree [Hlower [Hstride [Hcolumn Hstep]]]]].
    split;[exact Hagree|];split;[exact (proj2 (rectangular_launch_owner_ranges _ _ _ _ Hcontext))|];auto. }
  destruct (nested_loop_mapping_complete_with_body base settings P first
    (rectangular_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base initial)
    row_induction column_induction instructions source_lower rows_id upper_id source_step (base+2)%nat (base+3)%nat body
    rectangular_column_owner columns block rows grid source_context fuel groups middle final Hsource Hrow_id Hcolumn_id Hupper_id Hdistinct
    Erow Ecolumn Ezero Erows Ecolumns Eone Hread Hbounded Hframe Hbody Hparents Hcolumns Hblock Hcolumn_last Hrows (proj1 Hgrid) Hrow_last
    ltac:(rewrite Eowners;apply integer_sequence_unique)
    ltac:(intros value Hvalue;rewrite Eowners;apply integer_sequence_complete;exact Hvalue) Hfrontier
    ltac:(rewrite Ememory;exact Esource)) as [suffix [later [next [Esuffix Hnext]]]].
  exists (prefix_schedule++suffix),(early++later),next;split;[|exact Hnext].
  rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.

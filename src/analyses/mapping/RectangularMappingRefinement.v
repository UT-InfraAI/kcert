(** * Exact source memory for a fresh complete rectangular launch.
    The source prefix constructs all mapped parent environments. Shared launch
    geometry, initialization, row execution, and final returns form one trace. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence readonly.ReadonlySetup execution.IterationControl correspondence.CanonicalGroupedIteration mapping.NestedRowExecution mapping.NestedGroupedExecution mapping.NestedLoopMappingRefinement mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings mapping.RectangularMappingInitialization.
Import ListNotations.
Open Scope Z_scope.
Definition rectangular_mapped_region prefix base rows_id row_induction instructions upper_id column_induction body :=
  iteration_prefix_region (prefix++rectangular_generated_prefix base) base rows_id (base+1)%nat row_induction
    (readonly_row_region instructions (base+2)%nat upper_id (base+3)%nat column_induction body).
Theorem rectangular_mapping_complete : forall base settings P prefix initial first row_induction column_induction instructions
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
  forallb (readonly_setup_frames_id column_induction) instructions=true -> bounded_elementwise_region base body ->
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
  destruct (nested_loop_mapping_complete base settings P first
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

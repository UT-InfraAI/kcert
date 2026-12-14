(** * Fresh complete launches reach the rectangular outer frontier.
    Launch dimensions construct ordered groups. The original prefix and four
    generated GPU queries construct their environments for every context. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace FixedViews SingleThread Progress.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl correspondence.CanonicalGroupedIteration mapping.NestedGroupedExecution mapping.NestedGroupedInitialization mapping.RectangularLaunchGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch TiledOutputFoldPrefix TiledOutputFoldLaunchPrefix.
Import ListNotations.
Open Scope Z_scope.
Theorem tiled_output_fold_mapping_initialize : forall settings P prefix initial first base rows_id row_induction body grid block tiles static rows memory state source_context,
  settings_shape settings=tiled_output_fold_launch grid block tiles ->
  check_launch (settings_limits settings) (tiled_output_fold_launch grid block tiles)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  0<block -> 0<tiles -> grid*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  block*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    exists local,eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=Returned local) ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) source_context prefix initial=Returned first ->
  (rows_id<base)%nat -> (row_induction<base)%nat ->
  first rows_id=Some (ScalarBinding (Bits Index rows)) -> first row_induction=None ->
  0<=rows -> 0<grid<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+grid<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains memory ->
  control_views P (initial_thread_control
    (iteration_prefix_region (prefix++tiled_output_fold_launch_prefix base grid block tiles static) base rows_id (base+1)%nat row_induction body) initial) ->
  collective_settings state=settings -> collective_memory state=memory ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control
    (iteration_prefix_region (prefix++tiled_output_fold_launch_prefix base grid block tiles static) base rows_id (base+1)%nat row_induction body) initial))
      (materialize_participants (tiled_output_fold_launch grid block tiles) CompleteLaunchParticipants) ->
  exists schedule events groups next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=memory /\
    map iteration_group_owner groups=map Z.of_nat (seq 0 (Z.to_nat grid)) /\
    grouped_iteration_frontier settings
      (nested_group_phase settings P
        (tiled_output_fold_launch_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base grid block tiles static initial)
        row_induction body (tiled_output_fold_column_owner block tiles) (block*tiles) rows grid) 0 groups next.
Proof.
  intros settings P prefix initial first base rows_id row_induction body grid block tiles static rows memory state source_context
    Eshape Hlaunch Hsource Hbounded Hb Ht Hphysical_grid Hphysical_columns Htotal Efirst Hrows_id Hrow_id Erows Erow Hrows Hgrid Hlast Hglobal Hviews Es Em Et.
  assert (Hpure:forallb pure_prefix_instruction (prefix++tiled_output_fold_launch_prefix base grid block tiles static)=true).
  { rewrite forallb_app,(bounded_scalar_prefix_pure _ _ Hbounded),tiled_output_fold_launch_prefix_pure;reflexivity. }
  set (parents:=tiled_output_fold_launch_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base grid block tiles static initial).
  assert (Hparents:forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=Returned (parents context) /\
    parents context base=Some (ScalarBinding (Bits Index (tiled_output_fold_row_owner tiles context))) /\
    parents context rows_id=Some (ScalarBinding (Bits Index rows)) /\
    parents context (base+1)%nat=Some (ScalarBinding (Bits Index grid)) /\ parents context row_induction=None).
  { intros context Hcontext;rewrite Eshape in Hcontext.
    destruct (tiled_output_fold_launch_prefix_environment_correct prefix base (settings_limits settings) source_context context grid block tiles static initial first
      Hsource Hcontext Hbounded (proj1 Hgrid) Hb Ht Hphysical_grid Hphysical_columns Efirst
      (Htotal context ltac:(rewrite Eshape;exact Hcontext))) as [Eprefix [Hagree [Hlower [Hstride Hinner]]]].
    unfold parents;split;[exact Eprefix|];split;[exact Hlower|];split;[rewrite <-(Hagree _ Hrows_id);exact Erows|];
      split;[exact Hstride|rewrite <-(Hagree _ Hrow_id);exact Erow]. }
  set (program:=iteration_prefix_region (prefix++tiled_output_fold_launch_prefix base grid block tiles static) base rows_id (base+1)%nat row_induction body).
  set (groups:=tiled_output_fold_groups grid block tiles (fun _=>initial_thread_control program initial)).
  destruct (nested_initial_groups_execute settings P (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial parents base rows_id (base+1)%nat
    row_induction body (tiled_output_fold_row_owner tiles) (tiled_output_fold_column_owner block tiles) (block*tiles) rows grid memory groups state Hpure Hparents Hrows Hgrid Hlast Hglobal
    (tiled_output_fold_initial_groups_ready settings P program initial grid block tiles Eshape Hlaunch (proj1 Hgrid) Hb Ht Hviews) Es Em
    ltac:(unfold groups;rewrite (tiled_output_fold_groups_pool _ _ _ _ _ Hlaunch (proj1 Hgrid) Hb Ht);exact Et))
    as [schedule [events [mapped [next [Erun [Ememory [Eowners Hfrontier]]]]]]].
  exists schedule,events,mapped,next;split;[exact Erun|];split;[exact Ememory|];split;[|exact Hfrontier].
  rewrite Eowners;apply tiled_output_fold_group_owners.
Qed.

From Kcert.Analyses Require Import mapping.RectangularMappingRefinement mapping.StructuredMappingRefinement readonly.ReadonlySetup mapping.NestedRowExecution rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence mapping.NestedLoopMappingRefinement memory.RankOneAccess.
Definition tiled_output_fold_mapped_region prefix base grid block tiles static rows_id row_induction instructions upper_id column_induction body :=
  iteration_prefix_region (prefix++tiled_output_fold_launch_prefix base grid block tiles static) base rows_id (base+1)%nat row_induction
    (readonly_row_region instructions (base+2)%nat upper_id (base+3)%nat column_induction body).
Theorem tiled_output_fold_mapping_complete_with_body : forall base settings P prefix initial first row_induction column_induction instructions
    source_lower rows_id upper_id source_step body columns rows grid block tiles static source_context fuel state final,
  settings_shape settings=tiled_output_fold_launch grid block tiles ->
  check_launch (settings_limits settings) (tiled_output_fold_launch grid block tiles)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  0<tiles -> grid*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    exists local,eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (prefix++tiled_output_fold_launch_prefix base grid block tiles static) initial=Returned local) ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) source_context prefix initial=Returned first ->
  (row_induction<base)%nat -> (column_induction<base)%nat -> (rows_id<base)%nat -> (upper_id<base)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first rows_id=Some (ScalarBinding (Bits Index rows)) ->
  first upper_id=Some (ScalarBinding (Bits Index columns)) -> first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb base) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> context_independent_body base body ->
  0<=columns -> 0<block*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+block*tiles<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=rows -> 0<grid<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+grid<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains (collective_memory state) ->
  control_views P (initial_thread_control
    (tiled_output_fold_mapped_region prefix base grid block tiles static rows_id row_induction instructions upper_id column_induction body) initial) ->
  collective_settings state=settings ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control
    (tiled_output_fold_mapped_region prefix base grid block tiles static rows_id row_induction instructions upper_id column_induction body) initial))
      (materialize_participants (tiled_output_fold_launch grid block tiles) CompleteLaunchParticipants) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) source_context ReturnExit []
    (iteration_loop_region source_lower rows_id source_step row_induction
      (readonly_row_region instructions source_lower upper_id source_step column_induction body)) first (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros base settings P prefix initial first row_induction column_induction instructions source_lower rows_id upper_id source_step body
    columns rows grid block tiles static source_context fuel state final Eshape Hlaunch Hsource Hprefix Ht Hphysical_grid Htotal Efirst Hrow_id Hcolumn_id Hrows_id Hupper_id Hdistinct
    Erow Ecolumn Ezero Erows Ecolumns Eone Hread Hbounded Hframe Hbody Hcolumns Hblock Hcolumn_last Hrows Hgrid Hrow_last Hglobal Hviews Es Et Esource.
  destruct (tiled_output_fold_mapping_initialize settings P prefix initial first base rows_id row_induction
    (readonly_row_region instructions (base+2)%nat upper_id (base+3)%nat column_induction body) grid block tiles static rows
    (collective_memory state) state source_context Eshape Hlaunch Hsource Hprefix ltac:(nia) Ht Hphysical_grid (proj2 Hblock) Htotal Efirst Hrows_id Hrow_id Erows Erow Hrows Hgrid
    Hrow_last Hglobal Hviews Es eq_refl Et) as [prefix_schedule [early [groups [middle [Eprefix [Ememory [Eowners Hfrontier]]]]]]].
  assert (Hparents:nested_parent_compatibility base settings first
    (tiled_output_fold_launch_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base grid block tiles static initial)
    (base+2)%nat (base+3)%nat (tiled_output_fold_column_owner block tiles) (block*tiles)).
  { intros context Hcontext;rewrite Eshape in Hcontext.
    destruct (tiled_output_fold_launch_prefix_environment_correct prefix base (settings_limits settings) source_context context grid block tiles static initial first
      Hsource Hcontext Hprefix (proj1 Hgrid) ltac:(nia) Ht Hphysical_grid (proj2 Hblock) Efirst
      (Htotal context ltac:(rewrite Eshape;exact Hcontext))) as [Eactual [Hagree [Hlower [Hstride [Hcolumn Hstep]]]]].
    split;[exact Hagree|];split;[exact (proj2 (tiled_output_fold_owner_ranges _ _ _ _ _ Hcontext (proj1 Hgrid) ltac:(nia) Ht))|];auto. }
  destruct (nested_loop_mapping_complete_with_body base settings P first
    (tiled_output_fold_launch_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base grid block tiles static initial)
    row_induction column_induction instructions source_lower rows_id upper_id source_step (base+2)%nat (base+3)%nat body
    (tiled_output_fold_column_owner block tiles) columns (block*tiles) rows grid source_context fuel groups middle final Hsource Hrow_id Hcolumn_id Hupper_id Hdistinct
    Erow Ecolumn Ezero Erows Ecolumns Eone Hread Hbounded Hframe Hbody Hparents Hcolumns Hblock Hcolumn_last Hrows (proj1 Hgrid) Hrow_last
    ltac:(rewrite Eowners;apply integer_sequence_unique)
    ltac:(intros value Hvalue;rewrite Eowners;apply integer_sequence_complete;exact Hvalue) Hfrontier
    ltac:(rewrite Ememory;exact Esource)) as [suffix [later [next [Esuffix Hnext]]]].
  exists (prefix_schedule++suffix),(early++later),next;split;[|exact Hnext].
  rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.

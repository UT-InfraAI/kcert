(** * Fresh complete launches reach the rectangular outer frontier.
    Launch dimensions construct ordered groups. The original prefix and four
    generated GPU queries construct their environments for every context. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl correspondence.CanonicalGroupedIteration mapping.NestedGroupedExecution mapping.NestedGroupedInitialization mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings.
Import ListNotations.
Open Scope Z_scope.
Theorem rectangular_mapping_initialize : forall settings P prefix initial first base rows_id row_induction body grid block rows memory state source_context,
  settings_shape settings=rectangular_launch grid block ->
  check_launch (settings_limits settings) (rectangular_launch grid block)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  (forall id,(base<=id<base+4)%nat -> initial id=None) ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) source_context prefix initial=Returned first ->
  (rows_id<base)%nat -> (row_induction<base)%nat ->
  first rows_id=Some (ScalarBinding (Bits Index rows)) -> first row_induction=None ->
  0<=rows -> 0<grid<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+grid<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains memory ->
  control_views P (initial_thread_control
    (iteration_prefix_region (prefix++rectangular_generated_prefix base) base rows_id (base+1)%nat row_induction body) initial) ->
  collective_settings state=settings -> collective_memory state=memory ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control
    (iteration_prefix_region (prefix++rectangular_generated_prefix base) base rows_id (base+1)%nat row_induction body) initial))
      (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants) ->
  exists schedule events groups next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=memory /\
    map iteration_group_owner groups=map Z.of_nat (seq 0 (Z.to_nat grid)) /\
    grouped_iteration_frontier settings
      (nested_group_phase settings P
        (rectangular_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base initial)
        row_induction body rectangular_column_owner block rows grid) 0 groups next.
Proof.
  intros settings P prefix initial first base rows_id row_induction body grid block rows memory state source_context
    Eshape Hlaunch Hsource Hbounded Hfresh Efirst Hrows_id Hrow_id Erows Erow Hrows Hgrid Hlast Hglobal Hviews Es Em Et.
  assert (Hpure:forallb pure_prefix_instruction (prefix++rectangular_generated_prefix base)=true).
  { rewrite forallb_app,(bounded_scalar_prefix_pure _ _ Hbounded),rectangular_generated_pure;reflexivity. }
  set (parents:=rectangular_prefix_environment (launch_index_width (settings_limits settings)) (settings_limits settings) prefix base initial).
  assert (Hparents:forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (prefix++rectangular_generated_prefix base) initial=Returned (parents context) /\
    parents context base=Some (ScalarBinding (Bits Index (rectangular_row_owner context))) /\
    parents context rows_id=Some (ScalarBinding (Bits Index rows)) /\
    parents context (base+1)%nat=Some (ScalarBinding (Bits Index grid)) /\ parents context row_induction=None).
  { intros context Hcontext;rewrite Eshape in Hcontext.
    destruct (rectangular_prefix_environment_correct prefix base (settings_limits settings) source_context context grid block initial first
      Hsource Hcontext Hbounded Hfresh Efirst) as [Eprefix [Hagree [Hlower [Hstride Hinner]]]].
    unfold parents;split;[exact Eprefix|];split;[exact Hlower|];split;[rewrite <-(Hagree _ Hrows_id);exact Erows|];
      split;[exact Hstride|rewrite <-(Hagree _ Hrow_id);exact Erow]. }
  set (program:=iteration_prefix_region (prefix++rectangular_generated_prefix base) base rows_id (base+1)%nat row_induction body).
  set (groups:=rectangular_launch_groups grid block (fun _=>initial_thread_control program initial)).
  destruct (nested_initial_groups_execute settings P (prefix++rectangular_generated_prefix base) initial parents base rows_id (base+1)%nat
    row_induction body rectangular_row_owner rectangular_column_owner block rows grid memory groups state Hpure Hparents Hrows Hgrid Hlast Hglobal
    (rectangular_initial_groups_ready settings P program initial grid block Eshape Hlaunch Hviews) Es Em
    ltac:(unfold groups;rewrite (rectangular_launch_groups_pool _ _ _ _ Hlaunch);exact Et))
    as [schedule [events [mapped [next [Erun [Ememory [Eowners Hfrontier]]]]]]].
  exists schedule,events,mapped,next;split;[exact Erun|];split;[exact Ememory|];split;[|exact Hfrontier].
  rewrite Eowners;apply rectangular_launch_group_owners.
Qed.

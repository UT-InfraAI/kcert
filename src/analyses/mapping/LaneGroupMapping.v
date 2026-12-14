(** * Actual complete executions for two-dimensional lane-mapped outputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment memory.GlobalMemoryContext
 execution.IterationControl readonly.ReadonlySetup rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence
 correspondence.CanonicalGroupedIteration mapping.NestedRowExecution mapping.NestedGroupedInitialization
 mapping.RectangularLaunchGroups mapping.RectangularLaneGroups mapping.LaneGroupPrefix admission.MappedCollectiveAdmission.
From Kcert.Analyses.mapping Require Import GroupedLoopMapping.
Import ListNotations.
Open Scope Z_scope.
Definition lane_mapped_region prefix base groups tiles lane_rows lane_columns rows_id row_induction instructions columns_id column_induction body:=
 grouped_output_mapping_program(prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)
  base rows_id(base+1)%nat row_induction instructions(base+2)%nat columns_id(base+3)%nat column_induction body.
Theorem lane_mapping_complete_with_body : forall base settings P prefix initial first row_induction column_induction instructions
 source_lower rows_id columns_id source_step body columns rows groups tiles lane_rows lane_columns source_context fuel state final,
 settings_shape settings=lane_group_launch groups tiles lane_rows lane_columns->
 check_launch(settings_limits settings)(lane_group_launch groups tiles lane_rows lane_columns)=Returned tt->
 check_execution_context(launch_index_width(settings_limits settings))source_context=Returned tt->
 forallb(bounded_scalar_prefix_instructionb base)prefix=true->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half(launch_index_width(settings_limits settings))Index->
 lane_rows*lane_columns<scalar_half(launch_index_width(settings_limits settings))Index->
 (forall context,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
  exists local,eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)
  (prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial=Returned local)->
 eval_pure_prefix(launch_index_width(settings_limits settings))source_context prefix initial=Returned first->
 (row_induction<base)%nat->(column_induction<base)%nat->(rows_id<base)%nat->(columns_id<base)%nat->row_induction<>column_induction->
 first row_induction=None->first column_induction=None->
 first source_lower=Some(ScalarBinding(Bits Index 0))->first rows_id=Some(ScalarBinding(Bits Index rows))->
 first columns_id=Some(ScalarBinding(Bits Index columns))->first source_step=Some(ScalarBinding(Bits Index 1))->
 forallb readonly_setup_instructionb instructions=true->forallb(bounded_elementwise_instructionb base)instructions=true->
 forallb(readonly_setup_frames_id column_induction)instructions=true->context_independent_body base body->
 0<=columns->0<tiles*lane_columns<scalar_half(launch_index_width(settings_limits settings))Index->
 columns+tiles*lane_columns<=scalar_half(launch_index_width(settings_limits settings))Index->
 0<=rows->0<groups*lane_rows<scalar_half(launch_index_width(settings_limits settings))Index->
 rows+groups*lane_rows<=scalar_half(launch_index_width(settings_limits settings))Index->
 memory_global_domains(collective_memory state)->
 control_views P(initial_thread_control(lane_mapped_region prefix base groups tiles lane_rows lane_columns rows_id row_induction instructions columns_id column_induction body)initial)->
 collective_settings state=settings->
 collective_threads state=map(fun context=>single_thread context(initial_thread_control
  (lane_mapped_region prefix base groups tiles lane_rows lane_columns rows_id row_induction instructions columns_id column_induction body)initial))
  (materialize_participants(lane_group_launch groups tiles lane_rows lane_columns)CompleteLaunchParticipants)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context ReturnExit[]
  (iteration_loop_region source_lower rows_id source_step row_induction
   (readonly_row_region instructions source_lower columns_id source_step column_induction body))first(collective_memory state)=Returned([],final)->
 exists schedule events next,run_trace schedule state=Returned(next,events)/\collective_finished next/\collective_memory next=final.
Proof.
 intros base settings P prefix initial first row_induction column_induction instructions source_lower rows_id columns_id source_step body
 columns rows groups tiles lane_rows lane_columns source_context fuel state final Shape Launch Source BoundedPrefix Groups Tiles LaneRows LaneColumns
 PhysicalGrid PhysicalBlock Total First RowId ColumnId RowsId ColumnsId Distinct RowFresh ColumnFresh Zero RowsValue ColumnsValue One
 Read Bounded Frame Body Columns ColumnStride ColumnLast Rows RowStride RowLast Global Views Settings Threads Reference.
 set(parents:=lane_prefix_environment(launch_index_width(settings_limits settings))(settings_limits settings)prefix base groups tiles lane_rows lane_columns initial).
 assert(Parents:forall context,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
  eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)
   (prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial=Returned(parents context)/\
  environments_agree_below base first(parents context)/\lane_generated_bindings base groups tiles lane_rows lane_columns context(parents context)).
 { intros context Checked;rewrite Shape in Checked.
   apply lane_prefix_environment_correct with(source_context:=source_context);try assumption.
   - exact(proj2 RowStride).
   - exact(proj2 ColumnStride).
   - apply Total;rewrite Shape;exact Checked. }
 eapply grouped_output_mapping_complete with
  (bound:=base)(settings:=settings)(P:=P)(prefix:=prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)
  (initial:=initial)(first:=first)(row_lower:=base)(row_step:=(base+1)%nat)(column_lower:=(base+2)%nat)(column_step:=(base+3)%nat)
  (row_induction:=row_induction)(column_induction:=column_induction)(instructions:=instructions)
  (source_lower:=source_lower)(rows_id:=rows_id)(columns_id:=columns_id)(source_step:=source_step)(body:=body)
  (columns:=columns)(rows:=rows)(source_context:=source_context)(fuel:=fuel)
  (parents:=parents)(row_owner:=lane_group_row_owner tiles lane_rows lane_columns)
  (column_owner:=lane_group_column_owner tiles lane_columns)(row_stride:=groups*lane_rows)(column_stride:=tiles*lane_columns)
  (groups:=lane_groups groups tiles lane_rows lane_columns(fun _=>initial_thread_control
   (lane_mapped_region prefix base groups tiles lane_rows lane_columns rows_id row_induction instructions columns_id column_induction body)initial));
  try eassumption.
 - rewrite forallb_app,(bounded_scalar_prefix_pure _ _ BoundedPrefix),lane_generated_prefix_pure;reflexivity.
 - intros context Checked;destruct(Parents _ Checked)as[Run[Agree[Lower[Stride Rest]]]].
   repeat split;try assumption;[rewrite<-(Agree _ RowsId);exact RowsValue|rewrite<-(Agree _ RowId);exact RowFresh].
 - intros context Checked;destruct(Parents _ Checked)as[Run[Agree[Lower[Stride[Column Step]]]]].
   split;[exact Agree|];split;[|auto].
   rewrite Shape in Checked;exact(proj2(lane_group_owner_ranges _ _ _ _ _ _ Checked Groups Tiles LaneRows LaneColumns)).
 - eapply lane_groups_initial_ready;eassumption.
 - rewrite lane_group_owners;apply integer_sequence_unique.
 - intros value Member;rewrite lane_group_owners;apply integer_sequence_complete;exact Member.
 - rewrite Threads;eapply lane_groups_pool_permutation;eassumption.
Qed.

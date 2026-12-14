(** * Complete nested output mapping from actual prefix and ownership facts.
    Physical pool order is arbitrary: an actual logical-group execution is
    transported back to the complete physical pool by participant permutation. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread.
From Kcert.Analyses Require Import prefix.PurePrefix base.BoundedEnvironment memory.GlobalMemoryContext
 execution.IterationControl readonly.ReadonlySetup rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence
 correspondence.CanonicalGroupedIteration mapping.NestedRowExecution mapping.NestedGroupedExecution
 mapping.NestedGroupedInitialization mapping.StructuredMappingRefinement collective.PoolPermutation.
Import ListNotations.
Open Scope Z_scope.
Definition grouped_output_mapping_program prefix row_lower rows_id row_step row_induction instructions column_lower columns_id column_step column_induction body:=
 iteration_prefix_region prefix row_lower rows_id row_step row_induction
  (readonly_row_region instructions column_lower columns_id column_step column_induction body).
Theorem grouped_output_mapping_complete : forall bound settings P prefix initial first parents
 row_lower row_step column_lower column_step row_induction column_induction instructions
 source_lower rows_id columns_id source_step body row_owner column_owner
 columns column_stride rows row_stride source_context fuel groups state final,
 check_execution_context(launch_index_width(settings_limits settings))source_context=Returned tt->
 forallb pure_prefix_instruction prefix=true->
 (forall context,check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
  eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)prefix initial=Returned(parents context)/\
  parents context row_lower=Some(ScalarBinding(Bits Index(row_owner context)))/\
  parents context rows_id=Some(ScalarBinding(Bits Index rows))/\
  parents context row_step=Some(ScalarBinding(Bits Index row_stride))/\parents context row_induction=None)->
 nested_parent_compatibility bound settings first parents column_lower column_step column_owner column_stride->
 (row_induction<bound)%nat->(column_induction<bound)%nat->(columns_id<bound)%nat->row_induction<>column_induction->
 first row_induction=None->first column_induction=None->
 first source_lower=Some(ScalarBinding(Bits Index 0))->first rows_id=Some(ScalarBinding(Bits Index rows))->
 first columns_id=Some(ScalarBinding(Bits Index columns))->first source_step=Some(ScalarBinding(Bits Index 1))->
 forallb readonly_setup_instructionb instructions=true->forallb(bounded_elementwise_instructionb bound)instructions=true->
 forallb(readonly_setup_frames_id column_induction)instructions=true->context_independent_body bound body->
 0<=columns->0<column_stride<scalar_half(launch_index_width(settings_limits settings))Index->
 columns+column_stride<=scalar_half(launch_index_width(settings_limits settings))Index->
 0<=rows->0<row_stride<scalar_half(launch_index_width(settings_limits settings))Index->
 rows+row_stride<=scalar_half(launch_index_width(settings_limits settings))Index->
 memory_global_domains(collective_memory state)->
 Forall(nested_initial_group settings P
  (grouped_output_mapping_program prefix row_lower rows_id row_step row_induction instructions column_lower columns_id column_step column_induction body)
  initial row_owner column_owner column_stride row_stride)groups->
 NoDup(map iteration_group_owner groups)->
 (forall value,0<=value<row_stride->In value(map iteration_group_owner groups))->
 collective_settings state=settings->
 Permutation(iteration_group_pool groups)(collective_threads state)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)source_context ReturnExit[]
  (iteration_loop_region source_lower rows_id source_step row_induction
   (readonly_row_region instructions source_lower columns_id source_step column_induction body))first(collective_memory state)=Returned([],final)->
 exists schedule events next,run_trace schedule state=Returned(next,events)/\collective_finished next/\collective_memory next=final.
Proof.
 intros bound settings P prefix initial first parents row_lower row_step column_lower column_step row_induction column_induction instructions
 source_lower rows_id columns_id source_step body row_owner column_owner columns column_stride rows row_stride source_context fuel groups state final
 Source Pure Prefix Parents RowId ColumnId ColumnsId Distinct RowFresh ColumnFresh Zero RowsValue ColumnsValue One
 Read Bounded Frame Body Columns ColumnStride ColumnLast Rows RowStride RowLast Global Groups Unique Complete Settings Order Reference.
 set(logical:=with_collective state(iteration_group_pool groups)(collective_memory state)(collective_publications state)).
 destruct(nested_initial_groups_execute settings P prefix initial parents row_lower rows_id row_step row_induction
  (readonly_row_region instructions column_lower columns_id column_step column_induction body)
  row_owner column_owner column_stride rows row_stride(collective_memory state)groups logical
  Pure Prefix Rows RowStride RowLast Global Groups Settings eq_refl eq_refl)
  as[early[events[mapped[middle[Start[Memory[Owners Frontier]]]]]]].
 destruct(nested_loop_mapping_complete_with_body bound settings P first parents row_induction column_induction instructions
  source_lower rows_id columns_id source_step column_lower column_step body column_owner columns column_stride rows row_stride
  source_context fuel mapped middle final Source RowId ColumnId ColumnsId Distinct RowFresh ColumnFresh Zero RowsValue ColumnsValue One
  Read Bounded Frame Body Parents Columns ColumnStride ColumnLast Rows(proj1 RowStride)RowLast
  ltac:(rewrite Owners;exact Unique)ltac:(intros value Member;rewrite Owners;apply Complete;exact Member)
  Frontier ltac:(rewrite Memory;exact Reference))as[following[later[next[Following[Finished Result]]]]].
 assert(Run:run_trace(early++following)logical=Returned(next,events++later)).
 { rewrite run_trace_append,Start;cbn[bind_execution];rewrite Following;reflexivity. }
 assert(Pools:collective_pool_permuted logical state).
 { unfold logical,collective_pool_permuted;cbn[with_collective collective_settings collective_capabilities collective_memory collective_threads];repeat split;exact Order. }
 destruct(complete_trace_pool_permutation _ _ _ _ _ Run Pools)as[actual[last[trace[Actual[FinalOrder Termination]]]]].
 exists actual,trace,last;split;[exact Actual|];split;[apply Termination;exact Finished|].
 destruct FinalOrder as[_[_[CallerMemory _]]];rewrite<-CallerMemory;exact Result.
Qed.

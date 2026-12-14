(** * Complete nested mapping from a checked outer frontier.
    The source program supplies both loop bodies and its final memory. Shared
    row execution instantiates the group scheduler and final return proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.GlobalMemoryContext rewrite.BodyCorrespondence readonly.ReadonlySetup execution.IterationControl correspondence.SerialLoopEvaluation correspondence.CanonicalGroupedIteration mapping.NestedRowExecution mapping.NestedGroupedExecution mapping.NestedGroupedCompletion.
Import ListNotations.
Open Scope Z_scope.
Theorem nested_loop_mapping_complete : forall bound settings P first parents row_induction column_induction instructions source_lower rows_id upper_id source_step lower step body
    owner columns column_stride rows row_stride serial_context fuel groups state final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  (row_induction<bound)%nat -> (column_induction<bound)%nat -> (upper_id<bound)%nat -> row_induction<>column_induction ->
  first row_induction=None -> first column_induction=None ->
  first source_lower=Some (ScalarBinding (Bits Index 0)) -> first rows_id=Some (ScalarBinding (Bits Index rows)) ->
  first upper_id=Some (ScalarBinding (Bits Index columns)) -> first source_step=Some (ScalarBinding (Bits Index 1)) ->
  forallb readonly_setup_instructionb instructions=true -> forallb (bounded_elementwise_instructionb bound) instructions=true ->
  forallb (readonly_setup_frames_id column_induction) instructions=true -> bounded_elementwise_region bound body ->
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
  eapply nested_group_executor;
    [exact Hserial|exact Hrow_id|exact Hcolumn_id|exact Hupper_id|exact Hdistinct|exact Hrow_fresh|exact Hcolumn_fresh|
     exact Hsource_lower|exact Hsource_upper|exact Hsource_step|exact Hread|exact Hbounded|exact Hframe|exact Hbody|
     exact Hparents|exact Hcolumns|exact Hcolumn_stride|exact Hcolumn_last|exact Hrow_stride|exact Hrow_last].
Qed.

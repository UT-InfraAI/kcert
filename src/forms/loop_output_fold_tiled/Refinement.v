(** * Checked decoded bodies instantiate shared complete-launch refinement.
    Source-form and signature checks supply code structure and SSA freshness.
    The actual source evaluation supplies its retained prefix and final memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularCallerIdentities prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl readonly.ReadonlySetup mapping.NestedRowExecution mapping.RectangularLaunchGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldMapping TiledOutputFoldLaunch TiledOutputFoldPrefix TiledOutputFoldLaunchPrefix.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import mapping.RectangularBounds.
From Kcert.Forms.loop_output_fold_tiled Require Import Decoded.
Import ListNotations.
Open Scope Z_scope.
Theorem checked_tiled_output_fold_mapping_complete : forall base site grid block tiles static original candidate
    (checked:checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate) settings P parameters values arguments first source_context fuel rows columns state final,
  let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked) in let row:=rectangular_row description in
  settings_shape settings=tiled_output_fold_launch grid block tiles ->
  check_launch (settings_limits settings) (tiled_output_fold_launch grid block tiles)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  rectangular_parameter_identities_check base (rectangular_row_induction description) (rectangular_column_induction row) parameters=true ->
  0<tiles -> grid*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    exists local,eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (rectangular_prefix description++tiled_output_fold_launch_prefix base grid block tiles static) (argument_environment arguments)=Returned local) ->
  attach_arguments parameters values=Returned arguments ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) source_context (rectangular_prefix description)
    (argument_environment arguments)=Returned first ->
  first (rectangular_rows description)=Some (ScalarBinding (Bits Index rows)) -> first (rectangular_columns row)=Some (ScalarBinding (Bits Index columns)) ->
  0<=columns -> 0<block*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  columns+block*tiles<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=rows -> 0<grid<scalar_half (launch_index_width (settings_limits settings)) Index ->
  rows+grid<=scalar_half (launch_index_width (settings_limits settings)) Index -> memory_global_domains (collective_memory state) ->
  control_views P (initial_thread_control candidate (argument_environment arguments)) -> collective_settings state=settings ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control candidate (argument_environment arguments)))
      (materialize_participants (tiled_output_fold_launch grid block tiles) CompleteLaunchParticipants) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) source_context ReturnExit []
    original (argument_environment arguments) (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros base site grid block tiles static original candidate checked settings P parameters values arguments first source_context fuel rows columns state final.
  cbn zeta;intros Eshape Hlaunch Hcontext Hparameters Htiles Hphysical_grid Htotal Earguments Eprefix Erows Ecolumns Hcolumns Hblock Hcolumn_last Hrows Hgrid Hrow_last Hglobal Hviews Es Et Esource.
  set (form:=tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked).
  set (description:=serial_output_fold_data _ _ form).
  set (row:=rectangular_row description).
  destruct (checked_serial_output_fold_components _ _ form) as [Hprefix [Hids [Hlower [Hstep [Hdistinct [Hread [Hbounded [Hframe [Hrow_frame [Hcolumn_frame [Hbody [Hzero Hone]]]]]]]]]]]].
  destruct (checked_rectangular_caller_fresh _ _ _ _ _ _ Hparameters Earguments) as [Hrow_fresh [Hcolumn_fresh Hgenerated]].
  destruct (checked_serial_output_fold_prefix_fresh _ _ form _ _ _ _ Hrow_fresh Hcolumn_fresh Eprefix) as [Erow Ecolumn].
  assert (Ezero:first (rectangular_lower description)=Some (ScalarBinding (Bits Index 0))).
  { pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _ Hzero Eprefix) as Hconstant.
    rewrite (proj1 (zero_unit_index_bits _)) in Hconstant;exact Hconstant. }
  assert (Eone:first (rectangular_step description)=Some (ScalarBinding (Bits Index 1))).
  { pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _ Hone Eprefix) as Hconstant.
    rewrite (proj2 (zero_unit_index_bits _)) in Hconstant;exact Hconstant. }
  assert (Hpure:forallb pure_prefix_instruction (rectangular_prefix description)=true) by (eapply bounded_scalar_prefix_pure;exact Hprefix).
  rewrite (checked_serial_output_fold_canonical_shape _ _ form) in Esource.
  destruct (successful_pure_prefix_entry (rectangular_prefix description) _ _ _ _ _ _ _ _ _ _ _ Hcontext Hpure Esource) as [remaining [local [Elocal Eouter]]].
  change (eval_pure_prefix (launch_index_width (settings_limits settings)) source_context (rectangular_prefix description)
    (argument_environment arguments)=Returned first) in Eprefix.
  change (eval_pure_prefix (launch_index_width (settings_limits settings)) source_context (rectangular_prefix description)
    (argument_environment arguments)=Returned local) in Elocal.
  rewrite Eprefix in Elocal;inversion Elocal;subst local.
  pose proof (tiled_output_fold_candidate_shape _ _ _ _ _ _ _ _ checked) as Ecandidate.
  unfold tiled_output_fold_decoded_mapping in Ecandidate.
  rewrite Ecandidate in Hviews,Et.
  eapply tiled_output_fold_mapping_complete_with_body with (base:=base) (settings:=settings) (P:=P) (prefix:=rectangular_prefix description)
    (initial:=argument_environment arguments) (first:=first) (row_induction:=rectangular_row_induction description)
    (column_induction:=rectangular_column_induction row) (instructions:=rectangular_setup row) (source_lower:=rectangular_lower description)
    (rows_id:=rectangular_rows description) (upper_id:=rectangular_columns row) (source_step:=rectangular_step description)
    (body:=rectangular_body row) (columns:=columns) (rows:=rows) (grid:=grid) (block:=block) (tiles:=tiles) (static:=static) (source_context:=source_context) (fuel:=remaining).
  - exact Eshape.
  - exact Hlaunch.
  - exact Hcontext.
  - exact Hprefix.
  - exact Htiles.
  - exact Hphysical_grid.
  - exact Htotal.
  - exact Eprefix.
  - apply (proj1 (Forall_forall _ _) Hids);cbn;intuition.
  - apply (proj1 (Forall_forall _ _) Hids);cbn;intuition.
  - apply (proj1 (Forall_forall _ _) Hids);cbn;intuition.
  - apply (proj1 (Forall_forall _ _) Hids);cbn;intuition.
  - exact Hdistinct.
  - exact Erow.
  - exact Ecolumn.
  - exact Ezero.
  - exact Erows.
  - exact Ecolumns.
  - exact Eone.
  - exact Hread.
  - exact Hbounded.
  - exact Hframe.
  - exact Hbody.
  - exact Hcolumns.
  - exact Hblock.
  - exact Hcolumn_last.
  - exact Hrows.
  - exact Hgrid.
  - exact Hrow_last.
  - exact Hglobal.
  - exact Hviews.
  - exact Es.
  - exact Et.
  - exact Eouter.
Qed.

(** The checked source facts supply the prefix execution and numeric bounds.
    No caller supplies a separate proof for rows, columns, or loop arithmetic. *)
Definition tiled_output_fold_source_bounds iw cfg schema parameters base site grid block tiles static original candidate
  (checked:checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate) :=
  let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked) in
  checked_rectangular_bounds iw cfg schema parameters (rectangular_prefix description)
    (rectangular_rows description) (rectangular_columns (rectangular_row description)) grid (block*tiles).
Theorem checked_tiled_output_fold_caller_mapping_complete : forall base site grid block tiles static original candidate
    (checked:checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate) settings P parameters schema
    (bounds:tiled_output_fold_source_bounds (launch_index_width (settings_limits settings)) (settings_memory settings)
      schema parameters base site grid block tiles static original candidate checked) values entries arguments source_context fuel state final,
  let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked) in let row:=rectangular_row description in
  settings_shape settings=tiled_output_fold_launch grid block tiles ->
  check_launch (settings_limits settings) (tiled_output_fold_launch grid block tiles)=Returned tt ->
  check_execution_context (launch_index_width (settings_limits settings)) source_context=Returned tt ->
  rectangular_parameter_identities_check base (rectangular_row_induction description) (rectangular_column_induction row) parameters=true ->
  0<tiles -> grid*tiles<scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    exists local,eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (rectangular_prefix description++tiled_output_fold_launch_prefix base grid block tiles static) (argument_environment arguments)=Returned local) ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments -> memory_global_domains (collective_memory state) ->
  control_views P (initial_thread_control candidate (argument_environment arguments)) -> collective_settings state=settings ->
  collective_threads state=map (fun context=>single_thread context (initial_thread_control candidate (argument_environment arguments)))
    (materialize_participants (tiled_output_fold_launch grid block tiles) CompleteLaunchParticipants) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) source_context ReturnExit []
    original (argument_environment arguments) (collective_memory state)=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=final.
Proof.
  intros base site grid block tiles static original candidate checked settings P parameters schema bounds values entries arguments source_context fuel state final.
  cbn zeta;intros Eshape Hlaunch Hcontext Hparameters Htiles Hphysical_grid Htotal Hi Earguments Hglobal Hviews Es Et Esource.
  destruct (rectangular_bounds_from_caller _ _ _ _ _ _ _ _ _ bounds source_context values entries arguments Hi Earguments Hcontext)
    as [first [rows [columns [Eprefix [Erows [Ecolumns [Hrows [Hgrid [Hrow_last [Hcolumns [Hblock Hcolumn_last]]]]]]]]]]].
  eapply checked_tiled_output_fold_mapping_complete with (checked:=checked) (settings:=settings) (P:=P) (parameters:=parameters)
    (values:=values) (arguments:=arguments) (first:=first) (source_context:=source_context) (fuel:=fuel)
    (rows:=rows) (columns:=columns) (grid:=grid) (block:=block) (tiles:=tiles) (static:=static);
    eassumption.
Qed.

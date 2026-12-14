(** The complete actual publication tail is bound to the admitted caller and
    the original coordinate Store sequence, without an event/value oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission base.BoundedEnvironment execution.IterationFootprints execution.StructuredBindingFrame
 prefix.PurePrefix mapping.SerialRectangularForm mapping.RectangularLaneGroups mapping.NestedOwnership
 staging.DenseOutputSource staging.DenseMemberCallback staging.DenseLaneSource staging.NamedDenseLaneSource
 staging.DensePointEnvironment staging.DeferredMemberStores staging.RegisterProductRegion staging.CandidatePublication
 staging.FinitePointEnumeration staging.ProductPublicationShape staging.ProductPublicationAdmission
 staging.ProductPublicationCoordinates staging.ProductPublicationCaller.
From Kcert.Analyses.staging Require Import ProductValueAdmission ActiveMemberEnumeration ActiveValueProjection SourceScopeAndGeneratedFrame CompletedPublicationSequence.
Import ListNotations.
Open Scope Z_scope.

Theorem checked_completed_publication_is_exact_source_stores : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description)
 limits physical values entries arguments source_root environment common rows columns outputs source_fuel target_fuel memory source_final target_final,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 eval_pure_prefix iw(PhysicalContext limits physical)(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned source_root->
 eval_pure_prefix iw(PhysicalContext limits physical)(product_publication_prefix base geometry description)(argument_environment arguments)=Returned environment->
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 environment(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))->
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned common->
 let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _(value_publication _ _ _ _ _ _ _ _ checked))in
 let ro:=lane_group_row_owner(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)physical in
 let rs:=dense_lane_groups lane*dense_lane_rows lane in
 let co:=lane_group_column_owner(dense_lane_tiles lane)(dense_lane_columns lane)physical in
 let cs:=dense_lane_tiles lane*dense_lane_columns lane in
 store_member_values(map(coordinate_source_member(S source_fuel)iw cfg(PhysicalContext limits physical)description source_root)
  (active_rectangle_members(product_member_rows geometry)(product_member_columns geometry)ro rows rs co columns cs))
  (map(fun value=>[value])(selected_carry_values(fun index=>point_is_active rows columns(flat_member_point(product_member_columns geometry)ro rs co cs index))
   (seq 0(product_member_count geometry))outputs))memory=Returned source_final->
 eval_region_in_context target_fuel iw cfg(PhysicalContext limits physical)ReturnExit[]
  (fold_right RegionDo(RegionEnd ReturnExit[])(map(product_member_store base geometry description)(seq 0(product_member_count geometry))))common memory=Returned([],target_final)->
 source_final=target_final.
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments source_root environment common rows columns
 outputs source_fuel target_fuel memory source_final target_final Width Launch Caller Arguments SourcePrefix Prefix Rows Columns Bind;cbn zeta;intros Stores Target.
 set(publication:=value_publication _ _ _ _ _ _ _ _ checked)in *.
 set(lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication))in *.
 assert(Context:check_execution_context iw(PhysicalContext limits physical)=Returned tt)
  by(subst iw;eapply bound_context_execution;exact Launch).
 destruct(checked_publication_caller_coordinates _ _ _ _ _ _ _ _ publication limits physical values entries arguments Width Launch Caller Arguments)
  as[actual[actual_rows[actual_columns[Actual[ActualRows[RowsBound[ActualColumns[ColumnsBound[RowCapacity[ColumnCapacity Coordinates]]]]]]]]]].
 rewrite Prefix in Actual;injection Actual as <-.
 rewrite Rows in ActualRows;injection ActualRows as <-.
 rewrite Columns in ActualColumns;injection ActualColumns as <-.
 assert(Generated:eval_pure_prefix iw(PhysicalContext limits physical)(product_generated_prefix base geometry description)source_root=Returned environment).
 { unfold product_publication_prefix in Prefix;rewrite pure_prefix_append,SourcePrefix in Prefix;exact Prefix. }
 pose proof(actual_generated_prefix_preserves_source_scope _ _ _ _ _ _ _ Generated)as OriginalFrame.
 destruct(actual_common_result_environment base geometry environment outputs common(product_source_bound base geometry)eq_refl Bind)
  as[CommonFrame Values].
 assert(Frame:existing_bindings_preserved environment common)
  by(intros id binding Known;eapply bind_runtime_values_preserves_existing;[exact Bind|exact Known]).
 assert(Agreement:environments_agree_below base source_root common).
 { intros id Below;rewrite <-(CommonFrame id ltac:(unfold product_source_bound,product_private_input;lia));apply OriginalFrame;exact Below. }
 assert(Flag:lookup_scalar common(base+2)%nat=Returned(Bits(Integer W1)1)).
 { eapply actual_product_prefix_flag_in_frame;[exact Prefix|exact Frame]. }
 rewrite <-actual_selected_indices_are_source_points in Stores;unfold active_flat_member_indices in Stores.
 eapply completed_publication_tail_matches_ordered_source_stores with(bound:=base)(root:=source_root);try eassumption.
 - exact(checked_value_store_ids _ _ _ _ _ _ _ _ checked).
 - exact(checked_value_store_setup _ _ _ _ _ _ _ _ checked).
 - exact(publication_setup_pure _ _ _ _ _ _ _ _ publication).
 - apply Nat.ltb_lt;exact(value_result_bounded _ _ _ _ _ _ _ _ checked).
 - exact(value_store_bounded _ _ _ _ _ _ _ _ checked).
 - apply Frame;exact Rows.
 - apply Frame;exact Columns.
 - intros member Member;apply in_seq in Member.
   destruct(Coordinates member ltac:(lia))as[Mapping[RowRange[RowStep[ColumnRange ColumnStep]]]].
   split;[eapply nested_mapping_preserved;[exact Frame|exact Mapping]|].
   split;assumption.
Qed.

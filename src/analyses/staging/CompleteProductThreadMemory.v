(** Exact complete-thread memory for the checked ordinary register product.
    Both source and candidate execute; original caller/source facts derive
    the value relation and finite publication correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission contextual.ContextualAdmission
 prefix.PurePrefix execution.StructuredFuelTransport mapping.SerialRectangularForm mapping.RectangularLaneGroups
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseRootExecution staging.DenseMemberAdmission staging.DenseMemberRuntime
 staging.DenseLaneSource staging.NamedDenseLaneSource staging.CanonicalProductCompletion staging.RegisterProductRegion
 staging.PurePrefixActualRegion staging.CandidateLoopInstruction staging.DenseGridPointExecution staging.FinitePointEnumeration
 staging.DensePointEnvironment staging.DenseCoordinateSequence staging.DeferredMemberStores
 staging.ProductPublicationShape staging.ProductPublicationAdmission staging.ProductPublicationCaller.
From Kcert.Analyses.staging Require Import ProductValueAdmission CheckedActiveReadProjection CheckedPublicationValue PairedPrivateCommonCompletion ProductSourceRootFacts CheckedSourceGridCoverage.
Import ListNotations.

Theorem checked_product_complete_thread_memory : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description)
 limits physical values entries arguments memory source_fuel target_fuel source_final target_final,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 NoDup(map fst parameters)->input_contract_valid iw cfg(map snd parameters)schema values entries->
 attach_arguments parameters values=Returned arguments->memory_initialized_extension(listed_memory entries)memory->
 rectangular_body(rectangular_row(dense_output_grid description))=described_dense_output_reduction(dense_output_inner description)->
 eval_region_in_context source_fuel iw cfg(PhysicalContext limits physical)ReturnExit[]
  (described_rectangular_region(dense_output_grid description))(argument_environment arguments)memory=Returned([],source_final)->
 eval_region_in_context target_fuel iw cfg(PhysicalContext limits physical)ReturnExit[]
  (register_product_source_region base geometry description)(argument_environment arguments)memory=Returned([],target_final)->
 source_final=target_final.
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments memory source_fuel target_fuel source_final target_final
 Width Launch Unique Caller Arguments Extension Body Source Target.
 set(context:=PhysicalContext limits physical)in *.
 set(publication:=value_publication _ _ _ _ _ _ _ _ checked)in *.
 set(canonical:=publication_canonical _ _ _ _ _ _ _ _ publication)in *.
 set(prefix_checked:=dense_members_prefix _ _ _ _ _ _ _ _(canonical_dense_members _ _ _ _ _ _ _ _ canonical)).
 assert(Context:check_execution_context iw context=Returned tt)
  by(unfold context;subst iw;eapply bound_context_execution;exact Launch).
 assert(Scope:launch_context_scope shape context).
 { exists limits,physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Launch))]. }
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _ prefix_checked _ _ _ _ Caller Arguments Scope Context)
  as[root[environment[root_upper[root_seed[Root[Generated[Models Rest]]]]]]].
 assert(Prefix:eval_pure_prefix iw context(product_publication_prefix base geometry description)(argument_environment arguments)=Returned environment).
 { unfold product_publication_prefix;rewrite pure_prefix_append,Root;cbn[bind_execution];exact Generated. }
 assert(Nonempty:(0<product_member_count geometry)%nat).
 { pose proof(publication_geometry _ _ _ _ _ _ _ _ publication)as Geometry.
   unfold register_product_geometry_check in Geometry;repeat rewrite Bool.andb_true_iff in Geometry.
   destruct Geometry as[[[[RowsPositive ColumnsPositive]Count]MaxRows]MaxColumns];apply Nat.ltb_lt in RowsPositive,ColumnsPositive.
   unfold product_member_count;nia. }
 pose proof(structured_region_budget_transport target_fuel(length(product_publication_prefix base geometry description)+S target_fuel)
  iw cfg context ReturnExit[](register_product_source_region base geometry description)(argument_environment arguments)memory[]target_final ltac:(lia)Target)as WideTarget.
 change(eval_region_in_context(length(product_publication_prefix base geometry description)+S target_fuel)iw cfg context ReturnExit[]
  (fold_right RegionDo
   (RegionDo(common_product_loop base geometry description)
    (fold_right RegionDo(RegionEnd ReturnExit[])(map(product_member_store base geometry description)(seq 0(product_member_count geometry)))))
   (product_publication_prefix base geometry description))(argument_environment arguments)memory=Returned([],target_final))in WideTarget.
 rewrite(actual_pure_prefix_region_equation _ _ _ _ _ _ _ _ _ _ Context(publication_prefix_pure _ _ _ _ _ _ _ _ publication)),Prefix in WideTarget;
 cbn[bind_execution]in WideTarget.
 cbn[eval_region_in_context]in WideTarget;rewrite Context in WideTarget;cbn[bind_execution]in WideTarget.
 destruct(eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
  (common_product_loop base geometry description)environment memory)as[[common common_memory]|reason| |reason|reason]eqn:Common;
 cbn[bind_execution]in WideTarget;try discriminate.
 destruct(every_completed_common_has_actual_private_runs _ _ _ _ _ _ _ _ canonical context values entries arguments memory
  environment target_fuel common common_memory Caller Arguments Scope Context Nonempty Extension Prefix Common)
  as[-> [private_fuel[lower[upper[stride[seed[outputs[Lower[Upper[Stride[Seed[Fuel[Runs Bind]]]]]]]]]]]]].
 destruct(checked_source_root_retains_product_controls _ _ _ _ _ _ _ _ canonical context values entries arguments
  root environment lower upper stride seed Caller Arguments Scope Context Root Generated Lower Upper Stride Seed)
  as[RootLower[RootUpper[RootStride RootSeed]]].
 destruct(checked_publication_caller_coordinates _ _ _ _ _ _ _ _ publication limits physical values entries arguments Width Launch Caller Arguments)
  as[actual[rows[columns[Actual[Rows[RowsBound[Columns[ColumnsBound[RowCapacity[ColumnCapacity Coordinates]]]]]]]]]].
 change(eval_pure_prefix iw context(product_publication_prefix base geometry description)(argument_environment arguments)=Returned actual)in Actual.
 rewrite Prefix in Actual;injection Actual as <-.
 set(lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication))in *.
 destruct(checked_source_grid_actual_controls_and_coverage _ _ _ _ _ _ _ _ checked limits physical values entries arguments root environment rows columns
  Width Launch Caller Arguments Root Generated Rows Columns)
  as[RowStart[RootRows[RowStep[ColumnStart[RootColumns[ColumnStep[RowRange[RowsRange[RowStepRange[ColumnRange[ColumnsRange[ColumnStepRange
   [RowCover[ColumnCover[RowUpdate ColumnUpdate]]]]]]]]]]]]]]].
 set(point_budget:=(source_fuel+product_member_rows geometry+product_member_columns geometry)%nat).
 pose proof(structured_region_budget_transport source_fuel
  (length(rectangular_prefix(dense_output_grid description))+S(length(rectangular_setup(rectangular_row(dense_output_grid description)))+S(S(S point_budget))))
  iw cfg context ReturnExit[](described_rectangular_region(dense_output_grid description))(argument_environment arguments)memory[]source_final
  ltac:(unfold point_budget;lia)Source)as WideSource.
 assert(SourcePure:forallb pure_prefix_instruction(rectangular_prefix(dense_output_grid description))=true).
 { pose proof(publication_prefix_pure _ _ _ _ _ _ _ _ publication)as Pure;unfold product_publication_prefix in Pure;
   rewrite forallb_app in Pure;apply Bool.andb_true_iff in Pure;exact(proj1 Pure). }
 destruct(completed_prefixed_source_has_actual_grid_for(S point_budget)iw cfg context description(argument_environment arguments)root memory source_final
  Context SourcePure Root WideSource)as[source_local SourceGrid].
 pose proof(actual_grid_is_ordered_active_points(S point_budget)(product_member_rows geometry)(product_member_columns geometry)iw cfg context description
  root memory source_local source_final _ _ _ _ _ _ Context(publication_setup_pure _ _ _ _ _ _ _ _ publication)Body
  RowStart RootRows RowStep ColumnStart RootColumns ColumnStep RowRange RowsRange RowStepRange ColumnRange ColumnsRange ColumnStepRange
  ltac:(unfold point_budget;lia)ltac:(unfold point_budget;lia)RowCover ColumnCover RowUpdate ColumnUpdate SourceGrid)as Points.
 destruct(checked_original_input_views_are_separate_from_stores _ _ _ _ _ _ _ _ checked context values entries arguments root
  Unique Caller Arguments Root)as[stored[Stored[Separate Known]]].
 pose proof(returned_singleton_is_known_binding _ _ _ RootSeed)as RootSeedBinding.
 destruct(ordered_actual_points_defer_publication _ _ (product_value_read_views description)iw cfg context description root stored memory source_final
  lower upper stride seed Context RootLower RootUpper RootStride RootSeedBinding Known(value_original_read_views _ _ _ _ _ _ _ _ checked)
  (value_store_prefix_readonly _ _ _ _ _ _ _ _ checked)Stored Separate Points)as[source_values[Reads Stores]].
 pose proof(checked_active_reads_select_actual_private_carries _ _ _ _ _ _ _ _ publication limits physical values entries arguments memory root environment rows columns
  (S point_budget)private_fuel lower upper stride seed outputs source_values Width Launch Caller Arguments Root Prefix Rows Columns
  (value_dot_setup_scope _ _ _ _ _ _ _ _ checked)(value_setup_readonly _ _ _ _ _ _ _ _ checked)(value_dot_bounded _ _ _ _ _ _ _ _ checked)
  (value_dot_readonly _ _ _ _ _ _ _ _ checked)Fuel RootLower RootUpper RootStride RootSeed Runs Reads)as ReadValues.
 rewrite ReadValues in Stores.
 eapply checked_completed_publication_is_exact_source_stores with(checked:=checked)(outputs:=outputs)(source_fuel:=point_budget)
  (source_root:=root)(environment:=environment)(common:=common)(rows:=rows)(columns:=columns);try eassumption.
Qed.

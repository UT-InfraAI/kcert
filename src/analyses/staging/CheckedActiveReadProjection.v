(** Caller-bound active source reads are the selected actual private carries.
    The pointwise relation is discharged here by the executed dot proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission execution.StructuredBodyCorrespondence readonly.ReadonlySetup readonly.ReadonlyRegion
 prefix.PurePrefix mapping.SerialRectangularForm mapping.RectangularLaneGroups mapping.NestedOwnership
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DenseMemberCallback staging.DenseMemberSourceBinding
 staging.DensePointEnvironment staging.DenseMemberAdmission staging.DenseMemberRuntime staging.RegisterProductRegion
 staging.DeferredMemberStores staging.ReadonlyRegisterProduct staging.ScopedRegisterProduct staging.FinitePointEnumeration
 staging.ProductPublicationShape staging.ProductPublicationAdmission staging.ProductPublicationCaller staging.DenseLaneSource staging.NamedDenseLaneSource
 staging.CanonicalProductCompletion.
From Kcert.Analyses.staging Require Import ActiveMemberEnumeration CoordinateCarryValue ActiveValueProjection SourceScopeAndGeneratedFrame.
Import ListNotations.
Open Scope Z_scope.

Lemma actual_private_runs_are_indexed : forall indices outputs base geometry description seed fuel iw cfg context environment memory lower upper stride,
 Forall2(register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (dense_private_runtime_members indices base geometry description seed fuel iw cfg context environment)outputs->
 Forall2(fun index value=>register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory
  (source_register_runtime_member fuel iw cfg context environment(FloatingType Binary32)
   (dense_product_source_member base geometry description seed index))value)indices outputs.
Proof.
 intros indices outputs base geometry description seed fuel iw cfg context environment memory lower upper stride Runs.
 unfold dense_private_runtime_members in Runs;revert outputs Runs;induction indices;intros outputs Runs;inversion Runs;subst;constructor;auto.
Qed.
Lemma actual_private_runs_retain_indices{A B}:forall(R:A->B->Prop)indices outputs,
 Forall2 R indices outputs->Forall2(fun index value=>In index indices/\R index value)indices outputs.
Proof.
 intros R indices outputs Runs;induction Runs;constructor;[split;[cbn;auto|exact H]|].
 eapply Forall2_impl;[|exact IHRuns];intros index value[Inside Run];split;[cbn;auto|exact Run].
Qed.

Theorem checked_active_reads_select_actual_private_carries : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_publication_source iw cfg shape schema parameters base geometry description)
 limits physical values entries arguments memory source_root environment rows columns source_fuel target_fuel lower upper stride seed outputs source_values,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 eval_pure_prefix iw(PhysicalContext limits physical)(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned source_root->
 eval_pure_prefix iw(PhysicalContext limits physical)(product_publication_prefix base geometry description)(argument_environment arguments)=Returned environment->
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 environment(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))->
 checked_source_setup_scope base[dense_inner_induction(dense_output_inner description);dense_inner_argument(dense_output_inner description)]
  (rectangular_setup(rectangular_row(dense_output_grid description)))=true->
 forallb readonly_setup_instructionb(rectangular_setup(rectangular_row(dense_output_grid description)))=true->
 bounded_structured_regionb base(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))=true->
 readonly_regionb(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))=true->
 (2<=target_fuel)%nat->
 source_root(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 source_root(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 source_root(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings source_root[dense_inner_initial(dense_output_inner description)]=Returned[seed]->
 Forall2(register_member_run target_fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed target_fuel iw cfg(PhysicalContext limits physical)environment)outputs->
 let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ checked)in
 let ro:=lane_group_row_owner(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)physical in
 let rs:=dense_lane_groups lane*dense_lane_rows lane in
 let co:=lane_group_column_owner(dense_lane_tiles lane)(dense_lane_columns lane)physical in
 let cs:=dense_lane_tiles lane*dense_lane_columns lane in
 read_member_values(map(coordinate_source_member source_fuel iw cfg(PhysicalContext limits physical)description source_root)
  (active_rectangle_members(product_member_rows geometry)(product_member_columns geometry)ro rows rs co columns cs))memory=Returned source_values->
 source_values=map(fun value=>[value])
  (selected_carry_values(fun index=>point_is_active rows columns(flat_member_point(product_member_columns geometry)ro rs co cs index))
   (seq 0(product_member_count geometry))outputs).
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments memory source_root environment rows columns
 source_fuel target_fuel lower upper stride seed outputs source_values Width Launch Caller Arguments SourcePrefix Prefix Rows Columns
 SetupScoped SetupReadonly DotBound DotReadonly Fuel Lower Upper Stride Seed Runs;cbn zeta;intros Reads.
 set(lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ checked))in *.
 assert(Context:check_execution_context iw(PhysicalContext limits physical)=Returned tt)
  by(subst iw;eapply bound_context_execution;exact Launch).
 destruct(checked_publication_caller_coordinates _ _ _ _ _ _ _ _ checked limits physical values entries arguments Width Launch Caller Arguments)
  as[actual[actual_rows[actual_columns[Actual[ActualRows[RowsBound[ActualColumns[ColumnsBound[RowCapacity[ColumnCapacity Coordinates]]]]]]]]]].
 rewrite Prefix in Actual;injection Actual as <-.
 rewrite Rows in ActualRows;injection ActualRows as <-.
 rewrite Columns in ActualColumns;injection ActualColumns as <-.
 assert(Generated:eval_pure_prefix iw(PhysicalContext limits physical)(product_generated_prefix base geometry description)source_root=Returned environment).
 { unfold product_publication_prefix in Prefix;rewrite pure_prefix_append,SourcePrefix in Prefix;exact Prefix. }
 pose proof(actual_generated_prefix_preserves_dot_scope _ _ _ _ _ _ _ Generated)as Agree.
 pose proof(checked_source_setup_scope_sound _ _ _ SetupScoped)as Scoped.
 pose proof(actual_private_runs_retain_indices _ _ _ (actual_private_runs_are_indexed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Runs))as Indexed.
 rewrite <-actual_selected_indices_are_source_points in Reads.
 unfold active_flat_member_indices in Reads.
 eapply(completed_active_deferred_reads_select_actual_carries _ _ _ _ _ _ _ _ Indexed Reads).
 intros member private source[Inside Run]Active Read.
 apply in_seq in Inside;destruct Inside as[Nonnegative Member].
 apply Bool.andb_true_iff in Active as[RowActive ColumnActive].
 apply Z.ltb_lt in RowActive;apply Z.ltb_lt in ColumnActive.
 destruct(Coordinates member ltac:(lia))as[Mapping[RowRange[RowStrideRange[ColumnRange ColumnStrideRange]]]].
 unfold nested_mapping_environment,product_publication_ids in Mapping;cbn in Mapping.
 destruct Mapping as[RowStart[RowStep[ColumnStart ColumnStep]]].
 eapply actual_coordinate_read_equals_private_carry with(bound:=base)(rows:=rows)(columns:=columns);try eassumption.
 - unfold product_member_controls,member_row_argument,product_private_input;lia.
 - unfold product_member_controls,member_initial,product_private_input;lia.
 - exact(publication_setup_pure _ _ _ _ _ _ _ _ checked).
 - eapply checked_private_member_callback_readonly;[exact(dense_members_admitted _ _ _ _ _ _ _ _
    (canonical_dense_members _ _ _ _ _ _ _ _(publication_canonical _ _ _ _ _ _ _ _ checked)))|apply in_seq;lia].
 - change(environment(member_row_start(product_member_controls base geometry member))=
    Some(ScalarBinding(Bits Index(fst(flat_member_point(product_member_columns geometry)
     (lane_group_row_owner(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)physical)
     (dense_lane_groups lane*dense_lane_rows lane)
     (lane_group_column_owner(dense_lane_tiles lane)(dense_lane_columns lane)physical)
     (dense_lane_tiles lane*dense_lane_columns lane)member))))).
   exact RowStart.
 - exact RowStep.
 - exact ColumnStart.
 - exact ColumnStep.
 - split;[exact(proj1 RowRange)|exact RowActive].
 - split;[exact(proj1 ColumnRange)|exact ColumnActive].
Qed.

(** A complete actual-step access-phase controller for each checked product
    caller, without compiler-supplied invariant callbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import affine.AffineAccessFootprints mapping.RectangularAccessPlan execution.StructuredBindingFrame execution.IterationControl execution.IterationFootprints
 admission.MappedCollectiveAdmission prefix.PurePrefix staging.DenseOutputSource staging.RegisterProductRegion staging.DenseLaneSource
 staging.ScopedMemberProduct mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import NamedDenseLaneSource ProductPublicationAdmission ProductPublicationCaller ProductPublicationCoordinates ProductPublicationShape NestedPublicationBody FinitePublicationControl PrivateProductPhaseControl SingletonNestedPublication.
Import ListNotations.
Open Scope Z_scope.
Section Product.
Context(iw:index_width)(cfg:byte_memory_config)(shape:launch_shape)(schema:input_contract_schema)
 (parameters:list(nat*runtime_type))(base:nat)(geometry:register_product_geometry)(description:dense_output_source).
Variable checked:checked_product_publication_source iw cfg shape schema parameters base geometry description.
Context(limits:launch_limits)(physical:launch_context)(values:list runtime_binding)(arguments:list kernel_argument).
Let context:=PhysicalContext limits physical.
Let initial:=argument_environment arguments.
Let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ checked).
Let prefix:=product_publication_prefix base geometry description.
Let members:=seq 0(product_member_count geometry).
Let slots:=map(product_publication_slot base geometry description)members.
Let ro member:=publication_member_row lane geometry physical member.
Let co member:=publication_member_column lane geometry physical member.
Definition checked_product_member_control rows common slot remaining current:=
 exists member,(member<product_member_count geometry)%nat/\slot=product_publication_slot base geometry description member/\
 nested_publication_body iw context(base+2)%nat common remaining parameters values
  (product_publication_ids base geometry description member)prefix initial(product_publication_setup description)(product_publication_leaf description)
  (ro member)(product_maximum_rows geometry+1)(co member)(product_maximum_columns geometry+1)rows current.
Definition checked_product_control rows current:=
 let inner:=dense_output_inner description in
 private_product_phase_control iw context prefix initial(dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)
  (product_common_induction base geometry)(map(product_carry_argument base geometry)members)
  (repeat(dense_inner_initial inner)(product_member_count geometry))(map(product_final_result base geometry)members)
  (repeat(FloatingType Binary32)(product_member_count geometry))
  (scoped_product_region(base+2)%nat(product_member_applications base geometry description))(base+2)%nat slots
  (fun _ common=>checked_product_member_control rows common)current.
Hypothesis Width:iw=launch_index_width limits.
Hypothesis Launch:check_bound_launch_context limits shape physical=Returned tt.
Hypothesis CallerIds:NoDup(map fst parameters).
Hypothesis Arguments:attach_arguments parameters values=Returned arguments.
Variable entries:list allocation_entry.
Hypothesis Caller:input_contract_valid iw cfg(map snd parameters)schema values entries.

Theorem every_caller_has_actual_product_controller : exists rows,
 checked_product_control rows(initial_thread_control(register_product_source_region base geometry description)initial)/\
 (forall current memory next final,checked_product_control rows current->step_thread iw cfg context current memory=Returned(next,final)->
  checked_product_control rows next).
Proof.
 assert(ContextValid:check_execution_context iw context=Returned tt)
  by(unfold context;subst iw;eapply bound_context_execution;exact Launch).
 assert(Parameters:parameter_environment parameters values initial)by(eapply attached_parameter_environment;eassumption).
 destruct(checked_publication_caller_coordinates iw cfg shape schema parameters base geometry description checked limits physical values entries arguments
  Width Launch Caller Arguments)as[environment[rows[columns[Prefix[Rows[RowsBound[Columns[ColumnsBound[RowGuard[ColumnGuard Coordinates]]]]]]]]]].
 fold context initial prefix lane in Prefix,Coordinates.
 assert(Expected:forall actual,eval_pure_prefix iw context prefix initial=Returned actual->actual=environment)
  by(intros actual Execute;rewrite Prefix in Execute;injection Execute;auto).
 exists rows;split.
 - unfold checked_product_control,register_product_source_region.
   rewrite <-actual_product_publication_tail.
   apply private_product_phase_initial;exact(publication_prefix_pure _ _ _ _ _ _ _ _ checked).
 - intros current memory next final Control Step;unfold checked_product_control in Control|-*.
   eapply private_product_phase_step;[exact ContextValid|exact(publication_common_readonly _ _ _ _ _ _ _ _ checked)| | | |exact Control|exact Step].
   + intros actual common Execute Frame;eapply actual_product_prefix_flag_in_frame;eassumption.
   + intros actual common slot remaining captured_values captured Execute Frame Suffix Lookup Typed Capture.
     assert(Actual:actual=environment)by(apply Expected;exact Execute);subst actual.
     assert(Member:In slot slots).
     { destruct Suffix as[before All];rewrite All;apply in_or_app;right;cbn;auto. }
     unfold slots in Member;apply in_map_iff in Member as[member[<- InMembers]].
     assert(MemberBound:(member<product_member_count geometry)%nat)by(unfold members in InMembers;apply in_seq in InMembers;lia).
     unfold checked_product_member_control;exists member;split;[exact MemberBound|];split;[reflexivity|].
     rewrite actual_product_publication_header;apply NestedPublicationHeader.
     eapply(actual_prefix_extension_constructs_publication_header base geometry description member iw cfg context parameters values initial environment captured (ro member)(co member)rows).
     * exact(publication_prefix_pure _ _ _ _ _ _ _ _ checked).
     * exact Prefix.
     * exact Parameters.
     * exact(proj1(Coordinates member MemberBound)).
     * exact Rows.
     * intros id value Known;eapply bind_runtime_values_preserves_existing;[exact Capture|apply Frame;exact Known].
   + intros actual common slot remaining active before after written Execute Frame Suffix Inv ActualStep.
     destruct Inv as[member[MemberBound[Slot BodyInv]]].
     destruct(checked_product_publications_member _ _ _ _ _ _ _ (publication_members_checked _ _ _ _ _ _ _ _ checked)member
      ltac:(apply in_seq;lia))as[evidence _].
     destruct(Coordinates member MemberBound)as[Mapping[RowRange[RowStride[ColumnRange ColumnStride]]]].
     assert(HighRange:0<=rows<scalar_half iw Index)by lia.
     destruct(nested_publication_body_step iw cfg context(base+2)%nat common remaining parameters values
      (product_publication_ids base geometry description member)prefix initial(product_publication_setup description)(product_publication_leaf description)
      (ro member)(product_maximum_rows geometry+1)(co member)(product_maximum_columns geometry+1)rows
      ContextValid(publication_prefix_pure _ _ _ _ _ _ _ _ checked)(publication_setup_leaf _ _ _ _ _ _ _ _ checked)
      (publication_leaf_checked _ _ _ _ _ _ _ _ checked)Parameters RowRange RowStride ColumnRange ColumnStride HighRange
      ltac:(intros other Run;rewrite(Expected other Run);exact Mapping)
      (publication_column_free _ _ _ _ _ _ _ evidence)active before after written BodyInv ActualStep)as[Continue|Boundary].
     * left;exists member;repeat split;assumption.
     * right;exact Boundary.
Qed.

Theorem checked_product_control_actual_access : forall rows current memory event,
 checked_product_control rows current->thread_access iw cfg context current memory=Returned(Some event)->
 event_mode event=ReadAccess\/exists member plan footprint,
 (member<product_member_count geometry)%nat/\
 check_rectangular_access_plan iw parameters(product_publication_ids base geometry description member)prefix
  (product_publication_setup description)(product_publication_leaf description)=Some plan/\
 In footprint(rectangular_plan_element_accesses plan)/\
 0<=ro member<=product_maximum_rows geometry/\0<=co member<rectangular_plan_pitch plan/\
 iteration_event_matches values(ro member*rectangular_plan_pitch plan+co member)(affine_access_slot footprint)event.
Proof.
 intros rows current memory event Control Access.
 assert(Origin:private_product_access_origin iw context prefix initial slots
  (fun _ common=>checked_product_member_control rows common)current event).
 { eapply private_product_phase_access;[exact Control|exact Access]. }
 destruct Origin as[Read|actual common slot remaining Execute Frame Member Inv];[left;exact Read|].
 destruct Inv as[member[MemberBound[Slot BodyInv]]].
 destruct(checked_product_publications_member _ _ _ _ _ _ _ (publication_members_checked _ _ _ _ _ _ _ _ checked)member
  ltac:(apply in_seq;lia))as[evidence _].
 destruct(checked_publication_caller_coordinates iw cfg shape schema parameters base geometry description checked limits physical values entries arguments
  Width Launch Caller Arguments)as[environment[actual_rows[columns[Prefix[Rows[RowsBound[Columns[ColumnsBound[RowGuard[ColumnGuard Coordinates]]]]]]]]]].
 fold context initial prefix lane in Prefix,Coordinates.
 destruct(Coordinates member MemberBound)as[Mapping[RowRange[RowStride[ColumnRange ColumnStride]]]].
 destruct(singleton_nested_publication_event iw cfg context(base+2)%nat common remaining parameters schema values entries
  (publication_parameter_facts _ _ _ _ _ _ _ _ checked)(product_publication_ids base geometry description member)prefix initial
  (product_publication_setup description)(product_publication_leaf description)(ro member)(co member)
  (product_maximum_rows geometry)(product_maximum_columns geometry)rows(product_member_rows geometry)
  (dense_lane_groups lane*dense_lane_rows lane)current memory event(publication_access_plan _ _ _ _ _ _ _ evidence)
  Caller(publication_parameters_derived _ _ _ _ _ _ _ _ checked)(publication_rows_capacity _ _ _ _ _ _ _ _ checked)
  (publication_access_plan_checked _ _ _ _ _ _ _ evidence)(publication_index_capacity _ _ _ _ _ _ _ evidence)
  (publication_prefix_pure _ _ _ _ _ _ _ _ checked)(publication_setup_pure _ _ _ _ _ _ _ _ checked)
  (proj1 RowRange)(proj1 ColumnRange)ltac:(lia)ltac:(lia)
  ltac:(apply Z.leb_le;exact(publication_pitch_maximum _ _ _ _ _ _ _ evidence))BodyInv Access)
  as[footprint[Present[RowBound[ColumnBound Match]]]].
 right;exists member,(publication_access_plan _ _ _ _ _ _ _ evidence),footprint.
 split;[exact MemberBound|];split;[exact(publication_access_plan_checked _ _ _ _ _ _ _ evidence)|].
 split;[exact Present|];split;[exact RowBound|];split;assumption.
Qed.
End Product.


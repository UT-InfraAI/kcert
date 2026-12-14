(** Actual source-bound inputs and exact private outputs are independent
    across physical owners, under the original whole-caller headers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace AccessEvents FiniteMemory KernelArguments Ordering AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.InputFacts affine.AffineAccessFootprints execution.IterationControl execution.IterationFootprints
 execution.IterationIndependence execution.StructuredControlFrame correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts
 memory.DirectParameterReadFraming readonly.ReadonlyPrefixReadSetTransport mapping.RectangularAccessPlan
 staging.DenseOutputSource staging.DenseLaneSource staging.RegisterProductRegion.
From Kcert.Analyses.staging Require Import ProductAccessAdmission ProductPublicationAdmission ProductPublicationShape NamedDenseLaneSource ProductPublicationCaller ProductPublicationControl ProductReadWriteEvents PrivateMemberEventIndependence.
Import ListNotations.
Open Scope Z_scope.
Theorem original_input_output_footprint_independent : forall iw cfg parameters schema values entries position instructions index footprint first second,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 direct_parameter_reads_separatedb parameters schema position instructions=true->
 input_read_event(original_input_allocation_ids parameters values instructions)first->
 product_output_footprint_check position footprint=true->iteration_event_matches values index footprint second->
 event_within_memory(listed_memory entries)first->event_within_memory(listed_memory entries)second->~byte_conflict first second.
Proof.
 intros iw cfg parameters schema values entries position instructions index footprint first second Caller Separate[_ Input]Shape
 [view[Argument[Allocation Rest]]]FirstValid SecondValid.
 destruct(product_output_footprint_checked _ _ Shape)as[Position _];rewrite Position in Argument.
 eapply separated_allocation_events_do_not_conflict;
 [eapply input_contract_memory_disjoint;exact Caller| |exact FirstValid|exact SecondValid].
 intros Equal;eapply(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Caller Argument Separate).
 rewrite <-Allocation,<-Equal;exact Input.
Qed.
Section Product.
Context(iw:index_width)(cfg:byte_memory_config)(shape:launch_shape)(schema:input_contract_schema)
 (parameters:list(nat*runtime_type))(base:nat)(geometry:register_product_geometry)(description:dense_output_source).
Variable checked:checked_product_access_source iw cfg shape schema parameters base geometry description.
Let publication:=access_publication _ _ _ _ _ _ _ _ checked.
Let plan:=publication_access_plan _ _ _ _ _ _ _(access_shared_publication _ _ _ _ _ _ _ _ checked).
Let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication).
Theorem checked_product_distinct_actual_accesses_independent : forall limits first second values entries arguments
 first_rows second_rows first_control second_control first_memory second_memory a b,
 iw=launch_index_width limits->check_bound_launch_context limits shape first=Returned tt->check_bound_launch_context limits shape second=Returned tt->
 attach_arguments parameters values=Returned arguments->input_contract_valid iw cfg(map snd parameters)schema values entries->
 checked_product_control iw cfg shape schema parameters base geometry description publication limits first values arguments first_rows first_control->
 checked_product_control iw cfg shape schema parameters base geometry description publication limits second values arguments second_rows second_control->
 structured_control_frame(register_product_source_region base geometry description)(parameter_environment parameters values)first_control->
 structured_control_frame(register_product_source_region base geometry description)(parameter_environment parameters values)second_control->
 memory_headers_equal(listed_memory entries)first_memory->memory_headers_equal(listed_memory entries)second_memory->
 thread_access iw cfg(PhysicalContext limits first)first_control first_memory=Returned(Some a)->
 thread_access iw cfg(PhysicalContext limits second)second_control second_memory=Returned(Some b)->
 event_owner a<>event_owner b->~byte_conflict a b.
Proof.
 intros limits first second values entries arguments first_rows second_rows first_control second_control first_memory second_memory a b
 Width FirstLaunch SecondLaunch Arguments Caller FirstInv SecondInv FirstFrame SecondFrame FirstHeaders SecondHeaders FirstAccess SecondAccess Owners.
 pose proof(iteration_access_within_caller _ _ _ _ _ _ _ FirstHeaders FirstAccess)as FirstValid.
 pose proof(iteration_access_within_caller _ _ _ _ _ _ _ SecondHeaders SecondAccess)as SecondValid.
 pose proof(checked_product_actual_read_write_events iw cfg shape schema parameters base geometry description checked limits first values entries arguments
  first_rows first_control first_memory a Width FirstLaunch Arguments Caller FirstInv FirstFrame FirstAccess)as FirstOrigin.
 pose proof(checked_product_actual_read_write_events iw cfg shape schema parameters base geometry description checked limits second values entries arguments
  second_rows second_control second_memory b Width SecondLaunch Arguments Caller SecondInv SecondFrame SecondAccess)as SecondOrigin.
 destruct FirstOrigin as[FirstInput|[first_member[first_slot[FirstMember[FirstPresent[FirstRow[FirstColumn[FirstMatch FirstShape]]]]]]]];
 destruct SecondOrigin as[SecondInput|[second_member[second_slot[SecondMember[SecondPresent[SecondRow[SecondColumn[SecondMatch SecondShape]]]]]]]].
 - eapply reads_do_not_conflict;[exact(proj2(proj1 FirstInput))|exact(proj2(proj1 SecondInput))].
 - eapply original_input_output_footprint_independent;
   [exact Caller|exact(access_inputs_separated _ _ _ _ _ _ _ _ checked)|exact FirstInput|exact SecondShape|exact SecondMatch|exact FirstValid|exact SecondValid].
 - assert(Reverse:~byte_conflict b a).
   { eapply original_input_output_footprint_independent;
    [exact Caller|exact(access_inputs_separated _ _ _ _ _ _ _ _ checked)|exact SecondInput|exact FirstShape|exact FirstMatch|exact SecondValid|exact FirstValid]. }
   intros Conflict;apply Reverse;apply byte_conflict_symmetric;exact Conflict.
 - pose proof(named_source_lane_geometry_checked _ _ _(publication_lane _ _ _ _ _ _ _ _ publication))as Geometry;fold lane in Geometry.
   unfold dense_lane_geometry_check in Geometry;repeat rewrite Bool.andb_true_iff in Geometry;repeat rewrite Z.ltb_lt in Geometry.
   destruct Geometry as[[[[[[[Groups Tiles]Rows]Columns]Grid]Block]RowLogical]ColumnLogical].
   assert(FirstBound:check_bound_launch_context limits(dense_lane_shape lane)first=Returned tt)
    by(unfold lane;rewrite <-(named_source_lane_launch _ _ _(publication_lane _ _ _ _ _ _ _ _ publication));exact FirstLaunch).
   assert(SecondBound:check_bound_launch_context limits(dense_lane_shape lane)second=Returned tt)
    by(unfold lane;rewrite <-(named_source_lane_launch _ _ _(publication_lane _ _ _ _ _ _ _ _ publication));exact SecondLaunch).
   destruct(checked_rectangular_access_plan _ _ _ _ _ _ _ (publication_access_plan_checked _ _ _ _ _ _ _(access_shared_publication _ _ _ _ _ _ _ _ checked)))as[Pitch _].
   eapply distinct_private_member_events_nonconflicting;
   [exact FirstBound|exact SecondBound|exact Groups|exact Tiles|exact Rows|exact Columns|exact(proj1 Pitch)| |exact FirstColumn|exact SecondColumn|
    exact FirstShape|exact SecondShape|exact FirstMatch|exact SecondMatch|exact FirstValid|exact SecondValid].
   intro Equal;apply Owners.
   rewrite(proj2(thread_access_valid _ _ _ _ _ _ FirstAccess)),(proj2(thread_access_valid _ _ _ _ _ _ SecondAccess));exact Equal.
Qed.
End Product.

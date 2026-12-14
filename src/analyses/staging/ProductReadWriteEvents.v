(** Whole-controller read allocations and exact source-bound output events. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace AccessEvents FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import affine.AffineAccessFootprints execution.IterationControl execution.IterationFootprints
 execution.StructuredControlFrame correspondence.OriginalPrefixCallerProjection correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts
 memory.DirectParameterReadFraming readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyGlobalPrefixContext mapping.RectangularAccessPlan
 staging.DenseOutputSource staging.DenseLaneSource staging.RegisterProductRegion.
From Kcert.Analyses.staging Require Import ProductAccessAdmission ProductPublicationAdmission ProductPublicationShape NamedDenseLaneSource ProductPublicationCaller ProductPublicationControl OriginalStructuredReadEvents.
Import ListNotations.
Open Scope Z_scope.
Section Events.
Context(iw:index_width)(cfg:byte_memory_config)(shape:launch_shape)(schema:input_contract_schema)
 (parameters:list(nat*runtime_type))(base:nat)(geometry:register_product_geometry)(description:dense_output_source).
Variable checked:checked_product_access_source iw cfg shape schema parameters base geometry description.
Let publication:=access_publication _ _ _ _ _ _ _ _ checked.
Let plan:=publication_access_plan _ _ _ _ _ _ _(access_shared_publication _ _ _ _ _ _ _ _ checked).
Let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication).
Theorem checked_product_actual_read_write_events : forall limits physical values entries arguments rows current memory event,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 attach_arguments parameters values=Returned arguments->
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 checked_product_control iw cfg shape schema parameters base geometry description publication limits physical values arguments rows current->
 structured_control_frame(register_product_source_region base geometry description)(parameter_environment parameters values)current->
 thread_access iw cfg(PhysicalContext limits physical)current memory=Returned(Some event)->
 input_read_event(original_input_allocation_ids parameters values(product_input_instructions description))event\/
 exists member footprint,(member<product_member_count geometry)%nat/\
 In footprint(rectangular_plan_element_accesses plan)/\
 0<=publication_member_row lane geometry physical member<=product_maximum_rows geometry/\
 0<=publication_member_column lane geometry physical member<rectangular_plan_pitch plan/\
 iteration_event_matches values(publication_member_row lane geometry physical member*rectangular_plan_pitch plan+
  publication_member_column lane geometry physical member)(affine_access_slot footprint)event/\
 product_output_footprint_check(access_output_position _ _ _ _ _ _ _ _ checked)(affine_access_slot footprint)=true.
Proof.
 intros limits physical values entries arguments rows current memory event Width Launch Arguments Caller Control Frame Access.
 destruct(checked_product_control_actual_access iw cfg shape schema parameters base geometry description publication limits physical values arguments
  Width Launch Arguments entries Caller rows current memory event Control Access)as[Read|[member[other[footprint[Member[OtherPlan[Present[RowBound[ColumnBound Match]]]]]]]]].
 - left;eapply actual_structured_read_is_original_input;
   [exact Caller| |exact(access_input_scope _ _ _ _ _ _ _ _ checked)|exact Frame|exact Read|exact Access].
   eapply separated_direct_loads_are_direct;exact(access_inputs_separated _ _ _ _ _ _ _ _ checked).
 - assert(PlanEqual:other=plan).
   { pose proof(publication_access_plan_checked _ _ _ _ _ _ _(access_shared_publication _ _ _ _ _ _ _ _ checked))as Shared.
     rewrite(product_publication_plan_name_independent iw parameters base geometry description member 0)in OtherPlan.
     rewrite OtherPlan in Shared;injection Shared;auto. }
   subst other;right;exists member,footprint.
   split;[exact Member|];split;[exact Present|];split;[exact RowBound|];split;[exact ColumnBound|];split;[exact Match|].
   pose proof(access_output_footprints_checked _ _ _ _ _ _ _ _ checked)as Shapes.
   apply forallb_forall with(x:=affine_access_slot footprint)in Shapes;[exact Shapes|apply in_map;exact Present].
Qed.
End Events.

(** Distinct physical lane/member outputs have disjoint actual byte events.
    Full caller memory and layout stay in the shared iteration theorem. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AccessEvents Ordering.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.InputFacts execution.IterationFootprints execution.IterationIndependence
 staging.DenseLaneSource staging.RegisterProductRegion staging.RegisterProductOwnership.
From Kcert.Analyses.staging Require Import ProductAccessAdmission ProductPublicationCaller.
Open Scope Z_scope.
Theorem distinct_private_member_events_nonconflicting : forall limits lane geometry pitch position first second first_member second_member
 values memory first_slot second_slot a b,
 check_bound_launch_context limits(dense_lane_shape lane)first=ExecutionOutcome.Returned tt->
 check_bound_launch_context limits(dense_lane_shape lane)second=ExecutionOutcome.Returned tt->
 0<dense_lane_groups lane->0<dense_lane_tiles lane->0<dense_lane_rows lane->0<dense_lane_columns lane->0<pitch->
 physical_access_context first<>physical_access_context second->
 0<=publication_member_column lane geometry first first_member<pitch->
 0<=publication_member_column lane geometry second second_member<pitch->
 product_output_footprint_check position first_slot=true->product_output_footprint_check position second_slot=true->
 iteration_event_matches values(publication_member_row lane geometry first first_member*pitch+
  publication_member_column lane geometry first first_member)first_slot a->
 iteration_event_matches values(publication_member_row lane geometry second second_member*pitch+
  publication_member_column lane geometry second second_member)second_slot b->
 event_within_memory memory a->event_within_memory memory b->~byte_conflict a b.
Proof.
 intros limits lane geometry pitch position first second first_member second_member values memory first_slot second_slot a b
 First Second Groups Tiles Rows Columns Pitch Different FirstColumn SecondColumn FirstShape SecondShape FirstMatch SecondMatch FirstValid SecondValid.
 destruct(product_output_footprint_checked _ _ FirstShape)as[FirstArgument[FirstWidth[FirstMode FirstIndexed]]].
 destruct(product_output_footprint_checked _ _ SecondShape)as[SecondArgument[SecondWidth[SecondMode SecondIndexed]]].
 eapply same_argument_iteration_events_do_not_conflict;
 [rewrite FirstArgument,SecondArgument;reflexivity|rewrite FirstWidth,SecondWidth;reflexivity|exact FirstIndexed|exact SecondIndexed| |exact FirstMatch|exact SecondMatch|exact FirstValid|exact SecondValid].
 intros Same.
 assert(Owners:first=second).
 { destruct(lane_member_linear_output_injective limits(dense_lane_groups lane)(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)
   pitch first second(Z.of_nat(first_member/product_member_columns geometry))(Z.of_nat(first_member mod product_member_columns geometry))
   (Z.of_nat(second_member/product_member_columns geometry))(Z.of_nat(second_member mod product_member_columns geometry))
   First Second Groups Tiles Rows Columns Pitch ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
   FirstColumn SecondColumn Same)as[Owners _];exact Owners. }
 apply Different;rewrite Owners;reflexivity.
Qed.

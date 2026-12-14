(** * Complete selective caller slots and exact omitted written allocations.
    Source schema separation, not the witness, excludes every exact written
    allocation from arithmetic slots. Native numerical coupling is separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import base.ArithmeticObservation execution.StructuredObservationSlots.
From Kcert.Analyses.ordered Require Import SelectiveFoldObservation.
Import ListNotations.
Open Scope Z_scope.

Theorem selective_omitted_written_allocations_outside_slots : forall iw schema parameters body plan values slots,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  Forall (argument_separation values) (contract_separations schema) ->
  structured_observation_slots iw plan values=Some slots ->
  exists positions,
    arithmetic_output_positions_format Binary32 parameters (selective_source_written_views body)=Some positions /\
    forall position view,In position positions -> ~In position (arithmetic_output_arguments plan) ->
      argument_view values position=Some view ->
      forall address,~floating_output_byte slots (view_allocation view) address.
Proof.
  intros iw schema parameters body plan values slots Accepted Contract Slots.
  destruct (derive_selective_fold_observation_caller_separation _ _ _ _ _ _ Accepted Contract)
    as [positions [Recovery [Typed Separate]]].
  destruct (structured_observation_slots_count _ _ _ _ Slots) as [count [layouts [Count [Layouts SlotList]]]].
  exists positions;split;[exact Recovery|].
  intros position exactview Written Omitted ExactView address [slot [Member [Allocation Range]]].
  rewrite SlotList in Member;apply in_flat_map in Member as [layout [Layout Slot]].
  unfold structured_view_slots in Slot;apply in_map_iff in Slot as [index [Slot _]].
  subst slot;cbn [output_allocation] in Allocation.
  destruct (structured_output_layouts_member _ _ _ _ _ _ Layouts Layout) as [Output Binding].
  destruct (structured_output_binding_sound _ _ _ _ _ Binding) as [_ [Value _]].
  assert (View:argument_view values (structured_layout_position layout)=Some (structured_layout_view layout)).
  { unfold argument_view;rewrite Value;reflexivity. }
  destruct (Separate _ _ Output Written Omitted) as [left [right [Left [Right Different]]]].
  cbn [fst snd] in Left,Right,Different.
  rewrite View in Left;inversion Left;subst left.
  rewrite ExactView in Right;inversion Right;subst right.
  apply Different;exact Allocation.
Qed.

Theorem selective_omitted_written_bytes_exact : forall iw schema parameters body plan values slots
    order reference actual,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  Forall (argument_separation values) (contract_separations schema) ->
  structured_observation_slots iw plan values=Some slots ->
  floating_memory_observation order slots reference actual ->
  exists positions,
    arithmetic_output_positions_format Binary32 parameters (selective_source_written_views body)=Some positions /\
    forall position view address left right,
      In position positions -> ~In position (arithmetic_output_arguments plan) ->
      argument_view values position=Some view ->
      reference (view_allocation view)=Some left -> actual (view_allocation view)=Some right ->
      allocation_header left=allocation_header right /\ allocation_cells left address=allocation_cells right address.
Proof.
  intros iw schema parameters body plan values slots order reference actual Accepted Contract Slots Observation.
  destruct (selective_omitted_written_allocations_outside_slots _ _ _ _ _ _ _ Accepted Contract Slots)
    as [positions [Recovery Outside]].
  exists positions;split;[exact Recovery|].
  intros position view address left right Written Omitted View Left Right.
  eapply floating_observation_nonoutput_exact;[exact Observation|exact Left|exact Right|].
  eapply Outside;[exact Written|exact Omitted|exact View].
Qed.

Theorem selective_fold_caller_complete_layouts : forall iw schema parameters body plan values slots,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  structured_observation_slots iw plan values=Some slots ->
  exists count layouts,
    nth_error values (arithmetic_count_argument plan)=Some (ScalarBinding (Bits Index count)) /\
    0<=count<scalar_half iw Index /\
    structured_output_layouts Binary32 (count*arithmetic_elements_per_count plan)
      (arithmetic_output_arguments plan) values=Some layouts /\
    (forall slot,In slot slots <-> exists layout index,
      In layout layouts /\ 0<=index<count*arithmetic_elements_per_count plan /\
      slot={|output_format:=Binary32;output_allocation:=view_allocation (structured_layout_view layout);
        output_offset:=4*index|}) /\
    (forall layout,In layout layouts ->
      In (structured_layout_position layout) (arithmetic_output_arguments plan) /\
      nth_error values (structured_layout_position layout)=
        Some (FloatingMemrefBinding Binary32 (structured_layout_view layout)) /\
      view_offset (structured_layout_view layout)=0 /\ view_strides (structured_layout_view layout)=[1] /\
      exists extent,view_extents (structured_layout_view layout)=[extent] /\
        0<=count*arithmetic_elements_per_count plan<=extent).
Proof.
  intros iw schema parameters body plan values slots Accepted Slots.
  destruct (derive_selective_fold_observation_outputs _ _ _ _ _ Accepted) as [Format [Pitch Types]].
  destruct (structured_observation_slots_count _ _ _ _ Slots) as [count [layouts [Count [Layouts SlotList]]]].
  destruct (structured_count_binding_sound _ _ _ _ Count) as [Value Bound].
  rewrite Format in Layouts,SlotList.
  exists count,layouts;split;[exact Value|];split;[exact Bound|];split;[exact Layouts|];split.
  - intros slot;rewrite SlotList,in_flat_map;split.
    + intros [layout [Member Slot]].
      apply structured_view_slots_complete in Slot;[|nia].
      destruct Slot as [index [Index Slot]];exists layout,index;cbn in Slot;auto.
    + intros [layout [index [Member [Index Slot]]]];exists layout;split;[exact Member|].
      apply structured_view_slots_complete;[nia|exists index;split;[exact Index|exact Slot]].
  - intros layout Member.
    destruct (structured_output_layouts_member _ _ _ _ _ _ Layouts Member) as [Position Binding].
    destruct (structured_output_binding_sound _ _ _ _ _ Binding) as [_ [Typed [_ [_ [Offset [Stride Extent]]]]]].
    split;[exact Position|];split;[exact Typed|];split;[exact Offset|];split;[exact Stride|exact Extent].
Qed.


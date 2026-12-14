(** * Caller-complete typed slots for the checked ordered-fold observation plan.
    This theorem composes source-derived output ownership with the finite caller
    decoder. It supplies exact active bounds; numerical target correspondence is
    separate. Arithmetic origins are checked by OrderedFoldObservation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import base.ArithmeticObservation ordered.OrderedFoldObservation ordered.OrderedFoldProvenance execution.StructuredObservationSlots mapping.SerialRectangularForm prefix.ConstantPrefixBindings mapping.RectangularAccessPlan.
Import ListNotations.
Open Scope Z_scope.

Theorem ordered_fold_caller_scope : forall iw format parameters body plan values slots,
  derive_ordered_fold_observation_format iw format parameters body=Some plan ->
  structured_observation_slots iw plan values=Some slots ->
  arithmetic_format plan=format /\ 0<arithmetic_elements_per_count plan<scalar_half iw Index /\
  (forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view)) /\
  exists count layouts,
    nth_error values (arithmetic_count_argument plan)=Some (ScalarBinding (Bits Index count)) /\
    0<=count<scalar_half iw Index /\
    structured_output_layouts format (count*arithmetic_elements_per_count plan)
      (arithmetic_output_arguments plan) values=Some layouts /\
    (forall slot,In slot slots <-> exists layout index,
      In layout layouts /\ 0<=index<count*arithmetic_elements_per_count plan /\
      slot={|output_format:=format;output_allocation:=view_allocation (structured_layout_view layout);
        output_offset:=Z.of_nat (storage_bytes (structured_format_storage format))*index|}) /\
    (forall layout,In layout layouts ->
      In (structured_layout_position layout) (arithmetic_output_arguments plan) /\
      nth_error values (structured_layout_position layout)=
        Some (FloatingMemrefBinding format (structured_layout_view layout)) /\
      view_element (structured_layout_view layout)=structured_format_storage format /\
      view_offset (structured_layout_view layout)=0 /\ view_strides (structured_layout_view layout)=[1] /\
      exists extent,view_extents (structured_layout_view layout)=[extent] /\
        0<=count*arithmetic_elements_per_count plan<=extent).
Proof.
  intros iw format parameters body plan values slots D S.
  destruct (ordered_fold_observation_outputs _ _ _ _ _ D) as [F [P T]].
  split;[exact F|];split;[exact P|];split;[exact T|].
  destruct (structured_observation_slots_count _ _ _ _ S) as [count [layouts [C [L E]]]].
  destruct (structured_count_binding_sound _ _ _ _ C) as [V N].
  exists count,layouts;split;[exact V|];split;[exact N|].
  rewrite F in L,E;split;[exact L|];split.
  - intros slot;rewrite E,in_flat_map;split.
    + intros [layout [Hin Hslot]].
      apply structured_view_slots_complete in Hslot;[|nia].
      destruct Hslot as [index [Hi Hslot]];exists layout,index;auto.
    + intros [layout [index [Hin [Hi Hslot]]]];exists layout;split;[exact Hin|].
      apply structured_view_slots_complete;[nia|exists index;auto].
  - intros layout Hin.
    destruct (structured_output_layouts_member _ _ _ _ _ _ L Hin) as [Position B].
    destruct (structured_output_binding_sound _ _ _ _ _ B) as [_ [Binding [Width [Space [Offset [Stride Extent]]]]]].
    split;[exact Position|];split;[exact Binding|];split;[exact Width|];
      split;[exact Offset|];split;[exact Stride|exact Extent].
Qed.

(** The actual source stores, not caller metadata, determine the complete view
    list and the arithmetic origin at every listed store. *)
Theorem ordered_fold_source_provenance : forall iw format parameters body plan,
  derive_ordered_fold_observation_format iw format parameters body=Some plan ->
  exists description views facts,
    describe_serial_rectangular body=Some description /\
    ordered_outer_store_views (rectangular_body (rectangular_row description))=views /\
    NoDup views /\
    arithmetic_output_positions_format format parameters views=Some (arithmetic_output_arguments plan) /\
    (forall view,In view views ->
      ordered_store_site format (arithmetic_elements_per_count plan) facts
        (rectangular_prefix description++rectangular_setup (rectangular_row description))
        (rectangular_body (rectangular_row description)) view).
Proof.
  intros iw format parameters body plan E;unfold derive_ordered_fold_observation_format in E.
  destruct (describe_serial_rectangular body) as [description|] eqn:D;[|discriminate].
  destruct (forallb _ _ && _ && _ && _ && _);[|discriminate].
  destruct (arithmetic_parameter_position _ parameters) as [count|];[|discriminate].
  destruct (arithmetic_parameter_type _ parameters) as [ty|];[|discriminate].
  destruct ty;try discriminate;destruct ty;try discriminate.
  destruct (rectangular_pitch _ _ _) as [pitch|];[|discriminate].
  destruct (ordered_fold_store_views _ _ _ _ _ _) as [[|view rest]|] eqn:Stores;try discriminate.
  destruct (unique_output_viewsb _) eqn:Unique;[|discriminate].
  destruct (arithmetic_output_positions_format _ _ _) as [positions|] eqn:Positions;[|discriminate].
  inversion E;subst plan;cbn.
  eexists description,(view::rest),_;split;[reflexivity|];split.
  - eapply ordered_fold_store_views_complete;exact Stores.
  - split;[apply unique_output_viewsb_sound;exact Unique|];split;[exact Positions|].
    intros;eapply ordered_fold_store_views_provenance with (results:=[]);[intros;contradiction|exact Stores|exact H].
Qed.

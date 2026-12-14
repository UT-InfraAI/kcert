(** * Actual output slots from checked scope data and caller bindings.
    The finite decoder refuses a wrong count type, wrong floating format, or
    noncanonical rank-one output layout. It never accepts a caller-supplied
    semantic callback. Output cells are enumerated in parameter/store order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import base.ArithmeticObservation.
Import ListNotations.
Open Scope Z_scope.

Record structured_output_layout := {
  structured_layout_position:nat;
  structured_layout_view:memref_descriptor;
}.
Definition structured_format_storage format :=
  match format with Float8E5M2 | Float8E4M3FN=>Store8 | Binary16 | BFloat16=>Store16 | Binary32=>Store32 end.
Definition structured_count_binding iw position values : option Z :=
  match nth_error values position with
  | Some (ScalarBinding (Bits Index raw))=>if nonnegative_indexb iw raw then Some raw else None
  | _=>None end.
Definition structured_output_binding format total position values : option structured_output_layout :=
  match nth_error values position with
  | Some (FloatingMemrefBinding actual view)=>
    match view_extents view,view_strides view with
    | [extent],[stride]=>if floating_format_eqb actual format && storage_eqb (view_element view) (structured_format_storage format) &&
        space_eqb (view_space view) GlobalSpace && Z.eqb (view_offset view) 0 && Z.eqb stride 1 &&
        (0<=?total) && (total<=?extent)
      then Some {|structured_layout_position:=position;structured_layout_view:=view|} else None
    | _,_=>None end
  | _=>None end.
Fixpoint structured_output_layouts format total positions values : option (list structured_output_layout) :=
  match positions with
  | []=>Some []
  | position::rest=>match structured_output_binding format total position values,
      structured_output_layouts format total rest values with
    | Some first,Some following=>Some (first::following) | _,_=>None end end.
Definition structured_view_slots format total layout := map (fun index=>
  {|output_format:=format;output_allocation:=view_allocation (structured_layout_view layout);
    output_offset:=Z.of_nat (storage_bytes (structured_format_storage format))*Z.of_nat index|}) (seq 0 (Z.to_nat total)).
Definition structured_observation_slots iw plan values : option (list floating_output_slot) :=
  match structured_count_binding iw (arithmetic_count_argument plan) values with
  | Some count=>match structured_output_layouts (arithmetic_format plan)
      (count*arithmetic_elements_per_count plan) (arithmetic_output_arguments plan) values with
    | Some layouts=>Some (flat_map (structured_view_slots (arithmetic_format plan)
        (count*arithmetic_elements_per_count plan)) layouts)
    | None=>None end
  | None=>None end.

Theorem structured_count_binding_sound : forall iw position values count,
  structured_count_binding iw position values=Some count ->
  nth_error values position=Some (ScalarBinding (Bits Index count)) /\ 0<=count<scalar_half iw Index.
Proof.
  intros iw position values count H;unfold structured_count_binding in H.
  destruct (nth_error values position) as [binding|] eqn:E;[|discriminate].
  destruct binding as [value| | |];try discriminate;destruct value as [ty raw|];try discriminate;
    destruct ty;try discriminate.
  destruct (nonnegative_indexb iw raw) eqn:C;[|discriminate];inversion H;subst.
  split;[reflexivity|apply nonnegative_indexb_spec;exact C].
Qed.
Theorem structured_output_binding_sound : forall format total position values layout,
  structured_output_binding format total position values=Some layout ->
  structured_layout_position layout=position /\
  nth_error values position=Some (FloatingMemrefBinding format (structured_layout_view layout)) /\
  view_element (structured_layout_view layout)=structured_format_storage format /\
  view_space (structured_layout_view layout)=GlobalSpace /\
  view_offset (structured_layout_view layout)=0 /\ view_strides (structured_layout_view layout)=[1] /\
  exists extent,view_extents (structured_layout_view layout)=[extent] /\ 0<=total<=extent.
Proof.
  intros format total position values layout H;unfold structured_output_binding in H.
  destruct (nth_error values position) as [binding|] eqn:E;[|discriminate].
  destruct binding as [| | |actual view];try discriminate.
  destruct (view_extents view) as [|extent [|extra rest]] eqn:Ex;try discriminate.
  destruct (view_strides view) as [|stride [|extra rest]] eqn:Es;try discriminate.
  destruct (floating_format_eqb actual format && storage_eqb (view_element view) (structured_format_storage format) &&
    space_eqb (view_space view) GlobalSpace && Z.eqb (view_offset view) 0 && Z.eqb stride 1 &&
    (0<=?total) && (total<=?extent)) eqn:C;[|discriminate].
  inversion H;subst layout;cbn.
  repeat rewrite Bool.andb_true_iff in C.
  destruct C as [[[[[[Cf Cw] Cs] Co] Ct] Cn] Ce].
  apply floating_format_eqb_spec in Cf;subst actual.
  assert (W:view_element view=structured_format_storage format) by (destruct format,(view_element view);cbn [storage_eqb structured_format_storage] in Cw|-*;try reflexivity;discriminate).
  apply space_eqb_spec in Cs;apply Z.eqb_eq in Co,Ct;apply Z.leb_le in Cn,Ce;subst stride.
  repeat split;try assumption;try reflexivity;exists extent;auto.
Qed.
Theorem structured_output_layouts_order : forall format total positions values layouts,
  structured_output_layouts format total positions values=Some layouts ->
  map structured_layout_position layouts=positions.
Proof.
  intros format total positions;induction positions as [|position rest IH];intros values layouts H;cbn in H.
  - inversion H;reflexivity.
  - destruct (structured_output_binding format total position values) as [first|] eqn:E;[|discriminate].
    destruct (structured_output_layouts format total rest values) as [following|] eqn:F;[|discriminate].
    inversion H;subst;cbn;f_equal;[exact (proj1 (structured_output_binding_sound _ _ _ _ _ E))|exact (IH values following F)].
Qed.
Theorem structured_output_layouts_member : forall format total positions values layouts layout,
  structured_output_layouts format total positions values=Some layouts -> In layout layouts ->
  In (structured_layout_position layout) positions /\
  structured_output_binding format total (structured_layout_position layout) values=Some layout.
Proof.
  intros format total positions;induction positions as [|position rest IH];intros values layouts layout H Hin;cbn in H.
  - inversion H;subst;contradiction.
  - destruct (structured_output_binding format total position values) as [first|] eqn:E;[|discriminate].
    destruct (structured_output_layouts format total rest values) as [following|] eqn:F;[|discriminate].
    inversion H;subst;destruct Hin as [<-|Hin].
    + pose proof (proj1 (structured_output_binding_sound _ _ _ _ _ E)) as P;split;[rewrite P;left;reflexivity|rewrite P;exact E].
    + destruct (IH _ _ _ F Hin) as [A B];split;[right;exact A|exact B].
Qed.
Theorem structured_view_slots_complete : forall format total layout slot,
  0<=total ->
  In slot (structured_view_slots format total layout) <->
  exists index,0<=index<total /\ slot={|output_format:=format;
    output_allocation:=view_allocation (structured_layout_view layout);
    output_offset:=Z.of_nat (storage_bytes (structured_format_storage format))*index|}.
Proof.
  intros format total layout slot Htotal;unfold structured_view_slots;rewrite in_map_iff;split.
  - intros [index [E Hin]];apply in_seq in Hin;exists (Z.of_nat index);split;[|symmetry;exact E].
    rewrite <- (Z2Nat.id total Htotal);lia.
  - intros [index [[Hi Hbound] E]];exists (Z.to_nat index);split.
    + rewrite Z2Nat.id by assumption;symmetry;exact E.
    + apply in_seq;rewrite <- (Z2Nat.id total Htotal) in Hbound;lia.
Qed.
Theorem structured_observation_slots_count : forall iw plan values slots,
  structured_observation_slots iw plan values=Some slots ->
  exists count layouts,structured_count_binding iw (arithmetic_count_argument plan) values=Some count /\
    structured_output_layouts (arithmetic_format plan) (count*arithmetic_elements_per_count plan)
      (arithmetic_output_arguments plan) values=Some layouts /\
    slots=flat_map (structured_view_slots (arithmetic_format plan) (count*arithmetic_elements_per_count plan)) layouts.
Proof.
  intros iw plan values slots H;unfold structured_observation_slots in H.
  destruct (structured_count_binding _ _ _) as [count|] eqn:C;[|discriminate].
  destruct (structured_output_layouts _ _ _ _) as [layouts|] eqn:L;[|discriminate].
  inversion H;subst;exists count,layouts;auto.
Qed.
Theorem structured_observation_slots_zero : forall iw plan values slots,
  structured_count_binding iw (arithmetic_count_argument plan) values=Some 0 ->
  structured_observation_slots iw plan values=Some slots -> slots=[].
Proof.
  intros iw plan values slots C H.
  destruct (structured_observation_slots_count _ _ _ _ H) as [count [layouts [E [L S]]]].
  rewrite C in E;inversion E;subst count;rewrite S;clear S L H E C slots;replace (0*arithmetic_elements_per_count plan) with 0 by ring.
  induction layouts as [|layout rest IH];cbn [flat_map structured_view_slots];[reflexivity|exact IH].
Qed.
Theorem structured_output_layouts_position : forall format total positions values layouts position,
  structured_output_layouts format total positions values=Some layouts -> In position positions ->
  exists layout,In layout layouts /\ structured_layout_position layout=position /\
    structured_output_binding format total position values=Some layout.
Proof.
  intros format total positions values layouts position H Hin.
  rewrite <-(structured_output_layouts_order _ _ _ _ _ H) in Hin.
  apply in_map_iff in Hin as [layout [E Hin]].
  exists layout;split;[exact Hin|split;[exact E|]].
  destruct (structured_output_layouts_member _ _ _ _ _ _ H Hin) as [_ B];rewrite E in B;exact B.
Qed.
Theorem structured_observation_slots_complete : forall iw plan values slots count position layout index,
  structured_observation_slots iw plan values=Some slots ->
  structured_count_binding iw (arithmetic_count_argument plan) values=Some count ->
  In position (arithmetic_output_arguments plan) ->
  structured_output_binding (arithmetic_format plan) (count*arithmetic_elements_per_count plan) position values=Some layout ->
  0<=index<count*arithmetic_elements_per_count plan ->
  In {|output_format:=arithmetic_format plan;output_allocation:=view_allocation (structured_layout_view layout);
    output_offset:=Z.of_nat (storage_bytes (structured_format_storage (arithmetic_format plan)))*index|} slots.
Proof.
  intros iw plan values slots count position layout index H C P B Hi.
  destruct (structured_observation_slots_count _ _ _ _ H) as [actual [layouts [A [L S]]]].
  rewrite C in A;inversion A;subst actual.
  destruct (structured_output_layouts_position _ _ _ _ _ _ L P) as [found [Hin [E F]]].
  rewrite B in F;inversion F;subst found.
  rewrite S;apply in_flat_map;exists layout;split;[exact Hin|].
  apply structured_view_slots_complete;[lia|exists index;auto].
Qed.

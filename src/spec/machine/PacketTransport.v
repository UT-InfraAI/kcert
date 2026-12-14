(** * Typed memory packets with exact scalar byte expansion.
    Width and element size are separate. All lane bits use the storage codec.
    A packet describes independent scalar accesses and their byte effects. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage TypedMemory
  MemoryEquivalence AccessEvents Trace Ordering LaneReordering VectorTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Record memory_packet := {
  packet_kind:storage_kind;
  packet_lane_bits:list Z
}.
Definition packet_storage value := map
  (fun bits=>{|typed_storage_kind:=packet_kind value;typed_storage_bits:=bits|})
  (packet_lane_bits value).
Definition packet_valid value := Forall typed_storage_valid (packet_storage value).
Definition packet_encode order value := concat (map (typed_storage_encode order) (packet_storage value)).
Definition storage_sequence_encode order values := concat (map (typed_storage_encode order) values).

Lemma packet_storage_length : forall value,
  length (packet_storage value)=length (packet_lane_bits value).
Proof. intros;apply length_map. Qed.
Lemma packet_storage_kind : forall value lane,
  In lane (packet_storage value) -> typed_storage_kind lane=packet_kind value.
Proof. intros value lane Hin;apply in_map_iff in Hin as [bits [<- Hin]];reflexivity. Qed.
Theorem packet_encode_length : forall order value,
  length (packet_encode order value)=
    (length (packet_lane_bits value)*typed_storage_bytes (packet_kind value))%nat.
Proof.
  intros order [kind bits];unfold packet_encode,packet_storage;cbn [packet_kind packet_lane_bits].
  induction bits;cbn [map concat length];[reflexivity|].
  rewrite length_app,typed_storage_encode_length,IHbits;reflexivity.
Qed.
Theorem storage_sequence_encode_valid : forall order values,
  Forall byte_valid (storage_sequence_encode order values).
Proof.
  intros order values;induction values;[constructor|].
  cbn [storage_sequence_encode map concat];apply Forall_app;split;[apply typed_storage_encode_valid|exact IHvalues].
Qed.
Theorem packet_encode_valid : forall order value,Forall byte_valid (packet_encode order value).
Proof. intros;apply storage_sequence_encode_valid. Qed.

Fixpoint storage_sequence_write_cells order cells offset values := match values with
  | []=>cells
  | value::tail=>storage_sequence_write_cells order
      (write_bytes cells offset (typed_storage_encode order value))
      (offset+Z.of_nat (typed_storage_bytes (typed_storage_kind value))) tail end.
Definition packet_write_cells order cells offset value :=
  storage_sequence_write_cells order cells offset (packet_storage value).
Theorem storage_sequence_write_expansion : forall values order cells offset address,
  storage_sequence_write_cells order cells offset values address=
    write_bytes cells offset (storage_sequence_encode order values) address.
Proof.
  induction values as [|value tail IH];intros order cells offset address.
  - cbn [storage_sequence_write_cells storage_sequence_encode map concat];symmetry.
    apply write_bytes_frame;cbn;lia.
  - cbn [storage_sequence_write_cells storage_sequence_encode map concat].
    rewrite IH;rewrite <-typed_storage_encode_length with (order:=order) (v:=value).
    apply write_bytes_consecutive_expansion.
Qed.
Theorem packet_store_byte_expansion : forall order cells offset value address,
  packet_write_cells order cells offset value address=write_bytes cells offset (packet_encode order value) address.
Proof. intros;apply storage_sequence_write_expansion. Qed.
Theorem packet_store_frame : forall order cells offset value address,
  address<offset \/ offset+Z.of_nat (length (packet_lane_bits value)*typed_storage_bytes (packet_kind value))<=address ->
  packet_write_cells order cells offset value address=cells address.
Proof. intros;rewrite packet_store_byte_expansion;apply write_bytes_frame;rewrite packet_encode_length;exact H. Qed.

Fixpoint packet_scalar_load iw cfg ctx memory id offset kind count := match count with
  | O=>Returned []
  | S tail=>bind_execution (eval_typed_byte_load iw cfg ctx memory id offset kind) (fun first=>
      bind_execution (packet_scalar_load iw cfg ctx memory id
        (offset+Z.of_nat (typed_storage_bytes kind)) kind tail) (fun rest=>Returned (first::rest))) end.
Theorem packet_scalar_load_spec : forall count iw cfg ctx memory id offset kind values,
  packet_scalar_load iw cfg ctx memory id offset kind count=Returned values ->
  length values=count /\ Forall typed_storage_valid values /\
  Forall (fun value=>typed_storage_kind value=kind) values /\
  forall lane value,nth_error values lane=Some value ->
    eval_typed_byte_load iw cfg ctx memory id
      (offset+Z.of_nat lane*Z.of_nat (typed_storage_bytes kind)) kind=Returned value.
Proof.
  induction count as [|count IH];intros iw cfg ctx memory id offset kind values E.
  - cbn in E;inversion E;subst;repeat split;try constructor.
    intros lane value En;destruct lane;discriminate.
  - cbn [packet_scalar_load] in E.
    destruct (eval_typed_byte_load iw cfg ctx memory id offset kind) as [first|r| |r|r] eqn:Ef;
      cbn [bind_execution] in E;try discriminate.
    destruct (packet_scalar_load iw cfg ctx memory id (offset+Z.of_nat (typed_storage_bytes kind)) kind count)
      as [rest|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
    inversion E;subst values;clear E.
    destruct (IH _ _ _ _ _ _ _ _ Er) as [Hlen [Hvalid [Hkind Hlanes]]].
    split;[cbn;congruence|];split.
    + constructor;[eapply typed_byte_load_valid;exact Ef|exact Hvalid].
    + split;[constructor;[exact (proj1 (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ef))|exact Hkind]|].
      intros [|lane] value En;cbn in En.
      * inversion En;subst value;replace (offset+Z.of_nat 0*Z.of_nat (typed_storage_bytes kind)) with offset by ring;exact Ef.
      * specialize (Hlanes lane value En).
        replace (offset+Z.of_nat (S lane)*Z.of_nat (typed_storage_bytes kind)) with
          (offset+Z.of_nat (typed_storage_bytes kind)+Z.of_nat lane*Z.of_nat (typed_storage_bytes kind)) by (rewrite Nat2Z.inj_succ;ring).
        exact Hlanes.
Qed.

(** Adjacent half values occupy one 32-bit native carrier. The carrier is
    formed by bytes, so this operation does not perform floating arithmetic. *)
Definition fp16_storage bits := {|typed_storage_kind:=FloatingStorage Binary16;typed_storage_bits:=bits|}.
Definition fp16_pair_carrier order first second :=
  typed_storage_decode order (IntegerStorage Store32)
    (typed_storage_encode order (fp16_storage first)++typed_storage_encode order (fp16_storage second)).
Theorem fp16_pair_carrier_total : forall order first second,
  exists carrier,fp16_pair_carrier order first second=Some carrier /\
    typed_storage_kind carrier=IntegerStorage Store32 /\ typed_storage_valid carrier /\
    typed_storage_encode order carrier=
      typed_storage_encode order (fp16_storage first)++typed_storage_encode order (fp16_storage second).
Proof.
  intros order first second.
  set (bytes:=typed_storage_encode order (fp16_storage first)++typed_storage_encode order (fp16_storage second)).
  assert (Hlen:length bytes=typed_storage_bytes (IntegerStorage Store32)).
  { unfold bytes;rewrite length_app,!typed_storage_encode_length;reflexivity. }
  assert (Hbytes:Forall byte_valid bytes).
  { unfold bytes;apply Forall_app;split;apply typed_storage_encode_valid. }
  assert (E:typed_storage_decode order (IntegerStorage Store32) bytes=
    Some {|typed_storage_kind:=IntegerStorage Store32;typed_storage_bits:=decode_integer order bytes|}).
  { apply typed_storage_decode_spec;auto. }
  eexists;split;[exact E|];split;[reflexivity|];split.
  - eapply typed_storage_decode_valid;exact E.
  - eapply typed_storage_encode_decode;exact E.
Qed.
Fixpoint fp16_packet_carriers order bits := match bits with
  | []=>Some []
  | first::second::tail=>match fp16_pair_carrier order first second,fp16_packet_carriers order tail with
      | Some carrier,Some rest=>Some (carrier::rest) | _,_=>None end
  | _=>None end.
Theorem fp16_packet_carriers_total : forall count bits order,
  length bits=(2*count)%nat -> exists carriers,fp16_packet_carriers order bits=Some carriers.
Proof.
  induction count as [|count IH];intros bits order Hlen.
  - destruct bits;[exists [];reflexivity|cbn in Hlen;lia].
  - destruct bits as [|first [|second tail]];cbn in Hlen;try lia.
    destruct (IH tail order ltac:(lia)) as [rest Er].
    destruct (fp16_pair_carrier_total order first second) as [carrier [Ec Hcarrier]].
    exists (carrier::rest);cbn [fp16_packet_carriers];rewrite Ec,Er;reflexivity.
Qed.
Theorem fp16_packet_carriers_exact : forall bits order carriers,
  fp16_packet_carriers order bits=Some carriers ->
  length bits=(2*length carriers)%nat /\
  Forall (fun value=>typed_storage_kind value=IntegerStorage Store32 /\ typed_storage_valid value) carriers /\
  storage_sequence_encode order carriers=packet_encode order {|packet_kind:=FloatingStorage Binary16;packet_lane_bits:=bits|}.
Proof.
  fix IH 1;intros [|first [|second tail]] order carriers E.
  - cbn in E;inversion E;subst;repeat split;try constructor;reflexivity.
  - discriminate.
  - cbn [fp16_packet_carriers] in E.
    destruct (fp16_pair_carrier order first second) as [carrier|] eqn:Ec;[|discriminate].
    destruct (fp16_packet_carriers order tail) as [rest|] eqn:Er;[|discriminate].
    inversion E;subst carriers.
    destruct (IH tail order rest Er) as [Hlen [Hvalid Hbytes]].
    pose proof (typed_storage_decode_type _ _ _ _ Ec) as Hkind.
    pose proof (typed_storage_decode_valid _ _ _ _ Ec) as Hcarrier.
    pose proof (typed_storage_encode_decode _ _ _ _ Ec) as Ebytes.
    split;[cbn;lia|];split;[constructor;[auto|exact Hvalid]|].
    change (typed_storage_encode order carrier++storage_sequence_encode order rest=
      packet_encode order {|packet_kind:=FloatingStorage Binary16;packet_lane_bits:=first::second::tail|}).
    rewrite Ebytes,Hbytes.
    unfold packet_encode,packet_storage;cbn [packet_kind packet_lane_bits map concat].
    rewrite app_assoc;reflexivity.
Qed.

Theorem fp16_packet_carrier_store_exact : forall bits order carriers cells offset address,
  fp16_packet_carriers order bits=Some carriers ->
  storage_sequence_write_cells order cells offset carriers address=
    packet_write_cells order cells offset {|packet_kind:=FloatingStorage Binary16;packet_lane_bits:=bits|} address.
Proof.
  intros bits order carriers cells offset address E.
  rewrite storage_sequence_write_expansion,packet_store_byte_expansion.
  destruct (fp16_packet_carriers_exact _ _ _ E) as [_ [_ Hbytes]];rewrite Hbytes;reflexivity.
Qed.
Definition packet_element_indices width := map Z.of_nat (seq 0 width).
Definition packet_permitted_order width order := Permutation (packet_element_indices width) order.
Definition packet_independent_elements width (element:Z->lane_access) :=
  forall first second,In first (packet_element_indices width) -> In second (packet_element_indices width) -> first<>second ->
    access_lane (element first)<>access_lane (element second) /\
    ~byte_conflict (lane_event (element first)) (lane_event (element second)).
Theorem packet_element_order_correspondence : forall width element order,
  packet_independent_elements width element -> packet_permitted_order width order ->
  lane_reordering (map element (packet_element_indices width)) (map element order).
Proof. intros;eapply indexed_lane_permutation;[exact H0|exact H]. Qed.
Theorem packet_element_order_reference : forall iw cfg width element order memory next,
  packet_independent_elements width element -> packet_permitted_order width order ->
  reference_trace iw cfg memory (erase_lane_events (map element (packet_element_indices width))) next ->
  exists final,reference_trace iw cfg memory (erase_lane_events (map element order)) final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg width element order memory next Hind Horder Htrace.
  exact (lane_reordering_reference iw cfg (map element (packet_element_indices width))
    (map element order) memory next (packet_element_order_correspondence width element order Hind Horder) Htrace).
Qed.

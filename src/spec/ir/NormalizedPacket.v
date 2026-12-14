(** * Typed eight-lane FP16 packet expansion.
    Source passes must prove grouping and source refinement separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR StaticTypes
  NormalizedTypes NormalizedPrimitive NormalizedVector Structured PacketGuard.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage PacketTransport.
From Kcert.Spec.target Require Import Vector.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Record normalized_fp16_packet := {
  fp16_packet_mode:normalized_vector_memory_mode;
  fp16_packet_view:nat;
  fp16_packet_view_type:normalized_type;
  fp16_packet_index:nat;
  fp16_packet_lanes:list nat;
  fp16_packet_fresh_base:nat
}.
Definition fp16_packet_viewb ty := match ty with
  | NormalizedFloatingMemref (Binary16 | BFloat16) GlobalSpace [Some _] NormalizedIdentity=>true
  | _=>false end.
Definition fp16_packet_shapeb packet :=
  Nat.eqb (List.length (fp16_packet_lanes packet)) 8 && fp16_packet_viewb (fp16_packet_view_type packet).
Definition fp16_packet_format ty := match ty with
  | NormalizedFloatingMemref format _ _ _=>format | _=>Binary16 end.
Definition fp16_packet_shape_for format : vector_transport_shape :=
  {|transport_width:=8;transport_kind:=FloatingStorage format;transport_space:=GlobalSpace|}.
Definition fp16_packet_shape := fp16_packet_shape_for Binary16.
Theorem fp16_packet_shape_supported_fragment : vector_fp16_eight_shapeb fp16_packet_shape=true.
Proof. reflexivity. Qed.
(** The MLIR parser makes the default overflow flags explicit. Keep that
    canonical form so scalar packing retains the decoded operation metadata. *)
Definition fp16_packet_index_add id first second : normalized_primitive :=
  {|primitive_name:="arith.addi";primitive_operands:=[(first,NormalizedIndex);(second,NormalizedIndex)];
    primitive_results:=[(id,NormalizedIndex)];
    primitive_attributes:=[("overflowFlags",IntegerOverflowFlags false false)];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition fp16_packet_index_prefix packet :=
  let base:=fp16_packet_fresh_base packet in
  let index:=fp16_packet_index packet in
  map (fun lane=>normalized_vector_constant (base+lane)%nat (Z.of_nat (S lane))) (seq 0 7) ++
  map (fun lane=>fp16_packet_index_add (base+7+lane)%nat index (base+lane)%nat) (seq 0 7).
Definition fp16_packet_indices packet := fp16_packet_index packet::seq (fp16_packet_fresh_base packet+7)%nat 7.
Definition fp16_packet_lane_operation packet index lane : normalized_primitive :=
  let scalar:=NormalizedFloating (fp16_packet_format (fp16_packet_view_type packet)) in
  let view:=(fp16_packet_view packet,fp16_packet_view_type packet) in
  match fp16_packet_mode packet with
  | NormalizedVectorLoad=>
      {|primitive_name:="memref.load";primitive_operands:=[view;(index,NormalizedIndex)];
        primitive_results:=[(lane,scalar)];primitive_attributes:=[];
        primitive_region_count:=0;primitive_static_site:=N.of_nat lane|}
  | NormalizedVectorStore=>
      {|primitive_name:="memref.store";primitive_operands:=[(lane,scalar);view;(index,NormalizedIndex)];
        primitive_results:=[];primitive_attributes:=[];
        primitive_region_count:=0;primitive_static_site:=N.of_nat index|}
  end.
Definition fp16_packet_memory_expansion packet :=
  map (fun pair=>fp16_packet_lane_operation packet (fst pair) (snd pair))
    (combine (fp16_packet_indices packet) (fp16_packet_lanes packet)).
Definition fp16_packet_expansion packet := fp16_packet_index_prefix packet++fp16_packet_memory_expansion packet.
Definition fp16_packet_arithmetic_ids packet := seq (fp16_packet_fresh_base packet) 14.
Theorem fp16_packet_index_prefix_length : forall packet,List.length (fp16_packet_index_prefix packet)=14%nat.
Proof. intros;unfold fp16_packet_index_prefix;rewrite length_app,!length_map,!length_seq;reflexivity. Qed.
Theorem fp16_packet_indices_length : forall packet,List.length (fp16_packet_indices packet)=8%nat.
Proof. intros;unfold fp16_packet_indices;cbn [List.length];rewrite length_seq;reflexivity. Qed.
Theorem fp16_packet_memory_expansion_length : forall packet,
  fp16_packet_shapeb packet=true -> List.length (fp16_packet_memory_expansion packet)=8%nat.
Proof.
  intros packet H;unfold fp16_packet_shapeb in H;apply Bool.andb_true_iff in H as [Hlen Hview];apply Nat.eqb_eq in Hlen.
  unfold fp16_packet_memory_expansion;rewrite length_map,length_combine,fp16_packet_indices_length,Hlen;reflexivity.
Qed.
Theorem fp16_packet_expansion_length : forall packet,
  fp16_packet_shapeb packet=true -> List.length (fp16_packet_expansion packet)=22%nat.
Proof. intros;unfold fp16_packet_expansion;rewrite length_app,fp16_packet_index_prefix_length,fp16_packet_memory_expansion_length by assumption;reflexivity. Qed.
Theorem fp16_packet_arithmetic_ids_unique : forall packet,NoDup (fp16_packet_arithmetic_ids packet).
Proof. intros;apply seq_NoDup. Qed.
Definition decode_normalized_fp16_packet iw env packet :=
  if fp16_packet_shapeb packet then decode_normalized_primitive_sequence iw env (fp16_packet_expansion packet) else None.
Theorem decode_normalized_fp16_packet_sound : forall iw env packet instructions final,
  decode_normalized_fp16_packet iw env packet=Some (instructions,final) ->
  fp16_packet_shapeb packet=true /\
  normalized_primitive_sequence_corresponds iw env (fp16_packet_expansion packet) instructions final.
Proof.
  intros iw env packet instructions final E;unfold decode_normalized_fp16_packet in E.
  destruct (fp16_packet_shapeb packet) eqn:Eshape;[|discriminate].
  split;[reflexivity|apply decode_normalized_primitive_sequence_sound;exact E].
Qed.

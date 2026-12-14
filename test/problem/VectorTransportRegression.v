(** Four-lane storage and target capability cases. No pass is registered here. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage VectorTransport.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.profiles.a100_v0 Require Import Vector.
Import ListNotations.
Open Scope Z_scope.

Definition special_fp32_transport : vector_four_value :=
  {|vector_four_kind:=FloatingStorage Binary32;
    vector_four_bits:={|lane_zero:=2139095041;lane_one:=4286578689;
      lane_two:=2147483648;lane_three:=0|}|}.

Example signaling_nan_and_zero_bytes :
  vector_four_encode LittleEndian special_fp32_transport=
    [1;0;128;127;1;0;128;255;0;0;0;128;0;0;0;0].
Proof. vm_compute;reflexivity. Qed.
Example big_endian_lane_order :
  vector_four_encode BigEndian special_fp32_transport=
    [127;128;0;1;255;128;0;1;128;0;0;0;0;0;0;0].
Proof. vm_compute;reflexivity. Qed.
Example special_fp32_valid : vector_four_valid special_fp32_transport.
Proof.
  split;[reflexivity|];apply Forall_forall;intros lane Hin.
  cbn [four_lanes vector_four_storage map_four special_fp32_transport
    vector_four_kind vector_four_bits lane_zero lane_one lane_two lane_three] in Hin.
  destruct Hin as [Hin|[Hin|[Hin|[Hin|Hin]]]];try contradiction;subst lane;
    apply typed_storage_validb_spec;vm_compute;reflexivity.
Qed.
Example special_transport_length : List.length (vector_four_encode LittleEndian special_fp32_transport)=16%nat.
Proof. apply vector_four_encode_length;exact special_fp32_valid. Qed.
Example special_store_byte_effect : forall cells offset address,
  vector_four_write_cells LittleEndian cells offset special_fp32_transport address=
    write_bytes cells offset [1;0;128;127;1;0;128;255;0;0;0;128;0;0;0;0] address.
Proof. intros;rewrite <- signaling_nan_and_zero_bytes;apply vector_four_store_byte_expansion;exact special_fp32_valid. Qed.
Example reversed_hardware_element_order : vector_four_permitted_element_order [3;2;1;0].
Proof. apply Permutation_rev. Qed.
Example actual_aligned_view_address :
  vector_native_alignment_guard a100_vector_transport_capabilities 4096=true.
Proof. reflexivity. Qed.
Example actual_four_byte_view_addresses :
  map (vector_native_alignment_guard a100_vector_transport_capabilities) [4100;4104;4108]=[false;false;false].
Proof. reflexivity. Qed.
Example a100_positive_power_alignment :
  vector_required_alignment a100_vector_transport_capabilities=16 /\
  vector_transport_capabilitiesb a100_vector_transport_capabilities=true.
Proof. split;reflexivity. Qed.
Example wrong_width_rejected :
  vector_transport_supportedb a100_vector_transport_capabilities
    {|transport_width:=2;transport_kind:=IntegerStorage Store32;transport_space:=GlobalSpace|}=false.
Proof. reflexivity. Qed.
Example narrow_kind_rejected :
  vector_transport_supportedb a100_vector_transport_capabilities
    {|transport_width:=4;transport_kind:=IntegerStorage Store16;transport_space:=GlobalSpace|}=false.
Proof. reflexivity. Qed.
Example scalar_atomicity_retained :
  vector_atomicity_guarantee a100_vector_transport_capabilities=ScalarElementGuarantees.
Proof. reflexivity. Qed.

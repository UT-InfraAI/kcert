(** * H100 sixteen-byte global memory transport specification (#577), as on A100.
    ld.v4.b32 and st.v4.b32 require sixteen-byte natural alignment (PTX ISA 8.0).
    Their elements are scalar accesses in unspecified order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport.
From Kcert.Spec.target Require Import Vector.
Import ListNotations.

Definition h100_vector_four_integer_shape : vector_transport_shape :=
  {|transport_width:=4;transport_kind:=IntegerStorage Store32;transport_space:=GlobalSpace|}.
Definition h100_vector_four_floating_shape : vector_transport_shape :=
  {|transport_width:=4;transport_kind:=FloatingStorage Binary32;transport_space:=GlobalSpace|}.
Definition h100_vector_eight_fp16_shape : vector_transport_shape :=
  {|transport_width:=8;transport_kind:=FloatingStorage Binary16;transport_space:=GlobalSpace|}.
Definition h100_vector_eight_bf16_shape : vector_transport_shape :=
  {|transport_width:=8;transport_kind:=FloatingStorage BFloat16;transport_space:=GlobalSpace|}.
Definition h100_vector_transport_capabilities : vector_transport_capabilities :=
  {|vector_supported_shapes:=[h100_vector_four_integer_shape;h100_vector_four_floating_shape;h100_vector_eight_fp16_shape;h100_vector_eight_bf16_shape];
    vector_required_alignment:=16;
    vector_storage_layout:=ContiguousLaneStorage;
    vector_element_order:=UnspecifiedElementOrder;
    vector_atomicity_guarantee:=ScalarElementGuarantees|}.
Theorem h100_vector_transport_capabilities_valid :
  vector_transport_capabilities_valid h100_vector_transport_capabilities.
Proof. apply vector_transport_capabilitiesb_spec;reflexivity. Qed.
Definition h100_checked_vector_transport_capabilities : checked_vector_transport_capabilities :=
  {|checked_vector_capabilities:=h100_vector_transport_capabilities;
    checked_vector_capabilities_valid:=h100_vector_transport_capabilities_valid|}.
Theorem h100_vector_four_integer_supported :
  vector_transport_supportedb h100_vector_transport_capabilities h100_vector_four_integer_shape=true.
Proof. reflexivity. Qed.

Theorem h100_vector_alignment_guard_sound : forall canonical_address,
  vector_native_alignment_guard h100_vector_transport_capabilities canonical_address=true ->
  (canonical_address mod 16=0)%Z.
Proof.
  intros canonical_address H.
  exact (vector_native_alignment_guard_sound h100_vector_transport_capabilities canonical_address
    h100_vector_transport_capabilities_valid H).
Qed.
Theorem h100_vector_four_floating_supported :
  vector_transport_supportedb h100_vector_transport_capabilities h100_vector_four_floating_shape=true.
Proof. reflexivity. Qed.

Theorem h100_vector_eight_fp16_supported :
  vector_transport_supportedb h100_vector_transport_capabilities h100_vector_eight_fp16_shape=true.
Proof. reflexivity. Qed.

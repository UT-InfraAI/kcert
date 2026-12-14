(** * Portable selected index and byte-memory representation
    Pointer widths belong to the backend ABI configuration. They need not be
    equal to the scalar index width or the native instruction register width. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.target Require Import HardwareArithmetic.
Import ListNotations.
Open Scope Z_scope.
Record memory_layout := {
  layout_index_width : index_width;
  layout_byte_order : byte_order;
  layout_global_pointer_width : index_width;
  layout_workgroup_pointer_width : index_width;
  layout_private_pointer_width : index_width;
  layout_alignment : storage_width -> Z;
}.
Definition layout_address_width layout domain := match domain with
  | GlobalDomain => layout_global_pointer_width layout
  | WorkgroupDomain _ => layout_workgroup_pointer_width layout
  | PrivateDomain _ _ => layout_private_pointer_width layout end.
(** The target library computes the declared hardware arithmetic with the
    witness model of spec/target/HardwareArithmetic.v, the model the extracted
    CPU model realizes. Results about the device take their model as a
    parameter ([config_with_hardware]). *)
Definition layout_memory_config layout : byte_memory_config :=
  {|config_byte_order:=layout_byte_order layout;config_address_width:=layout_address_width layout;
    config_alignment:=layout_alignment layout;config_hardware:=fp32_witness_hardware|}.
Definition layout_valid layout : Prop := forall width, 0 < layout_alignment layout width.
Definition check_memory_layout layout := forallb (fun width => 0 <? layout_alignment layout width) [Store8;Store16;Store32;Store64].
Theorem check_memory_layout_spec : forall layout, check_memory_layout layout=true <-> layout_valid layout.
Proof.
  intros. unfold check_memory_layout,layout_valid. rewrite forallb_forall. split.
  - intros H width. apply Z.ltb_lt. apply H. destruct width; cbn; auto.
  - intros H width Hin. apply Z.ltb_lt. apply H.
Qed.
Record memory_layout_contract := { contract_layout : memory_layout; contract_layout_valid : layout_valid contract_layout }.
Theorem layout_pointer_capacity_positive : forall layout domain,
  0 < address_capacity (layout_memory_config layout) domain.
Proof. intros. apply scalar_modulus_positive. Qed.
Theorem layout_workgroup_width_uniform : forall layout a b,
  config_address_width (layout_memory_config layout) (WorkgroupDomain a)=
  config_address_width (layout_memory_config layout) (WorkgroupDomain b).
Proof. reflexivity. Qed.
Theorem layout_private_width_uniform : forall layout a b c d,
  config_address_width (layout_memory_config layout) (PrivateDomain a b)=
  config_address_width (layout_memory_config layout) (PrivateDomain c d).
Proof. reflexivity. Qed.
Theorem layout_integer_roundtrip : forall layout width value,
  value_well_formed (layout_index_width layout) (Bits (storage_type width) value) ->
  decode_integer (config_byte_order (layout_memory_config layout))
    (encode_integer (config_byte_order (layout_memory_config layout)) width value)=value.
Proof. intros. eapply decode_encode_integer; eauto. Qed.
Theorem contract_alignment_positive : forall contract width,
  0 < config_alignment (layout_memory_config (contract_layout contract)) width.
Proof. intros. apply contract_layout_valid. Qed.

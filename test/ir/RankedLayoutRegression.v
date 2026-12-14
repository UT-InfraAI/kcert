From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes MixedOperands StructuredIR StaticTypes StaticOperations StaticStructured NormalizedTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition identity2 : memref_constraints :=
  {| constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
     constraint_extents:=[None;None];constraint_strides:=[None;Some 1];constraint_identity:=true |}.
Definition explicit2 : memref_constraints :=
  {| constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=None;
     constraint_extents:=[None;None];constraint_strides:=[None;None];constraint_identity:=false |}.
Definition descriptor strides : memref_descriptor :=
  {|view_allocation:=0;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[2;3];view_strides:=strides|}.
Definition dense:=descriptor [3;1].
Definition padded:=descriptor [4;1].
Definition overlap:=descriptor [1;1].
Example rank0_layout : row_major_strides []=[] /\ row_major_offset [] []=0.
Proof. vm_compute;split;reflexivity. Qed.
Example rank3_layout : row_major_strides [2;3;4]=[12;4;1].
Proof. vm_compute;reflexivity. Qed.
Example dynamic_static_inference : partial_row_major_strides [None;Some 3;Some 4]=[Some 12;Some 4;Some 1].
Proof. vm_compute;reflexivity. Qed.
Example inner_dynamic_inference : partial_row_major_strides [Some 2;None;Some 4]=[None;Some 4;Some 1].
Proof. vm_compute;reflexivity. Qed.
Example identity_type_valid : memref_type_validb Index64 identity2=true.
Proof. vm_compute;reflexivity. Qed.
Example dense_cast : eval_memref_cast Index64 dense identity2=Returned dense.
Proof. vm_compute;reflexivity. Qed.
Example padded_identity_rejected : eval_memref_cast Index64 padded identity2=Undefined "memref.cast static assertion".
Proof. vm_compute;reflexivity. Qed.
Example overlapping_identity_rejected : eval_memref_cast Index64 overlap identity2=Undefined "memref.cast static assertion".
Proof. vm_compute;reflexivity. Qed.
Example explicit_padded_type_keeps_layout : eval_memref_cast Index64 padded explicit2=Returned padded.
Proof. vm_compute;reflexivity. Qed.
Example identity_runtime_binding : runtime_binding_check Index64 (MemrefType identity2) (MemrefBinding dense)=true.
Proof. vm_compute;reflexivity. Qed.
Example bad_identity_runtime_binding : runtime_binding_check Index64 (MemrefType identity2) (MemrefBinding padded)=false.
Proof. vm_compute;reflexivity. Qed.
Example identity_and_strided_types_differ : memref_type_eqb identity2
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[None;None];constraint_strides:=[None;Some 1];constraint_identity:=false|}=false.
Proof. vm_compute;reflexivity. Qed.
Example malformed_identity_declaration : memref_type_validb Index64
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=None;
    constraint_extents:=[None;None];constraint_strides:=[None;Some 1];constraint_identity:=true|}=false.
Proof. vm_compute;reflexivity. Qed.
Example incorrect_partial_identity_strides : memref_type_validb Index64
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[None;Some 3];constraint_strides:=[None;Some 1];constraint_identity:=true|}=false.
Proof. vm_compute;reflexivity. Qed.
Example row_major_projection : memref_byte_offset dense [1;2]=20.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_identity_has_injective_addresses : forall indices other,
  indices_check [2;3] indices=true -> indices_check [2;3] other=true ->
  memref_byte_offset dense indices=memref_byte_offset dense other -> indices=other.
Proof. intros;apply (identity_memref_indices_injective dense indices other);[split;reflexivity|exact H|exact H0|exact H1]. Qed.
Example cropped_subview_is_strided : eval_memref_subview Index64 dense [0;0] [2;2] [1;1]=Returned
  {|view_allocation:=0;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[2;2];view_strides:=[3;1]|}.
Proof. vm_compute;reflexivity. Qed.
Example cropped_subview_cannot_assert_identity : eval_view_subview Index64
  (fun id=>if Nat.eqb id 0 then Some (MemrefBinding dense) else None) 0
  [StaticIndex 0;StaticIndex 0] [StaticIndex 2;StaticIndex 2] [StaticIndex 1;StaticIndex 1] identity2=
  Undefined "memref.cast static assertion".
Proof. vm_compute;reflexivity. Qed.
Example normalized_signless_scalars : forallb (fun width=>match decode_normalized_type Index64 (NormalizedInteger width Signless) with Some _=>true | None=>false end)
  [1;8;16;32;64]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example signed_mlir_types_rejected : decode_normalized_type Index64 (NormalizedInteger 32 Signed)=None.
Proof. vm_compute;reflexivity. Qed.
Example unsigned_mlir_types_rejected : decode_normalized_type Index64 (NormalizedInteger 32 Unsigned)=None.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_integer_width : decode_normalized_type Index64 (NormalizedInteger 24 Signless)=None.
Proof. vm_compute;reflexivity. Qed.
Example normalized_index : decode_normalized_type Index32 NormalizedIndex=Some (ScalarType Index).
Proof. vm_compute;reflexivity. Qed.
Example normalized_dynamic_identity : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [None;None] NormalizedIdentity)=Some (MemrefType identity2).
Proof. vm_compute;reflexivity. Qed.
Example normalized_static_identity : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [Some 2;Some 3] NormalizedIdentity)=Some
  (MemrefType {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[Some 2;Some 3];constraint_strides:=[Some 3;Some 1];constraint_identity:=true|}).
Proof. vm_compute;reflexivity. Qed.
Example normalized_explicit_stride : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [None;None] (NormalizedStrided None [None;None]))=Some (MemrefType explicit2).
Proof. vm_compute;reflexivity. Qed.
Example predicate_memref_rejected : decode_normalized_type Index64 (NormalizedMemref 1 GlobalSpace [None] NormalizedIdentity)=None.
Proof. vm_compute;reflexivity. Qed.
Example layout_rank_mismatch : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [None;None] (NormalizedStrided None [Some 1]))=None.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_affine_layout : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [None;None] (UnsupportedLayout "affine tiled"))=None.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_vector_type : decode_normalized_type Index64 (UnsupportedType "vector<4xi32>")=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_static_extent : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [Some (-1)] NormalizedIdentity)=None.
Proof. vm_compute;reflexivity. Qed.
Example zero_static_stride : decode_normalized_type Index64 (NormalizedMemref 32 GlobalSpace [Some 8] (NormalizedStrided (Some 0) [Some 0]))=None.
Proof. vm_compute;reflexivity. Qed.
Example portable_type_range : decode_normalized_type Index32 (NormalizedMemref 32 GlobalSpace [Some (2^31)] NormalizedIdentity)=None.
Proof. vm_compute;reflexivity. Qed.
Example type_correspondence_evidence : normalized_type_corresponds Index64
  (NormalizedMemref 32 GlobalSpace [None;None] NormalizedIdentity) (MemrefType identity2).
Proof. apply decode_normalized_type_sound;exact normalized_dynamic_identity. Qed.

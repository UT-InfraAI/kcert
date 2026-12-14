(** Shared output storage for owned one-output blocks. The default preserves
    existing FP16 clients; FP32 clients select an explicit checked profile. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Export Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Export ByteEncoding TypedStorage Memref.
From Kcert.Spec.problem Require Export FloatingObservation.
Class owned_output_profile := { owned_output_format : floating_format }.
#[global] Instance half_output_profile : owned_output_profile :=
 {|owned_output_format:=Binary16|}.
Definition single_output_profile : owned_output_profile :=
 {|owned_output_format:=Binary32|}.
Definition owned_output_storage {profile:owned_output_profile} :=
 storage_representation(FloatingStorage owned_output_format).
Definition owned_output_integer_width {profile:owned_output_profile} :=
 storage_integer owned_output_storage.
Definition owned_output_bytes {profile:owned_output_profile} :=
 Z.of_nat(floating_bytes owned_output_format).
Lemma owned_output_bytes_positive {profile:owned_output_profile} :
 (0<owned_output_bytes)%Z.
Proof. unfold owned_output_bytes;destruct owned_output_format;cbn[floating_bytes];lia. Qed.
Lemma owned_output_storage_bytes {profile:owned_output_profile} :
 Z.of_nat(storage_bytes owned_output_storage)=owned_output_bytes.
Proof. unfold owned_output_storage,owned_output_bytes;destruct owned_output_format;reflexivity. Qed.

Import ListNotations.
Theorem resolved_owned_output_slot {profile:owned_output_profile}:forall iw view index offset,
 view_element view=owned_output_storage->view_offset view=0%Z->view_strides view=[1%Z]->
 resolve_memref_access iw view[Bits Index index]=Returned offset->offset=(owned_output_bytes*index)%Z.
Proof.
 intros iw view index offset Element Origin Stride Resolved.
 unfold resolve_memref_access in Resolved;cbn[decode_indices]in Resolved.
 destruct(value_wfb iw(Bits Index index));[|discriminate].
 destruct(indices_check(view_extents view)[index]);[|discriminate].
 destruct(nonnegative_indexb iw(view_offset view+dot_indices[index](view_strides view)));[|discriminate].
 inversion Resolved;subst offset;unfold memref_byte_offset;rewrite Element,Origin,Stride.
 cbn[dot_indices];rewrite owned_output_storage_bytes;ring.
Qed.

Lemma owned_output_storage_length {profile:owned_output_profile}:
 storage_bytes owned_output_storage=floating_bytes owned_output_format.
Proof. unfold owned_output_storage;destruct owned_output_format;reflexivity. Qed.

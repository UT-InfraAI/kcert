(** Partial pair coverage must never become a stronger pointer promise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Definition metadata_constraints : memref_constraints :=
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[Some 4];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition metadata_pointer := MemrefType metadata_constraints.
Definition metadata_signature := [metadata_pointer;metadata_pointer;metadata_pointer;ScalarType Index].
Definition metadata_schema pairs : input_contract_schema :=
  {|contract_scalars:=[];contract_buffers:=[];contract_separations:=pairs|}.
Example native_partial_pairs_only_separate_output :
  native_noalias_mask metadata_signature (metadata_schema [(0,2);(1,2)]%nat)=[false;false;true;false].
Proof. vm_compute;reflexivity. Qed.
Example native_missing_pair_never_marks_an_input :
  native_noalias_mask metadata_signature (metadata_schema [(0,1);(2,0)]%nat)=[true;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example native_alias_permitted_has_no_annotations :
  native_noalias_mask metadata_signature (metadata_schema [])=[false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example native_scalar_mask_rejected :
  normalized_native_argument_mask_valid [true] [(0%nat,NormalizedIndex)]=false.
Proof. vm_compute;reflexivity. Qed.
Example native_wrong_mask_arity_rejected :
  normalized_native_argument_mask_valid [false;false] [(0%nat,NormalizedIndex)]=false.
Proof. vm_compute;reflexivity. Qed.
Example native_outside_signature_never_marked :
  native_argument_noaliasb metadata_signature (metadata_schema [(0,4);(1,4);(2,4)]%nat) 4=false.
Proof. vm_compute;reflexivity. Qed.

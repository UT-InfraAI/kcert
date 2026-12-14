(** * Shared scalar and ranked memref runtime types and bindings
    Parameter contracts and structured execution use this representation.
    StaticTypes checks internal declarations; external MLIR correspondence is separate. *)
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.ir Require Export FloatingValue.
From Kcert.Spec.machine Require Import Memref.
Inductive runtime_type := ScalarType (ty : scalar_type) | MemrefType (ty : memref_constraints)
  | FloatingType (format : floating_format)
  | FloatingMemrefType (format : floating_format) (ty : memref_constraints).
Inductive runtime_binding := ScalarBinding (value : scalar_value) | MemrefBinding (view : memref_descriptor)
  | FloatingBinding (value : floating_value)
  | FloatingMemrefBinding (format : floating_format) (view : memref_descriptor).
Definition runtime_environment := nat -> option runtime_binding.

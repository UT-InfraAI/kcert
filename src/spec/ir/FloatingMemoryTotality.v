(** * Exact floating-point transport over admitted integer byte containers. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref.
Import ListNotations.

Lemma storage_width_eqb_spec : forall first second,storage_eqb first second=true <-> first=second.
Proof. intros [] [];cbn;split;intros;congruence. Qed.

Lemma floating_container_valid : forall iw format raw,
  value_well_formed iw (Bits (storage_type (storage_representation (FloatingStorage format))) raw) <->
  floating_raw_valid format raw.
Proof. intros;destruct format;reflexivity. Qed.
Theorem floating_runtime_load_total : forall iw cfg ctx memory format view args bits,
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} ->
  eval_memref_load iw cfg ctx memory view args=
    Returned (make_bits iw (storage_type (storage_representation (FloatingStorage format))) bits) ->
  eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding format view) args=
    Returned (FloatingBinding (FloatBits format
      (normalize_bits iw (storage_type (storage_representation (FloatingStorage format))) bits))).
Proof.
  intros iw cfg ctx memory format view args bits Hview Hload.
  apply typed_view_check_spec in Hview.
  rewrite runtime_load_erasure_equation;cbn [runtime_view_check runtime_view_layout];rewrite Hview,Hload;reflexivity.
Qed.
Theorem floating_runtime_store_equation : forall iw cfg ctx memory format view args raw,
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} ->
  floating_raw_valid format raw ->
  eval_runtime_memref_store iw cfg ctx memory (FloatingMemrefBinding format view) args
    (FloatingBinding (FloatBits format raw))=
  eval_memref_store iw cfg ctx memory view args
    (Bits (storage_type (storage_representation (FloatingStorage format))) raw).
Proof.
  intros iw cfg ctx memory format view args raw Hview Hraw.
  apply typed_view_check_spec in Hview;apply floating_raw_validb_spec in Hraw.
  rewrite runtime_store_erasure_equation;cbn [runtime_view_check runtime_view_layout];rewrite Hview.
  cbn [runtime_store_value];rewrite (proj2 (floating_format_eqb_spec _ _) eq_refl),Hraw;reflexivity.
Qed.

(** Actual successful floating stores supply their encoded write, metadata
    frame and all disjoint output value frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingResult RuntimeBinding RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import memory.NumericalOutputStore.
Import ListNotations.
Theorem actual_floating_store_has_checked_view:forall iw cfg owner memory format view args raw final,
 eval_runtime_memref_store iw cfg owner memory(FloatingMemrefBinding format view)args(FloatingBinding(FloatBits format raw))=Returned final->
 typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|}.
Proof.
 intros iw cfg owner memory format view args raw final Store.
 unfold eval_runtime_memref_store,traced_runtime_memref_store,runtime_view_check in Store.
 destruct(typed_view_check {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|})eqn:Checked;[apply typed_view_check_spec;exact Checked|discriminate].
Qed.
Theorem actual_floating_store_headers_frame:forall iw cfg owner memory format view args raw final offset,
 floating_raw_valid format raw->resolve_memref_access iw view args=Returned offset->
 eval_runtime_memref_store iw cfg owner memory(FloatingMemrefBinding format view)args(FloatingBinding(FloatBits format raw))=Returned final->
 memory_headers_equiv memory final/\memory_framing [{|output_format:=format;output_allocation:=view_allocation view;output_offset:=offset|}]memory final.
Proof.
 intros iw cfg owner memory format view args raw final offset Valid Resolve Store.
 destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _
   (actual_floating_store_has_checked_view _ _ _ _ _ _ _ _ _ Store)Valid Resolve Store)as[allocation[Present Final]].
 rewrite Final;split;[eapply floating_write_headers|eapply floating_write_single_frame];exact Present.
Qed.
Theorem actual_floating_store_preserves_other_slot:forall iw cfg owner memory format view args raw final offset slot,
 floating_raw_valid format raw->resolve_memref_access iw view args=Returned offset->
 eval_runtime_memref_store iw cfg owner memory(FloatingMemrefBinding format view)args(FloatingBinding(FloatBits format raw))=Returned final->
 floating_slot_disjoint {|output_format:=format;output_allocation:=view_allocation view;output_offset:=offset|}slot->
 floating_slot_value(config_byte_order cfg)final slot=floating_slot_value(config_byte_order cfg)memory slot.
Proof.
 intros iw cfg owner memory format view args raw final offset slot Valid Resolve Store Disjoint.
 destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _
   (actual_floating_store_has_checked_view _ _ _ _ _ _ _ _ _ Store)Valid Resolve Store)as[allocation[Present Final]].
 rewrite Final;eapply floating_written_slot_preserves_disjoint;eassumption.
Qed.
Theorem actual_floating_store_defines_slot:forall iw cfg owner memory format view args raw final offset,
 floating_raw_valid format raw->resolve_memref_access iw view args=Returned offset->
 eval_runtime_memref_store iw cfg owner memory(FloatingMemrefBinding format view)args(FloatingBinding(FloatBits format raw))=Returned final->
 floating_slot_value(config_byte_order cfg)final {|output_format:=format;output_allocation:=view_allocation view;output_offset:=offset|}=Some raw.
Proof.
 intros iw cfg owner memory format view args raw final offset Valid Resolve Store.
 destruct(actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _
   (actual_floating_store_has_checked_view _ _ _ _ _ _ _ _ _ Store)Valid Resolve Store)as[allocation[Present Final]].
 rewrite Final;apply floating_written_slot_value;exact Valid.
Qed.

(** Defined source accesses and prepared descriptors supply address-macro bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Theorem coalesced_resolved_rank_one_bounds:forall iw view extent index offset,
 view_extents view=[extent]->resolve_memref_access iw view[Bits Index index]=Returned offset->
 value_well_formed iw(Bits Index index) /\0<=index<extent.
Proof.
 intros iw view extent index offset Extents Resolved;unfold resolve_memref_access in Resolved.
 cbn[decode_indices]in Resolved;destruct(value_wfb iw(Bits Index index))eqn:Valid;[|discriminate].
 cbn in Resolved;rewrite Extents in Resolved.
 destruct(indices_check[extent][index])eqn:Range;[|discriminate].
 split;[apply value_wfb_spec;exact Valid|].
 apply indices_check_sound in Range;inversion Range;subst;assumption.
Qed.
Theorem coalesced_dense_extent_headroom:forall iw cfg owner memory view extent,
 dense_owned_word_access iw cfg owner memory view extent->0<=extent<scalar_half iw Index.
Proof.
 intros iw cfg owner memory view extent Access.
 destruct(admit_descriptor_sound _ _ _ _(dense_word_descriptor _ _ _ _ _ _ Access))as[Shape Rest].
 destruct Shape as[Offset[Lengths[Extents Strides]]].
 rewrite(dense_word_extents _ _ _ _ _ _ Access)in Extents;inversion Extents;subst;assumption.
Qed.
Theorem coalesced_runtime_load_bounds:forall iw cfg owner memory binding view extent index value,
 runtime_view_layout binding=Some view->view_extents view=[extent]->
 eval_runtime_memref_load iw cfg owner memory binding[Bits Index index]=Returned value->0<=index<extent.
Proof.
 intros iw cfg owner memory binding view extent index value View Extents Load.
 rewrite runtime_load_erasure_equation in Load;destruct(runtime_view_check binding);[|discriminate];rewrite View in Load.
 destruct(eval_memref_load iw cfg owner memory view[Bits Index index])as[container|reason| |reason|reason]eqn:Raw;
 cbn[bind_execution]in Load;try discriminate.
 destruct(memref_load_success _ _ _ _ _ _ _ Raw)as[offset[Resolved Rest]].
 exact(proj2(coalesced_resolved_rank_one_bounds _ _ _ _ _ Extents Resolved)).
Qed.
Theorem coalesced_runtime_store_bounds:forall iw cfg owner memory binding view extent index value final,
 runtime_view_layout binding=Some view->view_extents view=[extent]->
 eval_runtime_memref_store iw cfg owner memory binding[Bits Index index]value=Returned final->0<=index<extent.
Proof.
 intros iw cfg owner memory binding view extent index value final View Extents Store.
 rewrite runtime_store_erasure_equation in Store;destruct(runtime_view_check binding);[|discriminate];rewrite View in Store.
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(memref_store_success _ _ _ _ _ _ _ _ Store)as[offset[Resolved Rest]].
 exact(proj2(coalesced_resolved_rank_one_bounds _ _ _ _ _ Extents Resolved)).
Qed.

(** Dense scratch views preserve raw words under interleaved output slices.
    The same law covers FP32 partials and integer validity words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
From Kcert.Analyses Require Import memory.RankOneAccess admission.OwnedAttributionAdmission coalesce.CoalescedBlockLayout coalesce.CoalescedWordMemory coalesce.CoalescedByteTransport.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Lemma dense_owned_word_access_checks:forall iw cfg owner memory view extent index,
 dense_owned_word_access iw cfg owner memory view extent->0<=index<extent->
 exists allocation,memory(view_allocation view)=Some allocation /\allocation_validb cfg allocation=true /\
 byte_access_check cfg owner ReadAccess allocation(4*index)Store32=true /\
 byte_access_check cfg owner WriteAccess allocation(4*index)Store32=true.
Proof.
 intros iw cfg owner memory view extent index
 [Descriptor Width Offset Extents Strides[allocation[Known[Live[Read[Write[Visible Base]]]]]]Alignment]Range.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[other[Other[Valid _]]]].
 rewrite Known in Other;inversion Other;subst other.
 assert(R:byte_access_check cfg owner ReadAccess allocation
 (Z.of_nat(storage_bytes(view_element view))*index)(view_element view)=true).
 { eapply rank_one_visible_byte_access;try eassumption;rewrite Width;exact Alignment || exact Base. }
 assert(W:byte_access_check cfg owner WriteAccess allocation
 (Z.of_nat(storage_bytes(view_element view))*index)(view_element view)=true).
 { eapply rank_one_visible_byte_access;try eassumption;rewrite Width;exact Alignment || exact Base. }
 rewrite Width in R,W;change(byte_access_check cfg owner ReadAccess allocation(4*index)Store32=true)in R;
 change(byte_access_check cfg owner WriteAccess allocation(4*index)Store32=true)in W.
 exists allocation;split;[exact Known|];split;[apply allocation_validb_spec;exact Valid|];auto.
Qed.
Definition coalesced_view_cells groups slot first first_view second second_view :=
 forall first_allocation second_allocation,
 first(view_allocation first_view)=Some first_allocation->second(view_allocation second_view)=Some second_allocation->
 forall offset,allocation_cells first_allocation offset=
 coalesced_project groups slot(allocation_cells second_allocation)offset.
Theorem coalesced_dense_word_load_exact:forall iw cfg first_owner second_owner first second first_view second_view extent groups slot index,
 dense_owned_word_access iw cfg first_owner first first_view extent->
 dense_owned_word_access iw cfg second_owner second second_view(extent*groups)->
 0<groups->0<=slot<groups->0<=index<extent->
 coalesced_view_cells groups slot first first_view second second_view->
 eval_memref_load iw cfg first_owner first first_view[Bits Index index]=
 eval_memref_load iw cfg second_owner second second_view[Bits Index(coalesced_word groups slot index)].
Proof.
 intros iw cfg first_owner second_owner first second first_view second_view extent groups slot index
 First Second Groups Slot Range Cells.
 pose proof(coalesced_word_in_range _ _ _ _ Groups Slot Range)as Mapped.
 destruct(dense_owned_word_access_checks _ _ _ _ _ _ _ First Range)as[a[KnownA[ValidA[ReadA WriteA]]]].
 destruct(dense_owned_word_access_checks _ _ _ _ _ _ _ Second Mapped)as[b[KnownB[ValidB[ReadB WriteB]]]].
 pose proof(dense_word_descriptor _ _ _ _ _ _ First)as FirstDescriptor.
 pose proof(dense_word_descriptor _ _ _ _ _ _ Second)as SecondDescriptor.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ FirstDescriptor
 (dense_word_offset _ _ _ _ _ _ First)(dense_word_extents _ _ _ _ _ _ First)(dense_word_strides _ _ _ _ _ _ First)Range)as FirstOffset.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ SecondDescriptor
 (dense_word_offset _ _ _ _ _ _ Second)(dense_word_extents _ _ _ _ _ _ Second)(dense_word_strides _ _ _ _ _ _ Second)Mapped)as SecondOffset.
 rewrite(dense_word_width _ _ _ _ _ _ First)in FirstOffset.
 rewrite(dense_word_width _ _ _ _ _ _ Second)in SecondOffset.
 change(resolve_memref_access iw first_view[Bits Index index]=Returned(4*index))in FirstOffset.
 change(resolve_memref_access iw second_view[Bits Index(coalesced_word groups slot index)]=Returned(4*coalesced_word groups slot index))in SecondOffset.
 unfold eval_memref_load;rewrite FirstDescriptor,SecondDescriptor,FirstOffset,SecondOffset;cbn[bind_execution].
 rewrite(dense_word_width _ _ _ _ _ _ First),(dense_word_width _ _ _ _ _ _ Second).
 unfold eval_byte_load;rewrite KnownA,KnownB,ValidA,ValidB,ReadA,ReadB.
 assert(Bytes:read_bytes(allocation_cells a)(4*index)4=read_bytes(allocation_cells b)(4*coalesced_word groups slot index)4).
 { transitivity(read_bytes(coalesced_project groups slot(allocation_cells b))(4*index)4).
   - apply read_bytes_extensional;intros offset Bounds;apply(Cells a b KnownA KnownB).
   - apply coalesced_read_bytes_exact. }
 change(bind_execution(read_bytes(allocation_cells a)(4*index)4)
 (fun bytes=>Returned(make_bits iw(Integer W32)(decode_integer(config_byte_order cfg)bytes)))=
 bind_execution(read_bytes(allocation_cells b)(4*coalesced_word groups slot index)4)
 (fun bytes=>Returned(make_bits iw(Integer W32)(decode_integer(config_byte_order cfg)bytes)))).
 rewrite Bytes;reflexivity.
Qed.
Theorem coalesced_dense_word_store_exact:forall iw cfg first_owner second_owner first second first_view second_view extent groups slot index raw,
 dense_owned_word_access iw cfg first_owner first first_view extent->
 dense_owned_word_access iw cfg second_owner second second_view(extent*groups)->
 0<groups->0<=slot<groups->0<=index<extent->
 coalesced_view_cells groups slot first first_view second second_view->
 value_well_formed iw(Bits(Integer W32)raw)->
 exists first_after second_after,
 eval_memref_store iw cfg first_owner first first_view[Bits Index index](Bits(Integer W32)raw)=Returned first_after /\
 eval_memref_store iw cfg second_owner second second_view[Bits Index(coalesced_word groups slot index)](Bits(Integer W32)raw)=Returned second_after /\
 coalesced_view_cells groups slot first_after first_view second_after second_view.
Proof.
 intros iw cfg first_owner second_owner first second first_view second_view extent groups slot index raw
 First Second Groups Slot Range Cells Value.
 pose proof(coalesced_word_in_range _ _ _ _ Groups Slot Range)as Mapped.
 destruct(dense_owned_word_access_checks _ _ _ _ _ _ _ First Range)as[a[KnownA[ValidA[ReadA WriteA]]]].
 destruct(dense_owned_word_access_checks _ _ _ _ _ _ _ Second Mapped)as[b[KnownB[ValidB[ReadB WriteB]]]].
 pose proof(dense_word_descriptor _ _ _ _ _ _ First)as FirstDescriptor.
 pose proof(dense_word_descriptor _ _ _ _ _ _ Second)as SecondDescriptor.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ FirstDescriptor
 (dense_word_offset _ _ _ _ _ _ First)(dense_word_extents _ _ _ _ _ _ First)(dense_word_strides _ _ _ _ _ _ First)Range)as FirstOffset.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ SecondDescriptor
 (dense_word_offset _ _ _ _ _ _ Second)(dense_word_extents _ _ _ _ _ _ Second)(dense_word_strides _ _ _ _ _ _ Second)Mapped)as SecondOffset.
 rewrite(dense_word_width _ _ _ _ _ _ First)in FirstOffset.
 rewrite(dense_word_width _ _ _ _ _ _ Second)in SecondOffset.
 change(resolve_memref_access iw first_view[Bits Index index]=Returned(4*index))in FirstOffset.
 change(resolve_memref_access iw second_view[Bits Index(coalesced_word groups slot index)]=Returned(4*coalesced_word groups slot index))in SecondOffset.
 exists(replace_allocation first(view_allocation first_view)(with_cells a(write_bytes(allocation_cells a)(4*index)(encode_integer(config_byte_order cfg)Store32 raw)))),
 (replace_allocation second(view_allocation second_view)(with_cells b(write_bytes(allocation_cells b)(4*coalesced_word groups slot index)(encode_integer(config_byte_order cfg)Store32 raw)))).
 split.
 - unfold eval_memref_store;rewrite FirstDescriptor,FirstOffset;cbn[bind_execution].
   rewrite(dense_word_width _ _ _ _ _ _ First);unfold eval_byte_store.
   rewrite(proj2(value_wfb_spec _ _)Value);cbn[scalar_type_eqb andb].
   rewrite KnownA,ValidA,WriteA;reflexivity.
 - split.
   + unfold eval_memref_store;rewrite SecondDescriptor,SecondOffset;cbn[bind_execution].
     rewrite(dense_word_width _ _ _ _ _ _ Second);unfold eval_byte_store.
     rewrite(proj2(value_wfb_spec _ _)Value);cbn[scalar_type_eqb andb].
     rewrite KnownB,ValidB,WriteB;reflexivity.
   + intros first_actual second_actual FirstLookup SecondLookup offset.
     rewrite replace_allocation_same in FirstLookup,SecondLookup;inversion FirstLookup;inversion SecondLookup;subst first_actual second_actual.
     change(write_bytes(allocation_cells a)(4*index)(encode_integer(config_byte_order cfg)Store32 raw)offset=
     coalesced_project groups slot(write_bytes(allocation_cells b)(4*coalesced_word groups slot index)(encode_integer(config_byte_order cfg)Store32 raw))offset).
     rewrite coalesced_encoded_store_same_group by assumption.
     unfold write_bytes;destruct(_&&_)%bool;[reflexivity|apply(Cells a b KnownA KnownB)].
Qed.

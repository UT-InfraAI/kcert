(** * Exact word publication from actual copy write effects.
    A later program checker must derive this trace from its decoded copies.
    These laws neither assume readable initial scratch nor certify a program. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Analyses Require Import publication.BlockWordPublication publication.OwnedPublishedWordArray
 staging.DenseTileCoordinates.
Import ListNotations.
Open Scope Z_scope.
Inductive word_copy_effects cfg (destination:nat)(value:Z->Z):list Z->byte_memory->byte_memory->Prop:=
 | WordCopyDone:forall memory,word_copy_effects cfg destination value [] memory memory
 | WordCopyNext:forall slot slots before middle after event,
   write_event_effect cfg before middle event->event_allocation event=destination->event_width event=Store32->
   event_offset event=4*slot->event_value event=Bits(Integer W32)(value slot)->
   word_copy_effects cfg destination value slots middle after->
   word_copy_effects cfg destination value(slot::slots)before after.

Lemma word_copy_effects_preserve_other_slot : forall cfg destination value slots before after,
 word_copy_effects cfg destination value slots before after->forall slot raw,
 ~In slot slots->initialized_word cfg before destination(4*slot)raw->
 initialized_word cfg after destination(4*slot)raw.
Proof.
 intros cfg destination value slots before after Trace;induction Trace;intros index raw Outside Ready;[exact Ready|].
 apply IHTrace;[intro Member;apply Outside;right;exact Member|].
 eapply actual_lane_word_write_preserves_other_lane;[exact H|exact H1|exact H2|exact Ready|].
 intro Same;apply Outside;left;exact Same.
Qed.
Lemma word_copy_effects_publish : forall cfg destination value slots before after,
 word_copy_effects cfg destination value slots before after->forall slot,
 In slot slots->initialized_word cfg after destination(4*slot)(value slot).
Proof.
 intros cfg destination value slots before after Trace;induction Trace;intros index Member;[contradiction|].
 destruct Member as[<-|Member];[|apply IHTrace;exact Member].
 destruct(in_dec Z.eq_dec slot slots)as[Later|Final].
 - apply IHTrace;exact Later.
 - eapply word_copy_effects_preserve_other_slot;[exact Trace|exact Final|].
   destruct(actual_write_initializes_word _ _ _ _ H H1)as[raw[Value Ready]].
   rewrite H3 in Value;injection Value as <-;rewrite H0,H2 in Ready;exact Ready.
Qed.
Lemma word_copy_effects_frame_external : forall cfg destination value slots before after,
 word_copy_effects cfg destination value slots before after->forall id,
 id<>destination->after id=before id.
Proof.
 intros cfg destination value slots before after Trace;induction Trace;intros id Different;[reflexivity|].
 rewrite IHTrace by exact Different.
 eapply actual_write_frames_external_allocation;[exact H|congruence].
Qed.
Lemma word_copy_effects_dense_publication : forall cfg destination value slots before after iw view extent,
 word_copy_effects cfg destination value slots before after->view_allocation view=destination->
 (forall slot,0<=slot<extent->In slot slots)->
 (forall slot,0<=slot<extent->value_well_formed iw(Bits(Integer W32)(value slot)))->
 published_dense_word_array iw cfg after view extent.
Proof.
 intros cfg destination value slots before after iw view extent Trace View Coverage Values slot Range.
 exists(value slot);split;[rewrite View;eapply word_copy_effects_publish;[exact Trace|apply Coverage;exact Range]|apply Values;exact Range].
Qed.

Definition padded_tile_word width padding(source:Z->Z->Z)slot:=
 if slot mod(width+padding)<?width then source(slot/(width+padding))(slot mod(width+padding))else 0.
Lemma padded_tile_word_active : forall width padding source row column,
 0<width->0<=padding->0<=column<width->
 padded_tile_word width padding source(padded_tile_slot width padding row column)=source row column.
Proof.
 intros;unfold padded_tile_word;rewrite padded_tile_slot_column,padded_tile_slot_row by assumption.
 rewrite(proj2(Z.ltb_lt column width)ltac:(lia));reflexivity.
Qed.
Lemma padded_tile_one_word_zero : forall width source row,
 0<width->padded_tile_word width 1 source(padded_tile_slot width 1 row width)=0.
Proof.
 intros width source row Width;unfold padded_tile_word,padded_tile_slot.
 assert(Column:(row*(width+1)+width)mod(width+1)=width).
 { rewrite Z.add_mod,Z.mul_mod,Z.mod_same by lia.
   rewrite Z.mul_0_r,Z.mod_0_l,Z.add_0_l by lia;repeat rewrite Z.mod_mod by lia;apply Z.mod_small;lia. }
 rewrite Column,Z.ltb_irrefl;reflexivity.
Qed.
Lemma padded_tile_one_padding_disjoint : forall width row active_row column,
 0<width->0<=column<width->
 padded_tile_slot width 1 row width<>padded_tile_slot width 1 active_row column.
Proof.
 intros width row active_row column Width Column Same.
 apply(f_equal(fun slot=>slot mod(width+1)))in Same.
 rewrite(padded_tile_slot_column width 1 active_row column Width ltac:(lia) Column)in Same.
 unfold padded_tile_slot in Same.
 rewrite Z.add_mod,Z.mul_mod,Z.mod_same in Same by lia.
 rewrite Z.mul_0_r,Z.mod_0_l,Z.add_0_l in Same by lia.
 repeat rewrite Z.mod_mod in Same by lia.
 rewrite Z.mod_small in Same by lia;lia.
Qed.

From Kcert.Spec.ir Require Import RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import RuntimeTypedEvents.
Theorem copied_padded_fp32_tile_exact_read : forall cfg destination source width padding rows slots before after
 iw owner view row column,
 0<rows->0<width->0<=padding->0<=row<rows->0<=column<width->
 word_copy_effects cfg destination(padded_tile_word width padding source)slots before after->
 (forall slot,0<=slot<rows*(width+padding)->In slot slots)->
 view_allocation view=destination->
 dense_owned_word_access iw cfg owner after view(rows*(width+padding))->
 value_well_formed iw(Bits(Integer W32)(source row column))->
 exists event,traced_runtime_memref_load iw cfg owner after(FloatingMemrefBinding Binary32 view)
  [Bits Index(padded_tile_slot width padding row column)]=Returned(FloatingBinding(FloatBits Binary32(source row column)),event) /\
 event_owner event=owner /\event_allocation event=destination /\event_width event=Store32 /\
 event_offset event=4*padded_tile_slot width padding row column.
Proof.
 intros cfg destination source width padding rows slots before after iw owner view row column
 Rows Width Padding Row Column Trace Coverage Destination Access Valid.
 pose proof(padded_tile_slot_range rows width padding row column Rows Width Padding Row Column)as Range.
 assert(Published:initialized_word cfg after(view_allocation view)
  (4*padded_tile_slot width padding row column)(source row column)).
 { rewrite Destination.
   pose proof(word_copy_effects_publish _ _ _ _ _ _ Trace(padded_tile_slot width padding row column)(Coverage _ Range))as Ready.
   rewrite padded_tile_word_active in Ready by assumption;exact Ready. }
 destruct(dense_owned_exact_fp32_published_read iw cfg owner after view(rows*(width+padding))
  (padded_tile_slot width padding row column)(source row column)Access Range Published Valid)
 as[event[Read[Owner[Allocation[EventWidth Offset]]]]].
 exists event;split;[exact Read|];rewrite Destination in Allocation;auto.
Qed.

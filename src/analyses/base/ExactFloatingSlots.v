(** Equal raw floating output slots and an exact outside frame imply complete
    byte-memory equivalence. NaN payloads and uninitialized cells are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding TypedStorage MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation.
Import ListNotations.
Open Scope Z_scope.

Theorem equal_read_bytes_cells:forall count first second offset bytes,
 read_bytes first offset count=Returned bytes->read_bytes second offset count=Returned bytes->
 forall address,offset<=address<offset+Z.of_nat count->first address=second address.
Proof.
 induction count as[|count IH];intros first second offset bytes First Second address Range;[cbn in Range;lia|].
 cbn[read_bytes]in First,Second.
 destruct(first offset)as[a|]eqn:A;[|discriminate];destruct(second offset)as[b|]eqn:B;[|discriminate].
 destruct(byte_validb a);[|discriminate];destruct(byte_validb b);[|discriminate].
 destruct(read_bytes first(offset+1)count)as[left|reason| |reason|reason]eqn:Left;cbn[bind_execution]in First;try discriminate.
 destruct(read_bytes second(offset+1)count)as[right|reason| |reason|reason]eqn:Right;cbn[bind_execution]in Second;try discriminate.
 injection First as <-;injection Second as Equal Same;subst b right.
 destruct(Z.eq_dec address offset)as[Same|Different];[subst address;rewrite A,B;reflexivity|].
 eapply IH;[exact Left|exact Right|rewrite Nat2Z.inj_succ in Range;lia].
Qed.

Theorem actual_floating_slot_encoded_read:forall order memory slot raw,
 floating_slot_value order memory slot=Some raw->
 exists allocation,memory(output_allocation slot)=Some allocation/\
 read_bytes(allocation_cells allocation)(output_offset slot)(floating_bytes(output_format slot))=
 Returned(typed_storage_encode order{|typed_storage_kind:=FloatingStorage(output_format slot);typed_storage_bits:=raw|}).
Proof.
 intros order memory slot raw Value;unfold floating_slot_value in Value.
 destruct(memory(output_allocation slot))as[allocation|]eqn:Known;[|discriminate].
 destruct(read_bytes _ _ _)as[bytes|reason| |reason|reason]eqn:Read;try discriminate.
 destruct(typed_storage_decode order(FloatingStorage(output_format slot))bytes)as[[kind bits]|]eqn:Decode;[|discriminate].
 cbn[option_map typed_storage_bits]in Value;injection Value as <-.
 pose proof(typed_storage_decode_type _ _ _ _ Decode)as Kind;cbn[typed_storage_kind]in Kind;subst kind.
 pose proof(typed_storage_encode_decode _ _ _ _ Decode)as Encoded.
 exists allocation;split;[reflexivity|rewrite Encoded;exact Read].
Qed.

Definition floating_output_byteb slots id address:=existsb(fun slot=>
 Nat.eqb(output_allocation slot)id&&Z.leb(output_offset slot)address&&
 Z.ltb address(output_offset slot+Z.of_nat(floating_bytes(output_format slot))))slots.
Theorem floating_output_byteb_spec:forall slots id address,
 floating_output_byteb slots id address=true<->floating_output_byte slots id address.
Proof.
 intros slots id address;unfold floating_output_byteb,floating_output_byte;rewrite existsb_exists;split.
 - intros[slot[Member Test]];repeat rewrite andb_true_iff in Test;destruct Test as[[Allocation Lower]Upper].
   apply Nat.eqb_eq in Allocation;apply Z.leb_le in Lower;apply Z.ltb_lt in Upper;exists slot;auto.
 - intros[slot[Member[Allocation[Lower Upper]]]];exists slot;split;[exact Member|].
   repeat rewrite andb_true_iff;split;[split;[apply Nat.eqb_eq|apply Z.leb_le]|apply Z.ltb_lt];assumption.
Qed.

Theorem exact_floating_slots_and_frame:forall order slots first second,
 memory_headers_equiv first second->memory_framing slots first second->
 (forall slot,In slot slots->exists raw,floating_slot_value order first slot=Some raw/\floating_slot_value order second slot=Some raw)->
 byte_memory_equiv first second.
Proof.
 intros order slots first second Headers Frame Values id.
 pose proof(Headers id)as Header;destruct(first id)as[a|]eqn:A;destruct(second id)as[b|]eqn:B;try contradiction;[|exact I].
 split;[exact Header|];intros address.
 destruct(floating_output_byteb slots id address)eqn:Output.
 - apply floating_output_byteb_spec in Output as[slot[Member[Allocation Range]]].
   destruct(Values slot Member)as[raw[Left Right]].
   destruct(actual_floating_slot_encoded_read _ _ _ _ Left)as[left[KnownLeft ReadLeft]].
   destruct(actual_floating_slot_encoded_read _ _ _ _ Right)as[right[KnownRight ReadRight]].
   rewrite Allocation,A in KnownLeft;injection KnownLeft as <-.
   rewrite Allocation,B in KnownRight;injection KnownRight as <-.
   eapply equal_read_bytes_cells;[exact ReadLeft|exact ReadRight|exact Range].
 - assert(Outside:~floating_output_byte slots id address).
   { intros Inside;apply floating_output_byteb_spec in Inside;congruence. }
   specialize(Frame id address Outside);rewrite A,B in Frame;exact Frame.
Qed.

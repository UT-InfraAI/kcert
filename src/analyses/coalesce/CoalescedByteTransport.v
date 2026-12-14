(** Exact transport through the byte machine used by typed scratch accesses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout coalesce.CoalescedWordMemory.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_write_bytes_four:forall cells base a b c d offset,
 write_bytes cells base[a;b;c;d]offset=
 coalesced_put_word cells base(Some a)(Some b)(Some c)(Some d)offset.
Proof.
 intros cells base a b c d offset.
 unfold write_bytes,coalesced_put_word;cbn.
 destruct(offset=?base)eqn:A.
 - apply Z.eqb_eq in A;subst offset;rewrite Z.leb_refl.
   replace(base<?base+4)with true by(symmetry;apply Z.ltb_lt;lia).
   replace(base-base)with 0 by ring;reflexivity.
 - destruct(offset=?base+1)eqn:B.
   + apply Z.eqb_eq in B;subst offset.
     replace(base<=?base+1)with true by(symmetry;apply Z.leb_le;lia).
     replace(base+1<?base+4)with true by(symmetry;apply Z.ltb_lt;lia).
     replace(base+1-base)with 1 by ring;reflexivity.
   + destruct(offset=?base+2)eqn:C.
     * apply Z.eqb_eq in C;subst offset.
       replace(base<=?base+2)with true by(symmetry;apply Z.leb_le;lia).
       replace(base+2<?base+4)with true by(symmetry;apply Z.ltb_lt;lia).
       replace(base+2-base)with 2 by ring;reflexivity.
     * destruct(offset=?base+3)eqn:D.
       -- apply Z.eqb_eq in D;subst offset.
          replace(base<=?base+3)with true by(symmetry;apply Z.leb_le;lia).
          replace(base+3<?base+4)with true by(symmetry;apply Z.ltb_lt;lia).
          replace(base+3-base)with 3 by ring;reflexivity.
       -- apply Z.eqb_neq in A,B,C,D.
          destruct((base<=?offset)&&(offset<?base+4))eqn:Range;[|reflexivity].
          apply andb_true_iff in Range as[Lower Upper];apply Z.leb_le in Lower;apply Z.ltb_lt in Upper;lia.
Qed.
Theorem coalesced_write_bytes_same_group:forall groups slot cells word bytes offset,
 0<groups->0<=slot<groups->length bytes=4%nat ->
 coalesced_project groups slot(write_bytes cells(4*coalesced_word groups slot word)bytes)offset=
 write_bytes(coalesced_project groups slot cells)(4*word)bytes offset.
Proof.
 intros groups slot cells word bytes offset Positive Slot Length.
 destruct bytes as[|a[|b[|c[|d[|extra rest]]]]];cbn in Length;try discriminate.
 unfold coalesced_project at 1;rewrite coalesced_write_bytes_four.
 change(coalesced_project groups slot(coalesced_put_word cells(4*coalesced_word groups slot word)
 (Some a)(Some b)(Some c)(Some d))offset=write_bytes(coalesced_project groups slot cells)(4*word)[a;b;c;d]offset).
 rewrite coalesced_write_word_same_group by assumption.
 symmetry;apply coalesced_write_bytes_four.
Qed.
Theorem coalesced_write_bytes_other_group:forall groups write_slot slot cells word bytes offset,
 0<groups->0<=write_slot<groups->0<=slot<groups->slot<>write_slot->length bytes=4%nat ->
 coalesced_project groups slot(write_bytes cells(4*coalesced_word groups write_slot word)bytes)offset=
 coalesced_project groups slot cells offset.
Proof.
 intros groups write_slot slot cells word bytes offset Positive Write Slot Different Length.
 destruct bytes as[|a[|b[|c[|d[|extra rest]]]]];cbn in Length;try discriminate.
 unfold coalesced_project at 1;rewrite coalesced_write_bytes_four.
 change(coalesced_project groups slot(coalesced_put_word cells(4*coalesced_word groups write_slot word)
 (Some a)(Some b)(Some c)(Some d))offset=coalesced_project groups slot cells offset).
 apply coalesced_write_word_other_group;assumption.
Qed.
Lemma read_bytes_shifted:forall count first second first_base second_base,
 (forall i,0<=i<Z.of_nat count ->first(first_base+i)=second(second_base+i))->
 read_bytes first first_base count=read_bytes second second_base count.
Proof.
 induction count as[|count IH];intros first second first_base second_base Agree;[reflexivity|].
 cbn[read_bytes].
 assert(Head:first first_base=second second_base).
 { replace first_base with(first_base+0)at 1 by ring;replace second_base with(second_base+0)at 1 by ring;apply Agree;lia. }
 rewrite Head;destruct(second second_base)as[byte|];[|reflexivity].
 destruct(byte_validb byte);[|reflexivity].
 rewrite(IH first second(first_base+1)(second_base+1));[reflexivity|].
 intros i Range;replace(first_base+1+i)with(first_base+(i+1))by ring.
 replace(second_base+1+i)with(second_base+(i+1))by ring;apply Agree;lia.
Qed.
Theorem coalesced_read_bytes_exact:forall groups slot cells word,
 read_bytes(coalesced_project groups slot cells)(4*word)4=
 read_bytes cells(4*coalesced_word groups slot word)4.
Proof.
 intros;apply read_bytes_shifted;intros i Range;unfold coalesced_project.
 rewrite coalesced_word_byte by exact Range;reflexivity.
Qed.
Theorem coalesced_encoded_store_same_group:forall groups slot cells word order raw offset,
 0<groups->0<=slot<groups->
 coalesced_project groups slot(write_bytes cells(4*coalesced_word groups slot word)(encode_integer order Store32 raw))offset=
 write_bytes(coalesced_project groups slot cells)(4*word)(encode_integer order Store32 raw)offset.
Proof. intros;apply coalesced_write_bytes_same_group;try assumption;apply encode_integer_length. Qed.
Theorem coalesced_encoded_store_other_group:forall groups write_slot slot cells word order raw offset,
 0<groups->0<=write_slot<groups->0<=slot<groups->slot<>write_slot->
 coalesced_project groups slot(write_bytes cells(4*coalesced_word groups write_slot word)(encode_integer order Store32 raw))offset=
 coalesced_project groups slot cells offset.
Proof. intros;apply coalesced_write_bytes_other_group;try assumption;apply encode_integer_length. Qed.

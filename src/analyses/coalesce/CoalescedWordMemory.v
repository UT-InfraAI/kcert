(** Pointwise scratch memory transport preserves each 32-bit word's bytes.
    The payload type is arbitrary; no functional extensionality is required. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_project {A:Type} groups slot(data:Z->option A)offset:=
 data(coalesced_byte groups slot offset).
Definition coalesced_put_word {A:Type}(data:Z->option A)base(a b c d:option A)offset:=
 if offset=?base then a else if offset=?base+1 then b else
 if offset=?base+2 then c else if offset=?base+3 then d else data offset.
Definition coalesced_get_word {A:Type}(data:Z->option A)base:=map data[base;base+1;base+2;base+3].
Lemma coalesced_byte_eqb:forall groups slot first second,
 0<groups->0<=slot<groups->
 (coalesced_byte groups slot first=?coalesced_byte groups slot second)=(first=?second).
Proof.
 intros groups slot first second Positive Slot.
 destruct(Z.eq_dec first second)as[Same|Different];[subst;repeat rewrite Z.eqb_refl;reflexivity|].
 rewrite(proj2(Z.eqb_neq first second)Different);apply Z.eqb_neq;intros Equal.
 destruct(coalesced_bytes_injective _ _ _ _ _ Positive Slot Slot Equal);contradiction.
Qed.
Lemma coalesced_byte_other_group_eqb:forall groups first_slot first second_slot second,
 0<groups->0<=first_slot<groups->0<=second_slot<groups->first_slot<>second_slot->
 (coalesced_byte groups first_slot first=?coalesced_byte groups second_slot second)=false.
Proof.
 intros groups first_slot first second_slot second Positive First Second Different.
 apply Z.eqb_neq;intros Equal.
 destruct(coalesced_bytes_injective _ _ _ _ _ Positive First Second Equal);contradiction.
Qed.
Lemma coalesced_four_byte_positions:forall groups slot word,
 4*coalesced_word groups slot word=coalesced_byte groups slot(4*word) /\
 4*coalesced_word groups slot word+1=coalesced_byte groups slot(4*word+1) /\
 4*coalesced_word groups slot word+2=coalesced_byte groups slot(4*word+2) /\
 4*coalesced_word groups slot word+3=coalesced_byte groups slot(4*word+3).
Proof.
 intros;repeat split;rewrite ?coalesced_word_byte by lia;try reflexivity.
 replace(4*word)with(4*word+0)at 1 by ring;rewrite coalesced_word_byte by lia;ring.
Qed.
Theorem coalesced_read_word_exact:forall A groups slot(data:Z->option A)word,
 coalesced_get_word(coalesced_project groups slot data)(4*word)=
 coalesced_get_word data(4*coalesced_word groups slot word).
Proof.
 intros;destruct(coalesced_four_byte_positions groups slot word)as[A0[A1[A2 A3]]].
 unfold coalesced_get_word,coalesced_project;cbn[map];rewrite <-A0,<-A1,<-A2,<-A3;reflexivity.
Qed.
Theorem coalesced_write_word_same_group:forall A groups slot(data:Z->option A)word a b c d offset,
 0<groups->0<=slot<groups->
 coalesced_project groups slot(coalesced_put_word data(4*coalesced_word groups slot word)a b c d)offset=
 coalesced_put_word(coalesced_project groups slot data)(4*word)a b c d offset.
Proof.
 intros A groups slot data word a b c d offset Positive Slot.
 destruct(coalesced_four_byte_positions groups slot word)as[A0[A1[A2 A3]]].
 unfold coalesced_project,coalesced_put_word;rewrite A3,A2,A1,A0.
 repeat rewrite coalesced_byte_eqb by assumption;reflexivity.
Qed.
Theorem coalesced_write_word_other_group:forall A groups write_slot slot(data:Z->option A)word a b c d offset,
 0<groups->0<=write_slot<groups->0<=slot<groups->slot<>write_slot->
 coalesced_project groups slot(coalesced_put_word data(4*coalesced_word groups write_slot word)a b c d)offset=
 coalesced_project groups slot data offset.
Proof.
 intros A groups write_slot slot data word a b c d offset Positive Write Slot Different.
 destruct(coalesced_four_byte_positions groups write_slot word)as[A0[A1[A2 A3]]].
 unfold coalesced_project,coalesced_put_word;rewrite A3,A2,A1,A0.
 repeat rewrite coalesced_byte_other_group_eqb by assumption;reflexivity.
Qed.
Theorem coalesced_uninitialized_projection:forall A groups slot offset,
 coalesced_project groups slot(fun _=>@None A)offset=None.
Proof. reflexivity. Qed.

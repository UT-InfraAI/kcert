(** Byte-level agreement between the prepared compact phase slices and
    the read view used by the channel stage.  Allocation alignment is
    stated independently of the word bounds. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
Import ListNotations.
Open Scope Z_scope.

Definition l49_slice_words := 16777216.
Definition l49_compact_view allocation offset words :=
  {|view_allocation:=allocation; view_element:=Store32; view_space:=GlobalSpace;
    view_offset:=offset; view_extents:=[words]; view_strides:=[1]|}.
Definition l49_phase_view allocation phase :=
  l49_compact_view allocation (phase*l49_slice_words) l49_slice_words.
Definition l49_logits_view allocation := l49_compact_view allocation 0 (8*l49_slice_words).

Lemma l49_packed_position : forall phase word,
  0 <= phase < 8 -> 0 <= word < l49_slice_words ->
  0 <= phase*l49_slice_words+word < 8*l49_slice_words.
Proof. unfold l49_slice_words; lia. Qed.

Lemma l49_resolve_compact_word : forall allocation base extent word,
  0 <= base -> 0 <= word < extent -> 0 <= base+word < 8*l49_slice_words ->
  resolve_memref_access Index64 (l49_compact_view allocation base extent) [Bits Index word] =
  Returned (4*(base+word)).
Proof.
  intros allocation base extent word Base Word Location.
  assert (Valid : value_wfb Index64 (Bits Index word)=true).
  { apply value_wfb_spec. change (0<=word<18446744073709551616).
    unfold l49_slice_words in Location. lia. }
  assert (Index : ((0<=?word) && (word<?extent))%bool=true).
  { apply Bool.andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
  assert (Address : nonnegative_indexb Index64 (base+word)=true).
  { apply nonnegative_indexb_spec. change (0<=base+word<9223372036854775808).
    unfold l49_slice_words in Location. lia. }
  unfold resolve_memref_access. cbn [decode_indices]. rewrite Valid.
  cbn [l49_compact_view view_extents view_offset view_strides indices_check dot_indices].
  rewrite Index. cbn [andb]. replace (word*1+0) with word by ring.
  rewrite Address. unfold memref_byte_offset. cbn [l49_compact_view view_element
    view_offset view_strides dot_indices storage_bytes]. f_equal. ring.
Qed.

Theorem l49_slice_and_whole_address : forall allocation phase word,
  0 <= phase < 8 -> 0 <= word < l49_slice_words ->
  resolve_memref_access Index64 (l49_phase_view allocation phase) [Bits Index word] =
  resolve_memref_access Index64 (l49_logits_view allocation) [Bits Index (phase*l49_slice_words+word)].
Proof.
  intros allocation phase word Phase Word.
  pose proof (l49_packed_position phase word Phase Word) as Packed.
  assert (Base : 0 <= phase*l49_slice_words) by (unfold l49_slice_words; lia).
  unfold l49_phase_view, l49_logits_view.
  rewrite !l49_resolve_compact_word by lia. now rewrite Z.add_0_l.
Qed.

Theorem l49_slice_byte_disjoint : forall first second word other,
  0 <= first < second -> 0 <= word < l49_slice_words -> 0 <= other < l49_slice_words ->
  4*(first*l49_slice_words+word)+4 <= 4*(second*l49_slice_words+other).
Proof. unfold l49_slice_words. intros. lia. Qed.

Theorem l49_slice_pair_alignment : forall allocation_base phase word,
  (allocation_base mod 8)=0 -> word mod 2=0 ->
  (allocation_base+4*(phase*l49_slice_words+word)) mod 8=0.
Proof.
  intros allocation_base phase word Base Word.
  pose proof (Z.div_mod allocation_base 8 ltac:(lia)) as A.
  pose proof (Z.div_mod word 2 ltac:(lia)) as W.
  rewrite Base in A. rewrite Word in W.
  unfold l49_slice_words.
  replace (allocation_base+4*(phase*16777216+word))
    with (8*(allocation_base/8 + phase*8388608 + word/2)) by lia.
  rewrite Z.mul_comm. apply Z.mod_mul. lia.
Qed.

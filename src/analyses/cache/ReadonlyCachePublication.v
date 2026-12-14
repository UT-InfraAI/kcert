(** Dense readonly I32 staging from actual source reads and scratch writes.
    Copy ownership covers arbitrary static extents, including partial rounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier.
From Kcert.Analyses.publication Require Import BlockWordPublication.
Import ListNotations.
Open Scope Z_scope.

Definition cache_owner threads slot := Nat.modulo slot threads.
Definition cache_round threads slot := Nat.div slot threads.
Theorem cache_striped_copy_covers_every_slot : forall threads count slot,
 (0<threads)%nat -> (slot<count)%nat ->
 (cache_owner threads slot<threads)%nat /\
 (cache_round threads slot<count)%nat /\
 slot=(cache_owner threads slot+threads*cache_round threads slot)%nat.
Proof.
 intros threads count slot Positive Bound;unfold cache_owner,cache_round.
 split;[apply Nat.mod_upper_bound;lia|].
 split;[eapply Nat.le_lt_trans;[apply(Nat.div_le_upper_bound slot threads slot);nia|exact Bound]|].
 pose proof(Nat.div_mod slot threads ltac:(lia));lia.
Qed.
Theorem cache_striped_copy_owner_is_unique : forall threads lane round other_lane other_round,
 (0<threads)%nat -> (lane<threads)%nat -> (other_lane<threads)%nat ->
 (lane+threads*round=other_lane+threads*other_round)%nat ->
 lane=other_lane /\ round=other_round.
Proof.
 intros threads lane round other_lane other_round Positive Lane Other Equal.
 assert(Rounds:round=other_round).
 { destruct(Nat.lt_trichotomy round other_round)as[Less|[Same|Greater]];nia. }
 split;nia.
Qed.
Theorem cache_striped_copy_stays_in_bounds : forall threads count lane round,
 (lane+threads*round<count)%nat ->
 0<=4*Z.of_nat(lane+threads*round) /\
 4*Z.of_nat(lane+threads*round)+4<=4*Z.of_nat count.
Proof. intros;lia. Qed.

Definition cache_initialized cfg memory scratch words :=
 forall slot,(slot<List.length words)%nat ->
 initialized_word cfg memory scratch (4*Z.of_nat slot)(nth slot words 0).

(** Every copied value comes from the selected source allocation, at the exact
    source view offset. The write event retains the actual read value. *)
Inductive cache_copy_sequence iw cfg source origin scratch words :
 list nat -> byte_memory -> byte_memory -> Prop :=
 |CacheCopyDone : forall memory,
  cache_copy_sequence iw cfg source origin scratch words [] memory memory
 |CacheCopyNext : forall slot rest memory middle final read write,
  read_event_effect iw cfg memory read -> event_valid iw cfg memory read ->
  event_allocation read=source -> event_width read=Store32 ->
  event_offset read=origin+4*Z.of_nat slot ->
  event_value read=Bits(Integer W32)(nth slot words 0) ->
  write_event_effect cfg memory middle write ->
  event_allocation write=scratch -> event_width write=Store32 ->
  event_offset write=4*Z.of_nat slot -> event_value write=event_value read ->
  cache_copy_sequence iw cfg source origin scratch words rest middle final ->
  cache_copy_sequence iw cfg source origin scratch words(slot::rest)memory final.

Theorem cache_copy_sequence_frames_every_other_allocation :
 forall iw cfg source origin scratch words slots memory final caller,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 caller<>scratch -> final caller=memory caller.
Proof.
 intros iw cfg source origin scratch words slots memory final caller Copies.
 induction Copies;intros Different;[reflexivity|].
 rewrite IHCopies by exact Different.
 eapply actual_write_frames_external_allocation;[exact H5|rewrite H6;exact Different].
Qed.
Theorem cache_copy_sequence_frames_an_initialized_slot :
 forall iw cfg source origin scratch words slots memory final slot,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 ~In slot slots ->
 initialized_word cfg memory scratch(4*Z.of_nat slot)(nth slot words 0) ->
 initialized_word cfg final scratch(4*Z.of_nat slot)(nth slot words 0).
Proof.
 intros iw cfg source origin scratch words slots memory final slot Copies.
 induction Copies;intros Absent Ready;[exact Ready|].
 apply IHCopies;[intros Member;apply Absent;right;exact Member|].
 eapply actual_lane_word_write_preserves_other_lane;
 [exact H5|exact H7|exact H8|exact Ready|].
 intros Equal;apply Absent;left;lia.
Qed.
Theorem cache_copy_sequence_initializes_every_copied_slot :
 forall iw cfg source origin scratch words slots memory final,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 NoDup slots -> forall slot,In slot slots ->
 initialized_word cfg final scratch(4*Z.of_nat slot)(nth slot words 0).
Proof.
 intros iw cfg source origin scratch words slots memory final Copies.
 induction Copies;intros Unique selected Member;[contradiction|].
 inversion Unique as[|head tail Absent Distinct].
 destruct Member as[Equal|Member].
 - subst selected.
   destruct(actual_write_initializes_word _ _ _ _ H5 H7)as[raw[Value Ready]].
   rewrite H9,H4 in Value;injection Value as <-.
   rewrite H6,H8 in Ready.
   eapply cache_copy_sequence_frames_an_initialized_slot;
   [exact Copies|exact Absent|exact Ready].
 - apply IHCopies;assumption.
Qed.
Theorem cache_complete_copy_initializes_the_dense_view :
 forall iw cfg source origin scratch words slots memory final,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 NoDup slots ->
 (forall slot,(slot<List.length words)%nat -> In slot slots) ->
 cache_initialized cfg final scratch words.
Proof.
 intros iw cfg source origin scratch words slots memory final Copies Unique Complete slot Bound.
 eapply cache_copy_sequence_initializes_every_copied_slot;
 [exact Copies|exact Unique|apply Complete;exact Bound].
Qed.
Theorem cache_publication_keeps_the_complete_view :
 forall index state next cfg scratch words,
 release_block index state=Returned next ->
 cache_initialized cfg(collective_memory state)scratch words ->
 cache_initialized cfg(collective_memory next)scratch words.
Proof.
 intros index state next cfg scratch words Published Ready slot Bound.
 eapply publication_barrier_keeps_initialized_word;
 [exact Published|apply Ready;exact Bound].
Qed.

Theorem cache_initialized_read_returns_the_original_word :
 forall iw cfg memory scratch words slot read,
 cache_initialized cfg memory scratch words -> (slot<List.length words)%nat ->
 value_well_formed iw(Bits(Integer W32)(nth slot words 0)) ->
 read_event_effect iw cfg memory read ->
 event_allocation read=scratch -> event_width read=Store32 ->
 event_offset read=4*Z.of_nat slot ->
 event_value read=Bits(Integer W32)(nth slot words 0).
Proof.
 intros iw cfg memory scratch words slot read Ready Bound Well
  [_ [allocation[Lookup[Read Value]]]] Allocation Width Offset.
 destruct(Ready slot Bound)as[original[Original Bytes]].
 rewrite Allocation in Lookup;rewrite Original in Lookup;injection Lookup as <-.
 rewrite Width,Offset in Read;change 4%nat with(storage_bytes Store32)in Bytes.
 rewrite Bytes in Read;injection Read as BytesEqual.
 rewrite <-BytesEqual,Width in Value.
 rewrite(decode_encode_integer iw(config_byte_order cfg)Store32(nth slot words 0)Well)in Value.
 unfold make_bits in Value;rewrite normalize_bits_small in Value by exact Well;exact Value.
Qed.

Theorem cache_read_event_transport : forall iw cfg before after event,
 before(event_allocation event)=after(event_allocation event) ->
 read_event_effect iw cfg before event -> read_event_effect iw cfg after event.
Proof.
 intros iw cfg before after event Equal [Mode[allocation[Lookup[Read Value]]]].
 split;[exact Mode|];exists allocation;rewrite<-Equal;auto.
Qed.
Theorem cache_source_read_value_is_deterministic : forall iw cfg before after first second,
 read_event_effect iw cfg before first -> read_event_effect iw cfg after second ->
 event_allocation first=event_allocation second ->
 before(event_allocation first)=after(event_allocation second) ->
 event_offset first=event_offset second -> event_width first=event_width second ->
 event_value first=event_value second.
Proof.
 intros iw cfg before after first second [_[a[LookupA[ReadA ValueA]]]]
  [_[b[LookupB[ReadB ValueB]]]] Allocation Memory Offset Width.
 rewrite LookupA,LookupB in Memory;injection Memory as <-.
 rewrite Offset,Width,ReadB in ReadA;injection ReadA as Bytes.
 rewrite ValueA,ValueB,Width,Bytes;reflexivity.
Qed.
Theorem cache_copy_sequence_has_actual_source_reads :
 forall iw cfg source origin scratch words slots memory final,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 source<>scratch -> forall slot,In slot slots ->
 exists read,read_event_effect iw cfg memory read /\
 event_allocation read=source /\ event_width read=Store32 /\
 event_offset read=origin+4*Z.of_nat slot /\
 event_value read=Bits(Integer W32)(nth slot words 0).
Proof.
 intros iw cfg source origin scratch words slots memory final Copies.
 induction Copies;intros Different selected Member;[contradiction|].
 destruct Member as[Equal|Member].
 - subst selected;exists read;auto.
 - destruct(IHCopies Different selected Member)as[actual[Read[Allocation[Width[Offset Value]]]]].
   exists actual;split;[|repeat split;assumption].
   eapply cache_read_event_transport;[|exact Read].
   rewrite Allocation;eapply actual_write_frames_external_allocation;
   [exact H5|rewrite H6;exact Different].
Qed.

Theorem cache_copy_sequence_words_are_well_formed :
 forall iw cfg source origin scratch words slots memory final,
 cache_copy_sequence iw cfg source origin scratch words slots memory final ->
 forall slot,In slot slots -> value_well_formed iw(Bits(Integer W32)(nth slot words 0)).
Proof.
 intros iw cfg source origin scratch words slots memory final Copies.
 induction Copies;intros selected Member;[contradiction|].
 destruct Member as[Equal|Member];[subst selected|apply IHCopies;exact Member].
 assert(Well:value_well_formed iw(event_value read)).
 { unfold event_valid in H0;destruct H0 as[allocation Facts];tauto. }
 rewrite H4 in Well;exact Well.
Qed.
Theorem cache_complete_copy_matches_actual_source_load :
 forall iw cfg source origin scratch words slots before copied observed slot global cached,
 cache_copy_sequence iw cfg source origin scratch words slots before copied ->
 source<>scratch -> In slot slots -> (slot<List.length words)%nat ->
 cache_initialized cfg observed scratch words -> observed source=before source ->
 read_event_effect iw cfg observed global -> event_allocation global=source ->
 event_width global=Store32 -> event_offset global=origin+4*Z.of_nat slot ->
 read_event_effect iw cfg observed cached -> event_allocation cached=scratch ->
 event_width cached=Store32 -> event_offset cached=4*Z.of_nat slot ->
 event_value cached=event_value global.
Proof.
 intros iw cfg source origin scratch words slots before copied observed slot global cached
 Copies Different Member Bound Ready Frame Global GlobalAllocation GlobalWidth GlobalOffset
 Cached CachedAllocation CachedWidth CachedOffset.
 destruct(cache_copy_sequence_has_actual_source_reads _ _ _ _ _ _ _ _ _ Copies Different slot Member)
 as[original[Original[OriginalAllocation[OriginalWidth[OriginalOffset OriginalValue]]]]].
 assert(Equal:event_value original=event_value global).
 { eapply cache_source_read_value_is_deterministic;
   [exact Original|exact Global|congruence|rewrite OriginalAllocation,GlobalAllocation;congruence|congruence|congruence]. }
 rewrite<-Equal,OriginalValue.
 eapply cache_initialized_read_returns_the_original_word;
 [exact Ready|exact Bound|eapply cache_copy_sequence_words_are_well_formed;[exact Copies|exact Member]|
 exact Cached|exact CachedAllocation|exact CachedWidth|exact CachedOffset].
Qed.

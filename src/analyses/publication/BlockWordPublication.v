(** * Byte initialization and framing from actual write events.
    Initialization follows from the write effect. No prior initialized cells
    or numerical facts about the stored word are required. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents MemoryEquivalence Barrier.
Import ListNotations.
Open Scope Z_scope.
Definition initialized_word cfg (memory:byte_memory) (id:nat) offset raw:Prop:=exists allocation,
  memory id=Some allocation /\read_bytes(allocation_cells allocation)offset 4=
    Returned(encode_integer(config_byte_order cfg)Store32 raw).
Theorem actual_write_initializes_word : forall cfg memory next event,
  write_event_effect cfg memory next event ->event_width event=Store32 ->exists raw,
  event_value event=Bits(Integer W32)raw /\initialized_word cfg next(event_allocation event)(event_offset event)raw.
Proof.
  intros cfg memory next event Effect Width;
  destruct Effect as [_ [allocation [raw [Lookup [Value [Bytes Next]]]]]];subst next;
  exists raw;split;[rewrite Width in Value;exact Value|].
  exists(with_cells allocation(write_bytes(allocation_cells allocation)(event_offset event)(event_bytes event)));
  split;[apply replace_allocation_same|].
  cbn [allocation_cells with_cells];rewrite Bytes,Width;
  change 4%nat with(storage_bytes Store32);rewrite <-(encode_integer_length(config_byte_order cfg)Store32 raw);
  apply read_bytes_write_same;apply encode_integer_valid.
Qed.
Theorem actual_write_frames_initialized_word : forall cfg memory next event id offset raw,
  write_event_effect cfg memory next event ->initialized_word cfg memory id offset raw ->
  (id<>event_allocation event \/offset+4<=event_offset event \/
    event_offset event+Z.of_nat(List.length(event_bytes event))<=offset) ->
  initialized_word cfg next id offset raw.
Proof.
  intros cfg memory next event id offset raw Effect [allocation [Lookup Read]] Separate;
  destruct Effect as [_ [written [bits [Written [Value [Bytes Next]]]]]];subst next.
  destruct(Nat.eq_dec id(event_allocation event))as [Same|Different].
  - subst id;rewrite Written in Lookup;inversion Lookup;subst allocation;
    exists(with_cells written(write_bytes(allocation_cells written)(event_offset event)(event_bytes event)));
    split;[apply replace_allocation_same|].
    cbn [allocation_cells with_cells];rewrite read_bytes_write_disjoint;[exact Read|destruct Separate as [No|[Left|Right]];[contradiction|left;exact Left|right;exact Right]].
  - exists allocation;split;[rewrite replace_allocation_other by exact Different;exact Lookup|exact Read].
Qed.
Theorem actual_write_frames_external_allocation : forall cfg memory next event id,
  write_event_effect cfg memory next event ->id<>event_allocation event ->next id=memory id.
Proof.
  intros cfg memory next event id [_ [allocation [raw [_ [_ [_ Next]]]]]]Different;subst next;
  apply replace_allocation_other;exact Different.
Qed.
Theorem different_dense_slots_do_not_overlap : forall first second,
  first<>second ->4*first+4<=4*second \/4*second+4<=4*first.
Proof. intros;lia. Qed.
Theorem actual_lane_word_write_preserves_other_lane : forall cfg memory next event id first second raw,
  write_event_effect cfg memory next event ->event_width event=Store32 ->event_offset event=4*first ->
  initialized_word cfg memory id(4*second)raw ->first<>second ->initialized_word cfg next id(4*second)raw.
Proof.
  intros cfg memory next event id first second raw Effect Width Offset Ready Different;
  eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|].
  destruct(Nat.eq_dec id(event_allocation event))as [Same|Distinct];[right|left;exact Distinct].
  destruct(different_dense_slots_do_not_overlap first second Different)as [Left|Right];[right|left];rewrite Offset;
    [destruct Effect as [_ [allocation [bits [_ [_ [Bytes _]]]]]];rewrite Bytes,Width,encode_integer_length;exact Left|exact Right].
Qed.
Theorem publication_barrier_keeps_initialized_word : forall index state next cfg id offset raw,
  release_block index state=Returned next ->initialized_word cfg(collective_memory state)id offset raw ->
  initialized_word cfg(collective_memory next)id offset raw.
Proof. intros;destruct(release_block_contexts_memory _ _ _ H)as [_ [_ [_ Memory]]];rewrite Memory;exact H0. Qed.

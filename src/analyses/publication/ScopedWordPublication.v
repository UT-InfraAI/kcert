(** * Dense workgroup words: total stores and actual initialization.
    Domain visibility is derived from scoped ownership. Store completion uses
    layout/header facts and typed bits, without an initialized-byte premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryTotality AccessEvents.
From Kcert.Analyses Require Import memory.RankOneAccess publication.BlockWordPublication.
Import ListNotations.
Open Scope Z_scope.
Theorem scoped_rank_one_byte_access : forall iw cfg ctx memory view allocation extent index mode,
  admit_descriptor iw cfg memory view=Returned tt -> memory (view_allocation view)=Some allocation ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] ->
  allocation_live allocation=true -> domain_visible ctx(allocation_domain allocation) ->
  access_permission mode allocation=true ->
  config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view)) ->
  allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0 ->
  0<=index<extent ->
  byte_access_check cfg ctx mode allocation (Z.of_nat (storage_bytes (view_element view))*index) (view_element view)=true.
Proof.
  intros iw cfg ctx memory view allocation extent index mode Hadmit Ha Ho He Hs Hl Visible Hp Halign Hbase Hi.
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Hother [_ [_ [_ Hend]]]]]].
  rewrite Ha in Hother;inversion Hother;subst other.
  unfold view_byte_end,view_last_element,view_empty in Hend;rewrite He,Hs,Ho in Hend.
  cbn [existsb view_span] in Hend.
  assert (Hnonzero:(extent=?0)=false) by (apply Z.eqb_neq;lia).
  rewrite Hnonzero in Hend;cbn in Hend.
  pose proof (storage_bytes_positive (view_element view)) as Hwidth.
  apply byte_access_check_spec;unfold byte_access_valid;rewrite Hl,Hp,Halign;repeat split;try exact Visible;try reflexivity;try nia.
  rewrite Z.add_mod by lia;rewrite Hbase,Z.mul_mod by lia;rewrite Z.mod_same by lia;reflexivity.
Qed.

Theorem scoped_rank_one_write_total : forall iw cfg ctx memory view allocation extent index bits,
  admit_descriptor iw cfg memory view=Returned tt -> memory (view_allocation view)=Some allocation ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] ->
  allocation_live allocation=true -> domain_visible ctx(allocation_domain allocation) -> allocation_writable allocation=true ->
  config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view)) ->
  allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0 ->
  0<=index<extent -> value_well_formed iw (Bits (storage_type (view_element view)) bits) ->
  exists final,eval_memref_store iw cfg ctx memory view [Bits Index index]
    (Bits (storage_type (view_element view)) bits)=Returned final /\ memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory view allocation extent index bits Hadmit Ha Ho He Hs Hl Visible Hp Halign Hbase Hi Hbits.
  pose proof (scoped_rank_one_byte_access iw cfg ctx memory view allocation extent index WriteAccess Hadmit Ha Ho He Hs Hl Visible Hp Halign Hbase Hi) as Haccess.
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Hother [Hvalid _]]]].
  rewrite Ha in Hother;inversion Hother;subst other.
  assert (Estore:eval_memref_store iw cfg ctx memory view [Bits Index index]
    (Bits (storage_type (view_element view)) bits)=Returned
      (replace_allocation memory (view_allocation view)
        (with_cells allocation (write_bytes (allocation_cells allocation)
          (Z.of_nat (storage_bytes (view_element view))*index)
          (encode_integer (config_byte_order cfg) (view_element view) bits))))).
  { unfold eval_memref_store;rewrite Hadmit,(resolve_rank_one_access _ _ _ _ _ _ Hadmit Ho He Hs Hi).
    cbn [bind_execution];unfold eval_byte_store.
    rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),(proj2 (value_wfb_spec _ _) Hbits).
    cbn;rewrite Ha,(proj2 (allocation_validb_spec _ _) Hvalid),Haccess;reflexivity. }
  eexists;split;[exact Estore|eapply memref_store_initialized_extension;exact Estore].
Qed.
Theorem scoped_rank_one_word_publication_total : forall iw cfg ctx memory view allocation extent index bits,
  admit_descriptor iw cfg memory view=Returned tt -> memory(view_allocation view)=Some allocation ->
  view_element view=Store32 ->view_offset view=0 ->view_extents view=[extent] ->view_strides view=[1] ->
  allocation_live allocation=true ->domain_visible ctx(allocation_domain allocation) ->allocation_writable allocation=true ->
  config_alignment cfg Store32=4 ->allocation_base allocation mod 4=0 ->
  0<=index<extent ->value_well_formed iw(Bits(Integer W32)bits) ->
  exists final event,traced_memref_store iw cfg ctx memory view[Bits Index index](Bits(Integer W32)bits)=Returned(final,event) /\
    memory_initialized_extension memory final /\event_owner event=ctx /\
    event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index /\
    initialized_word cfg final(view_allocation view)(4*index)bits.
Proof.
  intros iw cfg ctx memory view allocation extent index bits DescriptorChecked Lookup Width Offset Extents Strides Live Visible Writable Alignment Base Range Wellformed.
  assert(Representation:storage_type(view_element view)=Integer W32)by(rewrite Width;reflexivity).
  destruct(scoped_rank_one_write_total iw cfg ctx memory view allocation extent index bits DescriptorChecked Lookup Offset Extents Strides
    Live Visible Writable ltac:(rewrite Width;exact Alignment)ltac:(rewrite Width;exact Base)Range
    ltac:(rewrite Representation;exact Wellformed))as [final[Stored Extension]].
  rewrite Representation in Stored.
  assert(Traced:exists event,traced_memref_store iw cfg ctx memory view[Bits Index index](Bits(Integer W32)bits)=Returned(final,event)).
  { unfold traced_memref_store;rewrite Stored;cbn [bind_execution].
    rewrite(resolve_rank_one_access _ _ _ _ _ _ DescriptorChecked Offset Extents Strides Range);cbn [bind_execution];
    unfold record_store;rewrite Lookup;cbn [bind_execution];eexists;reflexivity. }
  destruct Traced as [event Traced];pose proof(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Traced)
    as [_ [Effect [Owner [Allocation [EventWidth [Value Resolve]]]]]].
  rewrite Width in EventWidth;rewrite(resolve_rank_one_access _ _ _ _ _ _ DescriptorChecked Offset Extents Strides Range)in Resolve.
  rewrite Width in Resolve;cbn [storage_bytes]in Resolve;inversion Resolve;subst.
  destruct(actual_write_initializes_word _ _ _ _ Effect EventWidth)as [raw[Raw Ready]].
  rewrite Value in Raw;inversion Raw;subst raw.
  change(4*index=event_offset event)in H0.
  exists final,event;repeat split;try assumption.
  - symmetry;exact H0.
  - rewrite <-H0,Allocation in Ready;exact Ready.
Qed.

Theorem scoped_rank_one_initialized_word_read_total : forall iw cfg ctx memory view allocation extent index raw,
  admit_descriptor iw cfg memory view=Returned tt ->memory(view_allocation view)=Some allocation ->
  view_element view=Store32 ->view_offset view=0 ->view_extents view=[extent] ->view_strides view=[1] ->
  allocation_live allocation=true ->domain_visible ctx(allocation_domain allocation) ->allocation_readable allocation=true ->
  config_alignment cfg Store32=4 ->allocation_base allocation mod 4=0 ->0<=index<extent ->
  initialized_word cfg memory(view_allocation view)(4*index)raw ->value_well_formed iw(Bits(Integer W32)raw) ->
  exists event,traced_memref_load iw cfg ctx memory view[Bits Index index]=Returned(make_bits iw(Integer W32)raw,event) /\
    event_owner event=ctx /\event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
  intros iw cfg ctx memory view allocation extent index raw DescriptorChecked Lookup Width Offset Extents Strides Live Visible Readable
    Alignment Base Range [written[Written Initialized]] Wellformed.
  rewrite Lookup in Written;inversion Written;subst written.
  pose proof(scoped_rank_one_byte_access iw cfg ctx memory view allocation extent index ReadAccess DescriptorChecked Lookup Offset Extents Strides Live Visible
    Readable ltac:(rewrite Width;exact Alignment)ltac:(rewrite Width;exact Base)Range)as Accessible.
  destruct(admit_descriptor_sound _ _ _ _ DescriptorChecked)as [_[actual[Actual[Valid _]]]].
  rewrite Lookup in Actual;inversion Actual;subst actual.
  assert(Loaded:eval_memref_load iw cfg ctx memory view[Bits Index index]=Returned(make_bits iw(Integer W32)raw)).
  { unfold eval_memref_load;rewrite DescriptorChecked,(resolve_rank_one_access _ _ _ _ _ _ DescriptorChecked Offset Extents Strides Range).
    cbn [bind_execution];unfold eval_byte_load;rewrite Lookup,(proj2(allocation_validb_spec _ _)Valid),Accessible,Width.
    replace(Z.of_nat(storage_bytes Store32)*index)with(4*index)by reflexivity.
    replace(storage_bytes Store32)with 4%nat by reflexivity.
    rewrite Initialized;cbn [bind_execution];rewrite(decode_encode_integer iw(config_byte_order cfg)Store32 raw Wellformed);reflexivity. }
  assert(Traced:exists event,traced_memref_load iw cfg ctx memory view[Bits Index index]=Returned(make_bits iw(Integer W32)raw,event)).
  { unfold traced_memref_load;rewrite Loaded;cbn [bind_execution];
    rewrite(resolve_rank_one_access _ _ _ _ _ _ DescriptorChecked Offset Extents Strides Range);cbn [bind_execution];
    unfold record_load;rewrite Lookup,Width.
    replace(Z.of_nat(storage_bytes Store32)*index)with(4*index)by reflexivity.
    replace(storage_bytes Store32)with 4%nat by reflexivity.
    rewrite Initialized;cbn [bind_execution];eexists;reflexivity. }
  destruct Traced as [event Traced];pose proof(traced_memref_load_faithful _ _ _ _ _ _ _ _ Traced)
    as [_[_[Owner[Allocation[EventWidth[_ Resolve]]]]]].
  rewrite(resolve_rank_one_access _ _ _ _ _ _ DescriptorChecked Offset Extents Strides Range),Width in Resolve;
    cbn [storage_bytes]in Resolve;injection Resolve as EventOffset.
  exists event;repeat split;try assumption.
  - rewrite EventWidth;exact Width.
  - symmetry;exact EventOffset.
Qed.

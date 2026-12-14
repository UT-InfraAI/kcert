(** * Generic access facts for static rank-one integer buffers.
    Permissions and initialization come from the caller contract.
    Serial stores preserve these facts even when caller views alias. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts.
Import ListNotations.
Open Scope Z_scope.

Lemma storage_bytes_positive : forall width,0<Z.of_nat (storage_bytes width).
Proof. destruct width;cbn;lia. Qed.
Lemma index_half_modulus : forall iw,0<scalar_half iw Index<scalar_modulus iw Index.
Proof. destruct iw;vm_compute;auto. Qed.
Lemma signed_nonnegative_canonical : forall iw bits,
  value_well_formed iw (Bits Index bits) -> 0<=signed_bits iw Index bits -> signed_bits iw Index bits=bits.
Proof.
  intros iw bits Hvalid Hpositive;unfold value_well_formed in Hvalid.
  unfold signed_bits in *;rewrite (normalize_bits_small iw Index bits Hvalid) in *.
  destruct (bits>=?scalar_half iw Index) eqn:E;[|reflexivity].
  apply Z.geb_le in E;lia.
Qed.
Lemma signed_nonnegative_index : forall iw bits,
  0<=bits<scalar_half iw Index -> signed_bits iw Index bits=bits.
Proof.
  intros iw bits Hrange;pose proof (index_half_modulus iw) as Hwidth.
  unfold signed_bits;rewrite normalize_bits_small by lia.
  destruct (bits>=?scalar_half iw Index) eqn:E;[apply Z.geb_le in E;lia|reflexivity].
Qed.

Theorem resolve_rank_one_access : forall iw cfg memory view extent index,
  admit_descriptor iw cfg memory view=Returned tt ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] -> 0<=index<extent ->
  resolve_memref_access iw view [Bits Index index]=
    Returned (Z.of_nat (storage_bytes (view_element view))*index).
Proof.
  intros iw cfg memory view extent index Hadmit Ho He Hs Hi.
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [[_ [_ [Hext _]]] _].
  rewrite He in Hext;inversion Hext as [|? ? Hextent _];subst.
  unfold nonnegative_index in Hextent.
  assert (Hindex:value_wfb iw (Bits Index index)=true).
  { apply value_wfb_spec;unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hbound:indices_check [extent] [index]=true).
  { change ((0<=?index) && (index<?extent) && true=true).
    rewrite (proj2 (Z.leb_le 0 index) ltac:(lia)),(proj2 (Z.ltb_lt index extent) ltac:(lia));reflexivity. }
  assert (Hrepresentable:nonnegative_indexb iw index=true) by (apply nonnegative_indexb_spec;unfold nonnegative_index;lia).
  unfold resolve_memref_access;cbn [decode_indices];rewrite Hindex;cbn;rewrite He,Hbound,Hs,Ho.
  cbn [dot_indices];replace (0+(index*1+0)) with index by ring;rewrite Hrepresentable.
  unfold memref_byte_offset;rewrite Ho,Hs;cbn [dot_indices];f_equal;ring.
Qed.

Theorem rank_one_byte_access : forall iw cfg ctx memory view allocation extent index mode,
  admit_descriptor iw cfg memory view=Returned tt -> memory (view_allocation view)=Some allocation ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] ->
  allocation_live allocation=true -> allocation_domain allocation=GlobalDomain ->
  access_permission mode allocation=true ->
  config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view)) ->
  allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0 ->
  0<=index<extent ->
  byte_access_check cfg ctx mode allocation (Z.of_nat (storage_bytes (view_element view))*index) (view_element view)=true.
Proof.
  intros iw cfg ctx memory view allocation extent index mode Hadmit Ha Ho He Hs Hl Hd Hp Halign Hbase Hi.
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Hother [_ [_ [_ Hend]]]]]].
  rewrite Ha in Hother;inversion Hother;subst other.
  unfold view_byte_end,view_last_element,view_empty in Hend;rewrite He,Hs,Ho in Hend.
  cbn [existsb view_span] in Hend.
  assert (Hnonzero:(extent=?0)=false) by (apply Z.eqb_neq;lia).
  rewrite Hnonzero in Hend;cbn in Hend.
  pose proof (storage_bytes_positive (view_element view)) as Hwidth.
  apply byte_access_check_spec;unfold byte_access_valid;rewrite Hl,Hd,Hp,Halign;repeat split;try exact I;try reflexivity;try nia.
  rewrite Z.add_mod by lia;rewrite Hbase,Z.mul_mod by lia;rewrite Z.mod_same by lia;reflexivity.
Qed.

Theorem rank_one_read_total : forall iw cfg ctx memory view allocation extent count index,
  admit_descriptor iw cfg memory view=Returned tt -> memory (view_allocation view)=Some allocation ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] ->
  allocation_live allocation=true -> allocation_domain allocation=GlobalDomain -> allocation_readable allocation=true ->
  config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view)) ->
  allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0 ->
  initialized_bytes allocation 0 (Z.of_nat (storage_bytes (view_element view))*count) ->
  0<=index<extent -> index<count ->
  exists bits,eval_memref_load iw cfg ctx memory view [Bits Index index]=
    Returned (make_bits iw (storage_type (view_element view)) bits).
Proof.
  intros iw cfg ctx memory view allocation extent count index Hadmit Ha Ho He Hs Hl Hd Hp Halign Hbase Hinit Hi Hcount.
  pose proof (rank_one_byte_access iw cfg ctx memory view allocation extent index ReadAccess Hadmit Ha Ho He Hs Hl Hd Hp Halign Hbase Hi) as Haccess.
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Hother [Hvalid _]]]].
  rewrite Ha in Hother;inversion Hother;subst other.
  pose proof (storage_bytes_positive (view_element view)) as Hwidth.
  destruct (initialized_bytes_readable (storage_bytes (view_element view)) allocation 0
    (Z.of_nat (storage_bytes (view_element view))*count) (Z.of_nat (storage_bytes (view_element view))*index)
    Hinit ltac:(nia) ltac:(nia)) as [bytes Eread].
  unfold eval_memref_load;rewrite Hadmit,(resolve_rank_one_access _ _ _ _ _ _ Hadmit Ho He Hs Hi).
  cbn [bind_execution];unfold eval_byte_load;rewrite Ha,(proj2 (allocation_validb_spec _ _) Hvalid),Haccess,Eread.
  cbn [bind_execution];eexists;reflexivity.
Qed.

Theorem rank_one_write_total : forall iw cfg ctx memory view allocation extent index bits,
  admit_descriptor iw cfg memory view=Returned tt -> memory (view_allocation view)=Some allocation ->
  view_offset view=0 -> view_extents view=[extent] -> view_strides view=[1] ->
  allocation_live allocation=true -> allocation_domain allocation=GlobalDomain -> allocation_writable allocation=true ->
  config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view)) ->
  allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0 ->
  0<=index<extent -> value_well_formed iw (Bits (storage_type (view_element view)) bits) ->
  exists final,eval_memref_store iw cfg ctx memory view [Bits Index index]
    (Bits (storage_type (view_element view)) bits)=Returned final /\ memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory view allocation extent index bits Hadmit Ha Ho He Hs Hl Hd Hp Halign Hbase Hi Hbits.
  pose proof (rank_one_byte_access iw cfg ctx memory view allocation extent index WriteAccess Hadmit Ha Ho He Hs Hl Hd Hp Halign Hbase Hi) as Haccess.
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

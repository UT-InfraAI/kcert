(** * Exact FP32 byte execution for the fixed-shape ReLU family. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingValue FloatingCompute FloatingConversions FloatingOps RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref
  LaunchContext KernelArguments FiniteMemory ThreadStep ThreadCorrespondence FixedViews SingleThread
  Interleaving Barrier AccessEvents Trace MemoryEquivalence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans Model.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition relu_model_state storage raw (memory:byte_memory) : Prop :=
  memory 0%nat=Some (relu_input_allocation storage raw) /\
  (exists cells,memory 1%nat=Some (with_cells (relu_output_allocation storage) cells)) /\
  forall id,(1<id)%nat->memory id=None.
Lemma relu_initial_memory_state : forall storage raw,relu_model_state storage raw (relu_memory storage raw).
Proof. intros;split;[reflexivity|];split;[exists (relu_output_initial_cells storage);reflexivity|]. intros [|[|id]] H;try lia;reflexivity. Qed.
Lemma relu_input_byte_lookup : forall raw index byte,
  0<=index<relu_count -> (byte<4)%nat ->
  relu_input_cells raw (4*index+Z.of_nat byte)=
  nth_error (encode_integer LittleEndian Store32 (raw index)) byte.
Proof.
  intros raw index byte Hi Hb.
  assert (Eb:(0<=?4*index+Z.of_nat byte)&&(4*index+Z.of_nat byte<?4*relu_count)=true).
  { apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
  assert (Ed:(4*index+Z.of_nat byte)/4=index).
  { replace (4*index+Z.of_nat byte) with (Z.of_nat byte+index*4) by ring;
    rewrite Z.div_add by lia;rewrite Z.div_small by lia;lia. }
  assert (Em:(4*index+Z.of_nat byte) mod 4=Z.of_nat byte).
  { replace (4*index+Z.of_nat byte) with (Z.of_nat byte+index*4) by ring;
    rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  unfold relu_input_cells;rewrite Eb,Ed,Em,Nat2Z.id;reflexivity.
Qed.

Lemma relu_input_bytes_read : forall raw index,0<=index<relu_count ->
  read_bytes (relu_input_cells raw) (4*index) 4=Returned (encode_integer LittleEndian Store32 (raw index)).
Proof.
  intros raw index Hi.
  change (read_bytes (relu_input_cells raw) (4*index) (storage_bytes Store32)=Returned (encode_integer LittleEndian Store32 (raw index))).
  rewrite <- (encode_integer_length LittleEndian Store32 (raw index)).
  apply read_bytes_from_lookup;[apply encode_integer_valid|].
  intros k value Ek;assert (Hk:(k<4)%nat).
  { assert (Hl:(k<List.length (encode_integer LittleEndian Store32 (raw index)))%nat)
      by (apply nth_error_Some;rewrite Ek;discriminate).
    rewrite encode_integer_length in Hl;exact Hl. }
  rewrite relu_input_byte_lookup by assumption;exact Ek.
Qed.
Lemma relu_index_bits_exact : forall index,0<=index<=relu_count -> make_bits Index64 Index index=Bits Index index.
Proof.
  intros;unfold make_bits,normalize_bits;cbn [scalar_modulus scalar_bits index_bits];
  rewrite Z.mod_small;[reflexivity|change (0<=index<18446744073709551616);unfold relu_count in *;lia].
Qed.
Lemma relu_input_allocation_valid : forall storage raw,relu_storage_header_valid storage ->
  allocation_validb a100_byte_memory_config (relu_input_allocation storage raw)=true.
Proof.
  intros storage raw H;apply allocation_validb_spec.
  change (0<=relu_input_base storage /\ 0<=4*relu_count /\ relu_input_base storage+4*relu_count<=18446744073709551616).
  unfold relu_storage_header_valid in H;unfold relu_count in *;repeat split;lia.
Qed.
Lemma relu_output_allocation_valid : forall storage cells,relu_storage_header_valid storage ->
  allocation_validb a100_byte_memory_config (with_cells (relu_output_allocation storage) cells)=true.
Proof.
  intros storage cells H;apply allocation_validb_spec.
  change (0<=relu_output_base storage /\ 0<=relu_output_size storage /\
    relu_output_base storage+relu_output_size storage<=18446744073709551616).
  unfold relu_storage_header_valid in H;unfold relu_count in *;repeat split;lia.
Qed.
Lemma relu_input_descriptor_admitted : forall storage raw memory,
  relu_model_state storage raw memory -> relu_storage_header_valid storage ->
  admit_descriptor Index64 a100_byte_memory_config memory (relu_view 0)=Returned tt.
Proof.
  intros storage raw memory [Hi Hrest] Hv;unfold admit_descriptor;
    cbn [relu_view descriptor_shape_check view_extents view_strides view_offset view_allocation view_element view_space];rewrite Hi.
  rewrite relu_input_allocation_valid by exact Hv;reflexivity.
Qed.
Lemma relu_output_descriptor_admitted : forall storage raw memory,
  relu_model_state storage raw memory -> relu_storage_header_valid storage ->
  admit_descriptor Index64 a100_byte_memory_config memory (relu_view 1)=Returned tt.
Proof.
  intros storage raw memory [Hi [[cells Ho] Hrest]] Hv;unfold admit_descriptor;
    cbn [relu_view descriptor_shape_check view_extents view_strides view_offset view_allocation view_element view_space];rewrite Ho.
  rewrite relu_output_allocation_valid by exact Hv.
  assert (Esize:(4*relu_count<=?relu_output_size storage)=true)
    by (apply Z.leb_le;unfold relu_storage_header_valid in Hv;tauto).
  change ((if (4*relu_count<=?relu_output_size storage) then Returned tt
    else Undefined "memref layout or allocation bounds")=Returned tt).
  rewrite Esize;reflexivity.
Qed.
Lemma relu_access_resolved : forall allocation index,0<=index<relu_count ->
  resolve_memref_access Index64 (relu_view allocation) [Bits Index index]=Returned (4*index).
Proof.
  intros allocation index Hi;unfold resolve_memref_access.
  change ((match (if (0<=?index)&&(index<?18446744073709551616) then Some [index] else None) with
    |Some indices=>if indices_check [relu_count] indices then
      if nonnegative_indexb Index64 (dot_indices indices [1]) then Returned (4*dot_indices indices [1])
      else Undefined "memref index arithmetic overflow"
      else Undefined "memref index out of bounds"
    |None=>Unsupported "memref index binding" end)=Returned (4*index)).
  assert (E0:(0<=?index)=true) by (apply Z.leb_le;lia).
  assert (E64:(index<?18446744073709551616)=true) by (apply Z.ltb_lt;unfold relu_count in *;lia).
  assert (En:(index<?relu_count)=true) by (apply Z.ltb_lt;lia).
  rewrite E0,E64;cbn [andb indices_check];rewrite E0,En;cbn [andb dot_indices].
  rewrite Z.mul_1_r,Z.add_0_r.
  assert (Eh:nonnegative_indexb Index64 index=true).
  { apply nonnegative_indexb_spec;change (0<=index<9223372036854775808);unfold relu_count in *;lia. }
  rewrite Eh;reflexivity.
Qed.
Lemma relu_read_container : forall storage raw memory context index,
  relu_model_state storage raw memory -> relu_storage_header_valid storage ->
  relu_raw_input_valid raw -> 0<=index<relu_count ->
  eval_memref_load Index64 a100_byte_memory_config context memory (relu_view 0) [Bits Index index]=
    Returned (Bits (Integer W32) (raw index)).
Proof.
  intros storage raw memory context index Hm Hv Hr Hi.
  unfold eval_memref_load;rewrite (relu_input_descriptor_admitted storage raw memory Hm Hv).
  cbn [bind_execution];rewrite relu_access_resolved by exact Hi;cbn [bind_execution].
  destruct Hm as [Hinput Hrest];unfold eval_byte_load;cbn [relu_view view_allocation view_element];rewrite Hinput.
  rewrite relu_input_allocation_valid by exact Hv.
  assert (Ea:byte_access_check a100_byte_memory_config context ReadAccess (relu_input_allocation storage raw) (4*index) Store32=true).
  { apply byte_access_check_spec.
    change (true=true /\ True /\ true=true /\ 0<=4*index /\ 4*index+4<=4*relu_count /\ 0<4 /\ (relu_input_base storage+4*index) mod 4=0).
    repeat split;try reflexivity;try exact I;try lia.
    unfold relu_storage_header_valid in Hv;rewrite Z.add_mod by lia.
    replace (4*index) with (index*4) by ring;rewrite Z.mod_mul by lia.
    assert (Ebase:relu_input_base storage mod 4=0) by tauto;rewrite Ebase;reflexivity. }
  rewrite Ea;change (bind_execution (read_bytes (relu_input_cells raw) (4*index) 4)
    (fun bs=>Returned (make_bits Index64 (Integer W32) (decode_integer LittleEndian bs)))=
    Returned (Bits (Integer W32) (raw index))).
  rewrite relu_input_bytes_read by exact Hi;cbn [bind_execution].
  rewrite (decode_encode_integer Index64 LittleEndian Store32 (raw index)).
  - unfold make_bits,normalize_bits;rewrite Z.mod_small;[reflexivity|exact (Hr index Hi)].
  - exact (Hr index Hi).
Qed.
Lemma relu_load_value : forall storage raw memory context index,
  relu_model_state storage raw memory -> relu_storage_header_valid storage ->
  relu_raw_input_valid raw -> 0<=index<relu_count ->
  eval_runtime_memref_load Index64 a100_byte_memory_config context memory
    (FloatingMemrefBinding Binary32 (relu_view 0)) [Bits Index index]=
    Returned (FloatingBinding (FloatBits Binary32 (raw index))).
Proof.
  intros storage raw memory context index Hm Hv Hr Hi;rewrite runtime_floating_load_compatibility.
  assert (Et:eval_typed_memref_load Index64 a100_byte_memory_config context memory
    {|typed_view_kind:=FloatingStorage Binary32;typed_view_layout:=relu_view 0|} [Bits Index index]=
    Returned {|typed_storage_kind:=FloatingStorage Binary32;typed_storage_bits:=raw index|}).
  { apply typed_memref_load_spec;split;[reflexivity|];split;[reflexivity|].
    apply relu_read_container with storage;assumption. }
  rewrite Et;reflexivity.
Qed.
Definition relu_store_memory memory index raw := match memory 1%nat with
  |Some allocation=>replace_allocation memory 1 (with_cells allocation
    (write_bytes (allocation_cells allocation) (4*index) (encode_integer LittleEndian Store32 raw)))
  |None=>memory end.
Lemma relu_store_container : forall storage input memory context index raw,
  relu_model_state storage input memory -> relu_storage_header_valid storage ->
  floating_raw_valid Binary32 raw -> 0<=index<relu_count ->
  eval_memref_store Index64 a100_byte_memory_config context memory (relu_view 1) [Bits Index index]
    (Bits (Integer W32) raw)=Returned (relu_store_memory memory index raw).
Proof.
  intros storage input memory context index raw Hm Hv Hr Hi.
  unfold eval_memref_store;rewrite (relu_output_descriptor_admitted storage input memory Hm Hv).
  cbn [bind_execution];rewrite relu_access_resolved by exact Hi;cbn [bind_execution].
  assert (Ev:value_wfb Index64 (Bits (Integer W32) raw)=true) by (apply value_wfb_spec;exact Hr).
  unfold eval_byte_store;cbn [scalar_type_eqb storage_type storage_integer integer_width_eqb];rewrite Ev;cbn [andb].
  destruct Hm as [Hinput [[cells Houtput] Hother]];cbn [relu_view view_allocation view_element];rewrite Houtput.
  rewrite relu_output_allocation_valid by exact Hv.
  assert (Ea:byte_access_check a100_byte_memory_config context WriteAccess (with_cells (relu_output_allocation storage) cells) (4*index) Store32=true).
  { apply byte_access_check_spec.
    change (true=true /\ True /\ true=true /\ 0<=4*index /\ 4*index+4<=relu_output_size storage /\ 0<4 /\
      (relu_output_base storage+4*index) mod 4=0).
    unfold relu_storage_header_valid in Hv;repeat split;try reflexivity;try exact I;try lia.
    rewrite Z.add_mod by lia;replace (4*index) with (index*4) by ring;rewrite Z.mod_mul by lia.
    assert (Ebase:relu_output_base storage mod 4=0) by tauto;rewrite Ebase;reflexivity. }
  rewrite Ea;unfold relu_store_memory;rewrite Houtput;reflexivity.
Qed.
Lemma relu_store_value : forall storage input memory context index raw,
  relu_model_state storage input memory -> relu_storage_header_valid storage ->
  floating_raw_valid Binary32 raw -> 0<=index<relu_count ->
  eval_runtime_memref_store Index64 a100_byte_memory_config context memory
    (FloatingMemrefBinding Binary32 (relu_view 1)) [Bits Index index]
    (FloatingBinding (FloatBits Binary32 raw))=Returned (relu_store_memory memory index raw).
Proof.
  intros;rewrite runtime_floating_store_compatibility;[|reflexivity|exact H1].
  apply typed_memref_store_spec;split;[reflexivity|];split;[reflexivity|];split;[exact H1|].
  apply relu_store_container with storage input;assumption.
Qed.
Lemma relu_store_state : forall storage input memory index raw,
  relu_model_state storage input memory -> relu_model_state storage input (relu_store_memory memory index raw).
Proof.
  intros storage input memory index raw [Hi [[cells Ho] Hother]];unfold relu_store_memory;rewrite Ho.
  split;[rewrite replace_allocation_other by lia;exact Hi|];split.
  - exists (write_bytes cells (4*index) (encode_integer LittleEndian Store32 raw));rewrite replace_allocation_same;reflexivity.
  - intros id H;rewrite replace_allocation_other by lia;apply Hother;exact H.
Qed.
Lemma relu_store_frame : forall storage input memory index raw id,
  relu_model_state storage input memory -> id<>1%nat -> relu_store_memory memory index raw id=memory id.
Proof.
  intros storage input memory index raw id [Hi [[cells Ho] Hother]] H;unfold relu_store_memory;rewrite Ho.
  apply replace_allocation_other;exact H.
Qed.
Lemma relu_store_cells : forall memory storage cells index raw,
  memory 1%nat=Some (with_cells (relu_output_allocation storage) cells) ->
  relu_store_memory memory index raw 1%nat=Some (with_cells (relu_output_allocation storage)
    (write_bytes cells (4*index) (encode_integer LittleEndian Store32 raw))).
Proof. intros;unfold relu_store_memory;rewrite H;rewrite replace_allocation_same;reflexivity. Qed.
Lemma relu_encoded_write_at : forall cells index raw byte,
  (byte<4)%nat -> write_bytes cells (4*index) (encode_integer LittleEndian Store32 raw) (4*index+Z.of_nat byte)=
    nth_error (encode_integer LittleEndian Store32 raw) byte.
Proof.
  intros cells index raw byte Hbyte;unfold write_bytes.
  assert (Elo:(4*index<=?4*index+Z.of_nat byte)=true) by (apply Z.leb_le;lia).
  assert (Ehi:(4*index+Z.of_nat byte<?4*index+Z.of_nat (List.length (encode_integer LittleEndian Store32 raw)))=true).
  { rewrite encode_integer_length;apply Z.ltb_lt;cbn;lia. }
  rewrite Elo,Ehi;cbn [andb];replace (4*index+Z.of_nat byte-4*index) with (Z.of_nat byte) by lia;
    rewrite Nat2Z.id;reflexivity.
Qed.
Lemma relu_store_bytes_frame : forall cells index raw address,
  address<4*index \/4*index+4<=address ->
  write_bytes cells (4*index) (encode_integer LittleEndian Store32 raw) address=cells address.
Proof. intros;apply write_bytes_frame;rewrite encode_integer_length;exact H. Qed.

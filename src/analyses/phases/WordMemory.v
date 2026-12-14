(** * Word-level view of FP32 storage for phase runs.
    A ready flat view stays ready under any memory with the same headers, so
    every phase of a run can use the view facts of the initial memory. Words are
    read and written four bytes at a time; an access event depends only on the
    allocation's domain and base. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes RuntimeMemory Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ViewAccess.
Import ListNotations.
Open Scope Z_scope.

Definition word_event owner mode id domain base position value bytes : byte_access_event :=
  {|event_owner:=owner;event_mode:=mode;event_allocation:=id;event_domain:=domain;event_base:=base;
    event_offset:=4*position;event_width:=Store32;event_value:=value;event_bytes:=bytes|}.
Lemma access_event_word : forall owner mode id allocation position value bytes,
  access_event owner mode id allocation (4*position) Store32 value bytes=
  word_event owner mode id (allocation_domain allocation) (allocation_base allocation) position value bytes.
Proof. reflexivity. Qed.

Definition word_at (memory:byte_memory) id position bytes :=
  exists allocation,memory id=Some allocation /\ read_bytes (allocation_cells allocation) (4*position) 4=Returned bytes.
Definition store_word (memory:byte_memory) id position bytes : byte_memory :=
  match memory id with
  | Some allocation=>replace_allocation memory id (with_cells allocation (write_bytes (allocation_cells allocation) (4*position) bytes))
  | None=>memory end.

Definition view_at iw cfg owner mode memory descriptor extent domain base :=
  exists allocation,view_ready iw cfg owner mode memory descriptor extent allocation /\
    allocation_domain allocation=domain /\ allocation_base allocation=base.

Lemma header_fields : forall a b,allocation_header a=allocation_header b ->
  allocation_domain a=allocation_domain b /\ allocation_base a=allocation_base b /\ allocation_size a=allocation_size b /\
  allocation_live a=allocation_live b /\ allocation_readable a=allocation_readable b /\ allocation_writable a=allocation_writable b.
Proof. intros a b Same;unfold allocation_header in Same;injection Same;intros;repeat split;assumption. Qed.

Theorem view_at_headers : forall iw cfg owner mode memory other descriptor extent domain base,
  view_at iw cfg owner mode memory descriptor extent domain base -> memory_headers_equal memory other ->
  view_at iw cfg owner mode other descriptor extent domain base.
Proof.
  intros iw cfg owner mode memory other descriptor extent domain base [allocation [Ready [Domain Base]]] Headers.
  pose proof (Headers (view_allocation descriptor)) as Header;rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Header.
  destruct (other (view_allocation descriptor)) as [actual|] eqn:Found;cbn [option_map] in Header;[|discriminate].
  assert (Same:allocation_header allocation=allocation_header actual) by congruence;destruct (header_fields _ _ Same) as [D [B [S [L [R W]]]]].
  exists actual;split;[|split;congruence].
  destruct Ready as [Flat DescriptorOk Found0 Live Visible Permission Alignment Aligned Extent];split;try assumption;try congruence.
  - unfold admit_descriptor in *;destruct (descriptor_shape_check iw descriptor);[|discriminate].
    rewrite Found0 in DescriptorOk;rewrite Found.
    replace (allocation_validb cfg actual) with (allocation_validb cfg allocation) by (unfold allocation_validb;rewrite D,B,S;reflexivity).
    replace (descriptor_allocation_check iw actual descriptor) with (descriptor_allocation_check iw allocation descriptor)
      by (unfold descriptor_allocation_check;rewrite D,S;reflexivity).
    exact DescriptorOk.
  - unfold access_permission in *;destruct mode;congruence.
Qed.

Lemma store_word_headers : forall memory id position bytes,memory_headers_equal memory (store_word memory id position bytes).
Proof.
  intros memory id position bytes other;unfold store_word.
  destruct (memory id) as [allocation|] eqn:Found;[|reflexivity].
  destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite replace_allocation_same,Found;reflexivity.
  - rewrite replace_allocation_other by exact Different;reflexivity.
Qed.

Lemma read_bytes_write_outside : forall count cells offset bytes position,
  position+Z.of_nat count<=offset \/ offset+Z.of_nat (length bytes)<=position ->
  read_bytes (write_bytes cells offset bytes) position count=read_bytes cells position count.
Proof.
  induction count as [|count IH];intros cells offset bytes position Outside;[reflexivity|].
  cbn [read_bytes];rewrite write_bytes_frame by lia;rewrite IH by lia;reflexivity.
Qed.
Lemma read_bytes_write_same : forall bytes cells offset,Forall byte_valid bytes ->
  read_bytes (write_bytes cells offset bytes) offset (length bytes)=Returned bytes.
Proof.
  intros bytes cells offset Valid.
  assert (General:forall done,(done<=length bytes)%nat ->
    read_bytes (write_bytes cells offset bytes) (offset+Z.of_nat done) (length bytes-done)=Returned (skipn done bytes)).
  { intros done Below;remember (length bytes-done)%nat as left eqn:Left;revert done Below Left.
    induction left as [|left IH];intros done Below Left.
    - assert (done=length bytes) by lia;subst done;rewrite skipn_all;reflexivity.
    - assert (Inside:(done<length bytes)%nat) by lia.
      destruct (nth_error bytes done) as [byte|] eqn:Byte;[|apply nth_error_None in Byte;lia].
      cbn [read_bytes];rewrite (write_bytes_at cells offset bytes done byte Byte).
      assert (Valid_byte:byte_valid byte) by (eapply Forall_forall;[exact Valid|eapply nth_error_In;exact Byte]).
      replace (byte_validb byte) with true by (symmetry;unfold byte_validb,byte_valid in *;
        rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;lia).
      replace (offset+Z.of_nat done+1) with (offset+Z.of_nat (S done)) by lia.
      rewrite (IH (S done) ltac:(lia) ltac:(lia));cbn [bind_execution].
      clear -Byte;revert bytes Byte;induction done as [|done IH];intros [|head tail] Byte;cbn in Byte;try discriminate.
      + injection Byte as ->;reflexivity.
      + cbn [skipn];apply IH;exact Byte. }
  specialize (General 0%nat ltac:(lia));rewrite Nat.sub_0_r,Z.add_0_r in General;exact General.
Qed.

Lemma word_at_store_same : forall memory id position bytes,memory id<>None -> length bytes=4%nat -> Forall byte_valid bytes ->
  word_at (store_word memory id position bytes) id position bytes.
Proof.
  intros memory id position bytes Present Length Valid;unfold store_word,word_at.
  destruct (memory id) as [allocation|];[|contradiction].
  eexists;rewrite replace_allocation_same;split;[reflexivity|cbn [with_cells allocation_cells]].
  rewrite <-Length;apply read_bytes_write_same;exact Valid.
Qed.
Lemma word_at_store_other : forall memory id position bytes other other_position other_bytes,
  length bytes=4%nat -> (other<>id \/ other_position<>position) ->
  word_at memory other other_position other_bytes -> word_at (store_word memory id position bytes) other other_position other_bytes.
Proof.
  intros memory id position bytes other other_position other_bytes Length Distinct [allocation [Found Read]].
  unfold store_word,word_at;destruct (memory id) as [stored|] eqn:Stored;[|exists allocation;split;assumption].
  destruct (Nat.eq_dec other id) as [->|Different].
  - rewrite Found in Stored;injection Stored as ->.
    eexists;rewrite replace_allocation_same;split;[reflexivity|cbn [with_cells allocation_cells]].
    rewrite read_bytes_write_outside;[exact Read|rewrite Length;destruct Distinct as [Same|Apart];[contradiction|];
      destruct (Z.lt_total other_position position) as [Less|[Equal|Greater]];[left;lia|contradiction|right;lia]].
  - exists allocation;rewrite replace_allocation_other by exact Different;split;assumption.
Qed.
Lemma word_at_headers_present : forall memory id position bytes,word_at memory id position bytes -> memory id<>None.
Proof. intros memory id position bytes [allocation [Found _]];rewrite Found;discriminate. Qed.

(** ** Values stored as words *)
Lemma store_bytes_shape : forall cfg raw,length (flat_store_bytes cfg raw)=4%nat /\ Forall byte_valid (flat_store_bytes cfg raw).
Proof.
  intros cfg raw;unfold flat_store_bytes,encode_integer;split.
  - destruct (config_byte_order cfg);[|rewrite length_rev];apply encode_little_length.
  - apply encode_integer_valid.
Qed.
Lemma load_stored_raw : forall cfg raw,0<=raw<2^32 ->
  flat_load_binding Index64 cfg (flat_store_bytes cfg raw)=FloatingBinding (FloatBits Binary32 raw) /\
  flat_load_value Index64 cfg (flat_store_bytes cfg raw)=Bits (Integer W32) raw.
Proof.
  intros cfg raw Range;unfold flat_load_binding,flat_load_value,flat_store_bytes,make_bits.
  rewrite (decode_encode_integer Index64) by (cbn;exact Range).
  unfold normalize_bits;change (scalar_modulus Index64 (storage_type Store32)) with (2^32);rewrite Z.mod_small by exact Range.
  split;reflexivity.
Qed.

(** ** Segment steps over words *)
Section Segments.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).

Theorem segment_word_load : forall expected types result view index rest env memory descriptor extent domain base position bytes local,
  view_at Index64 cfg owner ReadAccess memory descriptor extent domain base -> 0<=position<extent ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  word_at memory (view_allocation descriptor) position bytes ->
  bind_fresh env result (flat_load_binding Index64 cfg bytes)=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (LoadInstruction result view [index]) rest) env memory
    [Some (word_event owner ReadAccess (view_allocation descriptor) domain base position (flat_load_value Index64 cfg bytes) bytes)]
    rest local memory.
Proof.
  intros expected types result view index rest env memory descriptor extent domain base position bytes local
    [allocation [Ready [Domain Base]]] Range View Index [actual [Found Read]] Bind.
  rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found;injection Found as <-.
  rewrite <-Domain,<-Base,<-access_event_word.
  eapply segment_flat_load;eassumption.
Qed.

Theorem segment_word_store : forall expected types view value index rest env memory descriptor extent domain base position raw,
  view_at Index64 cfg owner WriteAccess memory descriptor extent domain base -> 0<=position<extent -> 0<=raw<2^32 ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  env value=Some (FloatingBinding (FloatBits Binary32 raw)) ->
  segment_run Index64 cfg context expected types (RegionDo (StoreInstruction view value [index]) rest) env memory
    [Some (word_event owner WriteAccess (view_allocation descriptor) domain base position (Bits (Integer W32) raw)
      (flat_store_bytes cfg raw))] rest env (store_word memory (view_allocation descriptor) position (flat_store_bytes cfg raw)).
Proof.
  intros expected types view value index rest env memory descriptor extent domain base position raw
    [allocation [Ready [Domain Base]]] Range Raw View Index Value.
  unfold store_word;rewrite (ready_found _ _ _ _ _ _ _ _ Ready).
  rewrite <-Domain,<-Base,<-access_event_word.
  eapply segment_flat_store;try eassumption.
  - unfold floating_raw_validb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;change (floating_capacity Binary32) with (2^32);lia.
  - unfold value_wfb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;change (scalar_modulus Index64 (Integer W32)) with (2^32);lia.
Qed.
End Segments.

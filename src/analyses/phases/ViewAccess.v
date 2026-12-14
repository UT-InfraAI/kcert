(** * Exact FP32 element accesses through flat identity views.
    A flat view has offset zero, one extent and unit stride. When its descriptor is
    admitted and the allocation permits the access, element [i] covers bytes
    [4*i, 4*i+4). Loads return the stored raw bits and stores write their encoding,
    each with one exact access event. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes RuntimeMemory Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
Import ListNotations.
Open Scope Z_scope.

Definition flat_view (descriptor:memref_descriptor) extent :=
  view_element descriptor=Store32 /\ view_offset descriptor=0 /\ view_extents descriptor=[extent] /\ view_strides descriptor=[1].

Record view_ready iw cfg (owner:access_context) mode memory descriptor extent allocation : Prop := {
  ready_flat:flat_view descriptor extent;
  ready_admitted:admit_descriptor iw cfg memory descriptor=Returned tt;
  ready_found:memory (view_allocation descriptor)=Some allocation;
  ready_live:allocation_live allocation=true;
  ready_visible:domain_visible owner (allocation_domain allocation);
  ready_permission:access_permission mode allocation=true;
  ready_alignment:config_alignment cfg Store32=4;
  ready_base:allocation_base allocation mod 4=0;
  ready_extent:4*extent<scalar_half iw Index;
}.

Lemma flat_resolve : forall iw descriptor extent index,
  flat_view descriptor extent -> 0<=index<extent -> 4*extent<scalar_half iw Index ->
  resolve_memref_access iw descriptor [Bits Index index]=Returned (4*index).
Proof.
  intros iw descriptor extent index [Element [Offset [Extents Strides]]] Range Half.
  assert (Positive:0<scalar_half iw Index) by lia.
  assert (Modulus:scalar_half iw Index<=scalar_modulus iw Index) by (unfold scalar_half,scalar_modulus;
    destruct iw;cbn;lia).
  unfold resolve_memref_access;cbn [decode_indices].
  replace (value_wfb iw (Bits Index index)) with true by (symmetry;unfold value_wfb;apply Bool.andb_true_iff;
    split;[apply Z.leb_le|apply Z.ltb_lt];lia).
  rewrite Extents,Strides,Offset;cbn [indices_check dot_indices].
  replace ((0<=?index)&&(index<?extent)&&true) with true by (symmetry;rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto).
  replace (nonnegative_indexb iw (0+(index*1+0))) with true by (symmetry;apply nonnegative_indexb_spec;unfold nonnegative_index;lia).
  unfold memref_byte_offset;rewrite Element,Offset,Strides;cbn [storage_bytes dot_indices];f_equal;change (Z.of_nat 4) with 4;lia.
Qed.

Lemma flat_bytes_inside : forall iw cfg owner mode memory descriptor extent allocation index,
  view_ready iw cfg owner mode memory descriptor extent allocation -> 0<=index<extent ->
  4*index+4<=allocation_size allocation.
Proof.
  intros iw cfg owner mode memory descriptor extent allocation index Ready Range.
  pose proof (ready_admitted _ _ _ _ _ _ _ _ Ready) as DescriptorOk;pose proof (ready_found _ _ _ _ _ _ _ _ Ready) as Found.
  destruct (ready_flat _ _ _ _ _ _ _ _ Ready) as [Element [Offset [Extents Strides]]].
  unfold admit_descriptor in DescriptorOk;destruct (descriptor_shape_check iw descriptor);[|discriminate].
  rewrite Found in DescriptorOk;destruct (allocation_validb cfg allocation);[|discriminate].
  destruct (descriptor_allocation_check iw allocation descriptor) eqn:Check;[|discriminate].
  unfold descriptor_allocation_check in Check;rewrite !Bool.andb_true_iff in Check;destruct Check as [_ Bytes].
  apply Z.leb_le in Bytes;unfold view_byte_end,view_last_element,view_empty in Bytes.
  rewrite Element,Offset,Extents,Strides in Bytes;cbn [storage_bytes existsb view_span] in Bytes.
  destruct (Z.eqb_spec extent 0) as [Zero|Nonzero];[lia|];cbn [orb] in Bytes;change (Z.of_nat 4) with 4 in Bytes;lia.
Qed.

Lemma ready_valid : forall iw cfg owner mode memory descriptor extent allocation,
  view_ready iw cfg owner mode memory descriptor extent allocation -> allocation_validb cfg allocation=true.
Proof.
  intros iw cfg owner mode memory descriptor extent allocation Ready.
  pose proof (ready_admitted _ _ _ _ _ _ _ _ Ready) as DescriptorOk;pose proof (ready_found _ _ _ _ _ _ _ _ Ready) as Found.
  unfold admit_descriptor in DescriptorOk;destruct (descriptor_shape_check iw descriptor);[|discriminate].
  rewrite Found in DescriptorOk;destruct (allocation_validb cfg allocation);[reflexivity|discriminate].
Qed.

Lemma ready_access_check : forall iw cfg owner mode memory descriptor extent allocation index,
  view_ready iw cfg owner mode memory descriptor extent allocation -> 0<=index<extent ->
  byte_access_check cfg owner mode allocation (4*index) Store32=true.
Proof.
  intros iw cfg owner mode memory descriptor extent allocation index Ready Range.
  pose proof (flat_bytes_inside _ _ _ _ _ _ _ _ index Ready Range) as Inside.
  apply byte_access_check_spec;unfold byte_access_valid;cbn [storage_bytes].
  split;[exact (ready_live _ _ _ _ _ _ _ _ Ready)|];split;[exact (ready_visible _ _ _ _ _ _ _ _ Ready)|].
  split;[exact (ready_permission _ _ _ _ _ _ _ _ Ready)|];split;[lia|];split;[lia|].
  rewrite (ready_alignment _ _ _ _ _ _ _ _ Ready);split;[lia|].
  rewrite Z.add_mod,(ready_base _ _ _ _ _ _ _ _ Ready) by lia.
  replace (4*index) with (index*4) by ring;rewrite Z.mod_mul by lia;reflexivity.
Qed.

(** ** Loads *)
Definition flat_load_value iw cfg bytes :=
  make_bits iw (storage_type Store32) (decode_integer (config_byte_order cfg) bytes).
Definition flat_load_binding iw cfg bytes :=
  FloatingBinding (FloatBits Binary32 (normalize_bits iw (storage_type Store32) (decode_integer (config_byte_order cfg) bytes))).

Theorem flat_traced_load : forall iw cfg owner memory descriptor extent allocation index bytes,
  view_ready iw cfg owner ReadAccess memory descriptor extent allocation -> 0<=index<extent ->
  read_bytes (allocation_cells allocation) (4*index) 4=Returned bytes ->
  traced_runtime_memref_load iw cfg owner memory (FloatingMemrefBinding Binary32 descriptor) [Bits Index index]=
    Returned (flat_load_binding iw cfg bytes,
      access_event owner ReadAccess (view_allocation descriptor) allocation (4*index) Store32 (flat_load_value iw cfg bytes) bytes).
Proof.
  intros iw cfg owner memory descriptor extent allocation index bytes Ready Range Bytes.
  pose proof (ready_flat _ _ _ _ _ _ _ _ Ready) as Flat;destruct Flat as [Element [Offset [Extents Strides]]].
  pose proof (flat_resolve iw descriptor extent index (ready_flat _ _ _ _ _ _ _ _ Ready) Range (ready_extent _ _ _ _ _ _ _ _ Ready)) as Resolve.
  unfold traced_runtime_memref_load,runtime_view_check,runtime_view_layout,typed_view_check.
  cbn [typed_view_kind typed_view_layout storage_representation];rewrite Element;cbn [storage_eqb].
  unfold traced_memref_load,eval_memref_load;rewrite (ready_admitted _ _ _ _ _ _ _ _ Ready);cbn [bind_execution];rewrite Resolve;cbn [bind_execution].
  unfold eval_byte_load;rewrite (ready_found _ _ _ _ _ _ _ _ Ready),(ready_valid _ _ _ _ _ _ _ _ Ready),Element.
  rewrite (ready_access_check _ _ _ _ _ _ _ _ index Ready Range);cbn [storage_bytes];rewrite Bytes;cbn [bind_execution].
  unfold record_load;rewrite (ready_found _ _ _ _ _ _ _ _ Ready);cbn [storage_bytes];rewrite Bytes;cbn [bind_execution].
  unfold runtime_load_value,storage_from_container,flat_load_value,flat_load_binding,make_bits;cbn [bind_execution typed_storage_bits].
  reflexivity.
Qed.

Theorem segment_flat_load : forall iw cfg context expected types result view index rest env memory descriptor extent allocation position bytes local,
  check_execution_context iw context=Returned tt ->
  view_ready iw cfg (execution_access_context context) ReadAccess memory descriptor extent allocation -> 0<=position<extent ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  read_bytes (allocation_cells allocation) (4*position) 4=Returned bytes ->
  bind_fresh env result (flat_load_binding iw cfg bytes)=Returned local ->
  segment_run iw cfg context expected types (RegionDo (LoadInstruction result view [index]) rest) env memory
    [Some (access_event (execution_access_context context) ReadAccess (view_allocation descriptor) allocation (4*position) Store32
      (flat_load_value iw cfg bytes) bytes)] rest local memory.
Proof.
  intros iw cfg context expected types result view index rest env memory descriptor extent allocation position bytes local
    Context Ready Range View Index Bytes Bind.
  pose proof (flat_traced_load _ _ _ _ _ _ _ _ _ Ready Range Bytes) as Load.
  apply segment_primitive;[reflexivity|exact Context| |].
  - unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution].
    unfold lookup_runtime_view;rewrite View;cbn [bind_execution lookup_scalars];rewrite Index;cbn [bind_execution].
    unfold eval_runtime_memref_load,erase_access;rewrite Load;cbn [bind_execution];rewrite Bind;reflexivity.
  - intros continuation;cbn [thread_access];unfold lookup_runtime_view;rewrite View;cbn [bind_execution lookup_scalars].
    rewrite Index;cbn [bind_execution];rewrite Load;reflexivity.
Qed.

(** ** Stores *)
Definition flat_store_bytes cfg raw := encode_integer (config_byte_order cfg) Store32 raw.

Theorem flat_traced_store : forall iw cfg owner memory descriptor extent allocation index raw,
  view_ready iw cfg owner WriteAccess memory descriptor extent allocation -> 0<=index<extent ->
  floating_raw_validb Binary32 raw=true -> value_wfb iw (Bits (Integer W32) raw)=true ->
  traced_runtime_memref_store iw cfg owner memory (FloatingMemrefBinding Binary32 descriptor) [Bits Index index]
    (FloatingBinding (FloatBits Binary32 raw))=
    Returned (replace_allocation memory (view_allocation descriptor)
      (with_cells allocation (write_bytes (allocation_cells allocation) (4*index) (flat_store_bytes cfg raw))),
      access_event owner WriteAccess (view_allocation descriptor) allocation (4*index) Store32 (Bits (Integer W32) raw)
        (flat_store_bytes cfg raw)).
Proof.
  intros iw cfg owner memory descriptor extent allocation index raw Ready Range Raw Formed.
  pose proof (ready_flat _ _ _ _ _ _ _ _ Ready) as Flat;destruct Flat as [Element [Offset [Extents Strides]]].
  pose proof (flat_resolve iw descriptor extent index (ready_flat _ _ _ _ _ _ _ _ Ready) Range (ready_extent _ _ _ _ _ _ _ _ Ready)) as Resolve.
  unfold traced_runtime_memref_store,runtime_view_check,runtime_view_layout,typed_view_check.
  cbn [typed_view_kind typed_view_layout storage_representation];rewrite Element;cbn [storage_eqb].
  unfold runtime_store_value;cbn [floating_format_eqb];rewrite Raw;cbn [andb bind_execution storage_representation storage_type storage_integer].
  unfold traced_memref_store,eval_memref_store;rewrite (ready_admitted _ _ _ _ _ _ _ _ Ready);cbn [bind_execution];rewrite Resolve;cbn [bind_execution].
  unfold eval_byte_store;rewrite Element;cbn [storage_type storage_integer].
  change (storage_type Store32) with (Integer W32);rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),Formed;cbn [andb].
  rewrite (ready_found _ _ _ _ _ _ _ _ Ready),(ready_valid _ _ _ _ _ _ _ _ Ready),(ready_access_check _ _ _ _ _ _ _ _ index Ready Range).
  cbn [bind_execution];unfold record_store;rewrite (ready_found _ _ _ _ _ _ _ _ Ready);reflexivity.
Qed.

Theorem segment_flat_store : forall iw cfg context expected types view value index rest env memory descriptor extent allocation position raw,
  check_execution_context iw context=Returned tt ->
  view_ready iw cfg (execution_access_context context) WriteAccess memory descriptor extent allocation -> 0<=position<extent ->
  floating_raw_validb Binary32 raw=true -> value_wfb iw (Bits (Integer W32) raw)=true ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  env value=Some (FloatingBinding (FloatBits Binary32 raw)) ->
  segment_run iw cfg context expected types (RegionDo (StoreInstruction view value [index]) rest) env memory
    [Some (access_event (execution_access_context context) WriteAccess (view_allocation descriptor) allocation (4*position) Store32
      (Bits (Integer W32) raw) (flat_store_bytes cfg raw))] rest env
    (replace_allocation memory (view_allocation descriptor)
      (with_cells allocation (write_bytes (allocation_cells allocation) (4*position) (flat_store_bytes cfg raw)))).
Proof.
  intros iw cfg context expected types view value index rest env memory descriptor extent allocation position raw
    Context Ready Range Raw Formed View Index Value.
  pose proof (flat_traced_store _ _ _ _ _ _ _ _ _ Ready Range Raw Formed) as Store.
  apply segment_primitive;[reflexivity|exact Context| |].
  - unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution].
    unfold lookup_runtime_view;rewrite View;cbn [bind_execution];unfold lookup_binding;rewrite Value;cbn [bind_execution lookup_scalars].
    rewrite Index;cbn [bind_execution];unfold eval_runtime_memref_store,erase_access;rewrite Store;reflexivity.
  - intros continuation;cbn [thread_access];unfold lookup_runtime_view;rewrite View;cbn [bind_execution];
      unfold lookup_binding;rewrite Value;cbn [bind_execution lookup_scalars].
    rewrite Index;cbn [bind_execution];rewrite Store;reflexivity.
Qed.

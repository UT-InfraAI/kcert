(** * Leader reads from actual compiler-owned dense word publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory SequenceAdmission.
From Kcert.Spec.target Require Import Launch Visibility.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref MemoryEquivalence MemoryTotality AccessEvents FiniteMemory
  StaticScratch StaticAttributions AttributedInvocation Interleaving Barrier BlockCommutation.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction publication.BlockWordPublication publication.ScopedWordPublication.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch publication.OwnedBlockWordPublication.
Import ListNotations.
Open Scope Z_scope.
Record dense_owned_word_access iw cfg owner memory view extent : Prop := {
  dense_word_descriptor : admit_descriptor iw cfg memory view=Returned tt;
  dense_word_width : view_element view=Store32;
  dense_word_offset : view_offset view=0;
  dense_word_extents : view_extents view=[extent];
  dense_word_strides : view_strides view=[1];
  dense_word_allocation : exists allocation,memory(view_allocation view)=Some allocation /\
    allocation_live allocation=true /\allocation_readable allocation=true /\allocation_writable allocation=true /\
    domain_visible owner(allocation_domain allocation) /\allocation_base allocation mod 4=0;
  dense_word_alignment : config_alignment cfg Store32=4;
}.
Theorem owned_dense_word_access_derived : forall settings declarations caller(plan:owned_workgroup_plan settings declarations)
  (realization:owned_scratch_realization settings declarations caller) owner declaration extent memory,
  In owner(owned_workgroup_owners(settings_shape settings)) ->In declaration declarations ->
  attribution_kind_id declaration=WorkgroupAttribution ->attribution_element declaration=Store32 ->
  attribution_offset declaration=0 ->attribution_extents declaration=[extent] ->attribution_strides declaration=[1] ->
  config_alignment(settings_memory settings)Store32=4 ->
  memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))memory ->
  exists instance,lookup_instance(realized_owned_instances _ _ _ realization)(attribution_key declaration owner)=Some instance /\
  dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)owner memory
    (attribution_descriptor declaration(instance_reservation instance))extent.
Proof.
  intros settings declarations caller plan realization owner declaration extent memory Owner Declaration Kind Width Offset Extents Strides Alignment Extension.
  destruct(owned_workgroup_declared_layout _ _ plan caller owner declaration Owner Declaration)as [instance[Instance[Valid Domain]]].
  rewrite <-(realized_owned_generated _ _ _ realization)in Instance.
  pose proof(lookup_instance_in _ _ _ Instance)as [Member Key].
  pose proof(checked_scratch_lookup _ _ _ _(realized_owned_extension _ _ _ realization)
    ltac:(unfold invocation_reservations;apply in_map;exact Member))as Lookup.
  change(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization))
    (scratch_identity(instance_reservation instance))=Some(scratch_allocation(instance_reservation instance)))in Lookup.
  destruct(initialized_extension_preserves_known_header _ _ _ _ Extension Lookup)as [actual[Actual Header]].
  assert(Checked:admit_descriptor(launch_index_width(settings_limits settings))(settings_memory settings)memory
    (attribution_descriptor declaration(instance_reservation instance))=Returned tt).
  { destruct Valid as [_[_[_[_[_ Checked]]]]]. rewrite <-Checked;apply descriptor_admission_single_allocation with
      (a:=actual)(b:=scratch_allocation(instance_reservation instance));[exact Actual| |symmetry;exact Header].
    unfold listed_memory,scratch_entry,lookup_allocation;cbn;rewrite Nat.eqb_refl;reflexivity. }
  pose proof(owned_workgroup_alignment_checked _ _ plan caller instance Store32
    ltac:(rewrite <-(realized_owned_generated _ _ _ realization);exact Member))as [_ Aligned].
  rewrite Alignment in Aligned.
  assert(Visible:domain_visible owner(scratch_domain(scratch_owner_id(instance_reservation instance)))).
  { rewrite Domain;unfold attribution_domain;rewrite Kind;cbn;reflexivity. }
  exists instance;split;[exact Instance|]. constructor;try exact Checked;try exact Alignment;
    try (cbn [attribution_descriptor];assumption).
  exists actual;split;[exact Actual|].
  destruct actual as [ad ab az al ar aw ac];unfold allocation_header,scratch_allocation in Header;cbn in Header;inversion Header;subst;auto.
Qed.
Definition published_dense_word_array iw cfg memory view extent : Prop := forall index,0<=index<extent ->
  exists raw,initialized_word cfg memory(view_allocation view)(4*index)raw /\value_well_formed iw(Bits(Integer W32)raw).
Theorem dense_owned_published_read_total : forall iw cfg owner memory view extent index,
  dense_owned_word_access iw cfg owner memory view extent ->published_dense_word_array iw cfg memory view extent ->
  0<=index<extent ->exists raw event,
  traced_memref_load iw cfg owner memory view[Bits Index index]=Returned(make_bits iw(Integer W32)raw,event) /\
  event_owner event=owner /\event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
  intros iw cfg owner memory view extent index Access Published Range.
  destruct Access as [Checked Width Offset Extents Strides [allocation[Lookup[Live[Readable[Writable[Visible Base]]]]]] Alignment].
  destruct(Published index Range)as [raw[Initialized Wellformed]].
  destruct(scoped_rank_one_initialized_word_read_total _ _ _ _ _ _ _ _ _ Checked Lookup Width Offset Extents Strides Live Visible Readable
    Alignment Base Range Initialized Wellformed)as [event[Loaded[Owner[Allocation[EventWidth EventOffset]]]]].
  exists raw,event;auto.
Qed.
Lemma actual_traced_memref_load_value : forall iw cfg owner memory view indices value event,
  traced_memref_load iw cfg owner memory view indices=Returned(value,event) ->
  eval_memref_load iw cfg owner memory view indices=Returned value.
Proof.
  intros iw cfg owner memory view indices value event Traced;unfold traced_memref_load in Traced.
  destruct(eval_memref_load _ _ _ _ _ _)as [loaded|reason| |reason|reason]eqn:Loaded;cbn [bind_execution]in Traced;try discriminate.
  destruct(resolve_memref_access _ _ _)as [offset|reason| |reason|reason];cbn [bind_execution]in Traced;try discriminate.
  destruct(record_load _ _ _ _ _ _ _)as [recorded|reason| |reason|reason];cbn [bind_execution]in Traced;try discriminate.
  inversion Traced;subst;reflexivity.
Qed.
Theorem dense_owned_published_integer_view_models : forall iw cfg owner memory view extent,
  dense_owned_word_access iw cfg owner memory view extent ->published_dense_word_array iw cfg memory view extent ->
  admission_binding_models iw cfg owner memory(AdmissionView Store32 extent true false)(MemrefBinding view).
Proof.
  intros iw cfg owner memory view extent Access Published;exists view;split;[reflexivity|];split;[exact(dense_word_width _ _ _ _ _ _ Access)|].
  split;[|intros index Range Impossible;discriminate].
  intros index Range _;destruct(dense_owned_published_read_total _ _ _ _ _ _ _ Access Published Range)as [raw[event[Traced _]]].
  exists raw;exact(actual_traced_memref_load_value _ _ _ _ _ _ _ _ Traced).
Qed.
Theorem dense_owned_published_floating_view_models : forall iw cfg owner memory view extent,
  dense_owned_word_access iw cfg owner memory view extent ->published_dense_word_array iw cfg memory view extent ->
  admission_binding_models iw cfg owner memory(AdmissionFloatingView Binary32 extent true false)(FloatingMemrefBinding Binary32 view).
Proof.
  intros iw cfg owner memory view extent Access Published;exists view;split;[reflexivity|];split.
  - unfold typed_view_valid;cbn;exact(dense_word_width _ _ _ _ _ _ Access).
  - split;[|intros index Range Impossible;discriminate].
    intros index Range _;destruct(dense_owned_published_read_total _ _ _ _ _ _ _ Access Published Range)as [raw[event[Traced _]]].
    exists raw;exact(actual_traced_memref_load_value _ _ _ _ _ _ _ _ Traced).
Qed.
Theorem dense_owned_published_array_release : forall index state next iw cfg view extent,
  release_block index state=Returned next ->published_dense_word_array iw cfg(collective_memory state)view extent ->
  published_dense_word_array iw cfg(collective_memory next)view extent.
Proof.
  intros index state next iw cfg view extent Released Published lane Range;destruct(Published lane Range)as [raw[Ready Wellformed]].
  exists raw;split;[eapply publication_barrier_keeps_initialized_word;eassumption|exact Wellformed].
Qed.
Theorem dense_owned_word_access_initialized_extension : forall iw cfg owner memory next view extent,
  dense_owned_word_access iw cfg owner memory view extent ->memory_initialized_extension memory next ->
  dense_owned_word_access iw cfg owner next view extent.
Proof.
  intros iw cfg owner memory next view extent [Checked Width Offset Extents Strides [allocation[Lookup[Live[Readable[Writable[Visible Base]]]]]] Alignment]Extension.
  destruct(initialized_extension_preserves_known_header _ _ _ _ Extension Lookup)as [actual[Actual Header]].
  constructor;try assumption.
  - rewrite <-Checked;apply descriptor_admission_single_allocation with(a:=actual)(b:=allocation);[exact Actual|exact Lookup|symmetry;exact Header].
  - exists actual;split;[exact Actual|].
    destruct actual as [ad ab az al ar aw ac],allocation as [bd bb bz bl br bw bc];
      unfold allocation_header in Header;cbn in Header;inversion Header;subst;auto.
Qed.
Theorem dense_owned_exact_published_read : forall iw cfg owner memory view extent index raw,
  dense_owned_word_access iw cfg owner memory view extent ->0<=index<extent ->
  initialized_word cfg memory(view_allocation view)(4*index)raw ->value_well_formed iw(Bits(Integer W32)raw) ->
  exists event,traced_memref_load iw cfg owner memory view[Bits Index index]=Returned(Bits(Integer W32)raw,event) /\
    event_owner event=owner /\event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
  intros iw cfg owner memory view extent index raw [Checked Width Offset Extents Strides [allocation[Lookup[Live[Readable[Writable[Visible Base]]]]]] Alignment]Range Ready Valid.
  destruct(scoped_rank_one_initialized_word_read_total _ _ _ _ _ _ _ _ _ Checked Lookup Width Offset Extents Strides Live Visible Readable
    Alignment Base Range Ready Valid)as [event[Loaded Fields]].
  exists event;split;[unfold make_bits in Loaded;rewrite(normalize_bits_small _ _ _ Valid)in Loaded;exact Loaded|exact Fields].
Qed.
Theorem dense_owned_exact_fp32_published_read : forall iw cfg owner memory view extent index raw,
  dense_owned_word_access iw cfg owner memory view extent ->0<=index<extent ->
  initialized_word cfg memory(view_allocation view)(4*index)raw ->value_well_formed iw(Bits(Integer W32)raw) ->
  exists event,traced_runtime_memref_load iw cfg owner memory(FloatingMemrefBinding Binary32 view)[Bits Index index]=
    Returned(FloatingBinding(FloatBits Binary32 raw),event) /\
    event_owner event=owner /\event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
  intros iw cfg owner memory view extent index raw Access Range Ready Valid.
  destruct(dense_owned_exact_published_read _ _ _ _ _ _ _ _ Access Range Ready Valid)as [event[Loaded Fields]].
  exists event;split;[|exact Fields].
  assert(Checked:typed_view_check{|typed_view_kind:=FloatingStorage Binary32;typed_view_layout:=view|}=true).
  { apply typed_view_check_spec;exact(dense_word_width _ _ _ _ _ _ Access). }
  unfold traced_runtime_memref_load;cbn [runtime_view_check runtime_view_layout];rewrite Checked;cbn [bind_execution];rewrite Loaded;reflexivity.
Qed.
Theorem dense_owned_exact_i32_published_read : forall iw cfg owner memory view extent index raw,
  dense_owned_word_access iw cfg owner memory view extent ->0<=index<extent ->
  initialized_word cfg memory(view_allocation view)(4*index)raw ->value_well_formed iw(Bits(Integer W32)raw) ->
  exists event,traced_runtime_memref_load iw cfg owner memory(MemrefBinding view)[Bits Index index]=
    Returned(ScalarBinding(Bits(Integer W32)raw),event) /\
    event_owner event=owner /\event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
  intros iw cfg owner memory view extent index raw Access Range Ready Valid.
  destruct(dense_owned_exact_published_read _ _ _ _ _ _ _ _ Access Range Ready Valid)as [event[Loaded Fields]].
  exists event;split;[rewrite traced_runtime_integer_load_compatibility,Loaded;reflexivity|exact Fields].
Qed.

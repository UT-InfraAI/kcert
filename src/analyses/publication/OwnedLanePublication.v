(** * Actual FP32/i32 lane stores from the generated publication suffix. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR FloatingMemoryTotality.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref MemoryTotality LaunchContext ThreadStep AccessEvents Trace Interleaving Barrier.
From Kcert.Analyses Require Import publication.BlockWordPublication publication.ScopedWordPublication publication.BlockPublicationLedger memory.BoundMemoryStep.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Theorem dense_owned_word_publication_total : forall iw cfg owner memory view extent index raw,
  dense_owned_word_access iw cfg owner memory view extent ->0<=index<extent ->value_well_formed iw(Bits(Integer W32)raw) ->
  exists final event,traced_memref_store iw cfg owner memory view[Bits Index index](Bits(Integer W32)raw)=Returned(final,event) /\
    memory_initialized_extension memory final /\event_owner event=owner /\event_allocation event=view_allocation view /\
    event_width event=Store32 /\event_offset event=4*index /\initialized_word cfg final(view_allocation view)(4*index)raw.
Proof.
  intros iw cfg owner memory view extent index raw [Checked Width Offset Extents Strides [allocation[Lookup[Live[Readable[Writable[Visible Base]]]]]] Alignment]Range Valid.
  eapply scoped_rank_one_word_publication_total;eassumption.
Qed.
Lemma traced_fp32_store_container : forall iw cfg owner memory view indices raw final event,
  view_element view=Store32 ->floating_raw_valid Binary32 raw ->
  traced_memref_store iw cfg owner memory view indices(Bits(Integer W32)raw)=Returned(final,event) ->
  traced_runtime_memref_store iw cfg owner memory(FloatingMemrefBinding Binary32 view)indices(FloatingBinding(FloatBits Binary32 raw))=
    Returned(final,event).
Proof.
  intros iw cfg owner memory view indices raw final event Width Raw Traced.
  unfold traced_runtime_memref_store;cbn [runtime_view_check runtime_view_layout];
    assert(Checked:typed_view_check{|typed_view_kind:=FloatingStorage Binary32;typed_view_layout:=view|}=true).
  { apply typed_view_check_spec;exact Width. }
  rewrite Checked;cbn [runtime_store_value];rewrite(proj2(floating_raw_validb_spec _ _)Raw);cbn [bind_execution];exact Traced.
Qed.
Theorem actual_dense_bound_fp32_publication : forall iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest,
  check_execution_context iw context=Returned tt ->dense_owned_word_access iw cfg(execution_access_context context)memory view extent ->
  0<=lane<extent ->floating_raw_valid Binary32 raw ->
  env source_id=Some(FloatingMemrefBinding Binary32 view) ->env value_id=Some(FloatingBinding(FloatBits Binary32 raw)) ->
  env index_id=Some(ScalarBinding(Bits Index lane)) ->exists final event,
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(ThreadRunning expected types following env rest,final) /\
  thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(Some event) /\memory_initialized_extension memory final /\
  event_owner event=execution_access_context context /\event_allocation event=view_allocation view /\event_width event=Store32 /\
  event_offset event=4*lane /\published_lane_word iw cfg final(view_allocation view)lane.
Proof.
  intros iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest Context Access Range Raw Source Value BoundIndex.
  assert(Valid:value_well_formed iw(Bits(Integer W32)raw))by(apply(floating_container_valid iw Binary32 raw);exact Raw).
  destruct(dense_owned_word_publication_total _ _ _ _ _ _ _ _ Access Range Valid)
    as [final[event[Traced[Extended[Owner[Allocation[Width[Offset Initialized]]]]]]]].
  pose proof(traced_fp32_store_container _ _ _ _ _ _ _ _ _(dense_word_width _ _ _ _ _ _ Access)Raw Traced)as Runtime.
  destruct(actual_bound_runtime_store_step iw cfg context expected types source_id value_id index_id following env rest memory _ _ _ final event Context Source Value BoundIndex Runtime)as [Step Event].
  exists final,event;repeat split;try assumption;exists raw;auto.
Qed.
Theorem actual_dense_bound_i32_publication : forall iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest,
  check_execution_context iw context=Returned tt ->dense_owned_word_access iw cfg(execution_access_context context)memory view extent ->
  0<=lane<extent ->value_well_formed iw(Bits(Integer W32)raw) ->
  env source_id=Some(MemrefBinding view) ->env value_id=Some(ScalarBinding(Bits(Integer W32)raw)) ->
  env index_id=Some(ScalarBinding(Bits Index lane)) ->exists final event,
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(ThreadRunning expected types following env rest,final) /\
  thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(Some event) /\memory_initialized_extension memory final /\
  event_owner event=execution_access_context context /\event_allocation event=view_allocation view /\event_width event=Store32 /\
  event_offset event=4*lane /\published_lane_word iw cfg final(view_allocation view)lane.
Proof.
  intros iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest Context Access Range Valid Source Value BoundIndex.
  destruct(dense_owned_word_publication_total _ _ _ _ _ _ _ _ Access Range Valid)
    as [final[event[Traced[Extended[Owner[Allocation[Width[Offset Initialized]]]]]]]].
  assert(Runtime:traced_runtime_memref_store iw cfg(execution_access_context context)memory(MemrefBinding view)[Bits Index lane]
    (ScalarBinding(Bits(Integer W32)raw))=Returned(final,event)).
  { rewrite traced_runtime_integer_store_compatibility;exact Traced. }
  destruct(actual_bound_runtime_store_step iw cfg context expected types source_id value_id index_id following env rest memory _ _ _ final event Context Source Value BoundIndex Runtime)as [Step Event].
  exists final,event;repeat split;try assumption;exists raw;auto.
Qed.
Theorem actual_release_derives_complete_published_array : forall index state next iw cfg view selected wait,
  release_block index state=Returned next ->nth_error(collective_threads state)index=Some selected ->collective_wait selected=Some wait ->
  waiting_lane_publication iw cfg(view_allocation view)(block_of_thread selected)state ->
  published_dense_word_array iw cfg(collective_memory next)view
    (dimensions_volume(launch_block(settings_shape(collective_settings state)))).
Proof. intros;intros lane Range;eapply actual_complete_release_has_published_lane;eassumption. Qed.
Theorem actual_dense_two_word_publication : forall iw cfg context memory partial_view flag_view extent lane raw flag
  expected types partial_source partial_value flag_source flag_value index_id following env rest,
  check_execution_context iw context=Returned tt ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  view_allocation partial_view<>view_allocation flag_view ->0<=lane<extent ->
  floating_raw_valid Binary32 raw ->value_well_formed iw(Bits(Integer W32)flag) ->
  env partial_source=Some(FloatingMemrefBinding Binary32 partial_view) ->env partial_value=Some(FloatingBinding(FloatBits Binary32 raw)) ->
  env flag_source=Some(MemrefBinding flag_view) ->env flag_value=Some(ScalarBinding(Bits(Integer W32)flag)) ->
  env index_id=Some(ScalarBinding(Bits Index lane)) ->
  exists middle final first second,
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction partial_source partial_value[index_id])
    (RegionDo(StoreInstruction flag_source flag_value[index_id])following))env rest)memory=
    Returned(ThreadRunning expected types(RegionDo(StoreInstruction flag_source flag_value[index_id])following)env rest,middle) /\
  thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction partial_source partial_value[index_id])
    (RegionDo(StoreInstruction flag_source flag_value[index_id])following))env rest)memory=Returned(Some first) /\
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction flag_source flag_value[index_id])following)env rest)middle=
    Returned(ThreadRunning expected types following env rest,final) /\
  thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction flag_source flag_value[index_id])following)env rest)middle=
    Returned(Some second) /\memory_initialized_extension memory final /\
  event_allocation first=view_allocation partial_view /\event_allocation second=view_allocation flag_view /\
  event_owner first=execution_access_context context /\event_owner second=execution_access_context context /\
  event_offset first=4*lane /\event_offset second=4*lane /\
  published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane.
Proof.
  intros iw cfg context memory partial_view flag_view extent lane raw flag expected types partial_source partial_value flag_source flag_value index_id following env rest
    Context PartialAccess FlagAccess Distinct Range Raw Flag PartialSource PartialValue FlagSource FlagValue BoundIndex.
  destruct(actual_dense_bound_fp32_publication iw cfg context memory partial_view extent lane raw expected types partial_source partial_value index_id
    (RegionDo(StoreInstruction flag_source flag_value[index_id])following)env rest Context PartialAccess Range Raw PartialSource PartialValue BoundIndex)
    as [middle[first[PartialStep[PartialEvent[FirstExtension[FirstOwner[FirstAllocation[FirstWidth[FirstOffset PartialReady]]]]]]]]].
  pose proof(dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ FlagAccess FirstExtension)as NextFlagAccess.
  destruct(actual_dense_bound_i32_publication iw cfg context middle flag_view extent lane flag expected types flag_source flag_value index_id
    following env rest Context NextFlagAccess Range Flag FlagSource FlagValue BoundIndex)
    as [final[second[FlagStep[FlagEvent[SecondExtension[SecondOwner[SecondAllocation[SecondWidth[SecondOffset FlagReady]]]]]]]]].
  destruct(thread_store_event_changes_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FlagStep FlagEvent)as [_ SecondEffect].
  destruct PartialReady as [bits[Ready Valid]].
  assert(PartialFinal:published_lane_word iw cfg final(view_allocation partial_view)lane).
  { exists bits;split;[eapply actual_write_frames_initialized_word;[exact SecondEffect|exact Ready|left;rewrite SecondAllocation;exact Distinct]|exact Valid]. }
  exists middle,final,first,second;repeat split;try assumption.
  eapply memory_initialized_extension_trans;eassumption.
Qed.

(** Concrete publication retains the exact local arithmetic words.
    Both scratch arrays may be uninitialized before this prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR FloatingMemoryTotality.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import publication.BlockWordPublication publication.ScopedWordPublication publication.BlockPublicationLedger memory.BoundMemoryStep publication.PublicationBindingFrame publication.ValidityPublicationValue.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication vector.LanePublicationControl boolean.BooleanLanePublication boolean.BooleanLanePublicationControl.
Import ListNotations.
Theorem exact_dense_bound_fp32_publication:forall iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest,
 check_execution_context iw context=Returned tt->dense_owned_word_access iw cfg(execution_access_context context)memory view extent->
 (0<=lane<extent)%Z->floating_raw_valid Binary32 raw->env source_id=Some(FloatingMemrefBinding Binary32 view)->
 env value_id=Some(FloatingBinding(FloatBits Binary32 raw))->env index_id=Some(ScalarBinding(Bits Index lane))->exists final event,
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
 Returned(ThreadRunning expected types following env rest,final) /\
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=Returned(Some event) /\
 memory_initialized_extension memory final /\event_allocation event=view_allocation view /\initialized_word cfg final(view_allocation view)(4*lane)raw.
Proof.
 intros iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest Context Access Range Raw Source Value BoundIndex.
 assert(Valid:value_well_formed iw(Bits(Integer W32)raw))by(apply(floating_container_valid iw Binary32 raw);exact Raw).
 destruct(dense_owned_word_publication_total _ _ _ _ _ _ _ _ Access Range Valid)as[final[event[Traced[Extended[Owner[Allocation[Width[Offset Initialized]]]]]]]].
 pose proof(traced_fp32_store_container _ _ _ _ _ _ _ _ _(dense_word_width _ _ _ _ _ _ Access)Raw Traced)as Runtime.
 destruct(actual_bound_runtime_store_step iw cfg context expected types source_id value_id index_id following env rest memory _ _ _ final event Context Source Value BoundIndex Runtime)as[Step Event].
 exists final,event;repeat split;assumption.
Qed.
Theorem exact_dense_bound_i32_publication:forall iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest,
 check_execution_context iw context=Returned tt->dense_owned_word_access iw cfg(execution_access_context context)memory view extent->
 (0<=lane<extent)%Z->value_well_formed iw(Bits(Integer W32)raw)->env source_id=Some(MemrefBinding view)->
 env value_id=Some(ScalarBinding(Bits(Integer W32)raw))->env index_id=Some(ScalarBinding(Bits Index lane))->exists final event,
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
 Returned(ThreadRunning expected types following env rest,final) /\
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=Returned(Some event) /\
 memory_initialized_extension memory final /\event_allocation event=view_allocation view /\initialized_word cfg final(view_allocation view)(4*lane)raw.
Proof.
 intros iw cfg context memory view extent lane raw expected types source_id value_id index_id following env rest Context Access Range Valid Source Value BoundIndex.
 destruct(dense_owned_word_publication_total _ _ _ _ _ _ _ _ Access Range Valid)as[final[event[Traced[Extended[Owner[Allocation[Width[Offset Initialized]]]]]]]].
 assert(Runtime:traced_runtime_memref_store iw cfg(execution_access_context context)memory(MemrefBinding view)[Bits Index lane](ScalarBinding(Bits(Integer W32)raw))=Returned(final,event)).
 { rewrite traced_runtime_integer_store_compatibility;exact Traced. }
 destruct(actual_bound_runtime_store_step iw cfg context expected types source_id value_id index_id following env rest memory _ _ _ final event Context Source Value BoundIndex Runtime)as[Step Event].
 exists final,event;repeat split;assumption.
Qed.
Theorem exact_boolean_extension_and_two_publications:forall iw cfg context memory partial_view flag_view extent lane partial flag
 partial_source partial_value flag_source flag_value validity_value index_id barrier following env,
 check_execution_context iw context=Returned tt->dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent->view_allocation partial_view<>view_allocation flag_view->(0<=lane<extent)%Z->
 floating_raw_valid Binary32 partial->value_well_formed iw(Bits(Integer W1)flag)->env flag_value=None->
 publication_bindings partial_source flag_source index_id partial_view flag_view lane env->env partial_value=Some(FloatingBinding(FloatBits Binary32 partial))->
 env validity_value=Some(ScalarBinding(Bits(Integer W1)flag))->exists local final,
 thread_execution iw cfg context(ThreadRunning ReturnExit[](boolean_publication_region partial_source partial_value flag_source flag_value validity_value index_id barrier following)env FinishThread)memory
 (publication_barrier_control barrier following local)final /\memory_initialized_extension memory final /\
 initialized_word cfg final(view_allocation partial_view)(4*lane)partial /\initialized_word cfg final(view_allocation flag_view)(4*lane)flag /\
 local flag_value=Some(ScalarBinding(Bits(Integer W32)flag)) /\(flag=0%Z\/flag=1%Z).
Proof.
 intros iw cfg context memory partial_view flag_view extent lane partial flag partial_source partial_value flag_source flag_value validity_value index_id barrier following env
 Context PartialAccess FlagAccess Distinct Range Raw Flag Fresh Bindings PartialValue ValidityValue.
 destruct(actual_bound_validity_word_step iw cfg context memory ReturnExit[]flag_value validity_value(two_word_publication_region partial_source partial_value flag_source flag_value index_id barrier following)env FinishThread flag
 Context ValidityValue Flag Fresh)as[local[Extended[FlagValue[Frame[Boolean Wide]]]]].
 assert(NextBindings:publication_bindings partial_source flag_source index_id partial_view flag_view lane local)by(eapply publication_bindings_stable;[exact Frame|exact Bindings]).
 destruct NextBindings as[PartialSource[FlagSource Tid]].
 assert(NextPartial:local partial_value=Some(FloatingBinding(FloatBits Binary32 partial)))by(eapply Frame;exact PartialValue).
 destruct(exact_dense_bound_fp32_publication iw cfg context memory partial_view extent lane partial ReturnExit[]partial_source partial_value index_id(flag_publication_region flag_source flag_value index_id barrier following)local FinishThread
 Context PartialAccess Range Raw PartialSource NextPartial Tid)as[middle[first[FirstStep[FirstEvent[FirstExtension[FirstAllocation PartialReady]]]]]].
 assert(NextFlagAccess:dense_owned_word_access iw cfg(execution_access_context context)middle flag_view extent)by(eapply dense_owned_word_access_initialized_extension;[exact FlagAccess|exact FirstExtension]).
 destruct(exact_dense_bound_i32_publication iw cfg context middle flag_view extent lane flag ReturnExit[]flag_source flag_value index_id(RegionDo(BarrierInstruction barrier[])following)local FinishThread
 Context NextFlagAccess Range Wide FlagSource FlagValue Tid)as[final[second[SecondStep[SecondEvent[SecondExtension[SecondAllocation FlagReady]]]]]].
 destruct(thread_store_event_changes_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SecondStep SecondEvent)as[Memory Effect].
 assert(PartialFinal:initialized_word cfg final(view_allocation partial_view)(4*lane)partial).
 { eapply actual_write_frames_initialized_word;[exact Effect|exact PartialReady|left;rewrite SecondAllocation;exact Distinct]. }
 exists local,final;split.
 - econstructor;[exact Extended|];econstructor;[exact FirstStep|];econstructor;[exact SecondStep|constructor].
 - split;[eapply memory_initialized_extension_trans;eassumption|auto].
Qed.

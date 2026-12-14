(** Actual scratch address expansions execute and preserve original SSA observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedBlockLayout coalesce.CoalescedIRRewrite coalesce.CoalescedAccessIndex coalesce.CoalescedIdentityTransport coalesce.CoalescedMemrefTransport coalesce.CoalescedMemoryRelation.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import coalesce.CoalescedRuntimeMemory.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_runtime_load_instruction:forall iw cfg context fuel run result view index format descriptor position value env memory local,
 check_execution_context iw context=Returned tt->env view=Some(coalesced_word_binding format descriptor)->
 env index=Some(ScalarBinding(Bits Index position))->
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[Bits Index position]=Returned value->
 bind_fresh env result value=Returned local->
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view[index])env memory=Returned(local,memory).
Proof.
 intros iw cfg context fuel run result view index format descriptor position value env memory local Context View IndexKnown Load Bind.
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];unfold lookup_runtime_view;rewrite View.
 destruct format;cbn[coalesced_word_binding]in Load;cbn[coalesced_word_binding bind_execution lookup_scalars];rewrite IndexKnown;cbn[bind_execution];rewrite Load;cbn[bind_execution];rewrite Bind;reflexivity.
Qed.
Theorem coalesced_scratch_load_macro:forall iw cfg old_owner context groups extent slot index setup fresh index_id view result observations
 first_environment second_environment first_memory second_memory first_view second_view format value first_after expected types following continuation,
 check_execution_context iw context=Returned tt->
 dense_owned_word_access iw cfg old_owner first_memory first_view extent->
 dense_owned_word_access iw cfg(execution_access_context context)second_memory second_view(extent*groups)->
 0<groups->0<=slot<groups->0<=index<extent->extent*groups<scalar_half iw Index->
 coalesced_view_cells groups slot first_memory first_view second_memory second_view->
 (setup+3<=fresh)%nat->(forall observed,In observed observations->(observed<fresh)%nat)->
 (forall next,(fresh<=next)%nat->second_environment next=None)->
 second_environment index_id=Some(ScalarBinding(Bits Index index))->
 second_environment setup=Some(ScalarBinding(Bits Index groups))->
 second_environment(setup+2)%nat=Some(ScalarBinding(Bits Index slot))->
 second_environment view=Some(coalesced_word_binding format second_view)->
 environments_agree_on observations first_environment second_environment->In result observations->
 eval_runtime_memref_load iw cfg old_owner first_memory(coalesced_word_binding format first_view)[Bits Index index]=Returned value->
 bind_fresh first_environment result value=Returned first_after->
 exists second_after,
 thread_execution iw cfg context
 (ThreadRunning expected types(coalesced_ir_instructions(coalesced_index_instructions setup fresh index_id)
 (RegionDo(LoadInstruction result view[(fresh+1)%nat])following))second_environment continuation)second_memory
 (ThreadRunning expected types following second_after continuation)second_memory /\
 environments_agree_on observations first_after second_after.
Proof.
 intros iw cfg old_owner context groups extent slot index setup fresh index_id view result observations
 first_environment second_environment first_memory second_memory first_view second_view format value first_after expected types following continuation
 Context Old New Groups Slot Range Headroom Cells SetupBelow ObservationsBelow Absent IndexKnown Group SlotValue View Agree Member Load Bind.
 destruct(coalesced_access_index_total _ _ _ _ _ _ _ _ _ _ _ Context Groups Slot Range Headroom SetupBelow ObservationsBelow Absent IndexKnown Group SlotValue)
 as[address_environment[Prefix[Address[Frame Scope]]]].
 assert(Ready:address_environment view=Some(coalesced_word_binding format second_view)).
 { eapply pure_prefix_preserves_existing;[exact Prefix|exact View]. }
 assert(Related:environments_agree_on observations first_environment address_environment).
 { intros observed Present;rewrite <-(Frame observed Present);apply Agree;exact Present. }
 destruct(coalesced_agree_bind_fresh _ _ _ _ _ _ Related Member Bind)as[second_after[Next Final]].
 assert(TargetLoad:eval_runtime_memref_load iw cfg(execution_access_context context)second_memory
 (coalesced_word_binding format second_view)[Bits Index(coalesced_word groups slot index)]=Returned value).
 { rewrite <-(coalesced_runtime_word_load_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Old New Groups Slot Range Cells);exact Load. }
 exists second_after;split;[|exact Final].
 eapply thread_execution_trans.
 - unfold coalesced_ir_instructions;eapply pure_prefix_thread_execution;[exact Context|reflexivity|exact Prefix].
 - eapply thread_execution_step;[|constructor].
   rewrite(step_thread_primitive_correspondence iw cfg context expected types (LoadInstruction result view[(fresh+1)%nat]) following address_environment continuation second_memory 0 no_nested_runner eq_refl Context).
   rewrite(coalesced_runtime_load_instruction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Ready Address TargetLoad Next);reflexivity.
Qed.
Lemma coalesced_store_operand_lookup:forall source value container env id,
 runtime_store_value source value=Returned container->env id=Some value->lookup_binding env id=Returned value.
Proof.
 intros source value container env id Converted Known;unfold lookup_binding;rewrite Known.
 destruct value;try reflexivity;destruct source;discriminate.
Qed.
Lemma coalesced_runtime_store_instruction:forall iw cfg context fuel run view index value_id format descriptor position value env memory final,
 check_execution_context iw context=Returned tt->env view=Some(coalesced_word_binding format descriptor)->
 env index=Some(ScalarBinding(Bits Index position))->env value_id=Some value->
 eval_runtime_memref_store iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[Bits Index position]value=Returned final->
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view value_id[index])env memory=Returned(env,final).
Proof.
 intros iw cfg context fuel run view index value_id format descriptor position value env memory final Context View IndexKnown Value Store.
 destruct(traced_runtime_store_exists _ _ _ _ _ _ _ _ Store)as[event Traced].
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Traced)as[actual_view[container[Check[Converted Actual]]]].
 pose proof(coalesced_store_operand_lookup _ _ _ _ _ Converted Value)as Operand.
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];unfold lookup_runtime_view;rewrite View.
 destruct format;cbn[coalesced_word_binding]in Store;cbn[coalesced_word_binding bind_execution];
 rewrite Operand;cbn[bind_execution lookup_scalars];rewrite IndexKnown;cbn[bind_execution];rewrite Store;reflexivity.
Qed.
Theorem coalesced_scratch_store_macro:forall iw cfg old_owner context groups callers keys key extent index setup fresh index_id view value_id observations
 second_environment first_memory second_memory first_view second_view format value first_after expected types following continuation,
 check_execution_context iw context=Returned tt->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first_memory second_memory->In key keys->
 view_allocation first_view=slice_source key->view_allocation second_view=slice_parent key->
 dense_owned_word_access iw cfg old_owner first_memory first_view extent->
 dense_owned_word_access iw cfg(execution_access_context context)second_memory second_view(extent*groups)->
 0<=index<extent->extent*groups<scalar_half iw Index->
 (setup+3<=fresh)%nat->(forall observed,In observed observations->(observed<fresh)%nat)->
 (forall next,(fresh<=next)%nat->second_environment next=None)->
 second_environment index_id=Some(ScalarBinding(Bits Index index))->
 second_environment setup=Some(ScalarBinding(Bits Index groups))->
 second_environment(setup+2)%nat=Some(ScalarBinding(Bits Index(slice_slot key)))->
 second_environment view=Some(coalesced_word_binding format second_view)->second_environment value_id=Some value->
 eval_runtime_memref_store iw cfg old_owner first_memory(coalesced_word_binding format first_view)[Bits Index index]value=Returned first_after->
 exists second_after second_final,
 thread_execution iw cfg context
 (ThreadRunning expected types(coalesced_ir_instructions(coalesced_index_instructions setup fresh index_id)
 (RegionDo(StoreInstruction view value_id[(fresh+1)%nat])following))second_environment continuation)second_memory
 (ThreadRunning expected types following second_after continuation)second_final /\
 environments_agree_on observations second_environment second_after /\
 coalesced_memory_related groups callers keys first_after second_final.
Proof.
 intros iw cfg old_owner context groups callers keys key extent index setup fresh index_id view value_id observations
 second_environment first_memory second_memory first_view second_view format value first_after expected types following continuation
 Context Layout Related Member OldID NewID Old New Range Headroom SetupBelow ObservationsBelow Absent IndexKnown Group SlotValue View Value Store.
 pose proof(slice_groups_positive _ _ _ Layout)as Groups.
 pose proof(slice_slot_bound _ _ _ Layout key Member)as Slot.
 destruct(coalesced_access_index_total _ _ _ _ _ _ _ _ _ _ _ Context Groups Slot Range Headroom SetupBelow ObservationsBelow Absent IndexKnown Group SlotValue)
 as[address_environment[Prefix[Address[Frame Scope]]]].
 assert(Ready:address_environment view=Some(coalesced_word_binding format second_view)).
 { eapply pure_prefix_preserves_existing;[exact Prefix|exact View]. }
 assert(Operand:address_environment value_id=Some value).
 { eapply pure_prefix_preserves_existing;[exact Prefix|exact Value]. }
 destruct(coalesced_runtime_word_store_related iw cfg old_owner(execution_access_context context)groups callers keys key
 first_memory second_memory first_view second_view extent index format value first_after
 Layout Related Member OldID NewID Old New Range Store)as[second_final[Target Next]].
 exists address_environment,second_final;split;[|split;assumption].
 eapply thread_execution_trans.
 - unfold coalesced_ir_instructions;eapply pure_prefix_thread_execution;[exact Context|reflexivity|exact Prefix].
 - eapply thread_execution_step;[|constructor].
   rewrite(step_thread_primitive_correspondence iw cfg context expected types (StoreInstruction view value_id[(fresh+1)%nat]) following address_environment continuation second_memory 0 no_nested_runner eq_refl Context).
   rewrite(coalesced_runtime_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Ready Address Operand Target);reflexivity.
Qed.

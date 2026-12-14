(** Actual word events test three-way coalescing, FP32 bits, and macro boundaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import memory.BoundedIndexArithmetic base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedSetupRelation coalesce.CoalescedEnvironmentRelation coalesce.CoalescedObservationBindings coalesce.CoalescedMemoryRelation coalesce.CoalescedRuntimeMemory coalesce.CoalescedPrimitiveProgress coalesce.CoalescedBlockLayout coalesce.CoalescedEventTransport coalesce.CoalescedEventOrigins.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedWordFrontierOperands coalesce.CoalescedScratchFrontiers.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPreparedFrontiers.
Import ListNotations.
Open Scope Z_scope.
Definition transport_dim x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition transport_shape:launch_shape:={|launch_grid:=transport_dim 3 1 1;launch_block:=transport_dim 2 1 1|}.
Definition transport_physical:launch_context:={|context_launch:=coalesced_launch 3 transport_shape;
 context_block_coordinates:=transport_dim 0 0 0;context_thread_coordinates:=transport_dim 4 0 0|}.
Definition transport_old_context:=PhysicalContext a100_launch_limits(coalesced_virtual_context 3 transport_shape transport_physical).
Definition transport_new_context:=PhysicalContext a100_launch_limits transport_physical.
Definition transport_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition transport_view id extent:memref_descriptor:={|view_allocation:=id;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition transport_allocation block extent index raw:byte_allocation:={|allocation_domain:=WorkgroupDomain block;allocation_base:=0;
 allocation_size:=4*extent;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(fun _=>None)(4*index)(encode_integer LittleEndian Store32 raw)|}.
Definition transport_memory id block extent index raw:byte_memory:=fun other=>if Nat.eqb other id then Some(transport_allocation block extent index raw)else None.
Definition transport_old raw:=transport_memory 101 1 2 1 raw.
Definition transport_new raw:=transport_memory 200 0 6 4 raw.
Definition transport_value format raw:=match format with None=>ScalarBinding(Bits(Integer W32)raw)|Some f=>FloatingBinding(FloatBits f raw)end.
Definition transport_environment id extent format:runtime_environment:=fun key=>if Nat.eqb key 60 then Some(coalesced_word_binding format(transport_view id extent))else
 if Nat.eqb key 2 then Some(ScalarBinding(Bits Index 1))else if Nat.eqb key 3 then Some(transport_value format 23)else None.
Definition transport_source format:=transport_environment 101 2 format.
Definition transport_parent format:=transport_environment 200 6 format.
Definition transport_setup format:=match eval_pure_prefix Index64 transport_new_context(coalesced_setup_prefix 3 100)(transport_parent format)with
 Returned env=>env|_=>fun _=>None end.
Definition transport_addressed format:=match eval_pure_prefix Index64 transport_new_context(coalesced_index_instructions 100 103 2)(transport_setup format)with
 Returned env=>env|_=>fun _=>None end.
Definition transport_key:coalesced_memory_key:={|slice_source:=101;slice_parent:=200;slice_slot:=1|}.
Lemma transport_layout:coalesced_memory_layout 3[][transport_key].
Proof.
 constructor;cbn.
 - lia.
 - intros key[Same|Absent];[subst key;cbn;lia|contradiction].
 - intros first second[First|Absent][Second|OtherAbsent];try contradiction;congruence.
 - intros first second[First|Absent][Second|OtherAbsent];try contradiction;congruence.
 - intros key id Member Absent;contradiction.
 - intros key id Member Absent;contradiction.
Qed.
Lemma transport_old_dense:forall raw,dense_owned_word_access Index64 transport_cfg(execution_access_context transport_old_context)
 (transport_old raw)(transport_view 101 2)2.
Proof.
 intros raw;constructor;[vm_compute;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| |reflexivity].
 exists(transport_allocation 1 2 1 raw);repeat split;reflexivity.
Qed.
Lemma transport_new_dense:forall raw,dense_owned_word_access Index64 transport_cfg(execution_access_context transport_new_context)
 (transport_new raw)(transport_view 200 6)6.
Proof.
 intros raw;constructor;[vm_compute;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| |reflexivity].
 exists(transport_allocation 0 6 4 raw);repeat split;reflexivity.
Qed.
Lemma transport_environments:forall format,
 coalesced_environment_relation 3 transport_physical 100[60%nat](transport_source format)(transport_parent format)103
 (transport_source format)(transport_setup format).
Proof.
 intros format.
 destruct(coalesced_setup_environment_relation a100_launch_limits 3 transport_shape transport_physical 100[60%nat]
 (transport_source format)(transport_parent format)ltac:(constructor;vm_compute;reflexivity)eq_refl ltac:(vm_compute;reflexivity)
 ltac:(constructor;[lia|constructor])
 ltac:(intros id Member;apply coalesced_observation_ids_spec in Member as[Below Outside];
 unfold transport_source,transport_parent,transport_environment;destruct(Nat.eqb id 60)eqn:Root;[apply Nat.eqb_eq in Root;subst id;exfalso;apply Outside;now left|reflexivity])
 ltac:(intros id Above;unfold transport_parent,transport_environment;
 destruct(Nat.eqb id 60)eqn:Root;[apply Nat.eqb_eq in Root;lia|];
 destruct(Nat.eqb id 2)eqn:Index;[apply Nat.eqb_eq in Index;lia|];
 destruct(Nat.eqb id 3)eqn:Value;[apply Nat.eqb_eq in Value;lia|reflexivity]))
 as[after[Execute Related]].
 change(eval_pure_prefix Index64 transport_new_context(coalesced_setup_prefix 3 100)(transport_parent format)=Returned after)in Execute.
 unfold transport_setup;rewrite Execute;exact Related.
Qed.
Lemma transport_scratch:forall format raw,
 coalesced_scratch_accesses Index64 transport_cfg transport_old_context transport_new_context 3 transport_physical[60%nat]
 (transport_source format)(transport_parent format)[transport_key](transport_old raw)(transport_new raw).
Proof.
 intros format raw view[Same|Absent];[subst view|contradiction].
 exists format,(transport_view 101 2),(transport_view 200 6),2,transport_key;
 split;[now left|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[apply transport_old_dense|];
 split;[apply transport_new_dense|];split;reflexivity.
Qed.
Definition transport_control instruction env:=ThreadRunning ReturnExit[](RegionDo instruction(RegionEnd ReturnExit[]))env FinishThread.
Definition transport_event owner block extent index raw mode value:=access_event owner mode
 (if N.eqb block 0 then 200%nat else 101%nat)(transport_allocation block extent index raw)(4*index)Store32
 (Bits(Integer W32)value)(encode_integer LittleEndian Store32 value).
Definition transport_old_event raw mode value:=transport_event(execution_access_context transport_old_context)1 2 1 raw mode value.
Definition transport_new_event raw mode value:=transport_event(execution_access_context transport_new_context)0 6 4 raw mode value.
Lemma transport_load_mapping:forall format raw old new,
 thread_access Index64 transport_cfg transport_old_context(transport_control(LoadInstruction 8 60[2%nat])(transport_source format))(transport_old raw)=Returned(Some old)->
 thread_access Index64 transport_cfg transport_new_context(transport_control(LoadInstruction 8 60[104%nat])(transport_addressed format))(transport_new raw)=Returned(Some new)->
 coalesced_event_mapping 3[][transport_key]old new.
Proof.
 intros format raw old new Before After.
 eapply coalesced_scratch_load_frontier_mapping with(iw:=Index64)(new_context:=transport_new_context)(fresh:=103%nat)(first:=transport_source format)(second:=transport_setup format)(addressed:=transport_addressed format)
 (view:=60%nat)(index_id:=2%nat)(result:=8%nat).
 - vm_compute;reflexivity.
 - exact(transport_environments format).
 - constructor;[lia|constructor].
 - exact transport_layout.
 - exact(transport_scratch format raw).
 - now left.
 - apply coalesced_observation_ids_spec;cbn;split;[lia|intuition discriminate].
 - destruct format as[format|];[destruct format|];vm_compute;reflexivity.
 - exact Before.
 - exact After.
Qed.
Example transport_integer_load_event:
 coalesced_event_mapping 3[][transport_key](transport_old_event 42 ReadAccess 42)(transport_new_event 42 ReadAccess 42).
Proof. eapply transport_load_mapping with(format:=None)(raw:=42);vm_compute;reflexivity. Qed.
Example transport_fp32_nan_load_event:
 coalesced_event_mapping 3[][transport_key](transport_old_event 2143289345 ReadAccess 2143289345)(transport_new_event 2143289345 ReadAccess 2143289345).
Proof. eapply transport_load_mapping with(format:=Some Binary32)(raw:=2143289345);vm_compute;reflexivity. Qed.
Example transport_fp32_negative_zero_load_event:
 coalesced_event_mapping 3[][transport_key](transport_old_event 2147483648 ReadAccess 2147483648)(transport_new_event 2147483648 ReadAccess 2147483648).
Proof. eapply transport_load_mapping with(format:=Some Binary32)(raw:=2147483648);vm_compute;reflexivity. Qed.
Example transport_integer_store_event:
 coalesced_event_mapping 3[][transport_key](transport_old_event 42 WriteAccess 23)(transport_new_event 42 WriteAccess 23).
Proof.
 eapply coalesced_scratch_store_frontier_mapping with(iw:=Index64)(new_context:=transport_new_context)(fresh:=103%nat)(first:=transport_source None)(second:=transport_setup None)(addressed:=transport_addressed None)
 (view:=60%nat)(index_id:=2%nat)(value_id:=3%nat)(expected:=ReturnExit)(types:=[])
 (following:=RegionEnd ReturnExit[])(tail:=RegionEnd ReturnExit[])(rest:=FinishThread)(next:=FinishThread).
 - vm_compute;reflexivity.
 - exact(transport_environments None).
 - constructor;[lia|constructor].
 - exact transport_layout.
 - exact(transport_scratch None 42).
 - now left.
 - apply coalesced_observation_ids_spec;cbn;split;[lia|intuition discriminate].
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example transport_fp32_subnormal_store_event:
 coalesced_event_mapping 3[][transport_key](transport_old_event 42 WriteAccess 23)(transport_new_event 42 WriteAccess 23).
Proof.
 eapply coalesced_scratch_store_frontier_mapping with(iw:=Index64)(new_context:=transport_new_context)(fresh:=103%nat)
 (first:=transport_source(Some Binary32))(second:=transport_setup(Some Binary32))(addressed:=transport_addressed(Some Binary32))(view:=60%nat)(index_id:=2%nat)(value_id:=3%nat)(expected:=ReturnExit)(types:=[])
 (following:=RegionEnd ReturnExit[])(tail:=RegionEnd ReturnExit[])(rest:=FinishThread)(next:=FinishThread).
 - vm_compute;reflexivity.
 - exact(transport_environments(Some Binary32)).
 - constructor;[lia|constructor].
 - exact transport_layout.
 - exact(transport_scratch(Some Binary32)42).
 - now left.
 - apply coalesced_observation_ids_spec;cbn;split;[lia|intuition discriminate].
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example transport_source_index_is_derived:
 exists index,transport_source None 2%nat=Some(ScalarBinding(Bits Index index)) /\0<=index<2 /\
 CoalescedRuntimeEvents.coalesced_runtime_access Index64 transport_cfg(transport_old 42)(coalesced_word_binding None(transport_view 101 2))
 [Bits Index index]ReadAccess(transport_old_event 42 ReadAccess 42).
Proof.
 eapply coalesced_word_load_frontier_operands with(context:=transport_old_context)(expected:=ReturnExit)(types:=[])(result:=8%nat)
 (view:=60%nat)(index_id:=2%nat)(following:=RegionEnd ReturnExit[])(rest:=FinishThread);[reflexivity|reflexivity|vm_compute;reflexivity].
Qed.
Example transport_physical_owner_changes:
 event_owner(transport_old_event 42 ReadAccess 42)<>event_owner(transport_new_event 42 ReadAccess 42).
Proof. discriminate. Qed.
Example transport_address_prefix_is_silent:
 thread_access Index64 transport_cfg transport_new_context
 (transport_control(ScalarInstruction 103(unsigned_index_binary_operation Mul)[2%nat;100%nat])(transport_setup None))(transport_new 42)=Returned None.
Proof. reflexivity. Qed.
Example transport_wrong_slot_stays_uninitialized:
 match eval_runtime_memref_load Index64 transport_cfg(execution_access_context transport_new_context)(transport_new 42)
 (MemrefBinding(transport_view 200 6))[Bits Index 5]with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example transport_source_bound_is_enforced:
 match eval_runtime_memref_load Index64 transport_cfg(execution_access_context transport_old_context)(transport_old 42)
 (MemrefBinding(transport_view 101 2))[Bits Index 2]with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example transport_source_uninitialized_word_refuses:
 match eval_runtime_memref_load Index64 transport_cfg(execution_access_context transport_old_context)(transport_old 42)
 (MemrefBinding(transport_view 101 2))[Bits Index 0]with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.

Definition transport_sibling_store:=access_event(execution_access_context transport_new_context)WriteAccess 200
 (transport_allocation 0 6 4 42)20 Store32(Bits(Integer W32)77)(encode_integer LittleEndian Store32 77).
Example transport_sibling_store_is_actual:
 match traced_runtime_memref_store Index64 transport_cfg(execution_access_context transport_new_context)(transport_new 42)
 (MemrefBinding(transport_view 200 6))[Bits Index 5](ScalarBinding(Bits(Integer W32)77))with
 Returned(_,event)=>event|_=>transport_new_event 42 WriteAccess 23 end=transport_sibling_store.
Proof. vm_compute;reflexivity. Qed.
Example transport_sibling_store_does_not_conflict:
 Ordering.byte_conflictb(transport_new_event 42 WriteAccess 23)transport_sibling_store=false.
Proof. vm_compute;reflexivity. Qed.
Lemma transport_new_disjoint:allocations_disjoint(transport_new 42).
Proof.
 intros i j a b Different First Second LiveA LiveB Domain;unfold transport_new,transport_memory in First,Second.
 destruct(Nat.eqb i 200)eqn:I;[|discriminate];destruct(Nat.eqb j 200)eqn:J;[|discriminate].
 apply Nat.eqb_eq in I,J;subst i j;contradiction.
Qed.
Example transport_actual_conflict_reflects:
 Ordering.byte_conflict(transport_old_event 42 WriteAccess 23)(transport_old_event 42 ReadAccess 42).
Proof.
 eapply coalesced_mapped_conflict_reflects with(iw:=Index64)(cfg:=transport_cfg)(groups:=3)(callers:=[])(keys:=[transport_key])
 (old_memory:=transport_old 42)(new_memory:=transport_new 42)(new_first:=transport_new_event 42 WriteAccess 23)(new_second:=transport_new_event 42 ReadAccess 42).
 - exact transport_layout.
 - exact transport_new_disjoint.
 - exact(proj1(thread_access_valid Index64 transport_cfg transport_old_context(transport_control(StoreInstruction 60 3[2%nat])(transport_source None))
   (transport_old 42)(transport_old_event 42 WriteAccess 23)ltac:(vm_compute;reflexivity))).
 - exact(proj1(thread_access_valid Index64 transport_cfg transport_old_context(transport_control(LoadInstruction 8 60[2%nat])(transport_source None))
   (transport_old 42)(transport_old_event 42 ReadAccess 42)ltac:(vm_compute;reflexivity))).
 - exact(proj1(thread_access_valid Index64 transport_cfg transport_new_context(transport_control(StoreInstruction 60 3[104%nat])(transport_addressed None))
   (transport_new 42)(transport_new_event 42 WriteAccess 23)ltac:(vm_compute;reflexivity))).
 - exact(proj1(thread_access_valid Index64 transport_cfg transport_new_context(transport_control(LoadInstruction 8 60[104%nat])(transport_addressed None))
   (transport_new 42)(transport_new_event 42 ReadAccess 42)ltac:(vm_compute;reflexivity))).
 - exact transport_integer_store_event.
 - exact transport_integer_load_event.
 - apply Ordering.byte_conflictb_spec;vm_compute;reflexivity.
Qed.

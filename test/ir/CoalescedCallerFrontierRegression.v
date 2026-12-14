(** Runtime caller events preserve location while physical owners change. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory MemoryEquivalence Memref FixedViews LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerEvents memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedCallerFrontiers.
Import ListNotations.
Open Scope Z_scope.
Definition frontier_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition frontier_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=4;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(fun _=>None)0(encode_integer LittleEndian Store32 17)|}.
Definition frontier_memory:byte_memory:=fun id=>if Nat.eqb id 7 then Some frontier_allocation else None.
Definition frontier_callers:list allocation_entry:=[{|entry_identity:=7;entry_virtual_base:=4096;entry_allocation:=frontier_allocation|}].
Definition frontier_view:memref_descriptor:={|view_allocation:=7;view_element:=Store32;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[1];view_strides:=[1]|}.
Definition frontier_environment:runtime_environment:=fun id=>if Nat.eqb id 0 then Some(MemrefBinding frontier_view)else
 if Nat.eqb id 1 then Some(ScalarBinding(Bits Index 0))else if Nat.eqb id 2 then Some(ScalarBinding(Bits(Integer W32)23))else None.
Definition frontier_old_owner:access_context:={|context_block:=15;context_thread:=31|}.
Definition frontier_new_owner:access_context:={|context_block:=1;context_thread:=255|}.
Definition frontier_event owner mode value:=access_event owner mode 7 frontier_allocation 0 Store32(Bits(Integer W32)value)(encode_integer LittleEndian Store32 value).
Definition frontier_control instruction:=ThreadRunning ReturnExit[](RegionDo instruction(RegionEnd ReturnExit[]))frontier_environment FinishThread.
Lemma frontier_copied_memory:coalesced_memory_related 8[7%nat][]frontier_memory frontier_memory.
Proof.
 split.
 - intros id[Same|Absent];[subst id|contradiction];exists frontier_allocation,frontier_allocation;
   split;[reflexivity|];split;[reflexivity|apply allocation_equiv_refl].
 - intros key Absent;contradiction.
Qed.
Lemma frontier_caller_views:root_environment_views[60%nat](caller_view_origin frontier_callers)frontier_environment.
Proof.
 intros id binding Known Outside;unfold frontier_environment in Known.
 destruct(Nat.eqb id 0),(Nat.eqb id 1),(Nat.eqb id 2);try discriminate;
 inversion Known;subst binding;cbn[binding_views];try exact I.
 all:split;[reflexivity|cbn;auto].
Qed.
Example frontier_load_location_from_actual_events:
 coalesced_same_event_location(frontier_event frontier_old_owner ReadAccess 17)(frontier_event frontier_new_owner ReadAccess 17).
Proof.
 eapply coalesced_caller_load_frontier_location with(iw:=Index64)(cfg:=frontier_cfg)(old_context:=LogicalContext frontier_old_owner)
 (new_context:=LogicalContext frontier_new_owner)(groups:=8)(callers:=frontier_callers)(keys:=[])
 (old_memory:=frontier_memory)(new_memory:=frontier_memory)(observations:=[0%nat;1%nat])(roots:=[60%nat])
 (first:=frontier_environment)(second:=frontier_environment)(expected:=ReturnExit)(types:=[])(result:=3%nat)(view:=0%nat)(indices:=[1%nat])
 (following:=RegionEnd ReturnExit[])(tail:=RegionEnd ReturnExit[])(rest:=FinishThread)(next:=FinishThread).
 - unfold environments_agree_on;intros;reflexivity.
 - exact frontier_copied_memory.
 - exact frontier_caller_views.
 - cbn;auto.
 - cbn;intuition discriminate.
 - intros id[Same|Absent];[subst id;cbn;auto|contradiction].
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example frontier_store_location_from_actual_events:
 coalesced_same_event_location(frontier_event frontier_old_owner WriteAccess 23)(frontier_event frontier_new_owner WriteAccess 23).
Proof.
 eapply coalesced_caller_store_frontier_location with(iw:=Index64)(cfg:=frontier_cfg)(old_context:=LogicalContext frontier_old_owner)
 (new_context:=LogicalContext frontier_new_owner)(groups:=8)(callers:=frontier_callers)(keys:=[])
 (old_memory:=frontier_memory)(new_memory:=frontier_memory)(observations:=[0%nat;1%nat])(roots:=[60%nat])
 (first:=frontier_environment)(second:=frontier_environment)(expected:=ReturnExit)(types:=[])(view:=0%nat)(value:=2%nat)(indices:=[1%nat])
 (following:=RegionEnd ReturnExit[])(tail:=RegionEnd ReturnExit[])(rest:=FinishThread)(next:=FinishThread).
 - unfold environments_agree_on;intros;reflexivity.
 - exact frontier_copied_memory.
 - exact frontier_caller_views.
 - cbn;auto.
 - cbn;intuition discriminate.
 - intros id[Same|Absent];[subst id;cbn;auto|contradiction].
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example frontier_actual_load_owner_changes:
 event_owner(frontier_event frontier_old_owner ReadAccess 17)<>event_owner(frontier_event frontier_new_owner ReadAccess 17).
Proof. discriminate. Qed.
Example frontier_actual_store_records_new_owner:
 thread_access Index64 frontier_cfg(LogicalContext frontier_new_owner)(frontier_control(StoreInstruction 0 2[1%nat]))frontier_memory=
 Returned(Some(frontier_event frontier_new_owner WriteAccess 23)).
Proof. vm_compute;reflexivity. Qed.

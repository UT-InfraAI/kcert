(** Caller memrefs keep their actual descriptor checks and runtime effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence OperationalMemory.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation coalesce.CoalescedActualMemory.
Import ListNotations.
Theorem coalesced_caller_descriptor_check:forall iw cfg groups callers keys first second descriptor,
 coalesced_memory_related groups callers keys first second->In(view_allocation descriptor)callers->
 admit_descriptor iw cfg first descriptor=admit_descriptor iw cfg second descriptor.
Proof.
 intros iw cfg groups callers keys first second descriptor[Copied Slices]Member.
 destruct(Copied _ Member)as[a[b[KnownA[KnownB[Header Cells]]]]].
 unfold admit_descriptor;destruct(descriptor_shape_check iw descriptor);[|reflexivity].
 rewrite KnownA,KnownB.
 destruct(allocation_header_checks cfg{|context_block:=0%N;context_thread:=0%N|}ReadAccess 0%Z Store8 a b Header)as[Valid Access].
 rewrite Valid,(descriptor_allocation_header_check _ _ _ _ Header);reflexivity.
Qed.
Theorem coalesced_caller_memref_load_exact:forall iw cfg old_owner new_owner groups callers keys first second descriptor args,
 coalesced_memory_related groups callers keys first second->In(view_allocation descriptor)callers->
 (forall allocation,first(view_allocation descriptor)=Some allocation->allocation_domain allocation=GlobalDomain)->
 eval_memref_load iw cfg old_owner first descriptor args=eval_memref_load iw cfg new_owner second descriptor args.
Proof.
 intros iw cfg old_owner new_owner groups callers keys first second descriptor args Related Member Global.
 unfold eval_memref_load;rewrite(coalesced_caller_descriptor_check _ _ _ _ _ _ _ _ Related Member).
 destruct(admit_descriptor iw cfg second descriptor)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(resolve_memref_access iw descriptor args)as[offset|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 eapply coalesced_caller_load_exact;eassumption.
Qed.
Theorem coalesced_caller_memref_store_related:forall iw cfg old_owner new_owner groups callers keys first second descriptor args value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In(view_allocation descriptor)callers->
 (forall allocation,first(view_allocation descriptor)=Some allocation->allocation_domain allocation=GlobalDomain)->
 eval_memref_store iw cfg old_owner first descriptor args value=Returned first_after->
 exists second_after,eval_memref_store iw cfg new_owner second descriptor args value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys first second descriptor args value first_after Layout Related Member Global Store.
 unfold eval_memref_store in Store|-*;rewrite <-(coalesced_caller_descriptor_check _ _ _ _ _ _ _ _ Related Member).
 destruct(admit_descriptor iw cfg first descriptor)as[[]|reason| |reason|reason];cbn[bind_execution]in Store|-*;try discriminate.
 destruct(resolve_memref_access iw descriptor args)as[offset|reason| |reason|reason];cbn[bind_execution]in Store|-*;try discriminate.
 eapply coalesced_actual_caller_store;eassumption.
Qed.
Definition coalesced_caller_runtime_view callers(memory:byte_memory)binding:=forall descriptor,
 runtime_view_layout binding=Some descriptor->In(view_allocation descriptor)callers /\
 (forall allocation,memory(view_allocation descriptor)=Some allocation->allocation_domain allocation=GlobalDomain).
Theorem coalesced_caller_runtime_load_exact:forall iw cfg old_owner new_owner groups callers keys first second binding args,
 coalesced_memory_related groups callers keys first second->coalesced_caller_runtime_view callers first binding->
 eval_runtime_memref_load iw cfg old_owner first binding args=eval_runtime_memref_load iw cfg new_owner second binding args.
Proof.
 intros iw cfg old_owner new_owner groups callers keys first second binding args Related Caller.
 rewrite !runtime_load_erasure_equation;destruct(runtime_view_check binding);[|reflexivity].
 destruct(runtime_view_layout binding)as[descriptor|]eqn:View;[|reflexivity].
 destruct(Caller _ View)as[Member Global].
 rewrite(coalesced_caller_memref_load_exact iw cfg old_owner new_owner groups callers keys first second descriptor args Related Member Global);reflexivity.
Qed.
Theorem coalesced_caller_runtime_store_related:forall iw cfg old_owner new_owner groups callers keys first second binding args value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->
 coalesced_caller_runtime_view callers first binding->
 eval_runtime_memref_store iw cfg old_owner first binding args value=Returned first_after->
 exists second_after,eval_runtime_memref_store iw cfg new_owner second binding args value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys first second binding args value first_after Layout Related Caller Store.
 rewrite runtime_store_erasure_equation in Store|-*;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[descriptor|]eqn:View;[|discriminate].
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store|-*;try discriminate.
 destruct(Caller _ View)as[Member Global].
 eapply coalesced_caller_memref_store_related;eassumption.
Qed.

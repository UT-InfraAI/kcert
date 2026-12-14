(** Checked source accesses turn reserved-root provenance into caller-memory transport. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref FixedViews FiniteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation.
From Kcert.Analyses Require Import memory.RootViewInitialization coalesce.CoalescedCallerMemory.
Import ListNotations.
Lemma coalesced_load_descriptor_admitted:forall iw cfg owner memory view args value,
 eval_memref_load iw cfg owner memory view args=Returned value->admit_descriptor iw cfg memory view=Returned tt.
Proof.
 intros iw cfg owner memory view args value Load;unfold eval_memref_load in Load.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:DescriptorReady;cbn[bind_execution]in Load;try discriminate;reflexivity.
Qed.
Lemma coalesced_store_descriptor_admitted:forall iw cfg owner memory view args value final,
 eval_memref_store iw cfg owner memory view args value=Returned final->admit_descriptor iw cfg memory view=Returned tt.
Proof.
 intros iw cfg owner memory view args value final Store;unfold eval_memref_store in Store.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:DescriptorReady;cbn[bind_execution]in Store;try discriminate;reflexivity.
Qed.
Theorem coalesced_admitted_global_view_domain:forall iw cfg memory descriptor,
 view_space descriptor=GlobalSpace->admit_descriptor iw cfg memory descriptor=Returned tt->
 forall allocation,memory(view_allocation descriptor)=Some allocation->allocation_domain allocation=GlobalDomain.
Proof.
 intros iw cfg memory descriptor Space DescriptorReady allocation Known.
 destruct(admit_descriptor_sound _ _ _ _ DescriptorReady)as[_[actual[Actual[Valid[Domain Rest]]]]].
 rewrite Known in Actual;inversion Actual;subst actual;rewrite Space in Domain.
 destruct(allocation_domain allocation);cbn[domain_space]in Domain;congruence.
Qed.
Lemma coalesced_binding_view_origin:forall caller binding descriptor,
 binding_views(caller_view_origin caller)binding->runtime_view_layout binding=Some descriptor->caller_view_origin caller descriptor.
Proof.
 intros caller[scalar|view|floating|format view]descriptor Origin Layout;cbn[runtime_view_layout]in Layout;try discriminate;
 inversion Layout;subst descriptor;exact Origin.
Qed.
Theorem coalesced_caller_runtime_load_provenance:forall iw cfg owner memory caller binding args value,
 binding_views(caller_view_origin caller)binding->
 eval_runtime_memref_load iw cfg owner memory binding args=Returned value->
 coalesced_caller_runtime_view(map entry_identity caller)memory binding.
Proof.
 intros iw cfg owner memory caller binding args value Origin Load descriptor View.
 pose proof(coalesced_binding_view_origin _ _ _ Origin View)as[Space Member].
 split;[exact Member|].
 rewrite runtime_load_erasure_equation in Load;destruct(runtime_view_check binding);[|discriminate];rewrite View in Load.
 destruct(eval_memref_load iw cfg owner memory descriptor args)as[container|reason| |reason|reason]eqn:Raw;cbn[bind_execution]in Load;try discriminate.
 eapply coalesced_admitted_global_view_domain;[exact Space|eapply coalesced_load_descriptor_admitted;exact Raw].
Qed.
Theorem coalesced_caller_runtime_store_provenance:forall iw cfg owner memory caller binding args value final,
 binding_views(caller_view_origin caller)binding->
 eval_runtime_memref_store iw cfg owner memory binding args value=Returned final->
 coalesced_caller_runtime_view(map entry_identity caller)memory binding.
Proof.
 intros iw cfg owner memory caller binding args value final Origin Store descriptor View.
 pose proof(coalesced_binding_view_origin _ _ _ Origin View)as[Space Member].
 split;[exact Member|].
 rewrite runtime_store_erasure_equation in Store;destruct(runtime_view_check binding);[|discriminate];rewrite View in Store.
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 eapply coalesced_admitted_global_view_domain;[exact Space|eapply coalesced_store_descriptor_admitted;exact Store].
Qed.

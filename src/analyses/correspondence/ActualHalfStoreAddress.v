(** An actual FP16 thread store event uses the descriptor's resolved byte
    address and allocation, rather than an independently supplied footprint. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents LaunchContext ThreadStep Trace.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_half_thread_store_event_address:forall iw cfg context expected types following env continuation memory event
 view_id value_id indices view raw arguments offset,
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->env value_id=Some(FloatingBinding(FloatBits owned_output_format raw))->
 lookup_scalars env indices=Returned arguments->resolve_memref_access iw view arguments=Returned offset->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id indices)following)env continuation)memory=
   Returned(Some event)->
 event_offset event=offset/\event_allocation event=view_allocation view.
Proof.
 intros iw cfg context expected types following env continuation memory event view_id value_id indices view raw arguments offset View Value Arguments Resolve Access.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access;rewrite View in Access;cbn[bind_execution]in Access.
 unfold lookup_binding in Access;rewrite Value in Access;cbn[bind_execution]in Access;rewrite Arguments in Access;cbn[bind_execution]in Access.
 destruct(traced_runtime_memref_store _ _ _ _ _ _ _)as[[after actual]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Access;try discriminate.
 injection Access as <-.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[layout[container[Layout[Container Trace]]]].
 cbn[runtime_view_layout]in Layout;injection Layout as <-.
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Trace)as[Valid[Effect[Owner[Allocation[Width[Bits Resolved]]]]]].
 rewrite Resolve in Resolved;injection Resolved as Equal;split;[symmetry;exact Equal|exact Allocation].
Qed.


Theorem actual_output_thread_store_global:forall iw cfg context expected types following env continuation memory event view_id value_id indices view,
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->view_space view=GlobalSpace->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id indices)following)env continuation)memory=
 Returned(Some event)->event_domain event=GlobalDomain.
Proof.
 intros iw cfg context expected types following env continuation memory event view_id value_id indices view View Global Access.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access;rewrite View in Access;cbn[bind_execution]in Access.
 destruct(lookup_binding env value_id)as[value|r| |r|r];cbn[bind_execution]in Access;try discriminate.
 destruct(lookup_scalars env indices)as[args|r| |r|r];cbn[bind_execution]in Access;try discriminate.
 destruct(traced_runtime_memref_store _ _ _ _ _ _ _)as[[after actual]|r| |r|r]eqn:Store;cbn[bind_execution]in Access;try discriminate.
 injection Access as <-.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[layout[container[Layout[Container Trace]]]].
 cbn[runtime_view_layout]in Layout;injection Layout as <-.
 eapply global_view_successful_store_event;[exact Global|exact Trace].
Qed.

End OutputProfile.

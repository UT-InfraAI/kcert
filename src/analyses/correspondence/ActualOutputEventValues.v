(** Actual owned_output_storage event values and their persistence through later disjoint
    events. This proof retains the actual half bits, including NaN payloads,
    signed zeros and infinities. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingResult RuntimeBinding RuntimeMemory MixedOperands StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage Trace AccessEvents ThreadStep LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition event_disjoint_floating_slot event slot:=
 event_allocation event<>output_allocation slot \/
 event_offset event+Z.of_nat(List.length(event_bytes event))<=output_offset slot \/
 output_offset slot+Z.of_nat(floating_bytes(output_format slot))<=event_offset event.
Definition machine_event_disjoint_floating_slot slot event:=match event with
 |MemoryEvent access=>event_mode access=WriteAccess->event_disjoint_floating_slot access slot
 |PublicationEvent _=>True end.
Theorem actual_write_preserves_disjoint_floating_slot:forall cfg first final event slot,
 write_event_effect cfg first final event->event_disjoint_floating_slot event slot->
 floating_slot_value(config_byte_order cfg)final slot=floating_slot_value(config_byte_order cfg)first slot.
Proof.
 intros cfg first final event slot[_[allocation[z[Present[Value[Bytes Final]]]]]]Disjoint.
 unfold floating_slot_value;rewrite Final.
 destruct(Nat.eq_dec(output_allocation slot)(event_allocation event))as[Same|Different].
 - rewrite Same,replace_allocation_same,Present;cbn[allocation_cells with_cells].
   rewrite read_bytes_write_disjoint;[reflexivity|].
   destruct Disjoint as[Impossible|[After|Before]];[congruence|right;lia|left;lia].
 - rewrite replace_allocation_other by exact Different;reflexivity.
Qed.
Theorem actual_reference_trace_preserves_disjoint_floating_slot:forall iw cfg first events final slot,
 reference_trace iw cfg first events final->Forall(machine_event_disjoint_floating_slot slot)events->
 floating_slot_value(config_byte_order cfg)final slot=floating_slot_value(config_byte_order cfg)first slot.
Proof.
 intros iw cfg first events final slot Trace;induction Trace;intros Disjoint;[reflexivity|].
 inversion Disjoint as[|event' rest' Current Rest];subst.
 rewrite(IHTrace Rest);destruct H;[reflexivity|eapply actual_write_preserves_disjoint_floating_slot;[exact H0|apply Current;exact(proj1 H0)]|reflexivity].
Qed.
Theorem actual_store16_event_defines_half_slot:forall cfg first final event raw,
 write_event_effect cfg first final event->event_width event=owned_output_storage->event_value event=Bits (Integer owned_output_integer_width) raw->floating_raw_valid owned_output_format raw->
 floating_slot_value(config_byte_order cfg)final
 {|output_format:=owned_output_format;output_allocation:=event_allocation event;output_offset:=event_offset event|}=Some raw.
Proof.
 intros cfg first final event raw[_[allocation[z[Present[Value[Bytes Final]]]]]]Width Bits Valid.
 rewrite Width,Bits in Value;cbn[storage_type]in Value;inversion Value;subst z.
 rewrite Final,Bytes,Width.
 change(floating_slot_value(config_byte_order cfg)
   (floating_write_memory(config_byte_order cfg)first(event_allocation event)allocation(event_offset event)owned_output_format raw)
   {|output_format:=owned_output_format;output_allocation:=event_allocation event;output_offset:=event_offset event|}=Some raw).
 apply floating_written_slot_value;exact Valid.
Qed.
Theorem actual_store16_with_later_disjoint_events_defines_final_half_slot:forall iw cfg before after event rest final raw,
 write_event_effect cfg before after event->event_width event=owned_output_storage->event_value event=Bits (Integer owned_output_integer_width) raw->floating_raw_valid owned_output_format raw->
 reference_trace iw cfg after rest final->
 Forall(machine_event_disjoint_floating_slot {|output_format:=owned_output_format;output_allocation:=event_allocation event;output_offset:=event_offset event|})rest->
 floating_slot_value(config_byte_order cfg)final
 {|output_format:=owned_output_format;output_allocation:=event_allocation event;output_offset:=event_offset event|}=Some raw.
Proof.
 intros;rewrite(actual_reference_trace_preserves_disjoint_floating_slot _ _ _ _ _ _ H3 H4).
 eapply actual_store16_event_defines_half_slot;eassumption.
Qed.
Lemma projected_floating_slot_is_actual:forall caller memory order slot,
 caller_identityb caller(output_allocation slot)=true->
 floating_slot_value order(owned_caller_projection caller memory)slot=floating_slot_value order memory slot.
Proof. intros;unfold floating_slot_value,owned_caller_projection;unfold caller_identityb in H;rewrite H;reflexivity. Qed.
Theorem actual_store16_thread_event_has_exact_half_bits:forall iw cfg context expected types following env continuation memory event view_id value_id indices view raw,
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->env value_id=Some(FloatingBinding(FloatBits owned_output_format raw))->view_element view=owned_output_storage->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id indices)following)env continuation)memory=Returned(Some event)->
 event_width event=owned_output_storage /\event_value event=Bits (Integer owned_output_integer_width) raw /\floating_raw_valid owned_output_format raw.
Proof.
 intros iw cfg context expected types following env continuation memory event view_id value_id indices view raw View Value Width Access.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access;rewrite View in Access;cbn in Access.
 unfold lookup_binding in Access;rewrite Value in Access;cbn in Access.
 destruct(lookup_scalars env indices)as[args|r| |r|r]eqn:Args;cbn in Access;try discriminate.
 destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding owned_output_format view)args(FloatingBinding(FloatBits owned_output_format raw)))
 as[[after actual]|r| |r|r]eqn:Store;cbn in Access;try discriminate.
 inversion Access;subst actual.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[actual_view[container[Layout[Container Trace]]]].
 cbn[runtime_view_layout]in Layout;inversion Layout;subst actual_view.
 cbn[runtime_store_value]in Container.
 assert(Format:floating_format_eqb owned_output_format owned_output_format=true)by(apply floating_format_eqb_spec;reflexivity).
 rewrite Format in Container.
 destruct(floating_raw_validb owned_output_format raw)eqn:Raw;cbn in Container;try discriminate.
 inversion Container;subst container.
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Trace)as[Valid[Effect[Owner[Allocation[EventWidth[EventValue Resolve]]]]]].
 split;[rewrite EventWidth;exact Width|].
 split;[rewrite EventValue;unfold owned_output_integer_width,owned_output_storage;destruct owned_output_format;reflexivity|apply floating_raw_validb_spec;exact Raw].
Qed.

End OutputProfile.

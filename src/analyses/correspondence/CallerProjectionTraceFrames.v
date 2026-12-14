(** Caller projection framing for actual reference traces. Workgroup writes are
    excluded by the original caller's Global allocation domains. Global writes
    are covered by observed source output slots. The coverage is derived by the
    finite source/event classifier at the pass factory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents Trace AddressBinding MemoryEquivalence Invocation FiniteMemory Interleaving Barrier.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Definition caller_identityb caller id:=existsb(fun entry=>Nat.eqb id(entry_identity entry))caller.
Definition caller_global_memory caller memory:Prop:=forall id allocation,
 caller_identityb caller id=true->memory id=Some allocation->allocation_domain allocation=GlobalDomain.
Definition event_fits_floating_slot event slot:Prop:=
 event_allocation event=output_allocation slot /\ event_offset event=output_offset slot /\
 List.length(event_bytes event)=floating_bytes(output_format slot).
Definition global_write_output_coverage slots event:Prop:=
 event_mode event=WriteAccess->event_domain event=GlobalDomain->
 exists slot,In slot slots /\ event_fits_floating_slot event slot.
Definition machine_event_output_coverage slots event:Prop:=match event with
 |MemoryEvent access=>global_write_output_coverage slots access|PublicationEvent _=>True end.
Lemma caller_global_memory_from_original_projection:forall caller memory,
 caller_globalsb caller=true->
 (forall id,owned_caller_projection caller memory id=owned_caller_projection caller(listed_memory caller)id)->
 caller_global_memory caller memory.
Proof.
 intros caller memory Global Project id allocation Listed Present.
 specialize(Project id);unfold owned_caller_projection in Project;
 unfold caller_identityb in Listed;rewrite Listed in Project.
 rewrite Present in Project;symmetry in Project;eapply checked_caller_global;eassumption.
Qed.
Lemma caller_global_memory_headers:forall caller first final,
 caller_global_memory caller first->memory_headers_equal first final->caller_global_memory caller final.
Proof.
 intros caller first final Global Headers id allocation Listed Present.
 specialize(Headers id);rewrite Present in Headers;destruct(first id)as[before|]eqn:Before;[|discriminate].
 assert(Domain:allocation_domain before=allocation_domain allocation).
 { injection Headers as Header;unfold allocation_header in Header;inversion Header;reflexivity. }
 rewrite <-Domain;eapply Global;eassumption.
Qed.
Lemma projected_reference_trace_headers:forall iw cfg caller first events final,
 reference_trace iw cfg first events final->
 memory_headers_equiv(owned_caller_projection caller first)(owned_caller_projection caller final).
Proof.
 intros iw cfg caller first events final Trace id;pose proof(reference_trace_headers_equal _ _ _ _ _ Trace id)as Header.
 unfold owned_caller_projection;destruct(existsb _ caller);[|exact I].
 destruct(first id),(final id);cbn in Header;try discriminate;[congruence|exact I].
Qed.
Lemma covered_event_byte_is_output:forall slots event address,
 (exists slot,In slot slots /\event_fits_floating_slot event slot)->
 event_offset event<=address<event_offset event+Z.of_nat(List.length(event_bytes event))->
 floating_output_byte slots(event_allocation event)address.
Proof.
 intros slots event address[slot[Member[Allocation[Offset Size]]]]Range;exists slot.
 split;[exact Member|];split;[symmetry;exact Allocation|rewrite <-Offset,<-Size;exact Range].
Qed.
Theorem actual_write_caller_projection_frame:forall iw cfg caller slots first final event,
 caller_global_memory caller first->event_valid iw cfg first event->write_event_effect cfg first final event->
 global_write_output_coverage slots event->
 memory_framing slots(owned_caller_projection caller first)(owned_caller_projection caller final).
Proof.
 intros iw cfg caller slots first final event Global Valid Write Coverage id address Outside.
 unfold owned_caller_projection;destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))caller)eqn:Listed;[|exact I].
 destruct(Nat.eq_dec id(event_allocation event))as[Same|Different].
 - subst id;destruct Write as[Mode[before[z[Present[Value[Bytes Final]]]]]].
   destruct Valid as[allocation[Exists[Domain _]]];rewrite Present in Exists;inversion Exists;subst allocation.
   assert(IsGlobal:event_domain event=GlobalDomain)by(rewrite Domain;eapply Global;[exact Listed|exact Present]).
   assert(Range:address<event_offset event \/event_offset event+Z.of_nat(List.length(event_bytes event))<=address).
   { destruct(Z_lt_ge_dec address(event_offset event));[left;lia|].
     destruct(Z_lt_ge_dec address(event_offset event+Z.of_nat(List.length(event_bytes event))));[|right;lia].
     exfalso;apply Outside;eapply covered_event_byte_is_output;[apply Coverage;assumption|lia]. }
   rewrite Final,replace_allocation_same,Present;cbn[allocation_cells with_cells].
   symmetry;apply write_bytes_frame;exact Range.
 - rewrite(write_event_frame_other _ _ _ _ _ Write Different);destruct(first id);reflexivity||exact I.
Qed.
Theorem actual_reference_trace_caller_projection_frame:forall iw cfg caller slots first events final,
 caller_global_memory caller first->reference_trace iw cfg first events final->
 Forall(machine_event_output_coverage slots)events->
 memory_framing slots(owned_caller_projection caller first)(owned_caller_projection caller final).
Proof.
 intros iw cfg caller slots first events final Global Trace;revert Global.
 induction Trace;intros Global Coverage.
 - apply memory_framing_refl.
 - inversion Coverage as[|event' rest' Current Rest];subst.
   eapply memory_framing_trans.
   + destruct H as[mem access Valid Read|mem after access Valid Write|mem publication];
     [apply memory_framing_refl|eapply actual_write_caller_projection_frame;[exact Global|exact Valid|exact Write|exact Current]|apply memory_framing_refl].
   + apply IHTrace;[|exact Rest].
     eapply caller_global_memory_headers;[exact Global|].
     eapply reference_trace_headers_equal;econstructor;[exact H|constructor].
Qed.
Theorem actual_reference_trace_caller_projection_headers_and_frame:forall iw cfg caller slots first events final,
 caller_global_memory caller first->reference_trace iw cfg first events final->
 Forall(machine_event_output_coverage slots)events->
 memory_headers_equiv(owned_caller_projection caller first)(owned_caller_projection caller final)/\
 memory_framing slots(owned_caller_projection caller first)(owned_caller_projection caller final).
Proof. intros;split;[eapply projected_reference_trace_headers|eapply actual_reference_trace_caller_projection_frame];eassumption. Qed.
Theorem actual_owned_initial_caller_global_memory:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial,
 caller_globalsb caller=true->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 caller_global_memory caller(collective_memory initial).
Proof.
 intros settings declarations caller realization capabilities body parameters values initial Global Initialize.
 eapply caller_global_memory_from_original_projection;[exact Global|].
 intros id;eapply initialize_owned_invocation_caller_projection;exact Initialize.
Qed.

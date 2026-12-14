(** Delayed scratch publications relate two actual memories. A later phase
    can advance in both memories when it does not conflict with pending stores. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents Trace Ordering StableReads MemoryEquivalence AddressBinding
 ReferenceVisibility EventCommutation LaunchContext ThreadStep Barrier Interleaving OperationalMemory OperationalReplay OperationalCommutation.
Import ListNotations.

Definition pending_write_frame iw cfg pending current ahead:Prop:=
 Forall(fun event=>event_mode event=WriteAccess)pending/\
 exists completed,reference_trace iw cfg current(map MemoryEvent pending)completed/\byte_memory_equiv completed ahead.

Theorem pending_write_frame_refl:forall iw cfg memory,pending_write_frame iw cfg[]memory memory.
Proof. intros;split;[constructor|exists memory;split;[constructor|apply byte_memory_equiv_refl]]. Qed.
Theorem pending_write_frame_empty:forall iw cfg current ahead,
 pending_write_frame iw cfg[]current ahead->byte_memory_equiv current ahead.
Proof. intros iw cfg current ahead[Writes[completed[Trace Same]]];inversion Trace;subst;exact Same. Qed.
Theorem pending_write_frame_headers:forall iw cfg pending current ahead,
 pending_write_frame iw cfg pending current ahead->memory_headers_equal current ahead.
Proof.
 intros iw cfg pending current ahead[Writes[completed[Trace Same]]].
 pose proof(reference_trace_headers_equal _ _ _ _ _ Trace)as Headers.
 pose proof(byte_memory_equiv_headers _ _ Same)as Last;intro id;rewrite Headers;apply Last.
Qed.

Theorem reference_trace_pull_memory_event:forall iw cfg prefix suffix current final event,
 reference_trace iw cfg current(map MemoryEvent prefix++MemoryEvent event::map MemoryEvent suffix)final->
 (forall earlier,In earlier prefix->~byte_conflict earlier event)->
 exists after,reference_trace iw cfg current(MemoryEvent event::map MemoryEvent(prefix++suffix))after/\byte_memory_equiv final after.
Proof.
 intros iw cfg prefix;induction prefix as[|head prefix IH];intros suffix current final event Trace Independent.
 - exists final;split;[exact Trace|apply byte_memory_equiv_refl].
 - cbn[map app]in Trace.
   destruct(reference_trace_cons_inv _ _ _ _ _ _ Trace)as[middle[First Tail]].
   destruct(IH _ _ _ _ Tail ltac:(intros earlier Member;apply Independent;right;exact Member))as[last[Rest Same]].
   assert(Adjacent:reference_trace iw cfg current(MemoryEvent head::MemoryEvent event::map MemoryEvent(prefix++suffix))last).
   { econstructor;[exact First|exact Rest]. }
   destruct(reference_trace_adjacent_memory_swap _ _ _ _ _ _ _ Adjacent(Independent head(or_introl eq_refl)))as[after[Swapped Equal]].
   exists after;split;[exact Swapped|eapply byte_memory_equiv_trans;eassumption].
Qed.

Lemma reference_memory_event_unique:forall iw cfg current event first second,
 reference_event_step iw cfg current(MemoryEvent event)first->
 reference_event_step iw cfg current(MemoryEvent event)second->first=second.
Proof.
 intros iw cfg current event first second First Second.
 inversion First as[m r Valid Read|m next w Valid Write|];subst;
 inversion Second as[m r Valid2 Read2|m next w Valid2 Write2|];subst.
 - reflexivity.
 - destruct Read as[Mode Rest],Write2 as[Mode2 Rest2];congruence.
 - destruct Write as[Mode Rest],Read2 as[Mode2 Rest2];congruence.
 - pose proof(write_event_effect_exact _ _ _ _ Write)as A;pose proof(write_event_effect_exact _ _ _ _ Write2)as B;congruence.
Qed.

Theorem pending_write_frame_discharge:forall iw cfg prefix suffix current ahead event after,
 pending_write_frame iw cfg(prefix++event::suffix)current ahead->
 (forall earlier,In earlier prefix->~byte_conflict earlier event)->
 reference_event_step iw cfg current(MemoryEvent event)after->
 pending_write_frame iw cfg(prefix++suffix)after ahead.
Proof.
 intros iw cfg prefix suffix current ahead event after[Writes[completed[Trace Same]]]Independent Execute.
 rewrite map_app in Trace;cbn[map]in Trace.
 destruct(reference_trace_pull_memory_event _ _ _ _ _ _ _ Trace Independent)as[final[Ordered Equal]].
 destruct(reference_trace_cons_inv _ _ _ _ _ _ Ordered)as[first[Head Tail]].
 pose proof(reference_memory_event_unique _ _ _ _ _ _ Head Execute)as Exact;subst first.
 split.
 - apply Forall_forall;intros selected Member;apply(proj1(Forall_forall _ _)Writes).
   apply in_app_iff in Member as[Member|Member];apply in_or_app;[left;exact Member|right;right;exact Member].
 - exists final;split;[exact Tail|eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Equal|exact Same]].
Qed.

Theorem pending_write_frame_step:forall iw cfg pending current ahead event after ahead_after,
 pending_write_frame iw cfg pending current ahead->
 (forall earlier,In earlier pending->~byte_conflict earlier event)->
 reference_event_step iw cfg current(MemoryEvent event)after->
 reference_event_step iw cfg ahead(MemoryEvent event)ahead_after->
 pending_write_frame iw cfg pending after ahead_after.
Proof.
 intros iw cfg pending current ahead event after ahead_after[Writes[completed[Trace Same]]]Independent Execute Ahead.
 destruct(reference_event_equiv_transport _ _ _ _ _ _(byte_memory_equiv_sym _ _ Same)Ahead)as[last[AtLast LastEqual]].
 assert(Full:reference_trace iw cfg current(map MemoryEvent pending++[MemoryEvent event])last).
 { eapply reference_trace_append;[exact Trace|econstructor;[exact AtLast|constructor]]. }
 destruct(reference_trace_pull_memory_event _ _ pending[]current last event Full Independent)as[final[Ordered Equal]].
 rewrite app_nil_r in Ordered.
 destruct(reference_trace_cons_inv _ _ _ _ _ _ Ordered)as[first[Head Tail]].
 pose proof(reference_memory_event_unique _ _ _ _ _ _ Head Execute)as Exact;subst first.
 split;[exact Writes|exists final;split;[exact Tail|]].
 eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Equal|apply byte_memory_equiv_sym;exact LastEqual].
Qed.

Theorem reference_trace_reflects_read:forall iw cfg current events ahead read,
 reference_trace iw cfg current events ahead->event_valid iw cfg current read->read_event_effect iw cfg ahead read->
 trace_preserves_read events read->read_event_effect iw cfg current read.
Proof.
 intros iw cfg current events ahead read Trace;induction Trace;intros Valid Read Independent;[exact Read|].
 assert(Tail:trace_preserves_read rest read)by(intros w Member Mode;apply Independent;[right;exact Member|exact Mode]).
 assert(MiddleValid:event_valid iw cfg middle read).
 { eapply event_valid_headers_equal;[eapply reference_event_headers_equal;exact H|exact Valid]. }
 pose proof(IHTrace MiddleValid Read Tail)as MiddleRead.
 destruct H;[exact MiddleRead| |exact MiddleRead].
 eapply nonconflicting_write_reflects_read;[exact H|exact Valid|exact H0|exact MiddleRead|].
 apply Independent;[left;reflexivity|exact(proj1 H0)].
Qed.
Theorem pending_write_frame_read:forall iw cfg pending current ahead read,
 pending_write_frame iw cfg pending current ahead->event_valid iw cfg ahead read->read_event_effect iw cfg ahead read->
 (forall earlier,In earlier pending->~byte_conflict earlier read)->read_event_effect iw cfg current read.
Proof.
 intros iw cfg pending current ahead read Frame Valid Read Independent.
 pose proof(pending_write_frame_headers _ _ _ _ _ Frame)as Headers.
 destruct Frame as[Writes[completed[Trace Same]]].
 eapply reference_trace_reflects_read;[exact Trace| | |].
 - eapply event_valid_headers_equal;[apply memory_headers_equal_sym;exact Headers|exact Valid].
 - eapply read_event_effect_equiv;[apply byte_memory_equiv_sym;exact Same|exact Read].
 - intros earlier Member Mode;apply in_map_iff in Member as[event[Equal Present]];injection Equal as Equal;subst event;apply Independent;exact Present.
Qed.

Lemma collective_memory_reference_event:forall settings capabilities thread memory next after event,
 step_collective_thread settings capabilities thread memory=Returned(next,after)->collective_access settings thread memory=Returned(Some event)->
 reference_event_step(launch_index_width(settings_limits settings))(settings_memory settings)memory(MemoryEvent event)after.
Proof.
 intros settings capabilities thread memory next after event Step Access.
 pose proof(collective_access_valid _ _ _ _ Access)as Valid.
 destruct(collective_access_effect _ _ _ _ _ _ _ Step Access)as[[Same Read]|Write].
 - subst after;eapply ReferenceRead;[exact Valid|exact Read].
 - eapply ReferenceWrite;[exact Valid|exact Write].
Qed.

Theorem pending_write_frame_collective_replay:forall settings capabilities pending current ahead thread next ahead_after observation,
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)pending current ahead->
 step_collective_thread settings capabilities thread ahead=Returned(next,ahead_after)->
 collective_access settings thread ahead=Returned observation->
 (forall earlier event,In earlier pending->observation=Some event->~byte_conflict earlier event)->
 exists after,step_collective_thread settings capabilities thread current=Returned(next,after)/\
 collective_access settings thread current=Returned observation/\
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)pending after ahead_after.
Proof.
 intros settings capabilities pending current ahead thread next ahead_after observation Frame Step Access Independent.
 assert(Headers:memory_headers_equal ahead current)by(apply memory_headers_equal_sym;eapply pending_write_frame_headers;exact Frame).
 assert(Reads:read_observation_holds(launch_index_width(settings_limits settings))(settings_memory settings)current observation).
 { destruct observation as[event|];[|exact I];intro Mode.
   eapply pending_write_frame_read;[exact Frame|exact(collective_access_valid _ _ _ _ Access)| |].
   - exact(collective_observation_read _ _ _ _ _ _ _ Step Access Mode).
   - intros earlier Member;apply(Independent earlier event Member eq_refl). }
 destruct(step_collective_thread_replay _ _ _ _ _ _ _ _ Headers Step Access Reads)as[after[Execute Recorded]].
 exists after;split;[exact Execute|];split;[exact Recorded|].
 destruct observation as[event|].
 - eapply pending_write_frame_step;[exact Frame| | |].
   + intros earlier Member;apply(Independent earlier event Member eq_refl).
   + eapply collective_memory_reference_event;[exact Execute|exact Recorded].
   + eapply collective_memory_reference_event;[exact Step|exact Access].
 - pose proof(collective_silent_memory _ _ _ _ _ _ Step Access)as A.
   pose proof(collective_silent_memory _ _ _ _ _ _ Execute Recorded)as B;subst;exact Frame.
Qed.

Definition pending_access_independentb pending event:=forallb(fun earlier=>negb(byte_conflictb earlier event))pending.
Theorem pending_access_independentb_spec:forall pending event,
 pending_access_independentb pending event=true<->forall earlier,In earlier pending->~byte_conflict earlier event.
Proof.
 intros pending event;unfold pending_access_independentb;rewrite forallb_forall;split;intros Checked earlier Member.
 - specialize(Checked earlier Member);apply Bool.negb_true_iff in Checked;intro Conflict;apply byte_conflictb_spec in Conflict;congruence.
 - apply Bool.negb_true_iff;destruct(byte_conflictb earlier event)eqn:Conflict;[|reflexivity].
   exfalso;apply(Checked earlier Member);apply byte_conflictb_spec;exact Conflict.
Qed.

(** * Exact byte framing from actual execution footprints.
    Every byte outside the trace's write intervals retains its initial value.
    This theorem applies to all kernels and allocation permissions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Trace Interleaving Barrier.
Import ListNotations.
Open Scope Z_scope.
Definition memory_cell (memory:byte_memory) id offset := match memory id with
  | Some allocation=>allocation_cells allocation offset | None=>None end.
Definition access_avoids_byte id offset event : Prop := event_mode event=ReadAccess \/
  id<>event_allocation event \/ offset<event_offset event \/
  event_offset event+Z.of_nat (List.length (event_bytes event))<=offset.
Definition machine_event_avoids_byte id offset event : Prop := match event with
  | MemoryEvent access=>access_avoids_byte id offset access | PublicationEvent _=>True end.
Theorem reference_event_frames_byte : forall iw cfg memory event next id offset,
  reference_event_step iw cfg memory event next -> machine_event_avoids_byte id offset event ->
  memory_cell next id offset=memory_cell memory id offset.
Proof.
  intros iw cfg memory event next id offset Hstep Havoid;destruct Hstep;try reflexivity.
  cbn [machine_event_avoids_byte access_avoids_byte] in Havoid.
  destruct H0 as [Hmode [allocation [value [Eallocation [Htype [Evalue Enext]]]]]].
  destruct Havoid as [Hread|[Hother|Hrange]];[congruence| |].
  - rewrite Enext;unfold memory_cell;rewrite replace_allocation_other;[reflexivity|exact Hother].
  - destruct (Nat.eq_dec id (event_allocation e)) as [Eid|Hother].
    + subst id;rewrite Enext;unfold memory_cell;rewrite replace_allocation_same,Eallocation;cbn [allocation_cells].
      apply write_bytes_frame;exact Hrange.
    + rewrite Enext;unfold memory_cell;rewrite replace_allocation_other;[reflexivity|exact Hother].
Qed.
Theorem reference_trace_frames_byte : forall iw cfg memory events next id offset,
  reference_trace iw cfg memory events next -> Forall (machine_event_avoids_byte id offset) events ->
  memory_cell next id offset=memory_cell memory id offset.
Proof.
  intros iw cfg memory events next id offset Htrace;induction Htrace;intros Havoid;[reflexivity|].
  inversion Havoid;subst;rewrite IHHtrace by assumption;eapply reference_event_frames_byte;eassumption.
Qed.
Theorem actual_trace_frames_byte : forall schedule initial next events id offset,
  run_trace schedule initial=Returned (next,events) -> Forall (machine_event_avoids_byte id offset) events ->
  memory_cell (collective_memory next) id offset=memory_cell (collective_memory initial) id offset.
Proof. intros;eapply reference_trace_frames_byte;[eapply run_trace_reference_memory;exact H|exact H0]. Qed.

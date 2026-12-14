(** * Source phase discipline derives executable trace admission
    Ordering is a source proof condition over actual modeled executions. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory Memref RankedLayout ThreadStep Interleaving Barrier AccessEvents Trace Ordering FiniteMemory
  OperationalConfluence PhaseSchedule CollectiveRank BlockCommutation Progress.
Import ListNotations.
Definition phase_ordered_trace trace : Prop := forall i j a b,
  (i<j)%nat -> nth_error trace i=Some (MemoryEvent a) -> nth_error trace j=Some (MemoryEvent b) ->
  byte_conflict a b -> order_edge trace i j.
Lemma publications_firstn_complete : forall n trace k publication,
  (k<n)%nat -> nth_error trace k=Some (PublicationEvent publication) -> In publication (publications (firstn n trace)).
Proof.
  induction n as [|n IH];intros trace k publication Hlt Hpub;[lia|].
  destruct trace as [|[access|head] rest];destruct k as [|k];cbn in Hpub;try discriminate;cbn.
  - exact (IH rest k publication ltac:(lia) Hpub).
  - inversion Hpub;subst;left;reflexivity.
  - right;exact (IH rest k publication ltac:(lia) Hpub).
Qed.
Lemma ordered_pairb_complete : forall seen a b,
  (byte_conflict a b -> witnessed_order seen a b) -> ordered_pairb seen a b=true.
Proof.
  intros seen a b H;unfold ordered_pairb.
  destruct (byte_conflictb a b) eqn:E;cbn;[|reflexivity].
  apply byte_conflictb_spec in E;destruct (H E) as [Howner|[p [Hin Hp]]].
  - rewrite (proj2 (owner_eqb_spec _ _) Howner);reflexivity.
  - assert (Ep:existsb (fun p=>publication_ordersb p a b) seen=true).
    { apply existsb_exists;exists p;split;[exact Hin|apply publication_ordersb_spec;exact Hp]. }
    rewrite Ep,Bool.orb_true_r;reflexivity.
Qed.
Lemma check_after_complete : forall rest a seen,
  (forall j b,nth_error rest j=Some (MemoryEvent b) -> byte_conflict a b ->
    witnessed_order (seen++publications (firstn j rest)) a b) -> check_after a seen rest=true.
Proof.
  induction rest as [|[head|p] rest IH];intros a seen H;cbn;[reflexivity| |].
  - apply Bool.andb_true_iff;split.
    + apply ordered_pairb_complete;intros Hconf;specialize (H 0%nat head eq_refl Hconf);cbn in H;rewrite app_nil_r in H;exact H.
    + apply IH;intros j b Hb Hconf;exact (H (S j) b Hb Hconf).
  - apply IH;intros j b Hb Hconf;specialize (H (S j) b Hb Hconf);cbn in H.
    rewrite <- app_assoc;exact H.
Qed.
Lemma order_edge_tail : forall trace event i j,
  order_edge (event::trace) (S i) (S j) -> order_edge trace i j.
Proof.
  intros trace event i j H;inversion H;subst.
  - eapply ProgramOrder;cbn in *;eauto;lia.
  - destruct k as [|k];[lia|]. eapply BlockPublicationOrder with (k:=k);cbn in *;eauto;lia.
Qed.
Lemma phase_ordered_trace_tail : forall trace event,
  phase_ordered_trace (event::trace) -> phase_ordered_trace trace.
Proof. intros trace event H i j a b Hlt Ha Hb Hconf;apply order_edge_tail with event;eapply H;[lia|exact Ha|exact Hb|exact Hconf]. Qed.
Lemma phase_ordered_trace_head : forall trace a,
  phase_ordered_trace (MemoryEvent a::trace) -> forall j b,
  nth_error trace j=Some (MemoryEvent b) -> byte_conflict a b -> witnessed_order (publications (firstn j trace)) a b.
Proof.
  intros trace a H j b Hb Hconf;pose proof (H 0%nat (S j) a b ltac:(lia) eq_refl Hb Hconf) as Ho.
  inversion Ho;subst;cbn in *.
  - assert (a0=a) by congruence;assert (b0=b) by congruence;subst;left;assumption.
  - destruct k as [|k];[lia|]. assert (a0=a) by congruence;assert (b0=b) by congruence;subst.
    right;exists p;split;[eapply publications_firstn_complete;cbn in *;eauto;lia|assumption].
Qed.
Theorem check_no_unordered_conflict_complete : forall trace,
  phase_ordered_trace trace -> check_no_unordered_conflict trace=true.
Proof.
  induction trace as [|[a|p] rest IH];intros H;cbn;[reflexivity| |].
  - apply Bool.andb_true_iff;split.
    + apply check_after_complete;intros j b Hb Hconf;cbn;exact (phase_ordered_trace_head _ _ H _ _ Hb Hconf).
    + apply IH;eapply phase_ordered_trace_tail;exact H.
  - apply IH;eapply phase_ordered_trace_tail;exact H.
Qed.
Theorem check_phase_ordered_trace_spec : forall trace,
  check_no_unordered_conflict trace=true <-> phase_ordered_trace trace.
Proof. intros trace;split;intros H;[exact (check_no_unordered_conflict_direct trace H)|apply check_no_unordered_conflict_complete;exact H]. Qed.
Theorem finite_phase_trace_admission : forall iw cfg entries trace next,
  check_finite_memory cfg entries=true -> reference_trace iw cfg (listed_memory entries) trace next ->
  phase_ordered_trace trace -> check_finite_trace iw cfg entries trace=true.
Proof. intros;eapply finite_reference_trace_admission;[exact H|exact H0|apply check_no_unordered_conflict_complete;exact H1]. Qed.
Definition descriptor_injective descriptor : Prop := forall indices other,
  indices_check (view_extents descriptor) indices=true -> indices_check (view_extents descriptor) other=true ->
  memref_byte_offset descriptor indices=memref_byte_offset descriptor other -> indices=other.
Lemma identity_descriptor_injective : forall descriptor,
  row_major_layout (view_offset descriptor) (view_extents descriptor) (view_strides descriptor) -> descriptor_injective descriptor.
Proof. intros descriptor H indices other Hi Ho Eq;eapply identity_memref_indices_injective;eassumption. Qed.
Definition thread_layouts_valid thread : Prop := match thread_state (collective_thread thread) with
| ThreadRunning _ _ _ env _=>forall id descriptor,env id=Some (MemrefBinding descriptor) -> descriptor_injective descriptor
| ThreadFinished=>True end.
Definition state_layouts_valid state : Prop := Forall thread_layouts_valid (collective_threads state).
Record phase_source_certificate initial := {
  phase_operational:operational_source_certificate initial;
  phase_source_layouts:forall state,reachable_collective initial state -> state_layouts_valid state;
  phase_source_order:forall schedule final events,run_trace schedule initial=Returned (final,events) -> phase_ordered_trace events;
}.
Theorem phase_source_reference_exists : forall initial (certificate:phase_source_certificate initial),
  exists schedule final events,
  run_phase_schedule (collective_variant initial) initial=Returned (schedule,(final,events)) /\
  run_trace schedule initial=Returned (final,events) /\ collective_finished final /\ phase_ordered_trace events /\
  forall other_schedule other other_events,maximal_finite_execution initial other_schedule other other_events -> block_state_equiv final other.
Proof.
  intros initial certificate;destruct (bounded_phase_reference initial (phase_operational initial certificate))
    as [schedule [final [events [Ephase [Erun [Hfinished [Hbound Hother]]]]]]].
  exists schedule,final,events;split;[exact Ephase|]. split;[exact Erun|]. split;[exact Hfinished|].
  split;[exact (phase_source_order initial certificate _ _ _ Erun)|exact Hother].
Qed.

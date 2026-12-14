(** * Nonconflicting reference memory events admit a commuting diamond
    Publication is excluded. Thread control and program-order admissibility
    require separate operational scheduling laws. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Trace Ordering Barrier Interleaving AddressBinding
  StableReads MemoryEquivalence ReferenceVisibility.
Import ListNotations.
Open Scope Z_scope.
Theorem write_event_replay : forall iw cfg source after memory event,
  write_event_effect cfg source after event -> event_valid iw cfg memory event ->
  write_event_effect cfg memory (apply_event_write memory event) event.
Proof.
  intros iw cfg source after memory event [Hm [a [z [Ha [Hv [Hb He]]]]]] [b [Hlookup _]].
  split;[exact Hm|]. exists b,z. split;[exact Hlookup|]. split;[exact Hv|]. split;[exact Hb|].
  unfold apply_event_write. rewrite Hlookup. reflexivity.
Qed.
Theorem nonconflicting_write_reflects_read : forall iw cfg memory next w r,
  event_valid iw cfg memory w -> event_valid iw cfg memory r -> write_event_effect cfg memory next w ->
  read_event_effect iw cfg next r -> ~byte_conflict w r -> read_event_effect iw cfg memory r.
Proof.
  intros iw cfg memory next w r Hwv Hrv Hw Hr Hconf.
  destruct Hw as [Hmode [a [z [Ha [Hvalue [Hbytes Em]]]]]].
  destruct Hr as [Hrmode [after [Hafter [Hread Hdecoded]]]].
  split;[exact Hrmode|]. rewrite Em in Hafter.
  destruct (Nat.eq_dec (event_allocation r) (event_allocation w)) as [E|E].
  - rewrite E,replace_allocation_same in Hafter. inversion Hafter;subst after. cbn in Hread.
    exists a. split;[rewrite E;exact Ha|]. split;[|exact Hdecoded].
    destruct Hwv as [wa [Hwa [Hwd [Hwb Hrest]]]]. destruct Hrest as [_ [_ [_ [_ [Hlen _]]]]].
    rewrite Ha in Hwa. inversion Hwa;subst wa.
    destruct Hrv as [ra [Hra [Hrd [Hrb _]]]]. rewrite E,Ha in Hra. inversion Hra;subst ra.
    assert (Hdomain : event_domain w=event_domain r) by congruence.
    pose proof (no_conflict_separates_write w r Hmode Hdomain Hconf) as Hsep.
    unfold event_end,event_address in Hsep. rewrite Hwb,Hrb in Hsep.
    rewrite read_bytes_write_disjoint in Hread;[exact Hread|]. rewrite Hlen. destruct Hsep;[right|left];lia.
  - rewrite replace_allocation_other in Hafter by exact E. exists after. repeat split;assumption.
Qed.
Theorem reference_memory_event_diamond : forall iw cfg memory middle next a b,
  reference_event_step iw cfg memory (MemoryEvent a) middle ->
  reference_event_step iw cfg middle (MemoryEvent b) next -> ~byte_conflict a b ->
  exists swapped final,
    reference_event_step iw cfg memory (MemoryEvent b) swapped /\
    reference_event_step iw cfg swapped (MemoryEvent a) final /\ byte_memory_equiv final next.
Proof.
  intros iw cfg memory middle next a b Ha Hb Hconf.
  inversion Ha as [m ar Hvalid_a Hread_a|m middle' aw Hvalid_a Hwrite_a|];subst.
  - inversion Hb as [m br Hvalid_b Hread_b|m next' bw Hvalid_b Hwrite_b|];subst.
    + exists next,next. split;[apply ReferenceRead;assumption|]. split;[apply ReferenceRead;assumption|apply byte_memory_equiv_refl].
    + assert (Hconf' : ~byte_conflict b a) by (intros H;apply Hconf;apply byte_conflict_symmetric;exact H).
      destruct (nonconflicting_write_preserves_read _ _ _ _ _ _ Hvalid_b Hvalid_a Hwrite_b Hread_a Hconf') as [Hva Hra].
      exists next,next. split;[apply ReferenceWrite;assumption|]. split;[apply ReferenceRead;assumption|apply byte_memory_equiv_refl].
  - assert (Hvalid_b_before : event_valid iw cfg memory b).
    { eapply event_valid_headers_equal;[apply memory_headers_equal_sym;eapply write_event_headers_equal;exact Hwrite_a|].
      inversion Hb;assumption. }
    inversion Hb as [m br Hvalid_b Hread_b|m next' bw Hvalid_b Hwrite_b|];subst.
    + pose proof (nonconflicting_write_reflects_read _ _ _ _ _ _ Hvalid_a Hvalid_b_before Hwrite_a Hread_b Hconf) as Hrb.
      exists memory,next. split;[apply ReferenceRead;assumption|]. split;[apply ReferenceWrite;assumption|apply byte_memory_equiv_refl].
    + pose proof (write_event_replay _ _ _ _ _ _ Hwrite_b Hvalid_b_before) as Hwb.
      pose proof (write_event_preserves_valid _ _ _ _ _ _ Hwb Hvalid_a) as Hva.
      pose proof (write_event_replay _ _ _ _ _ _ Hwrite_a Hva) as Hwa.
      exists (apply_event_write memory b),(apply_event_write (apply_event_write memory b) a).
      split;[apply ReferenceWrite;assumption|]. split;[apply ReferenceWrite;assumption|].
      pose proof (write_event_effect_exact _ _ _ _ Hwrite_a) as Ea.
      pose proof (write_event_effect_exact _ _ _ _ Hwrite_b) as Eb.
      rewrite <- Eb,<- Ea. apply byte_memory_equiv_sym.
      apply (nonconflicting_writes_commute iw cfg memory a b);try assumption;exact (proj1 Hwrite_a) || exact (proj1 Hwrite_b).
Qed.
Theorem reference_event_equiv_transport : forall iw cfg memory other event next,
  byte_memory_equiv memory other -> reference_event_step iw cfg memory event next ->
  exists final, reference_event_step iw cfg other event final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg memory other event next He Hstep. destruct Hstep.
  - exists other. split;[apply ReferenceRead;[eapply event_valid_equiv|eapply read_event_effect_equiv];eassumption|exact He].
  - assert (Hv : event_valid iw cfg other e) by (eapply event_valid_equiv;eassumption).
    exists (apply_event_write other e). split;[apply ReferenceWrite;[exact Hv|eapply write_event_replay;eassumption]|].
    rewrite <- (write_event_effect_exact _ _ _ _ H0). apply apply_event_write_equiv. exact He.
  - exists other. split;[apply ReferencePublication|exact He].
Qed.
Theorem reference_trace_equiv_transport : forall iw cfg memory events next other,
  reference_trace iw cfg memory events next -> byte_memory_equiv memory other ->
  exists final, reference_trace iw cfg other events final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg memory events next other Htrace. revert other. induction Htrace;intros other He.
  - exists other. split;[constructor|exact He].
  - destruct (reference_event_equiv_transport _ _ _ _ _ _ He H) as [after [Hs Ha]].
    destruct (IHHtrace after Ha) as [final [Ht Hf]]. exists final. split;[eapply ReferenceMore;eassumption|exact Hf].
Qed.
Lemma reference_trace_cons_inv : forall iw cfg memory event rest next,
  reference_trace iw cfg memory (event::rest) next -> exists middle,
    reference_event_step iw cfg memory event middle /\ reference_trace iw cfg middle rest next.
Proof. intros. inversion H;subst;eauto. Qed.
Theorem reference_trace_adjacent_memory_swap : forall iw cfg memory a b rest next,
  reference_trace iw cfg memory (MemoryEvent a::MemoryEvent b::rest) next -> ~byte_conflict a b ->
  exists final, reference_trace iw cfg memory (MemoryEvent b::MemoryEvent a::rest) final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg memory a b rest next Htrace Hconf.
  destruct (reference_trace_cons_inv _ _ _ _ _ _ Htrace) as [middle [Ha Htail]].
  destruct (reference_trace_cons_inv _ _ _ _ _ _ Htail) as [after [Hb Hrest]].
  destruct (reference_memory_event_diamond _ _ _ _ _ _ _ Ha Hb Hconf) as [swapped [last [Hb' [Ha' He]]]].
  destruct (reference_trace_equiv_transport _ _ _ _ _ _ Hrest (byte_memory_equiv_sym _ _ He)) as [final [Hf Hsame]].
  exists final. split;[eapply ReferenceMore;[exact Hb'|eapply ReferenceMore;[exact Ha'|exact Hf]]|exact Hsame].
Qed.
Theorem reference_trace_contextual_memory_swap : forall iw cfg prefix memory a b suffix next,
  reference_trace iw cfg memory (prefix++MemoryEvent a::MemoryEvent b::suffix) next -> ~byte_conflict a b ->
  exists final, reference_trace iw cfg memory (prefix++MemoryEvent b::MemoryEvent a::suffix) final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg prefix. induction prefix as [|event rest IH];intros memory a b suffix next Htrace Hconf.
  - eapply reference_trace_adjacent_memory_swap;eassumption.
  - cbn in Htrace. destruct (reference_trace_cons_inv _ _ _ _ _ _ Htrace) as [middle [Hs Htail]].
    destruct (IH _ _ _ _ _ Htail Hconf) as [final [Hf He]]. exists final. split;[cbn;eapply ReferenceMore;eassumption|exact He].
Qed.
Inductive phase_reordering : list machine_event -> list machine_event -> Prop :=
  | PhaseRefl : forall events, phase_reordering events events
  | PhaseSwap : forall prefix suffix a b,
      event_owner a<>event_owner b -> ~byte_conflict a b ->
      phase_reordering (prefix++MemoryEvent a::MemoryEvent b::suffix) (prefix++MemoryEvent b::MemoryEvent a::suffix)
  | PhaseTrans : forall first middle last, phase_reordering first middle -> phase_reordering middle last -> phase_reordering first last.
Theorem phase_reordering_symmetric : forall first last, phase_reordering first last -> phase_reordering last first.
Proof.
  intros first last H. induction H.
  - constructor.
  - apply PhaseSwap;[congruence|intros Hc;apply H0;apply byte_conflict_symmetric;exact Hc].
  - eapply PhaseTrans;[exact IHphase_reordering2|exact IHphase_reordering1].
Qed.
Theorem phase_reordering_preserves_reference : forall iw cfg first last memory next,
  phase_reordering first last -> reference_trace iw cfg memory first next ->
  exists final, reference_trace iw cfg memory last final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg first last memory next Hr. revert memory next. induction Hr;intros memory next Htrace.
  - exists next. split;[exact Htrace|apply byte_memory_equiv_refl].
  - eapply reference_trace_contextual_memory_swap;eassumption.
  - destruct (IHHr1 _ _ Htrace) as [after [Ht He]]. destruct (IHHr2 _ _ Ht) as [final [Hf Hsame]].
    exists final. split;[exact Hf|eapply byte_memory_equiv_trans;eassumption].
Qed.
Theorem phase_reordering_permutation : forall first last,
  phase_reordering first last -> Permutation first last.
Proof.
  intros first last H. induction H;[reflexivity| |eapply Permutation_trans;eassumption].
  apply Permutation_app_head. apply perm_swap.
Qed.
Definition publication_events events := filter (fun event => match event with PublicationEvent _ => true | _ => false end) events.
Theorem phase_reordering_publications : forall first last,
  phase_reordering first last -> publication_events first=publication_events last.
Proof.
  intros first last H. induction H;[reflexivity| |congruence].
  unfold publication_events. rewrite !filter_app. reflexivity.
Qed.
Definition owner_projection_select owner event := match event with
  | MemoryEvent access => owner_eqb owner (event_owner access)
  | PublicationEvent publication => N.eqb (context_block owner) (publication_block publication) end.
Definition owner_projection owner events := filter (owner_projection_select owner) events.
Theorem phase_reordering_owner_projection : forall first last owner,
  phase_reordering first last -> owner_projection owner first=owner_projection owner last.
Proof.
  intros first last owner H. induction H;[reflexivity| |congruence].
  unfold owner_projection. rewrite !filter_app. cbn.
  destruct (owner_eqb owner (event_owner a)) eqn:Ea;
  destruct (owner_eqb owner (event_owner b)) eqn:Eb;cbn;try reflexivity.
  apply owner_eqb_spec in Ea,Eb. congruence.
Qed.
Theorem phase_reordering_length : forall first last, phase_reordering first last -> length first=length last.
Proof. intros. apply Permutation_length. apply phase_reordering_permutation. exact H. Qed.

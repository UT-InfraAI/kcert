(** * Checked metadata and scalar observations for baseline byte traces
    Publication origin, full caller coverage, and universal program conditions
    remain independent obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Trace Ordering MemoryEquivalence AddressBinding ReadFrom ReferenceVisibility TraceValues.
From Kcert.Spec.target Require Import Visibility.
Import ListNotations.
Open Scope Z_scope.
Lemma forallb_byte_valid_spec : forall bytes, forallb byte_validb bytes=true <-> Forall byte_valid bytes.
Proof.
  intros. rewrite forallb_forall,Forall_forall. split; intros H byte Hin; specialize (H _ Hin); apply byte_validb_spec; exact H.
Qed.
Definition check_access_event iw cfg m e := match m (event_allocation e) with
  | None => false
  | Some a => domain_eqb (event_domain e) (allocation_domain a) && (event_base e =? allocation_base a) &&
      allocation_validb cfg a && byte_access_check cfg (event_owner e) (event_mode e) a (event_offset e) (event_width e) &&
      scalar_type_eqb (value_type (event_value e)) (storage_type (event_width e)) && value_wfb iw (event_value e) &&
      Nat.eqb (length (event_bytes e)) (storage_bytes (event_width e)) && forallb byte_validb (event_bytes e) end.
Theorem check_access_event_spec : forall iw cfg m e,
  check_access_event iw cfg m e=true <-> event_valid iw cfg m e.
Proof.
  intros. unfold check_access_event,event_valid. destruct (m (event_allocation e)) as [a|] eqn:E.
  - rewrite !Bool.andb_true_iff,domain_eqb_spec,Z.eqb_eq,allocation_validb_spec,byte_access_check_spec,
      scalar_type_eqb_spec,value_wfb_spec,Nat.eqb_eq,forallb_byte_valid_spec.
    split; [intros H; exists a; split; [reflexivity|tauto]|intros [b [Hb Hrest]]; inversion Hb; subst b; tauto].
  - split; [intros;discriminate|intros [a [Ha _]];discriminate].
Qed.
Definition trace_accesses_valid iw cfg m trace := Forall (fun event => match event with
  | MemoryEvent e => event_valid iw cfg m e | PublicationEvent _ => True end) trace.
Definition check_trace_accesses iw cfg m trace := forallb (fun event => match event with
  | MemoryEvent e => check_access_event iw cfg m e | PublicationEvent _ => true end) trace.
Theorem check_trace_accesses_spec : forall iw cfg m trace,
  check_trace_accesses iw cfg m trace=true <-> trace_accesses_valid iw cfg m trace.
Proof.
  intros. unfold check_trace_accesses,trace_accesses_valid. rewrite forallb_forall,Forall_forall.
  split; intros H [e|p] Hin; specialize (H _ Hin); cbn in *; auto; apply check_access_event_spec; assumption.
Qed.
Theorem reference_trace_initial_accesses_valid : forall iw cfg m trace next,
  reference_trace iw cfg m trace next -> trace_accesses_valid iw cfg m trace.
Proof.
  intros iw cfg m trace next Htrace. induction Htrace; [constructor|]. constructor.
  - destruct H; cbn; auto.
  - unfold trace_accesses_valid in *. apply Forall_forall. intros [e|p] Hin; [|exact I].
    pose proof (proj1 (Forall_forall _ _) IHHtrace (MemoryEvent e) Hin) as Hv. cbn in Hv.
    eapply event_valid_headers_equal; [apply memory_headers_equal_sym; eapply reference_event_headers_equal; exact H|exact Hv].
Qed.
Lemma check_sequential_visibility_complete : forall initial trace,
  sequential_byte_visibility initial trace ->
  (forall i r, nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
    length (event_bytes r)=storage_bytes (event_width r)) -> check_sequential_visibility initial trace=true.
Proof.
  intros initial trace Hvisibility Hlength. unfold check_sequential_visibility. apply forallb_forall.
  intros i Hi. destruct (nth_error trace i) as [[r|p]|] eqn:Hr; try reflexivity.
  destruct (event_mode r) eqn:Hmode; [|reflexivity]. apply forallb_forall. intros byte Hb.
  apply in_seq in Hb. assert (Hbyte : (byte < storage_bytes (event_width r))%nat) by lia.
  destruct (nth_error (event_bytes r) byte) as [value|] eqn:Hv.
  - rewrite (Hvisibility _ _ _ _ Hr Hmode Hbyte Hv). apply Z.eqb_refl.
  - apply nth_error_None in Hv. rewrite (Hlength _ _ Hr Hmode) in Hv. lia.
Qed.
Definition trace_mappings_resolve mappings trace := Forall (fun event => match event with
  | MemoryEvent e => exists address, native_event_address mappings e=Some address | PublicationEvent _ => True end) trace.
Definition check_trace_mappings mappings trace := forallb (fun event => match event with
  | MemoryEvent e => match native_event_address mappings e with Some _ => true | None => false end
  | PublicationEvent _ => true end) trace.
Lemma check_trace_mappings_spec : forall mappings trace,
  check_trace_mappings mappings trace=true <-> trace_mappings_resolve mappings trace.
Proof.
  intros. unfold check_trace_mappings,trace_mappings_resolve. rewrite forallb_forall,Forall_forall.
  split; intros H [e|p] Hin; specialize (H _ Hin); cbn in *; try reflexivity; try exact I.
  - destruct (native_event_address mappings e) as [address|] eqn:E; [exists address;reflexivity|discriminate].
  - destruct H as [address Haddress]. rewrite Haddress. reflexivity.
Qed.
Lemma lookup_mapping_member : forall mappings id binding,
  In binding mappings -> mapping_allocation binding=id ->
  exists selected, lookup_mapping id mappings=Some selected.
Proof.
  induction mappings as [|head rest IH]; intros id binding Hin Hid; [contradiction|].
  cbn. destruct (Nat.eqb id (mapping_allocation head)) eqn:E.
  - exists head. reflexivity.
  - destruct Hin as [Ehead|Htail].
    + subst head. rewrite Hid,Nat.eqb_refl in E. discriminate.
    + eapply IH; eauto.
Qed.
Lemma covered_accesses_have_mappings : forall iw cfg m mappings trace,
  bindings_cover m mappings -> canonical_bindings_valid cfg m mappings ->
  trace_accesses_valid iw cfg m trace -> trace_mappings_resolve mappings trace.
Proof.
  intros iw cfg m mappings trace Hcover Hbindings Hvalid.
  apply Forall_forall. intros [e|p] Hin; [|exact I].
  pose proof (proj1 (Forall_forall _ _) Hvalid _ Hin) as He. cbn in He.
  destruct He as [a [Ha [Hd [Hb [Hall [Haccess Hrest]]]]]]. destruct Haccess as [Hlive _].
  destruct (Hcover _ _ Ha Hlive) as [binding [Hinbinding Hid]].
  pose proof (lookup_mapping_member mappings (event_allocation e) binding Hinbinding Hid) as Hlookup.
  destruct Hlookup as [selected Hlookup]. unfold native_event_address. rewrite Hlookup. eexists. reflexivity.
Qed.
Definition check_admissible_trace iw cfg m mappings trace :=
  check_canonical_bindings cfg m mappings && check_trace_accesses iw cfg m trace &&
  check_trace_values iw cfg trace && check_no_unordered_conflict trace &&
  check_sequential_visibility m trace && check_trace_mappings mappings trace.
Definition admissible_trace iw cfg m mappings trace : Prop :=
  canonical_bindings_valid cfg m mappings /\ trace_accesses_valid iw cfg m trace /\
  trace_values_consistent iw cfg trace /\ no_unordered_conflict trace /\
  sequential_byte_visibility m trace /\ trace_mappings_resolve mappings trace.
Theorem check_admissible_trace_sound : forall iw cfg m mappings trace,
  check_admissible_trace iw cfg m mappings trace=true -> admissible_trace iw cfg m mappings trace.
Proof.
  intros iw cfg m mappings trace H. unfold check_admissible_trace in H. rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[Hm Ha] Hv] Ho] Hb] Hmap]. split; [apply check_canonical_bindings_spec;exact Hm|].
  split; [apply check_trace_accesses_spec;exact Ha|]. split; [apply check_trace_values_spec;exact Hv|].
  split; [apply check_no_unordered_conflict_sound;exact Ho|].
  split; [apply check_sequential_visibility_sound;exact Hb|apply check_trace_mappings_spec;exact Hmap].
Qed.
Theorem reference_trace_admission : forall iw cfg m mappings trace next,
  reference_trace iw cfg m trace next -> check_canonical_bindings cfg m mappings=true -> bindings_cover m mappings ->
  check_no_unordered_conflict trace=true -> check_admissible_trace iw cfg m mappings trace=true.
Proof.
  intros iw cfg m mappings trace next Htrace Hbindings Hcover Hordered.
  pose proof (reference_trace_initial_accesses_valid _ _ _ _ _ Htrace) as Hvalid.
  pose proof (proj1 (check_canonical_bindings_spec _ _ _) Hbindings) as Hcanonical.
  assert (Hseparate : allocations_disjoint m) by (eapply canonical_bindings_allocations_disjoint; eauto).
  unfold check_admissible_trace. rewrite Hbindings,Hordered.
  rewrite (proj2 (check_trace_accesses_spec _ _ _ _) Hvalid).
  rewrite (proj2 (check_trace_values_spec _ _ _) (reference_trace_values_consistent _ _ _ _ _ Htrace)).
  assert (Hbytes : check_sequential_visibility m trace=true).
  { apply check_sequential_visibility_complete; [eapply reference_trace_sequential_visibility; eauto|].
    intros i r Hr Hmode. assert (Hin : In (MemoryEvent r) trace) by (eapply nth_error_In;exact Hr).
    pose proof (proj1 (Forall_forall _ _) Hvalid _ Hin) as He. cbn in He.
    destruct He as [a [Ha [Hd [Hb Hrest]]]]. destruct Hrest as [_ [_ [_ [_ [Hlength _]]]]]. exact Hlength. }
  rewrite Hbytes. rewrite (proj2 (check_trace_mappings_spec _ _) (covered_accesses_have_mappings _ _ _ _ _ Hcover Hcanonical Hvalid)). reflexivity.
Qed.
Theorem checked_target_read_value : forall contract iw cfg m mappings trace sources i r,
  check_admissible_trace iw cfg m mappings trace=true -> admitted_visibility contract m trace sources ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  reconstructed_read_value iw cfg m trace i r=Some (event_value r).
Proof.
  intros contract iw cfg m mappings trace sources i r Hcheck Hvisibility Hr Hmode.
  destruct (check_admissible_trace_sound _ _ _ _ _ Hcheck) as [_ [Haccess [Hvalues [Hsafe _]]]].
  assert (Hin : In (MemoryEvent r) trace) by (eapply nth_error_In;exact Hr).
  pose proof (proj1 (Forall_forall _ _) Haccess _ Hin) as Hvalid.
  pose proof (proj1 (Forall_forall _ _) Hvalues _ Hin) as Hvalue. cbn in Hvalid,Hvalue.
  destruct Hvalid as [a [Ha [Hd [Hb Hrest]]]]. destruct Hrest as [_ [_ [_ [_ [Hlength _]]]]].
  eapply target_typed_read_value; eauto.
Qed.
Theorem checked_reference_target_witness : forall contract iw cfg m mappings trace next,
  check_admissible_trace iw cfg m mappings trace=true -> bindings_cover m mappings ->
  reference_trace iw cfg m trace next -> exists sources, admitted_visibility contract m trace sources.
Proof.
  intros contract iw cfg m mappings trace next Hcheck Hcover Htrace.
  destruct (check_admissible_trace_sound _ _ _ _ _ Hcheck) as [Hbindings _].
  eapply reference_trace_target_witness; [exact Htrace|].
  eapply canonical_bindings_allocations_disjoint; eauto.
Qed.
Theorem checked_trace_target_witness : forall contract iw cfg m mappings trace,
  check_admissible_trace iw cfg m mappings trace=true -> exists sources, admitted_visibility contract m trace sources.
Proof.
  intros contract iw cfg m mappings trace Hcheck.
  destruct (check_admissible_trace_sound _ _ _ _ _ Hcheck) as [_ [_ [_ [_ [Hbytes _]]]]].
  apply target_visibility_has_witness. exact Hbytes.
Qed.
Theorem checked_native_access_bounds : forall iw cfg m mappings trace i e,
  check_admissible_trace iw cfg m mappings trace=true -> nth_error trace i=Some (MemoryEvent e) ->
  exists address, native_event_address mappings e=Some address /\
    0 <= address < address_capacity cfg (event_domain e) /\
    address+Z.of_nat (storage_bytes (event_width e)) <= address_capacity cfg (event_domain e) /\
    address mod config_alignment cfg (event_width e)=0.
Proof.
  intros iw cfg m mappings trace i e Hcheck He.
  destruct (check_admissible_trace_sound _ _ _ _ _ Hcheck) as [Hbindings [Hvalid [Hvalues [Hsafe [Hbytes Hmapped]]]]].
  assert (Hin : In (MemoryEvent e) trace) by (eapply nth_error_In; exact He).
  pose proof (proj1 (Forall_forall _ _) Hvalid _ Hin) as Hv.
  pose proof (proj1 (Forall_forall _ _) Hmapped _ Hin) as Hm. cbn in Hv,Hm.
  destruct Hm as [address Haddress]. exists address. split; [exact Haddress|].
  eapply native_event_address_safe; eauto.
Qed.

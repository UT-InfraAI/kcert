(** * Reference memory correspondence with independent byte visibility witnesses *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Interleaving Barrier Trace Ordering StableReads MemoryEquivalence AddressBinding ReadFrom.
From Kcert.Spec.target Require Import Visibility.
Import ListNotations.
Open Scope Z_scope.

Lemma read_bytes_lookup : forall n cells offset bytes i value,
  read_bytes cells offset n = Returned bytes -> nth_error bytes i = Some value ->
  cells (offset+Z.of_nat i) = Some value.
Proof.
  induction n as [|n IH]; intros cells offset bytes i value Hread Hvalue.
  - cbn in Hread. inversion Hread; subst bytes. destruct i; discriminate.
  - cbn in Hread. destruct (cells offset) as [head|] eqn:E; [|discriminate].
    destruct (byte_validb head); [|discriminate].
    destruct (read_bytes cells (offset+1) n) as [tail|r| |r|r] eqn:Et; cbn in Hread; try discriminate.
    inversion Hread; subst bytes. destruct i as [|i]; cbn in Hvalue.
    + inversion Hvalue; subst value. replace (offset+Z.of_nat O) with offset by lia. exact E.
    + replace (offset+Z.of_nat (S i)) with (offset+1+Z.of_nat i) by lia. eapply IH; eauto.
Qed.
Lemma memory_headers_equal_sym : forall m n, memory_headers_equal m n -> memory_headers_equal n m.
Proof. intros m n H id. symmetry. apply H. Qed.
Lemma event_valid_headers_equal : forall iw cfg m n e,
  memory_headers_equal m n -> event_valid iw cfg m e -> event_valid iw cfg n e.
Proof.
  intros iw cfg m n e H [a [Ha Hrest]]. specialize (H (event_allocation e)). rewrite Ha in H.
  destruct (n (event_allocation e)) as [b|] eqn:Hb; [|discriminate].
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc].
  cbn in H. inversion H; subst. eexists. split; [exact Hb|exact Hrest].
Qed.
Lemma allocations_disjoint_headers_equal : forall m n,
  memory_headers_equal m n -> allocations_disjoint m -> allocations_disjoint n.
Proof.
  intros m n Hheaders Hdisjoint i j a b Hneq Ha Hb Hal Hbl Hd.
  pose proof (Hheaders i) as Hi. pose proof (Hheaders j) as Hj. rewrite Ha in Hi. rewrite Hb in Hj.
  destruct (m i) as [c|] eqn:Hc; [|discriminate]. destruct (m j) as [d|] eqn:Hd'; [|discriminate].
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc],
    c as [cd cb csz cl cr cw cc],d as [dd db dsz dl dr dw dc].
  cbn in Hi,Hj. inversion Hi; inversion Hj; subst. eapply (Hdisjoint i j _ _ Hneq Hc Hd'); eauto.
Qed.
Lemma reference_trace_preserves_event_valid : forall iw cfg m trace next e,
  reference_trace iw cfg m trace next -> event_valid iw cfg m e -> event_valid iw cfg next e.
Proof. intros. eapply event_valid_headers_equal; [eapply reference_trace_headers_equal; eauto|exact H0]. Qed.
Lemma reference_trace_preserves_disjoint : forall iw cfg m trace next,
  reference_trace iw cfg m trace next -> allocations_disjoint m -> allocations_disjoint next.
Proof. intros. eapply allocations_disjoint_headers_equal; [eapply reference_trace_headers_equal; eauto|exact H0]. Qed.

Lemma covering_write_same_allocation : forall iw cfg m w r byte value,
  allocations_disjoint m -> event_valid iw cfg m w -> event_valid iw cfg m r ->
  (byte < storage_bytes (event_width r))%nat ->
  write_byte_value (MemoryEvent w) r byte = Some value -> event_allocation w = event_allocation r.
Proof.
  intros iw cfg m w r byte value Hdisjoint
    [a [Ha [Hwd [Hwb [_ [Hwa _]]]]]] [b [Hb [Hrd [Hrb [_ [Hra _]]]]]] Hbyte Hvalue.
  destruct (Nat.eq_dec (event_allocation w) (event_allocation r)) as [E|E]; [exact E|].
  unfold write_byte_value in Hvalue. destruct (_ && _ && _ && _) eqn:Hcheck; [|discriminate].
  rewrite !Bool.andb_true_iff,access_writes_spec,domain_eqb_spec,Z.leb_le,Z.ltb_lt in Hcheck.
  destruct Hwa as [Hal [_ [_ [Hwo [Hws _]]]]]. destruct Hra as [Hbl [_ [_ [Hro [Hrs _]]]]].
  assert (Hd : allocation_domain a=allocation_domain b) by intuition congruence.
  exfalso. destruct (Hdisjoint _ _ _ _ E Ha Hb Hal Hbl Hd) as [Hsep|Hsep];
    unfold event_end,event_address in Hcheck; rewrite Hwb,Hrb in Hcheck; intuition lia.
Qed.

Lemma write_event_byte_cell : forall iw cfg m next w r byte,
  allocations_disjoint m -> event_valid iw cfg m w -> event_valid iw cfg m r ->
  write_event_effect cfg m next w -> (byte < storage_bytes (event_width r))%nat ->
  initial_read_byte next r byte = match write_byte_value (MemoryEvent w) r byte with
    | Some value => Some value | None => initial_read_byte m r byte end.
Proof.
  intros iw cfg m next w r byte Hdisjoint Hwv Hrv Hw Hbyte.
  destruct Hw as [Hmode [a [z [Ha [_ [_ Em]]]]]].
  destruct Hrv as [b [Hb [Hrd [Hrb Hrest]]]].
  destruct (Nat.eq_dec (event_allocation r) (event_allocation w)) as [E|E].
  - rewrite E in Hb. rewrite Ha in Hb. inversion Hb; subst b.
    destruct Hwv as [c [Hc [Hwd [Hwb Hcrest]]]].
    destruct Hcrest as [_ [_ [_ [_ [Hlen _]]]]].
    rewrite Ha in Hc. inversion Hc; subst c.
    unfold initial_read_byte. rewrite Em,E,replace_allocation_same,Ha. cbn.
    unfold write_byte_value. rewrite (proj2 (access_writes_spec _) Hmode).
    assert (Hdomain : event_domain w=event_domain r) by congruence.
    rewrite (proj2 (domain_eqb_spec _ _) Hdomain). cbn.
    unfold event_end,event_address. rewrite Hwb,Hrb.
    unfold write_bytes. rewrite Hlen.
    replace (allocation_base a+event_offset r+Z.of_nat byte-(allocation_base a+event_offset w))
      with (event_offset r+Z.of_nat byte-event_offset w) by ring.
    assert (Hlo : (allocation_base a+event_offset w <=? allocation_base a+event_offset r+Z.of_nat byte) =
      (event_offset w <=? event_offset r+Z.of_nat byte)) by (apply Bool.eq_true_iff_eq; rewrite !Z.leb_le; lia).
    assert (Hhi : (allocation_base a+event_offset r+Z.of_nat byte <? allocation_base a+event_offset w+Z.of_nat (storage_bytes (event_width w))) =
      (event_offset r+Z.of_nat byte <? event_offset w+Z.of_nat (storage_bytes (event_width w)))) by (apply Bool.eq_true_iff_eq; rewrite !Z.ltb_lt; lia).
    rewrite Hlo,Hhi.
    destruct ((event_offset w <=? event_offset r+Z.of_nat byte) &&
      (event_offset r+Z.of_nat byte <? event_offset w+Z.of_nat (storage_bytes (event_width w)))) eqn:Hinside; [|reflexivity].
    destruct (nth_error (event_bytes w) (Z.to_nat (event_offset r+Z.of_nat byte-event_offset w))) eqn:Hnth; [reflexivity|].
    apply nth_error_None in Hnth. apply Bool.andb_true_iff in Hinside as [Hl Hh].
    apply Z.leb_le in Hl. apply Z.ltb_lt in Hh. rewrite Hlen in Hnth.
    assert (Hdiff : 0 <= event_offset r+Z.of_nat byte-event_offset w) by lia.
    pose proof (Z2Nat.id _ Hdiff). lia.
  - unfold initial_read_byte. rewrite Em,replace_allocation_other by exact E. rewrite Hb.
    destruct (write_byte_value (MemoryEvent w) r byte) as [value|] eqn:Hvalue; [|reflexivity].
    exfalso. apply E. symmetry. eapply covering_write_same_allocation; eauto.
    exists b. auto.
Qed.

Lemma reference_event_headers_equal : forall iw cfg m event next,
  reference_event_step iw cfg m event next -> memory_headers_equal m next.
Proof. intros iw cfg m event next H. destruct H; try (intros id; reflexivity). eapply write_event_headers_equal; eauto. Qed.
Lemma reference_event_byte_cell : forall iw cfg m event next r byte,
  reference_event_step iw cfg m event next -> allocations_disjoint m -> event_valid iw cfg m r ->
  (byte < storage_bytes (event_width r))%nat ->
  initial_read_byte next r byte = match write_byte_value event r byte with
    | Some value => Some value | None => initial_read_byte m r byte end.
Proof.
  intros iw cfg m event next r byte Hstep Hdisjoint Hv Hbyte. destruct Hstep.
  - destruct H0 as [Hmode _]. unfold write_byte_value. assert (E : access_writes e=false) by (unfold access_writes;rewrite Hmode;reflexivity).
    rewrite E. cbn. reflexivity.
  - eapply write_event_byte_cell; eauto.
  - reflexivity.
Qed.
Definition trace_byte_value initial trace r byte := match last_byte_write trace r byte with
  | Some (_,value) => Some value | None => initial_read_byte initial r byte end.
Theorem reference_trace_byte_value : forall iw cfg m trace next r byte,
  reference_trace iw cfg m trace next -> allocations_disjoint m -> event_valid iw cfg m r ->
  (byte < storage_bytes (event_width r))%nat -> initial_read_byte next r byte = trace_byte_value m trace r byte.
Proof.
  intros iw cfg m trace next r byte Htrace. induction Htrace; intros Hdisjoint Hv Hbyte.
  - reflexivity.
  - assert (Hheaders : memory_headers_equal memory middle) by (eapply reference_event_headers_equal; eauto).
    assert (Hvalid : event_valid iw cfg middle r) by (eapply event_valid_headers_equal; eauto).
    assert (Hseparate : allocations_disjoint middle) by (eapply allocations_disjoint_headers_equal; eauto).
    rewrite (IHHtrace Hseparate Hvalid Hbyte). unfold trace_byte_value. cbn [last_byte_write].
    destruct (last_byte_write rest r byte) as [[j value]|] eqn:E; [reflexivity|].
    pose proof (reference_event_byte_cell iw cfg memory event middle r byte H Hdisjoint Hv Hbyte) as Hcell.
    destruct (write_byte_value event r byte); exact Hcell.
Qed.
Theorem reference_trace_read_at : forall iw cfg m trace next i r,
  reference_trace iw cfg m trace next -> nth_error trace i = Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  exists before, reference_trace iw cfg m (firstn i trace) before /\ event_valid iw cfg before r /\ read_event_effect iw cfg before r.
Proof.
  intros iw cfg m trace next i r Htrace. revert i r. induction Htrace; intros i r Hr Hmode.
  - destruct i; discriminate.
  - destruct i as [|i].
    + destruct H as [memory e Hv He|memory middle e Hv He|memory p]; cbn in Hr; inversion Hr; subst.
      * exists memory. split; [constructor|]. auto.
      * destruct He as [Hm _]. congruence.
    + cbn in Hr. destruct (IHHtrace _ _ Hr Hmode) as [before [Hprefix Hrest]].
      exists before. split; [cbn; eapply ReferenceMore; eauto|exact Hrest].
Qed.
Theorem reference_trace_sequential_visibility : forall iw cfg m trace next,
  reference_trace iw cfg m trace next -> allocations_disjoint m -> sequential_byte_visibility m trace.
Proof.
  intros iw cfg m trace next Htrace Hdisjoint i r byte value Hr Hmode Hbyte Hv.
  destruct (reference_trace_read_at _ _ _ _ _ _ _ Htrace Hr Hmode) as [before [Hprefix [Hvalid Hread]]].
  assert (Hinitial : event_valid iw cfg m r).
  { eapply event_valid_headers_equal; [apply memory_headers_equal_sym; eapply reference_trace_headers_equal; exact Hprefix|exact Hvalid]. }
  pose proof (reference_trace_byte_value _ _ _ _ _ _ _ Hprefix Hdisjoint Hinitial Hbyte) as E.
  unfold trace_byte_value in E. unfold sequential_byte_value. rewrite <- E.
  destruct Hread as [_ [a [Ha [Hread _]]]]. unfold initial_read_byte. rewrite Ha.
  eapply read_bytes_lookup; eauto.
Qed.
Theorem reference_trace_causal_witness : forall iw cfg m trace next,
  reference_trace iw cfg m trace next -> allocations_disjoint m -> causal_visibility m trace (sequential_sources trace).
Proof. intros. apply sequential_visibility_causal. eapply reference_trace_sequential_visibility; eauto. Qed.

Theorem reference_trace_target_witness : forall contract iw cfg m trace next,
  reference_trace iw cfg m trace next -> allocations_disjoint m ->
  exists sources, admitted_visibility contract m trace sources.
Proof. intros. apply target_visibility_has_witness. eapply reference_trace_sequential_visibility; eauto. Qed.
Theorem run_trace_target_witness : forall contract schedule s next events,
  run_trace schedule s = Returned (next,events) -> allocations_disjoint (collective_memory s) ->
  exists sources, admitted_visibility contract (collective_memory s) events sources.
Proof.
  intros. eapply reference_trace_target_witness; [eapply run_trace_reference_memory; exact H|exact H0].
Qed.

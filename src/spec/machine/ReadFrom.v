(** * Per-byte visibility laws independent of the reference evaluator
    Causal read sources determine values on traces without unordered conflicts.
    This abstraction is for the selected non-atomic, canonical-mapping fragment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering.
Import ListNotations.
Open Scope Z_scope.

Inductive byte_source := InitialSource | WriteSource (position : nat).
Definition read_sources := nat -> nat -> option byte_source.
Definition initial_read_byte (initial : byte_memory) (r : byte_access_event) (byte : nat) :=
  match initial (event_allocation r) with
  | None => None | Some a => allocation_cells a (event_offset r+Z.of_nat byte) end.
Definition writes_byte (trace : list machine_event) (position : nat) (r : byte_access_event) (byte : nat) (value : Z) : Prop :=
  exists w, nth_error trace position = Some (MemoryEvent w) /\ event_mode w = WriteAccess /\
    event_domain w = event_domain r /\
    event_address w <= event_address r+Z.of_nat byte < event_end w /\
    nth_error (event_bytes w) (Z.to_nat (event_address r+Z.of_nat byte-event_address w)) = Some value.
Definition source_constraints initial trace i r byte value source : Prop := match source with
  | InitialSource => initial_read_byte initial r byte = Some value /\
      forall j other, writes_byte trace j r byte other -> ~ happens_before trace j i
  | WriteSource j => writes_byte trace j r byte value /\ ~ happens_before trace i j /\
      forall k other, writes_byte trace k r byte other -> happens_before trace k i -> ~ happens_before trace j k end.
Definition causal_visibility initial trace (sources : read_sources) : Prop :=
  forall i r byte value, nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
    (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
    exists source, sources i byte = Some source /\ source_constraints initial trace i r byte value source.
Definition latest_write_before trace i r byte j value : Prop :=
  writes_byte trace j r byte value /\ (j < i)%nat /\
  forall k other, writes_byte trace k r byte other -> (k < i)%nat -> (k <= j)%nat.

Lemma writes_byte_value_unique : forall trace j r byte v w,
  writes_byte trace j r byte v -> writes_byte trace j r byte w -> v=w.
Proof.
  intros trace j r byte v w [a [Ha [_ [_ [_ Hv]]]]] [b [Hb [_ [_ [_ Hw]]]]].
  assert (a=b) by congruence. subst b. congruence.
Qed.

(** A constructive sequential witness uses byte events, without invoking the
    source evaluator. The causal target relation can admit additional traces. *)
Definition write_byte_value (e : machine_event) (r : byte_access_event) (byte : nat) : option Z :=
  match e with
  | PublicationEvent _ => None
  | MemoryEvent w =>
      if access_writes w && domain_eqb (event_domain w) (event_domain r) &&
         (event_address w <=? event_address r+Z.of_nat byte) &&
         (event_address r+Z.of_nat byte <? event_end w)
      then nth_error (event_bytes w) (Z.to_nat (event_address r+Z.of_nat byte-event_address w))
      else None end.
Lemma write_byte_value_spec : forall trace j r byte value,
  writes_byte trace j r byte value <->
  exists e, nth_error trace j = Some e /\ write_byte_value e r byte = Some value.
Proof.
  intros. unfold writes_byte. split.
  - intros [w [Hw [Hm [Hd [Hr Hv]]]]]. exists (MemoryEvent w). split; [exact Hw|].
    unfold write_byte_value. assert (E : access_writes w && domain_eqb (event_domain w) (event_domain r) &&
      (event_address w <=? event_address r+Z.of_nat byte) && (event_address r+Z.of_nat byte <? event_end w) = true).
    { rewrite !Bool.andb_true_iff,access_writes_spec,domain_eqb_spec,Z.leb_le,Z.ltb_lt. tauto. }
    rewrite E. exact Hv.
  - intros [[w|p] [He Hv]]; [|discriminate]. unfold write_byte_value in Hv.
    destruct (_ && _ && _ && _) eqn:E; [|discriminate].
    rewrite !Bool.andb_true_iff,access_writes_spec,domain_eqb_spec,Z.leb_le,Z.ltb_lt in E.
    exists w. intuition.
Qed.
Lemma writes_byte_cons_succ : forall e trace j r byte value,
  writes_byte (e::trace) (S j) r byte value <-> writes_byte trace j r byte value.
Proof. intros. unfold writes_byte. reflexivity. Qed.
Fixpoint last_byte_write (trace : list machine_event) (r : byte_access_event) (byte : nat) : option (nat*Z) :=
  match trace with
  | [] => None
  | e::rest => match last_byte_write rest r byte with
    | Some (j,v) => Some (S j,v)
    | None => match write_byte_value e r byte with Some v => Some (O,v) | None => None end end end.
Lemma last_byte_write_none : forall trace r byte,
  last_byte_write trace r byte = None -> forall j value, ~ writes_byte trace j r byte value.
Proof.
  induction trace as [|e trace IH]; intros r byte H j value Hw.
  - destruct Hw as [w [Hw _]]. destruct j; discriminate.
  - cbn in H. destruct (last_byte_write trace r byte) as [[k v]|] eqn:E; [discriminate|].
    destruct (write_byte_value e r byte) eqn:Ev; [discriminate|]. destruct j.
    + apply write_byte_value_spec in Hw as [a [Ha Hv]]. cbn in Ha. inversion Ha; subst a. congruence.
    + apply writes_byte_cons_succ in Hw. eapply IH; eauto.
Qed.
Lemma last_byte_write_some : forall trace r byte j value,
  last_byte_write trace r byte = Some (j,value) ->
  writes_byte trace j r byte value /\ (j < length trace)%nat /\
  forall k other, writes_byte trace k r byte other -> (k <= j)%nat.
Proof.
  induction trace as [|e trace IH]; intros r byte j value H; [discriminate|].
  cbn in H. destruct (last_byte_write trace r byte) as [[k v]|] eqn:E.
  - inversion H; subst j value. destruct (IH _ _ _ _ E) as [Hw [Hk Hmax]].
    split; [apply writes_byte_cons_succ; exact Hw|]. split; [cbn; lia|].
    intros [|l] other Hl; [lia|]. apply writes_byte_cons_succ in Hl. specialize (Hmax _ _ Hl). lia.
  - destruct (write_byte_value e r byte) as [v|] eqn:Ev; [|discriminate]. inversion H; subst j value.
    split; [apply write_byte_value_spec; exists e; auto|]. split; [cbn; lia|].
    intros [|l] other Hl; [lia|]. apply writes_byte_cons_succ in Hl.
    exfalso. eapply last_byte_write_none; eauto.
Qed.
Lemma nth_error_firstn_inside : forall i (trace : list machine_event) j,
  (j < i)%nat -> nth_error (firstn i trace) j = nth_error trace j.
Proof.
  induction i as [|i IH]; intros [|e trace] [|j] H; cbn; try reflexivity; try lia.
  apply IH. lia.
Qed.
Lemma writes_byte_firstn : forall i trace j r byte value,
  writes_byte (firstn i trace) j r byte value <-> (j < i)%nat /\ writes_byte trace j r byte value.
Proof.
  intros. unfold writes_byte. split.
  - intros [w [Hw Hrest]]. assert (Hj : (j < length (firstn i trace))%nat).
    { apply nth_error_Some. rewrite Hw. discriminate. }
    rewrite length_firstn in Hj. split; [lia|]. exists w. rewrite nth_error_firstn_inside in Hw by lia. auto.
  - intros [Hj [w [Hw Hrest]]]. exists w. rewrite nth_error_firstn_inside by exact Hj. auto.
Qed.
Definition sequential_byte_value initial trace i r byte :=
  match last_byte_write (firstn i trace) r byte with
  | Some (_,value) => Some value | None => initial_read_byte initial r byte end.
Definition sequential_byte_visibility initial trace : Prop :=
  forall i r byte value, nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
    (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
    sequential_byte_value initial trace i r byte = Some value.
Definition sequential_sources trace : read_sources := fun i byte =>
  match nth_error trace i with
  | Some (MemoryEvent r) => match last_byte_write (firstn i trace) r byte with
    | Some (j,_) => Some (WriteSource j) | None => Some InitialSource end
  | _ => None end.
Theorem sequential_visibility_causal : forall initial trace,
  sequential_byte_visibility initial trace -> causal_visibility initial trace (sequential_sources trace).
Proof.
  intros initial trace Hvisibility i r byte value Hr Hmode Hbyte Hv.
  specialize (Hvisibility _ _ _ _ Hr Hmode Hbyte Hv). unfold sequential_byte_value in Hvisibility.
  unfold sequential_sources. rewrite Hr.
  destruct (last_byte_write (firstn i trace) r byte) as [[j written]|] eqn:E.
  - inversion Hvisibility; subst written. exists (WriteSource j). split; [reflexivity|]. cbn.
    destruct (last_byte_write_some _ _ _ _ _ E) as [Hw [_ Hmax]].
    apply writes_byte_firstn in Hw as [Hji Hw]. split; [exact Hw|]. split.
    + intros H. apply happens_before_strict in H. lia.
    + intros k other Hk Hki Hjk. apply happens_before_strict in Hki,Hjk.
      assert (Hprefix : writes_byte (firstn i trace) k r byte other) by (apply writes_byte_firstn; auto).
      specialize (Hmax _ _ Hprefix). lia.
  - exists InitialSource. split; [reflexivity|]. cbn. split; [exact Hvisibility|].
    intros j other Hj Hji. apply happens_before_strict in Hji.
    apply (last_byte_write_none _ _ _ E j other). apply writes_byte_firstn. auto.
Qed.
Lemma writes_byte_conflicts_read : forall trace j r byte value,
  (byte < storage_bytes (event_width r))%nat -> writes_byte trace j r byte value -> exists w,
  nth_error trace j = Some (MemoryEvent w) /\ byte_conflict w r.
Proof.
  intros trace j r byte value Hbyte [w [Hw [Hmode [Hdomain [Hrange _]]]]].
  exists w. split; [exact Hw|]. unfold byte_conflict,intervals_overlap,event_end in *. repeat split; auto; lia.
Qed.
Lemma writes_same_byte_conflict : forall trace j k r byte v w,
  writes_byte trace j r byte v -> writes_byte trace k r byte w -> exists a b,
    nth_error trace j = Some (MemoryEvent a) /\ nth_error trace k = Some (MemoryEvent b) /\ byte_conflict a b.
Proof.
  intros trace j k r byte v w [a [Ha [Hma [Hda [Hra _]]]]] [b [Hb [Hmb [Hdb [Hrb _]]]]].
  exists a,b. split; [exact Ha|]. split; [exact Hb|]. unfold byte_conflict,intervals_overlap. repeat split; auto; try congruence; lia.
Qed.
Lemma ordered_write_precedes_read : forall trace i r byte value j,
  no_unordered_conflict trace -> nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
  (byte < storage_bytes (event_width r))%nat -> writes_byte trace j r byte value ->
  ~ happens_before trace i j -> (j < i)%nat.
Proof.
  intros trace i r byte value j Hsafe Hr Hmode Hbyte Hwrite Hfuture.
  destruct (writes_byte_conflicts_read _ _ _ _ _ Hbyte Hwrite) as [w [Hw Hconf]].
  destruct (Nat.lt_trichotomy j i) as [Hbefore|[E|Hafter]]; [exact Hbefore| |].
  - subst j. assert (w=r) by congruence. subst w. destruct Hwrite as [a [Ha [Hma _]]]. assert (a=r) by congruence. subst a. congruence.
  - exfalso. apply Hfuture. eapply Hsafe; [exact Hafter|exact Hr|exact Hw|apply byte_conflict_symmetric; exact Hconf].
Qed.
Lemma preceding_write_ordered : forall trace i r byte value j,
  no_unordered_conflict trace -> nth_error trace i = Some (MemoryEvent r) ->
  (byte < storage_bytes (event_width r))%nat -> writes_byte trace j r byte value -> (j < i)%nat -> happens_before trace j i.
Proof.
  intros trace i r byte value j Hsafe Hr Hbyte Hwrite Hbefore.
  destruct (writes_byte_conflicts_read _ _ _ _ _ Hbyte Hwrite) as [w [Hw Hconf]]. eapply Hsafe; eauto.
Qed.
Theorem causal_visibility_latest_byte : forall initial trace sources i r byte value j written,
  causal_visibility initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
  (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
  latest_write_before trace i r byte j written -> value=written.
Proof.
  intros initial trace sources i r byte value j written Hvisibility Hsafe Hr Hmode Hbyte Hvalue [Hwrite [Hji Hlatest]].
  destruct (Hvisibility _ _ _ _ Hr Hmode Hbyte Hvalue) as [[|source] [_ Hsource]]; cbn in Hsource.
  - destruct Hsource as [_ Hstale]. exfalso. eapply Hstale; [exact Hwrite|]. eapply preceding_write_ordered; eauto.
  - destruct Hsource as [Hfrom [Hfuture Hstale]].
    pose proof (ordered_write_precedes_read _ _ _ _ _ _ Hsafe Hr Hmode Hbyte Hfrom Hfuture) as Hsi.
    pose proof (Hlatest _ _ Hfrom Hsi) as Hsj.
    destruct (Nat.eq_dec source j) as [E|E].
    + subst source. eapply writes_byte_value_unique; eauto.
    + assert (Hlt : (source < j)%nat) by lia.
      destruct (writes_same_byte_conflict _ _ _ _ _ _ _ Hfrom Hwrite) as [a [b [Ha [Hb Hconf]]]].
      exfalso. eapply Hstale; [exact Hwrite|eapply preceding_write_ordered; eauto|]. eapply Hsafe; eauto.
Qed.
Theorem causal_visibility_initial_byte : forall initial trace sources i r byte value,
  causal_visibility initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
  (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
  (forall j written, (j < i)%nat -> ~ writes_byte trace j r byte written) -> initial_read_byte initial r byte = Some value.
Proof.
  intros initial trace sources i r byte value Hvisibility Hsafe Hr Hmode Hbyte Hvalue Hnone.
  destruct (Hvisibility _ _ _ _ Hr Hmode Hbyte Hvalue) as [[|source] [_ Hsource]]; cbn in Hsource.
  - exact (proj1 Hsource).
  - destruct Hsource as [Hfrom [Hfuture _]]. exfalso. eapply Hnone; [|exact Hfrom]. eapply ordered_write_precedes_read; eauto.
Qed.
Theorem latest_write_before_unique : forall trace i r byte j k v w,
  latest_write_before trace i r byte j v -> latest_write_before trace i r byte k w -> j=k /\ v=w.
Proof.
  intros trace i r byte j k v w [Hj [Hji Hmaxj]] [Hk [Hki Hmaxk]].
  assert (E : j=k) by (pose proof (Hmaxj _ _ Hk Hki);pose proof (Hmaxk _ _ Hj Hji);lia).
  split; [exact E|]. subst k. eapply writes_byte_value_unique; eauto.
Qed.

Theorem causal_visibility_sequential_bytes : forall initial trace sources,
  causal_visibility initial trace sources -> no_unordered_conflict trace ->
  sequential_byte_visibility initial trace.
Proof.
  intros initial trace sources Hvisibility Hsafe i r byte value Hr Hmode Hbyte Hv.
  unfold sequential_byte_value. destruct (last_byte_write (firstn i trace) r byte) as [[j written]|] eqn:E.
  - destruct (last_byte_write_some _ _ _ _ _ E) as [Hw [_ Hmax]].
    apply writes_byte_firstn in Hw as [Hji Hw].
    assert (Hlatest : latest_write_before trace i r byte j written).
    { split; [exact Hw|]. split; [exact Hji|]. intros k other Hk Hki.
      apply Hmax with (other:=other). apply writes_byte_firstn. auto. }
    pose proof (causal_visibility_latest_byte _ _ _ _ _ _ _ _ _ Hvisibility Hsafe Hr Hmode Hbyte Hv Hlatest). congruence.
  - eapply causal_visibility_initial_byte; eauto. intros j written Hji Hw.
    apply (last_byte_write_none _ _ _ E j written). apply writes_byte_firstn. auto.
Qed.

Definition check_sequential_visibility initial trace :=
  forallb (fun i => match nth_error trace i with
    | Some (MemoryEvent r) => match event_mode r with
      | WriteAccess => true
      | ReadAccess => forallb (fun byte => match nth_error (event_bytes r) byte,
          sequential_byte_value initial trace i r byte with
        | Some value,Some expected => Z.eqb value expected | _,_ => false end)
          (seq O (storage_bytes (event_width r))) end
    | _ => true end) (seq O (length trace)).
Theorem check_sequential_visibility_sound : forall initial trace,
  check_sequential_visibility initial trace = true -> sequential_byte_visibility initial trace.
Proof.
  intros initial trace H i r byte value Hr Hmode Hbyte Hv.
  unfold check_sequential_visibility in H. rewrite forallb_forall in H.
  assert (Hi : In i (seq O (length trace))).
  { apply in_seq. split; [lia|]. apply nth_error_Some. rewrite Hr. discriminate. }
  specialize (H i Hi). rewrite Hr,Hmode in H. rewrite forallb_forall in H.
  assert (Hb : In byte (seq O (storage_bytes (event_width r)))) by (apply in_seq; lia).
  specialize (H byte Hb). rewrite Hv in H.
  destruct (sequential_byte_value initial trace i r byte) as [expected|] eqn:E; [|discriminate].
  apply Z.eqb_eq in H. subst expected. reflexivity.
Qed.

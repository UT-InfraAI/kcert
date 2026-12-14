(** * Recorded scalar values agree with the byte representation
    Value consistency is independent of allocation bounds and publication origin. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering ReadFrom ReferenceVisibility.
From Kcert.Spec.target Require Import Visibility.
Import ListNotations.
Open Scope Z_scope.
Definition event_value_consistent iw cfg e : Prop := match event_mode e with
  | ReadAccess => event_value e=make_bits iw (storage_type (event_width e)) (decode_integer (config_byte_order cfg) (event_bytes e))
  | WriteAccess => exists z, event_value e=Bits (storage_type (event_width e)) z /\
      event_bytes e=encode_integer (config_byte_order cfg) (event_width e) z end.
Definition check_event_value iw cfg e := match event_value e with
  | Poison _ => false
  | Bits t z => scalar_type_eqb t (storage_type (event_width e)) && match event_mode e with
    | ReadAccess => Z.eqb z (normalize_bits iw (storage_type (event_width e)) (decode_integer (config_byte_order cfg) (event_bytes e)))
    | WriteAccess => integers_eqb (event_bytes e) (encode_integer (config_byte_order cfg) (event_width e) z) end end.
Theorem check_event_value_spec : forall iw cfg e,
  check_event_value iw cfg e=true <-> event_value_consistent iw cfg e.
Proof.
  intros. unfold check_event_value,event_value_consistent.
  destruct (event_value e) as [t z|t] eqn:Ev; destruct (event_mode e); cbn.
  - rewrite Bool.andb_true_iff,scalar_type_eqb_spec,Z.eqb_eq. unfold make_bits.
    split; [intros [E F]; subst; reflexivity|intros E; inversion E; auto].
  - rewrite Bool.andb_true_iff,scalar_type_eqb_spec,integers_eqb_spec.
    split; [intros [E F]; subst; exists z; auto|intros [value [E F]]; inversion E; subst; auto].
  - unfold make_bits. split; intros; discriminate.
  - split; [intros; discriminate|intros [value [E _]]; discriminate].
Qed.
Definition trace_values_consistent iw cfg trace := Forall (fun event => match event with
  | MemoryEvent e => event_value_consistent iw cfg e | PublicationEvent _ => True end) trace.
Definition check_trace_values iw cfg trace := forallb (fun event => match event with
  | MemoryEvent e => check_event_value iw cfg e | PublicationEvent _ => true end) trace.
Theorem check_trace_values_spec : forall iw cfg trace,
  check_trace_values iw cfg trace=true <-> trace_values_consistent iw cfg trace.
Proof.
  intros. unfold check_trace_values,trace_values_consistent. rewrite forallb_forall,Forall_forall.
  split; intros H [e|p] Hin; specialize (H _ Hin); cbn in *; auto; apply check_event_value_spec; assumption.
Qed.
Theorem reference_trace_values_consistent : forall iw cfg m trace next,
  reference_trace iw cfg m trace next -> trace_values_consistent iw cfg trace.
Proof.
  intros iw cfg m trace next H. induction H; [constructor|]. constructor; [|exact IHreference_trace].
  destruct H as [memory' e' Hvalid Hread|memory' next' e' Hvalid Hwrite|memory' p']; cbn.
  - destruct Hread as [Hmode [a [_ [_ Hvalue]]]]. unfold event_value_consistent. rewrite Hmode. exact Hvalue.
  - destruct Hwrite as [Hmode [a [z [_ [Hvalue [Hbytes _]]]]]]. unfold event_value_consistent. rewrite Hmode. exists z. auto.
  - exact I.
Qed.
Fixpoint collect_byte_values (values : nat -> option Z) (start count : nat) : option (list Z) :=
  match count with O => Some [] | S rest => match values start,collect_byte_values values (S start) rest with
    | Some value,Some bytes => Some (value::bytes) | _,_ => None end end.
Lemma collect_byte_values_from_list : forall bytes values start,
  (forall j value, nth_error bytes j=Some value -> values (start+j)%nat=Some value) ->
  collect_byte_values values start (length bytes)=Some bytes.
Proof.
  induction bytes as [|head bytes IH]; intros values start H; [reflexivity|]. cbn.
  replace start with (start+O)%nat at 1 by lia. rewrite (H O head eq_refl).
  rewrite IH; [reflexivity|]. intros j value Hj.
  replace (S start+j)%nat with (start+S j)%nat by lia. apply H. exact Hj.
Qed.
Definition reconstructed_read_value iw cfg initial trace i r :=
  match collect_byte_values (sequential_byte_value initial trace i r) O (storage_bytes (event_width r)) with
  | Some bytes => Some (make_bits iw (storage_type (event_width r)) (decode_integer (config_byte_order cfg) bytes))
  | None => None end.
Theorem sequential_typed_read_value : forall iw cfg initial trace i r,
  sequential_byte_visibility initial trace ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  length (event_bytes r)=storage_bytes (event_width r) -> event_value_consistent iw cfg r ->
  reconstructed_read_value iw cfg initial trace i r=Some (event_value r).
Proof.
  intros iw cfg initial trace i r Hbytes Hr Hmode Hlength Hvalue.
  unfold reconstructed_read_value. rewrite <- Hlength.
  assert (Hcollect : collect_byte_values (sequential_byte_value initial trace i r) O (length (event_bytes r))=Some (event_bytes r)).
  { apply collect_byte_values_from_list. intros j value Hj. cbn.
    eapply Hbytes; [exact Hr|exact Hmode| |exact Hj]. rewrite <- Hlength.
    apply nth_error_Some. rewrite Hj. discriminate. }
  rewrite Hcollect. unfold event_value_consistent in Hvalue. rewrite Hmode in Hvalue. rewrite Hvalue. reflexivity.
Qed.
Theorem causal_typed_read_value : forall iw cfg initial trace sources i r,
  causal_visibility initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  length (event_bytes r)=storage_bytes (event_width r) -> event_value_consistent iw cfg r ->
  reconstructed_read_value iw cfg initial trace i r=Some (event_value r).
Proof. intros. eapply sequential_typed_read_value; eauto using causal_visibility_sequential_bytes. Qed.
Theorem target_typed_read_value : forall contract iw cfg initial trace sources i r,
  admitted_visibility contract initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  length (event_bytes r)=storage_bytes (event_width r) -> event_value_consistent iw cfg r ->
  reconstructed_read_value iw cfg initial trace i r=Some (event_value r).
Proof. intros. eapply causal_typed_read_value; eauto using admitted_causal. Qed.

Theorem conforming_target_typed_read_value : forall contract device_behaviour iw cfg initial trace i r,
  visibility_conforms contract device_behaviour -> device_behaviour initial trace -> no_unordered_conflict trace ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  length (event_bytes r)=storage_bytes (event_width r) -> event_value_consistent iw cfg r ->
  reconstructed_read_value iw cfg initial trace i r=Some (event_value r).
Proof.
  intros contract device_behaviour iw cfg initial trace i r Hconforms Hdevice Hsafe Hr Hmode Hlength Hvalue.
  destruct (Hconforms _ _ Hdevice) as [sources Hsources]. eapply target_typed_read_value; eauto.
Qed.
Theorem reference_trace_typed_read_value : forall iw cfg initial trace next i r,
  reference_trace iw cfg initial trace next -> allocations_disjoint initial ->
  nth_error trace i=Some (MemoryEvent r) -> event_mode r=ReadAccess ->
  reconstructed_read_value iw cfg initial trace i r=Some (event_value r).
Proof.
  intros iw cfg initial trace next i r Htrace Hseparate Hr Hmode.
  destruct (reference_trace_read_at _ _ _ _ _ _ _ Htrace Hr Hmode) as [before [_ [Hv He]]].
  destruct Hv as [a [Ha [Hd [Hb Hrest]]]].
  destruct Hrest as [_ [_ [_ [_ [Hlength _]]]]].
  destruct He as [_ [b [_ [_ Hdecoded]]]].
  eapply sequential_typed_read_value; [eapply reference_trace_sequential_visibility; eauto|exact Hr|exact Hmode|exact Hlength|].
  unfold event_value_consistent. rewrite Hmode. exact Hdecoded.
Qed.

(** * Typed events and visible-byte reconstruction through the shared trace laws. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref
  AccessEvents Barrier Trace Ordering ReadFrom TraceValues.
From Kcert.Spec.target Require Import Visibility.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Record typed_access_event := {
  typed_event_base : byte_access_event;
  typed_event_value : typed_storage_value
}.
Definition typed_event_consistent iw cfg (e : typed_access_event) : Prop :=
  typed_storage_valid (typed_event_value e) /\
  event_width (typed_event_base e) = storage_representation (typed_storage_kind (typed_event_value e)) /\
  event_value (typed_event_base e) = storage_container (typed_event_value e) /\
  event_value_consistent iw cfg (typed_event_base e).

Definition traced_typed_memref_load iw cfg ctx m d args :=
  if typed_view_check d then
    bind_execution (traced_memref_load iw cfg ctx m (typed_view_layout d) args)
      (fun '(raw, event) => bind_execution (storage_from_container (typed_view_kind d) raw)
        (fun value => Returned (value, {| typed_event_base := event; typed_event_value := value |})))
  else Unsupported "memref interpretation or width".
Definition traced_typed_memref_store iw cfg ctx m d args value :=
  if typed_view_check d && storage_kind_eqb (typed_storage_kind value) (typed_view_kind d) && typed_storage_validb value then
    bind_execution (traced_memref_store iw cfg ctx m (typed_view_layout d) args (storage_container value))
      (fun '(next, event) => Returned (next, {| typed_event_base := event; typed_event_value := value |}))
  else Unsupported "memref store interpretation or bits".
Definition erase_typed_access {A} (outcome : execution_outcome (A * typed_access_event)) : execution_outcome A :=
  bind_execution outcome (fun '(value, _) => Returned value).

Theorem traced_typed_load_erasure : forall iw cfg ctx m d args,
  erase_typed_access (traced_typed_memref_load iw cfg ctx m d args) = eval_typed_memref_load iw cfg ctx m d args.
Proof.
  intros. unfold eval_typed_memref_load. rewrite <- (traced_memref_load_erasure iw cfg ctx m (typed_view_layout d) args).
  unfold traced_typed_memref_load, erase_typed_access, erase_access.
  destruct (typed_view_check d); cbn; [|reflexivity].
  destruct (traced_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r]; cbn; try reflexivity.
  destruct value; reflexivity.
Qed.
Theorem traced_typed_store_erasure : forall iw cfg ctx m d args value,
  erase_typed_access (traced_typed_memref_store iw cfg ctx m d args value) = eval_typed_memref_store iw cfg ctx m d args value.
Proof.
  intros. unfold eval_typed_memref_store.
  rewrite <- (traced_memref_store_erasure iw cfg ctx m (typed_view_layout d) args (storage_container value)).
  unfold traced_typed_memref_store, erase_typed_access, erase_access.
  destruct (typed_view_check d && storage_kind_eqb (typed_storage_kind value) (typed_view_kind d) && typed_storage_validb value); cbn; [|reflexivity].
  destruct (traced_memref_store _ _ _ _ _ _ _) as [[next event]|r| |r|r]; reflexivity.
Qed.
Theorem traced_typed_load_result : forall iw cfg ctx m d args value event,
  traced_typed_memref_load iw cfg ctx m d args = Returned (value, event) ->
  eval_typed_memref_load iw cfg ctx m d args = Returned value.
Proof.
  intros. pose proof (traced_typed_load_erasure iw cfg ctx m d args) as E. rewrite H in E. exact (eq_sym E).
Qed.
Theorem traced_typed_store_result : forall iw cfg ctx m d args value next event,
  traced_typed_memref_store iw cfg ctx m d args value = Returned (next, event) ->
  eval_typed_memref_store iw cfg ctx m d args value = Returned next.
Proof.
  intros. pose proof (traced_typed_store_erasure iw cfg ctx m d args value) as E. rewrite H in E. exact (eq_sym E).
Qed.
Theorem traced_typed_load_origin : forall iw cfg ctx m d args value event,
  traced_typed_memref_load iw cfg ctx m d args = Returned (value, event) ->
  event_owner (typed_event_base event) = ctx /\
  event_allocation (typed_event_base event) = view_allocation (typed_view_layout d) /\
  resolve_memref_access iw (typed_view_layout d) args = Returned (event_offset (typed_event_base event)).
Proof.
  intros. unfold traced_typed_memref_load in H. destruct (typed_view_check d); [|discriminate].
  destruct (traced_memref_load _ _ _ _ _ _) as [[raw base]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct raw; cbn in H; [|discriminate]. inversion H; subst value event.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ E) as [_ [_ [Howner [Halloc [_ [_ Hoffset]]]]]].
  cbn. auto.
Qed.
Theorem traced_typed_store_origin : forall iw cfg ctx m d args value next event,
  traced_typed_memref_store iw cfg ctx m d args value = Returned (next, event) ->
  event_owner (typed_event_base event) = ctx /\
  event_allocation (typed_event_base event) = view_allocation (typed_view_layout d) /\
  resolve_memref_access iw (typed_view_layout d) args = Returned (event_offset (typed_event_base event)).
Proof.
  intros. unfold traced_typed_memref_store in H.
  destruct (typed_view_check d && storage_kind_eqb (typed_storage_kind value) (typed_view_kind d) && typed_storage_validb value); [|discriminate].
  destruct (traced_memref_store _ _ _ _ _ _ _) as [[after base]|r| |r|r] eqn:E; cbn in H; try discriminate.
  inversion H; subst next event.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ E) as [_ [_ [Howner [Halloc [_ [_ Hoffset]]]]]].
  cbn. auto.
Qed.
Theorem traced_typed_load_faithful : forall iw cfg ctx m d args value event,
  traced_typed_memref_load iw cfg ctx m d args = Returned (value, event) ->
  event_valid iw cfg m (typed_event_base event) /\ read_event_effect iw cfg m (typed_event_base event) /\
  typed_event_value event = value /\ typed_storage_kind value = typed_view_kind d /\
  typed_event_consistent iw cfg event.
Proof.
  intros iw cfg ctx m d args value event H.
  pose proof (typed_memref_load_valid _ _ _ _ _ _ _ (traced_typed_load_result _ _ _ _ _ _ _ _ H)) as Hv.
  unfold traced_typed_memref_load in H. destruct (typed_view_check d) eqn:Hd; [|discriminate].
  apply typed_view_check_spec in Hd.
  destruct (traced_memref_load _ _ _ _ _ _) as [[raw base]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct raw as [ty bits|ty]; cbn in H; [|discriminate]. inversion H; subst value event.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ E) as [Hvalid [Hread [_ [_ [Hwidth [Hvalue _]]]]]].
  cbn in *. split; [exact Hvalid|]. split; [exact Hread|]. split; [reflexivity|]. split; [reflexivity|].
  unfold typed_event_consistent; cbn. split; [exact Hv|]. split.
  - unfold typed_view_valid in Hd. rewrite Hwidth. exact Hd.
  - split.
    + unfold storage_container; cbn. rewrite Hvalue.
      pose proof Hvalid as [a [_ [_ [_ [_ [_ [Ht _]]]]]]].
      rewrite Hvalue, Hwidth in Ht. cbn in Ht. unfold typed_view_valid in Hd. rewrite Hd in Ht. subst ty. reflexivity.
    + unfold event_value_consistent. destruct Hread as [Hmode [a [_ [_ Hdecoded]]]]. rewrite Hmode. exact Hdecoded.
Qed.
Theorem traced_typed_store_faithful : forall iw cfg ctx m d args value next event,
  traced_typed_memref_store iw cfg ctx m d args value = Returned (next, event) ->
  event_valid iw cfg m (typed_event_base event) /\ write_event_effect cfg m next (typed_event_base event) /\
  typed_event_value event = value /\ typed_storage_kind value = typed_view_kind d /\
  typed_event_consistent iw cfg event.
Proof.
  intros iw cfg ctx m d args value next event H.
  unfold traced_typed_memref_store in H.
  destruct (typed_view_check d && storage_kind_eqb (typed_storage_kind value) (typed_view_kind d) && typed_storage_validb value) eqn:Echeck; [|discriminate].
  rewrite !Bool.andb_true_iff, typed_view_check_spec, storage_kind_eqb_spec, typed_storage_validb_spec in Echeck.
  destruct Echeck as [[Hd Hkind] Hv].
  destruct (traced_memref_store _ _ _ _ _ _ _) as [[after base]|r| |r|r] eqn:E; cbn in H; try discriminate.
  inversion H; subst next event.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ E) as [Hvalid [Hwrite [_ [_ [Hwidth [Hvalue _]]]]]].
  cbn. split; [exact Hvalid|]. split; [exact Hwrite|]. split; [reflexivity|]. split; [exact Hkind|].
  unfold typed_event_consistent; cbn. split; [exact Hv|]. split.
  - unfold typed_view_valid in Hd. rewrite Hwidth, Hkind. exact Hd.
  - split; [exact Hvalue|]. unfold event_value_consistent.
    destruct Hwrite as [Hmode [a [raw [_ [Hraw [Hbytes _]]]]]]. rewrite Hmode. exists raw. auto.
Qed.

Theorem typed_event_decode : forall iw cfg m event,
  event_valid iw cfg m (typed_event_base event) -> typed_event_consistent iw cfg event ->
  typed_storage_decode (config_byte_order cfg) (typed_storage_kind (typed_event_value event))
    (event_bytes (typed_event_base event)) = Some (typed_event_value event).
Proof.
  intros iw cfg m [base value] Hvalid [Hv [Hwidth [Hvalue Hconsistent]]]. cbn in *.
  destruct Hvalid as [a [_ [_ [_ [_ [_ [_ [_ [Hlen Hbytes]]]]]]]]].
  destruct (event_mode base) eqn:Emode.
  - unfold event_value_consistent in Hconsistent. rewrite Emode in Hconsistent.
    assert (Hrange : value_well_formed iw
      (Bits (storage_type (event_width base)) (decode_integer (config_byte_order cfg) (event_bytes base)))).
    { unfold value_well_formed. rewrite <- (storage_capacity iw), <- Hlen.
      apply decode_integer_range. exact Hbytes. }
    unfold make_bits in Hconsistent. rewrite normalize_bits_small in Hconsistent by exact Hrange.
    apply typed_storage_decode_spec. split; [unfold typed_storage_bytes; rewrite <- Hwidth; exact Hlen|].
    split; [exact Hbytes|]. destruct value as [kind raw].
    unfold storage_container in Hvalue; cbn in *. rewrite Hvalue in Hconsistent.
    inversion Hconsistent. reflexivity.
  - unfold event_value_consistent in Hconsistent. rewrite Emode in Hconsistent.
    destruct Hconsistent as [raw [Hraw Hencode]].
    rewrite Hvalue in Hraw. unfold storage_container in Hraw. inversion Hraw.
    replace (event_bytes base) with (typed_storage_encode (config_byte_order cfg) value).
    + apply typed_storage_decode_encode. exact Hv.
    + unfold typed_storage_encode. rewrite <- Hwidth. rewrite Hencode. congruence.
Qed.

Definition reconstructed_typed_read cfg initial trace i event :=
  match collect_byte_values (sequential_byte_value initial trace i (typed_event_base event))
    O (typed_storage_bytes (typed_storage_kind (typed_event_value event))) with
  | Some bytes => typed_storage_decode (config_byte_order cfg) (typed_storage_kind (typed_event_value event)) bytes
  | None => None
  end.
Theorem sequential_storage_read_value : forall iw cfg initial trace i event memory,
  sequential_byte_visibility initial trace ->
  nth_error trace i = Some (MemoryEvent (typed_event_base event)) ->
  event_mode (typed_event_base event) = ReadAccess ->
  event_valid iw cfg memory (typed_event_base event) -> typed_event_consistent iw cfg event ->
  reconstructed_typed_read cfg initial trace i event = Some (typed_event_value event).
Proof.
  intros iw cfg initial trace i event memory Hvisibility Hat Hmode Hvalid Hconsistent.
  pose proof Hvalid as [a [_ [_ [_ [_ [_ [_ [_ [Hlength _]]]]]]]]].
  pose proof Hconsistent as [_ [Hwidth _]].
  assert (Hlen : length (event_bytes (typed_event_base event)) =
    typed_storage_bytes (typed_storage_kind (typed_event_value event))).
  { unfold typed_storage_bytes. rewrite <- Hwidth. exact Hlength. }
  unfold reconstructed_typed_read. rewrite <- Hlen.
  assert (Hcollect : collect_byte_values (sequential_byte_value initial trace i (typed_event_base event)) O
    (length (event_bytes (typed_event_base event))) = Some (event_bytes (typed_event_base event))).
  { apply collect_byte_values_from_list. intros j value Hbyte. cbn.
    eapply Hvisibility; [exact Hat|exact Hmode| |exact Hbyte]. rewrite <- Hlength.
    apply nth_error_Some. rewrite Hbyte. discriminate. }
  rewrite Hcollect. eapply typed_event_decode; eauto.
Qed.
Theorem causal_storage_read_value : forall iw cfg initial trace sources i event memory,
  causal_visibility initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent (typed_event_base event)) ->
  event_mode (typed_event_base event) = ReadAccess ->
  event_valid iw cfg memory (typed_event_base event) -> typed_event_consistent iw cfg event ->
  reconstructed_typed_read cfg initial trace i event = Some (typed_event_value event).
Proof. intros. eapply sequential_storage_read_value; eauto using causal_visibility_sequential_bytes. Qed.
Theorem target_storage_read_value : forall contract iw cfg initial trace sources i event memory,
  admitted_visibility contract initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent (typed_event_base event)) ->
  event_mode (typed_event_base event) = ReadAccess ->
  event_valid iw cfg memory (typed_event_base event) -> typed_event_consistent iw cfg event ->
  reconstructed_typed_read cfg initial trace i event = Some (typed_event_value event).
Proof. intros. eapply causal_storage_read_value; eauto using admitted_causal. Qed.

Theorem conforming_target_storage_read_value : forall contract device_behaviour iw cfg initial trace i event memory,
  visibility_conforms contract device_behaviour -> device_behaviour initial trace -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent (typed_event_base event)) ->
  event_mode (typed_event_base event) = ReadAccess ->
  event_valid iw cfg memory (typed_event_base event) -> typed_event_consistent iw cfg event ->
  reconstructed_typed_read cfg initial trace i event = Some (typed_event_value event).
Proof.
  intros contract device_behaviour iw cfg initial trace i event memory Hconforms Hdevice Hsafe Hat Hmode Hvalid Hconsistent.
  destruct (Hconforms _ _ Hdevice) as [sources Hadmitted]. eapply target_storage_read_value; eauto.
Qed.

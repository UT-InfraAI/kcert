(** * Faithful byte-access events for successful memref operations
    Instrumentation preserves all original outcomes. Events describe reference
    memory accesses, without a hardware visibility or race-freedom claim. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record byte_access_event := {
  event_owner : access_context;
  event_mode : access_mode;
  event_allocation : nat;
  event_domain : memory_domain;
  event_base : Z;
  event_offset : Z;
  event_width : storage_width;
  event_value : scalar_value;
  event_bytes : list Z;
}.
Definition event_address (e : byte_access_event) := event_base e + event_offset e.
Definition event_end (e : byte_access_event) := event_address e + Z.of_nat (storage_bytes (event_width e)).
Definition access_event (ctx : access_context) (mode : access_mode) (id : nat)
    (a : byte_allocation) (offset : Z) (w : storage_width) (v : scalar_value) (bs : list Z) :=
  {| event_owner := ctx; event_mode := mode; event_allocation := id;
     event_domain := allocation_domain a; event_base := allocation_base a;
     event_offset := offset; event_width := w; event_value := v; event_bytes := bs |}.

Definition record_load (cfg : byte_memory_config) (ctx : access_context) (m : byte_memory)
    (id : nat) (offset : Z) (w : storage_width) (v : scalar_value) : execution_outcome byte_access_event :=
  match m id with
  | Some a => bind_execution (read_bytes (allocation_cells a) offset (storage_bytes w))
      (fun bs => Returned (access_event ctx ReadAccess id a offset w v bs))
  | None => Unsupported "missing successful load allocation" end.
Definition record_store (cfg : byte_memory_config) (ctx : access_context) (m : byte_memory)
    (id : nat) (offset : Z) (w : storage_width) (v : scalar_value) : execution_outcome byte_access_event :=
  match m id, v with
  | Some a, Bits _ z => Returned (access_event ctx WriteAccess id a offset w v
      (encode_integer (config_byte_order cfg) w z))
  | _, _ => Unsupported "missing successful store allocation or value" end.

Definition traced_memref_load iw cfg ctx m d args :=
  bind_execution (eval_memref_load iw cfg ctx m d args) (fun v =>
    bind_execution (resolve_memref_access iw d args) (fun offset =>
      bind_execution (record_load cfg ctx m (view_allocation d) offset (view_element d) v)
        (fun event => Returned (v, event)))).
Definition traced_memref_store iw cfg ctx m d args v :=
  bind_execution (eval_memref_store iw cfg ctx m d args v) (fun next =>
    bind_execution (resolve_memref_access iw d args) (fun offset =>
      bind_execution (record_store cfg ctx m (view_allocation d) offset (view_element d) v)
        (fun event => Returned (next, event)))).
Definition erase_access {A} (o : execution_outcome (A * byte_access_event)) : execution_outcome A :=
  bind_execution o (fun '(value, _) => Returned value).

Lemma memref_load_success : forall iw cfg ctx m d args v,
  eval_memref_load iw cfg ctx m d args = Returned v -> exists offset,
    resolve_memref_access iw d args = Returned offset /\
    eval_byte_load iw cfg ctx m (view_allocation d) offset (view_element d) = Returned v.
Proof.
  intros. unfold eval_memref_load in H.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r] eqn:E; cbn in H; try discriminate.
  exists offset. auto.
Qed.
Lemma memref_store_success : forall iw cfg ctx m d args v next,
  eval_memref_store iw cfg ctx m d args v = Returned next -> exists offset,
    resolve_memref_access iw d args = Returned offset /\
    eval_byte_store iw cfg ctx m (view_allocation d) offset (view_element d) v = Returned next.
Proof.
  intros. unfold eval_memref_store in H.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r] eqn:E; cbn in H; try discriminate.
  exists offset. auto.
Qed.

Lemma record_load_success : forall iw cfg ctx m id offset w v,
  eval_byte_load iw cfg ctx m id offset w = Returned v ->
  exists e, record_load cfg ctx m id offset w v = Returned e.
Proof.
  intros. destruct (eval_byte_load_safe _ _ _ _ _ _ _ _ H) as [a [bs [Ea [_ [_ [Eb _]]]]]].
  unfold record_load. rewrite Ea, Eb. cbn. eexists. reflexivity.
Qed.
Lemma record_store_success : forall iw cfg ctx m id offset w v next,
  eval_byte_store iw cfg ctx m id offset w v = Returned next ->
  exists e, record_store cfg ctx m id offset w v = Returned e.
Proof.
  intros. destruct (eval_byte_store_safe _ _ _ _ _ _ _ _ _ H) as [a [z [Ea [Ev _]]]].
  unfold record_store. rewrite Ea, Ev. eexists. reflexivity.
Qed.
Theorem traced_memref_load_erasure : forall iw cfg ctx m d args,
  erase_access (traced_memref_load iw cfg ctx m d args) = eval_memref_load iw cfg ctx m d args.
Proof.
  intros. unfold traced_memref_load, erase_access.
  destruct (eval_memref_load _ _ _ _ _ _) as [v|r| |r|r] eqn:E; cbn; try reflexivity.
  destruct (memref_load_success _ _ _ _ _ _ _ E) as [offset [Er Eb]]. rewrite Er. cbn.
  destruct (record_load_success _ _ _ _ _ _ _ _ Eb) as [event Ee]. rewrite Ee. reflexivity.
Qed.
Theorem traced_memref_store_erasure : forall iw cfg ctx m d args v,
  erase_access (traced_memref_store iw cfg ctx m d args v) = eval_memref_store iw cfg ctx m d args v.
Proof.
  intros. unfold traced_memref_store, erase_access.
  destruct (eval_memref_store _ _ _ _ _ _ _) as [next|r| |r|r] eqn:E; cbn; try reflexivity.
  destruct (memref_store_success _ _ _ _ _ _ _ _ E) as [offset [Er Eb]]. rewrite Er. cbn.
  destruct (record_store_success _ _ _ _ _ _ _ _ _ Eb) as [event Ee]. rewrite Ee. reflexivity.
Qed.
Theorem traced_memref_load_result : forall iw cfg ctx m d args v e,
  traced_memref_load iw cfg ctx m d args = Returned (v,e) -> eval_memref_load iw cfg ctx m d args = Returned v.
Proof. intros. pose proof (traced_memref_load_erasure iw cfg ctx m d args). rewrite H in H0. exact (eq_sym H0). Qed.
Theorem traced_memref_store_result : forall iw cfg ctx m d args v next e,
  traced_memref_store iw cfg ctx m d args v = Returned (next,e) -> eval_memref_store iw cfg ctx m d args v = Returned next.
Proof. intros. pose proof (traced_memref_store_erasure iw cfg ctx m d args v). rewrite H in H0. exact (eq_sym H0). Qed.

Definition event_valid (iw : index_width) (cfg : byte_memory_config) (m : byte_memory) (e : byte_access_event) : Prop :=
  exists a, m (event_allocation e) = Some a /\
    event_domain e = allocation_domain a /\ event_base e = allocation_base a /\
    allocation_valid cfg a /\ byte_access_valid cfg (event_owner e) (event_mode e) a (event_offset e) (event_width e) /\
    value_type (event_value e) = storage_type (event_width e) /\ value_well_formed iw (event_value e) /\
    length (event_bytes e) = storage_bytes (event_width e) /\ Forall byte_valid (event_bytes e).
Definition read_event_effect (iw : index_width) (cfg : byte_memory_config) (m : byte_memory) (e : byte_access_event) : Prop :=
  event_mode e = ReadAccess /\ exists a,
    m (event_allocation e) = Some a /\
    read_bytes (allocation_cells a) (event_offset e) (storage_bytes (event_width e)) = Returned (event_bytes e) /\
    event_value e = make_bits iw (storage_type (event_width e)) (decode_integer (config_byte_order cfg) (event_bytes e)).
Definition write_event_effect (cfg : byte_memory_config) (m next : byte_memory) (e : byte_access_event) : Prop :=
  event_mode e = WriteAccess /\ exists a z,
    m (event_allocation e) = Some a /\ event_value e = Bits (storage_type (event_width e)) z /\
    event_bytes e = encode_integer (config_byte_order cfg) (event_width e) z /\
    next = replace_allocation m (event_allocation e)
      (with_cells a (write_bytes (allocation_cells a) (event_offset e) (event_bytes e))).

Theorem traced_memref_load_faithful : forall iw cfg ctx m d args v e,
  traced_memref_load iw cfg ctx m d args = Returned (v,e) ->
  event_valid iw cfg m e /\ read_event_effect iw cfg m e /\ event_owner e = ctx /\
  event_allocation e = view_allocation d /\ event_width e = view_element d /\ event_value e = v /\
  resolve_memref_access iw d args = Returned (event_offset e).
Proof.
  intros. unfold traced_memref_load in H.
  destruct (eval_memref_load _ _ _ _ _ _) as [value|r| |r|r] eqn:El; cbn in H; try discriminate.
  destruct (memref_load_success _ _ _ _ _ _ _ El) as [offset [Er Eb]]. rewrite Er in H. cbn in H.
  unfold record_load in H. unfold eval_byte_load in Eb.
  destruct (m (view_allocation d)) as [a|] eqn:Ea; [|discriminate].
  destruct (allocation_validb cfg a) eqn:Ev; [|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess a offset (view_element d)) eqn:Ec; [|discriminate].
  destruct (read_bytes _ _ _) as [bs|r| |r|r] eqn:Ebs; cbn in Eb, H; try discriminate.
  inversion Eb; subst value. inversion H; subst v e. clear H Eb. cbn.
  pose proof (read_bytes_valid _ _ _ _ Ebs) as [Hl Hbytes].
  split.
  - unfold event_valid; cbn. exists a. split; [exact Ea|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply allocation_validb_spec; exact Ev|]. split; [apply byte_access_check_spec; exact Ec|].
    split; [reflexivity|]. split; [apply make_bits_well_formed|]. split; assumption.
  - split.
    + unfold read_event_effect; cbn. split; [reflexivity|]. exists a. repeat split; assumption || reflexivity.
    + repeat split; assumption || reflexivity.
Qed.

Theorem traced_memref_store_faithful : forall iw cfg ctx m d args v next e,
  traced_memref_store iw cfg ctx m d args v = Returned (next,e) ->
  event_valid iw cfg m e /\ write_event_effect cfg m next e /\ event_owner e = ctx /\
  event_allocation e = view_allocation d /\ event_width e = view_element d /\ event_value e = v /\
  resolve_memref_access iw d args = Returned (event_offset e).
Proof.
  intros. unfold traced_memref_store in H.
  destruct (eval_memref_store _ _ _ _ _ _ _) as [after|r| |r|r] eqn:Es; cbn in H; try discriminate.
  destruct (memref_store_success _ _ _ _ _ _ _ _ Es) as [offset [Er Eb]]. rewrite Er in H. cbn in H.
  destruct (eval_byte_store_safe _ _ _ _ _ _ _ _ _ Eb) as [a [z [Ea [Et [Ht [Hv Haccess]]]]]].
  subst v. unfold record_store in H. rewrite Ea in H. cbn in H. inversion H; subst next e.
  assert (Em : after = replace_allocation m (view_allocation d)
      (with_cells a (write_bytes (allocation_cells a) offset (encode_integer (config_byte_order cfg) (view_element d) z)))).
  { unfold eval_byte_store in Eb.
    rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl), (proj2 (value_wfb_spec _ _) Ht) in Eb. cbn in Eb.
    rewrite Ea, (proj2 (allocation_validb_spec _ _) Hv), (proj2 (byte_access_check_spec _ _ _ _ _ _) Haccess) in Eb.
    inversion Eb. reflexivity. }
  split.
  - unfold event_valid; cbn. exists a. split; [exact Ea|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hv|]. split; [exact Haccess|]. split; [reflexivity|]. split; [exact Ht|].
    split; [apply encode_integer_length|apply encode_integer_valid].
  - split.
    + unfold write_event_effect; cbn. split; [reflexivity|]. exists a,z. repeat split; assumption || reflexivity.
    + cbn. repeat split; assumption || reflexivity.
Qed.

Theorem event_interval_safe : forall iw cfg m e,
  event_valid iw cfg m e ->
  0 <= event_address e /\ event_address e < event_end e /\
  event_end e <= address_capacity cfg (event_domain e) /\ domain_visible (event_owner e) (event_domain e).
Proof.
  intros iw cfg m e [a [Ea [Ed [Eb [Hv [Ha _]]]]]].
  unfold allocation_valid in Hv. unfold byte_access_valid in Ha.
  destruct Hv as [Hbase [Hsize Hcap]]. destruct Ha as [_ [Hdomain [_ [Hoffset [Hbound _]]]]].
  unfold event_end, event_address. rewrite Ed, Eb. split; [lia|]. split.
  - destruct (event_width e); cbn; lia.
  - split; [lia|exact Hdomain].
Qed.
Theorem write_event_frame_other : forall cfg m next e other,
  write_event_effect cfg m next e -> other <> event_allocation e -> next other = m other.
Proof. intros cfg m next e other [_ [a [z [_ [_ [_ Em]]]]]] Hother. rewrite Em. apply replace_allocation_other. exact Hother. Qed.
Theorem write_event_frame_byte : forall cfg m next e a address,
  write_event_effect cfg m next e -> m (event_allocation e) = Some a ->
  address < event_offset e \/ event_offset e + Z.of_nat (length (event_bytes e)) <= address ->
  exists after, next (event_allocation e) = Some after /\ allocation_cells after address = allocation_cells a address.
Proof.
  intros cfg m next e a address [_ [before [z [Ea [_ [_ Em]]]]]] Ha Hrange.
  rewrite Ha in Ea. inversion Ea; subst before. rewrite Em, replace_allocation_same.
  eexists. split; [reflexivity|]. cbn. apply write_bytes_frame. exact Hrange.
Qed.

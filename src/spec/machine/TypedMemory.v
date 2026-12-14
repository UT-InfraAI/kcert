(** * Typed storage execution through the shared checked byte machine.
    Integer values used here are bit containers, not floating-point arithmetic. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition storage_container (v : typed_storage_value) : scalar_value :=
  Bits (storage_type (storage_representation (typed_storage_kind v))) (typed_storage_bits v).
Definition storage_from_container (kind : storage_kind) (v : scalar_value)
  : execution_outcome typed_storage_value :=
  match v with
  | Bits _ raw => Returned {| typed_storage_kind := kind; typed_storage_bits := raw |}
  | Poison _ => Unsupported "poison storage container"
  end.

Lemma storage_container_valid : forall iw v,
  value_well_formed iw (storage_container v) <-> typed_storage_valid v.
Proof.
  intros. unfold storage_container, value_well_formed, typed_storage_valid,
    typed_storage_capacity, typed_storage_bytes.
  rewrite (storage_capacity iw). tauto.
Qed.
Lemma storage_container_roundtrip : forall v,
  storage_from_container (typed_storage_kind v) (storage_container v) = Returned v.
Proof. intros [kind raw]. reflexivity. Qed.
Lemma byte_load_container : forall iw cfg ctx m id offset width result,
  eval_byte_load iw cfg ctx m id offset width = Returned result ->
  exists raw, result = Bits (storage_type width) raw /\ value_well_formed iw result.
Proof.
  intros iw cfg ctx m id offset width result H.
  pose proof (eval_byte_load_safe _ _ _ _ _ _ _ _ H) as [_ [_ [_ [_ [_ [_ [_ [_ Hv]]]]]]]].
  unfold eval_byte_load in H.
  destruct (m id); [|discriminate]. destruct (allocation_validb cfg b); [|discriminate].
  destruct (byte_access_check cfg ctx ReadAccess b offset width); [|discriminate].
  destruct (read_bytes _ _ _) as [bytes|r| |r|r]; cbn in H; try discriminate.
  inversion H; subst. eexists. split; [reflexivity|exact Hv].
Qed.

Definition eval_typed_byte_load iw cfg ctx m id offset kind :=
  bind_execution (eval_byte_load iw cfg ctx m id offset (storage_representation kind))
    (storage_from_container kind).
Definition eval_typed_byte_store iw cfg ctx m id offset kind (v : typed_storage_value) :=
  if storage_kind_eqb (typed_storage_kind v) kind && typed_storage_validb v then
    eval_byte_store iw cfg ctx m id offset (storage_representation kind) (storage_container v)
  else Unsupported "typed store interpretation or bits".

Theorem typed_byte_load_spec : forall iw cfg ctx m id offset kind v,
  eval_typed_byte_load iw cfg ctx m id offset kind = Returned v <->
  typed_storage_kind v = kind /\
  eval_byte_load iw cfg ctx m id offset (storage_representation kind) = Returned (storage_container v).
Proof.
  intros iw cfg ctx m id offset kind v. unfold eval_typed_byte_load.
  destruct (eval_byte_load _ _ _ _ _ _ _) as [value|r| |r|r] eqn:E; cbn;
    try (split; [discriminate|intros [_ H]; discriminate]).
  destruct (byte_load_container _ _ _ _ _ _ _ _ E) as [raw [-> Hv]]. cbn.
  split.
  - intros H. inversion H; subst. split; reflexivity.
  - intros [Ht H]. destruct v as [ty bits]. cbn in Ht. subst ty.
    unfold storage_container in H; cbn in H. inversion H; subst. reflexivity.
Qed.
Theorem typed_byte_load_valid : forall iw cfg ctx m id offset kind v,
  eval_typed_byte_load iw cfg ctx m id offset kind = Returned v -> typed_storage_valid v.
Proof.
  intros. apply typed_byte_load_spec in H as [Ht H].
  destruct (byte_load_container _ _ _ _ _ _ _ _ H) as [_ [_ Hv]].
  apply (storage_container_valid iw). exact Hv.
Qed.
Theorem typed_byte_load_safe : forall iw cfg ctx m id offset kind v,
  eval_typed_byte_load iw cfg ctx m id offset kind = Returned v ->
  exists a bytes, m id = Some a /\ allocation_valid cfg a /\
    byte_access_valid cfg ctx ReadAccess a offset (storage_representation kind) /\
    read_bytes (allocation_cells a) offset (typed_storage_bytes kind) = Returned bytes /\
    Forall byte_valid bytes.
Proof.
  intros. apply typed_byte_load_spec in H as [_ H].
  destruct (eval_byte_load_safe _ _ _ _ _ _ _ _ H) as [a [bs [Ha [Hv [Haccess [Hread [Hbytes _]]]]]]].
  exists a, bs. split; [exact Ha|]. split; [exact Hv|]. split; [exact Haccess|].
  split; [exact Hread|exact Hbytes].
Qed.
Theorem typed_byte_store_spec : forall iw cfg ctx m id offset kind v next,
  eval_typed_byte_store iw cfg ctx m id offset kind v = Returned next <->
  typed_storage_kind v = kind /\ typed_storage_valid v /\
  eval_byte_store iw cfg ctx m id offset (storage_representation kind) (storage_container v) = Returned next.
Proof.
  intros. unfold eval_typed_byte_store.
  destruct (storage_kind_eqb (typed_storage_kind v) kind && typed_storage_validb v) eqn:E.
  - rewrite Bool.andb_true_iff, storage_kind_eqb_spec, typed_storage_validb_spec in E. tauto.
  - split; [discriminate|intros [Ht [Hv _]]].
    rewrite (proj2 (storage_kind_eqb_spec _ _) Ht), (proj2 (typed_storage_validb_spec _) Hv) in E.
    discriminate.
Qed.
Theorem typed_byte_store_safe : forall iw cfg ctx m id offset kind v next,
  eval_typed_byte_store iw cfg ctx m id offset kind v = Returned next ->
  typed_storage_kind v = kind /\ typed_storage_valid v /\
  exists a, m id = Some a /\ allocation_valid cfg a /\
    byte_access_valid cfg ctx WriteAccess a offset (storage_representation kind).
Proof.
  intros. apply typed_byte_store_spec in H as [Ht [Hv H]]. split; [exact Ht|]. split; [exact Hv|].
  destruct (eval_byte_store_safe _ _ _ _ _ _ _ _ _ H) as [a [z [Ha [_ [_ [Hm Haccess]]]]]].
  exists a. auto.
Qed.
Theorem typed_byte_store_frame_other : forall iw cfg ctx m id offset kind v next other,
  eval_typed_byte_store iw cfg ctx m id offset kind v = Returned next ->
  other <> id -> next other = m other.
Proof. intros. apply typed_byte_store_spec in H as [_ [_ H]]. eapply eval_byte_store_frame_other; eauto. Qed.

Theorem typed_byte_store_effect : forall iw cfg ctx m id offset kind v next,
  eval_typed_byte_store iw cfg ctx m id offset kind v = Returned next ->
  exists a, m id = Some a /\ next = replace_allocation m id
    (with_cells a (write_bytes (allocation_cells a) offset (typed_storage_encode (config_byte_order cfg) v))).
Proof.
  intros iw cfg ctx m id offset kind v next H.
  apply typed_byte_store_spec in H as [Ht [_ H]].
  unfold eval_byte_store, storage_container in H.
  destruct (scalar_type_eqb _ _ && value_wfb _ _) eqn:Eb; [|discriminate].
  destruct (m id) as [a|] eqn:Ea; [|discriminate].
  destruct (allocation_validb cfg a); [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset (storage_representation kind)); [|discriminate].
  inversion H; subst next. exists a. split; [reflexivity|].
  unfold typed_storage_encode. rewrite Ht. reflexivity.
Qed.
Theorem typed_byte_store_frame_byte : forall iw cfg ctx m id offset kind v next a address,
  eval_typed_byte_store iw cfg ctx m id offset kind v = Returned next -> m id = Some a ->
  address < offset \/ offset + Z.of_nat (typed_storage_bytes kind) <= address ->
  exists after, next id = Some after /\ allocation_cells after address = allocation_cells a address.
Proof.
  intros iw cfg ctx m id offset kind v next a address H Ha Hrange.
  pose proof (proj1 (typed_byte_store_spec _ _ _ _ _ _ _ _ _) H) as [Ht _].
  destruct (typed_byte_store_effect _ _ _ _ _ _ _ _ _ H) as [before [Hb ->]].
  rewrite Ha in Hb. inversion Hb; subst before. rewrite replace_allocation_same.
  eexists. split; [reflexivity|]. cbn. apply write_bytes_frame.
  rewrite typed_storage_encode_length, Ht. exact Hrange.
Qed.

Theorem typed_byte_store_load : forall iw cfg ctx m id a offset v,
  m id = Some a -> allocation_validb cfg a = true ->
  byte_access_check cfg ctx WriteAccess a offset (storage_representation (typed_storage_kind v)) = true ->
  byte_access_check cfg ctx ReadAccess a offset (storage_representation (typed_storage_kind v)) = true ->
  typed_storage_valid v -> exists next,
    eval_typed_byte_store iw cfg ctx m id offset (typed_storage_kind v) v = Returned next /\
    eval_typed_byte_load iw cfg ctx next id offset (typed_storage_kind v) = Returned v.
Proof.
  intros iw cfg ctx m id a offset v Hm Ha Hw Hr Hv.
  pose proof (proj2 (storage_container_valid iw v) Hv) as Hbits.
  destruct (typed_store_load_roundtrip iw cfg ctx m id a offset
    (storage_representation (typed_storage_kind v)) (typed_storage_bits v) Hm Ha Hw Hr Hbits)
    as [next [Hs Hl]].
  exists next. split.
  - apply typed_byte_store_spec. split; [reflexivity|]. split; assumption.
  - apply typed_byte_load_spec. split; [reflexivity|exact Hl].
Qed.

Theorem typed_integer_store_compatibility : forall iw cfg ctx m id offset width raw,
  typed_storage_valid {| typed_storage_kind := IntegerStorage width; typed_storage_bits := raw |} ->
  eval_typed_byte_store iw cfg ctx m id offset (IntegerStorage width)
    {| typed_storage_kind := IntegerStorage width; typed_storage_bits := raw |} =
  eval_byte_store iw cfg ctx m id offset width (Bits (storage_type width) raw).
Proof.
  intros. unfold eval_typed_byte_store.
  rewrite (proj2 (storage_kind_eqb_spec _ _) eq_refl), (proj2 (typed_storage_validb_spec _) H).
  reflexivity.
Qed.

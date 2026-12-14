(** * Interpretation-preserving views over the shared ranked memory machine. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory AccessEvents.
Open Scope string_scope.

Record typed_memref_descriptor := {
  typed_view_kind : storage_kind;
  typed_view_layout : memref_descriptor
}.
Definition typed_view_valid (d : typed_memref_descriptor) : Prop :=
  view_element (typed_view_layout d) = storage_representation (typed_view_kind d).
Definition typed_view_check (d : typed_memref_descriptor) : bool :=
  storage_eqb (view_element (typed_view_layout d)) (storage_representation (typed_view_kind d)).
Lemma typed_view_check_spec : forall d, typed_view_check d = true <-> typed_view_valid d.
Proof.
  intros [kind layout]. unfold typed_view_check, typed_view_valid; cbn.
  destruct kind as [width|format]; [destruct width|destruct format];
    destruct (view_element layout); cbn; split; intros H; try discriminate; reflexivity.
Qed.

Definition eval_typed_memref_load iw cfg ctx m (d : typed_memref_descriptor) args :=
  if typed_view_check d then
    bind_execution (eval_memref_load iw cfg ctx m (typed_view_layout d) args)
      (storage_from_container (typed_view_kind d))
  else Unsupported "memref interpretation or width".
Definition eval_typed_memref_store iw cfg ctx m (d : typed_memref_descriptor) args v :=
  if typed_view_check d && storage_kind_eqb (typed_storage_kind v) (typed_view_kind d) && typed_storage_validb v then
    eval_memref_store iw cfg ctx m (typed_view_layout d) args (storage_container v)
  else Unsupported "memref store interpretation or bits".

Lemma memref_load_container : forall iw cfg ctx m d args value,
  eval_memref_load iw cfg ctx m d args = Returned value ->
  exists raw, value = Bits (storage_type (view_element d)) raw /\ value_well_formed iw value.
Proof.
  intros. destruct (memref_load_success _ _ _ _ _ _ _ H) as [offset [_ Hl]].
  eapply byte_load_container; eauto.
Qed.
Theorem typed_memref_load_spec : forall iw cfg ctx m d args v,
  eval_typed_memref_load iw cfg ctx m d args = Returned v <->
  typed_view_valid d /\ typed_storage_kind v = typed_view_kind d /\
  eval_memref_load iw cfg ctx m (typed_view_layout d) args = Returned (storage_container v).
Proof.
  intros. unfold eval_typed_memref_load.
  destruct (typed_view_check d) eqn:Ed.
  - apply typed_view_check_spec in Ed.
    destruct (eval_memref_load _ _ _ _ _ _) as [value|r| |r|r] eqn:E; cbn;
      try (split; [discriminate|intros [_ [_ H]]; discriminate]).
    destruct (memref_load_container _ _ _ _ _ _ _ E) as [raw [-> Hv]]. cbn.
    split.
    + intros H. inversion H; subst. split; [exact Ed|]. split; [reflexivity|].
      unfold storage_container; cbn. unfold typed_view_valid in Ed. rewrite Ed. reflexivity.
    + intros [_ [Ht H]]. destruct v as [kind bits]. cbn in Ht. subst kind.
      unfold storage_container in H; cbn in H. inversion H; subst. reflexivity.
  - split; [discriminate|intros [Hv _]]. apply typed_view_check_spec in Hv. congruence.
Qed.
Theorem typed_memref_load_valid : forall iw cfg ctx m d args v,
  eval_typed_memref_load iw cfg ctx m d args = Returned v -> typed_storage_valid v.
Proof.
  intros. apply typed_memref_load_spec in H as [_ [_ Hl]].
  destruct (memref_load_container _ _ _ _ _ _ _ Hl) as [_ [_ Hv]].
  apply (storage_container_valid iw). exact Hv.
Qed.
Theorem typed_memref_load_safe : forall iw cfg ctx m d args v,
  eval_typed_memref_load iw cfg ctx m d args = Returned v ->
  descriptor_shape iw (typed_view_layout d) /\ exists offset,
    resolve_memref_access iw (typed_view_layout d) args = Returned offset /\
    eval_typed_byte_load iw cfg ctx m (view_allocation (typed_view_layout d))
      offset (typed_view_kind d) = Returned v.
Proof.
  intros. apply typed_memref_load_spec in H as [Hd [Ht Hl]].
  split; [apply (proj1 (eval_memref_load_typed _ _ _ _ _ _ _ Hl))|].
  destruct (memref_load_success _ _ _ _ _ _ _ Hl) as [offset [Hr Hb]].
  exists offset. split; [exact Hr|]. apply typed_byte_load_spec. split; [exact Ht|].
  unfold typed_view_valid in Hd. rewrite Hd in Hb. exact Hb.
Qed.
Theorem typed_memref_store_spec : forall iw cfg ctx m d args v next,
  eval_typed_memref_store iw cfg ctx m d args v = Returned next <->
  typed_view_valid d /\ typed_storage_kind v = typed_view_kind d /\ typed_storage_valid v /\
  eval_memref_store iw cfg ctx m (typed_view_layout d) args (storage_container v) = Returned next.
Proof.
  intros. unfold eval_typed_memref_store.
  destruct (typed_view_check d && storage_kind_eqb (typed_storage_kind v) (typed_view_kind d) && typed_storage_validb v) eqn:E.
  - rewrite !Bool.andb_true_iff, typed_view_check_spec, storage_kind_eqb_spec, typed_storage_validb_spec in E. tauto.
  - split; [discriminate|intros [Hd [Ht [Hv _]]]].
    rewrite (proj2 (typed_view_check_spec _) Hd), (proj2 (storage_kind_eqb_spec _ _) Ht),
      (proj2 (typed_storage_validb_spec _) Hv) in E. discriminate.
Qed.
Theorem typed_memref_store_safe : forall iw cfg ctx m d args v next,
  eval_typed_memref_store iw cfg ctx m d args v = Returned next ->
  typed_view_valid d /\ typed_storage_kind v = typed_view_kind d /\ typed_storage_valid v /\
  exists offset, resolve_memref_access iw (typed_view_layout d) args = Returned offset /\
    eval_typed_byte_store iw cfg ctx m (view_allocation (typed_view_layout d))
      offset (typed_view_kind d) v = Returned next.
Proof.
  intros. apply typed_memref_store_spec in H as [Hd [Ht [Hv Hs]]].
  split; [exact Hd|]. split; [exact Ht|]. split; [exact Hv|].
  destruct (memref_store_success _ _ _ _ _ _ _ _ Hs) as [offset [Hr Hb]].
  exists offset. split; [exact Hr|]. apply typed_byte_store_spec.
  split; [exact Ht|]. split; [exact Hv|]. unfold typed_view_valid in Hd. rewrite Hd in Hb. exact Hb.
Qed.
Theorem typed_memref_store_frame_other : forall iw cfg ctx m d args v next other,
  eval_typed_memref_store iw cfg ctx m d args v = Returned next ->
  other <> view_allocation (typed_view_layout d) -> next other = m other.
Proof.
  intros. apply typed_memref_store_spec in H as [_ [_ [_ Hs]]].
  eapply eval_memref_store_frame_other; eauto.
Qed.

Definition eval_typed_memref_cast iw (src : typed_memref_descriptor) kind ty :=
  if typed_view_check src && storage_kind_eqb (typed_view_kind src) kind &&
    storage_eqb (constraint_element ty) (storage_representation kind) then
    bind_execution (eval_memref_cast iw (typed_view_layout src) ty)
      (fun layout => Returned {| typed_view_kind := kind; typed_view_layout := layout |})
  else Unsupported "memref.cast interpretation".
Definition eval_typed_memref_subview iw (src : typed_memref_descriptor) offsets sizes steps :=
  if typed_view_check src then
    bind_execution (eval_memref_subview iw (typed_view_layout src) offsets sizes steps)
      (fun layout => Returned {| typed_view_kind := typed_view_kind src; typed_view_layout := layout |})
  else Unsupported "memref.subview interpretation".

Theorem typed_memref_cast_keeps_descriptor : forall iw src kind ty dst,
  eval_typed_memref_cast iw src kind ty = Returned dst -> dst = src /\ typed_view_valid dst.
Proof.
  intros. unfold eval_typed_memref_cast in H.
  destruct (typed_view_check src && storage_kind_eqb (typed_view_kind src) kind &&
    storage_eqb (constraint_element ty) (storage_representation kind)) eqn:E; [|discriminate].
  rewrite !Bool.andb_true_iff, typed_view_check_spec, storage_kind_eqb_spec in E.
  destruct E as [[Hd Hkind] _].
  destruct (eval_memref_cast _ _ _) as [layout|r| |r|r] eqn:Ec; cbn in H; try discriminate.
  apply memref_cast_keeps_descriptor in Ec. subst layout.
  inversion H; subst dst. destruct src as [sk sl]. cbn in *. subst kind. auto.
Qed.
Theorem typed_memref_subview_keeps_kind : forall iw src offsets sizes steps dst,
  eval_typed_memref_subview iw src offsets sizes steps = Returned dst ->
  typed_view_kind dst = typed_view_kind src /\ typed_view_valid dst /\
  view_allocation (typed_view_layout dst) = view_allocation (typed_view_layout src) /\
  view_space (typed_view_layout dst) = view_space (typed_view_layout src) /\ descriptor_shape iw (typed_view_layout dst).
Proof.
  intros. unfold eval_typed_memref_subview in H.
  destruct (typed_view_check src) eqn:Ed; [|discriminate]. apply typed_view_check_spec in Ed.
  destruct (eval_memref_subview _ _ _ _ _) as [layout|r| |r|r] eqn:Es; cbn in H; try discriminate.
  inversion H; subst dst. cbn. destruct (subview_keeps_allocation _ _ _ _ _ _ Es) as [Ha [He [Hspace Hshape]]].
  split; [reflexivity|]. split.
  - unfold typed_view_valid in *. cbn. rewrite He. exact Ed.
  - auto.
Qed.

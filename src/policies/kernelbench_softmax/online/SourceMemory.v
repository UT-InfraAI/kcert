(** FP32 words in the flat memrefs used by the six softmax stages. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedMemref TypedStorage.
Import ListNotations.
Open Scope Z_scope.

Definition flat_view id capacity : memref_descriptor :=
  {| view_allocation := id; view_element := Store32; view_space := GlobalSpace;
     view_offset := 0; view_extents := [capacity]; view_strides := [1] |}.

(** A successful load always reads four initialized bytes. The default only
    totalizes the observation at unused or uninitialized addresses. *)
Definition flat_word cfg (memory : byte_memory) id index :=
  match memory id with
  | Some a =>
      match read_bytes (allocation_cells a) (4 * index) 4 with
      | Returned bs => normalize_bits Index64 (Integer W32) (decode_integer (config_byte_order cfg) bs)
      | _ => 0
      end
  | None => 0
  end.

Lemma flat_word_valid : forall cfg memory id i,
  floating_raw_valid Binary32 (flat_word cfg memory id i).
Proof.
  intros; unfold flat_word; destruct (memory id) as [a|]; [destruct (read_bytes _ _ _)|];
    try (change (0 <= 0 < 4294967296); lia).
  apply Z.mod_pos_bound; reflexivity.
Qed.

Lemma flat_resolve : forall id capacity index offset,
  resolve_memref_access Index64 (flat_view id capacity) [Bits Index index] = Returned offset ->
  offset = 4 * index.
Proof.
  intros id capacity index offset H. unfold resolve_memref_access in H.
  cbn [decode_indices] in H. destruct (value_wfb Index64 (Bits Index index)); [|discriminate].
  destruct (indices_check _ _); [|discriminate].
  destruct (nonnegative_indexb _ _); [|discriminate].
  inversion H. unfold memref_byte_offset. cbn [view_element view_offset view_strides flat_view dot_indices].
  rewrite Z.mul_1_r, Z.add_0_r. reflexivity.
Qed.

Lemma flat_load : forall cfg ctx memory id capacity i value,
  eval_runtime_memref_load Index64 cfg ctx memory (FloatingMemrefBinding Binary32 (flat_view id capacity))
    [Bits Index i] = Returned value ->
  value = FloatingBinding (FloatBits Binary32 (flat_word cfg memory id i)).
Proof.
  intros * H. apply runtime_floating_load_bits in H as [raw [-> [_ H]]].
  unfold eval_memref_load in H.
  destruct (admit_descriptor _ _ _ _) as [[]| | | |]; try discriminate.
  destruct (resolve_memref_access _ _ _) eqn:Addr; try discriminate.
  apply flat_resolve in Addr; subst. cbn [bind_execution view_allocation view_element flat_view] in H.
  unfold eval_byte_load in H. unfold flat_word. destruct (memory id) as [a|]; [|discriminate].
  destruct (allocation_validb _ _); [|discriminate].
  destruct (byte_access_check _ _ _ _ _ _); [|discriminate].
  change (storage_bytes Store32) with 4%nat in H.
  destruct (read_bytes _ _ 4) eqn:Read; try discriminate. inversion H; reflexivity.
Qed.

Lemma flat_store_update : forall cfg ctx memory id capacity i w next,
  floating_raw_valid Binary32 w ->
  eval_runtime_memref_store Index64 cfg ctx memory (FloatingMemrefBinding Binary32 (flat_view id capacity))
    [Bits Index i] (FloatingBinding (FloatBits Binary32 w)) = Returned next ->
  exists a, memory id = Some a /\ next = replace_allocation memory id (with_cells a
    (write_bytes (allocation_cells a) (4*i) (encode_integer (config_byte_order cfg) Store32 w))).
Proof.
  intros * Valid H. rewrite runtime_floating_store_compatibility in H by (try reflexivity; exact Valid).
  apply typed_memref_store_spec in H as [_ [_ [_ H]]]. unfold eval_memref_store in H.
  destruct (admit_descriptor _ _ _ _) as [[]| | | |]; try discriminate.
  destruct (resolve_memref_access _ _ _) eqn:Addr; try discriminate.
  apply flat_resolve in Addr; subst.
  change (eval_byte_store Index64 cfg ctx memory id (4*i) Store32 (Bits (Integer W32) w) = Returned next) in H.
  unfold eval_byte_store in H.
  destruct (_ && value_wfb _ _) eqn:Check; [|discriminate].
  destruct (memory id) as [a|] eqn:Allocation; [|discriminate].
  destruct (allocation_validb _ _); [|discriminate].
  destruct (byte_access_check _ _ _ _ _ _); [|discriminate].
  change (Returned (replace_allocation memory id (with_cells a (write_bytes (allocation_cells a)
    (4*i) (encode_integer (config_byte_order cfg) Store32 w)))) = Returned next) in H.
  injection H as <-. exists a; auto.
Qed.

Lemma flat_store : forall cfg ctx memory id capacity i w next,
  floating_raw_valid Binary32 w ->
  eval_runtime_memref_store Index64 cfg ctx memory (FloatingMemrefBinding Binary32 (flat_view id capacity))
    [Bits Index i] (FloatingBinding (FloatBits Binary32 w)) = Returned next ->
  forall other j, flat_word cfg next other j =
    if Nat.eqb other id && (j =? i) then w else flat_word cfg memory other j.
Proof.
  intros * Valid H other j. destruct (flat_store_update _ _ _ _ _ _ _ _ Valid H) as [a [Allocation ->]].
  unfold flat_word.
  destruct (Nat.eqb_spec other id) as [->|Other].
  - rewrite replace_allocation_same, Allocation. cbn [allocation_cells with_cells andb].
    destruct (Z.eqb_spec j i) as [->|Different].
    + generalize (read_bytes_write_same (allocation_cells a) (4*i) _
        (encode_integer_valid (config_byte_order cfg) Store32 w)).
      rewrite encode_integer_length. intros Read. cbn [storage_bytes] in Read. lazymatch goal with |- context[write_bytes _ ?off _] => change off with (4*i) end. rewrite Read.
      rewrite (decode_encode_integer Index64) by exact Valid.
      apply Z.mod_small; exact Valid.
    + lazymatch goal with |- context[write_bytes _ ?off _] => change off with (4*i) end. rewrite read_bytes_write_disjoint; [reflexivity|].
      rewrite encode_integer_length. change (4*j+4 <= 4*i \/ 4*i+4 <= 4*j). lia.
  - rewrite replace_allocation_other by exact Other. reflexivity.
Qed.

Definition initialized_prefix (memory:byte_memory) id n :=
  forall j, 0<=j<n -> exists a bs, memory id=Some a /\ read_bytes (allocation_cells a) (4*j) 4=Returned bs.

Lemma store_initializes_next : forall cfg ctx m id capacity i w next, floating_raw_valid Binary32 w ->
  eval_runtime_memref_store Index64 cfg ctx m (FloatingMemrefBinding Binary32 (flat_view id capacity))
    [Bits Index i] (FloatingBinding (FloatBits Binary32 w)) = Returned next ->
  initialized_prefix m id i -> initialized_prefix next id (i+1).
Proof.
  intros * Valid Store Prefix j J.
  destruct (flat_store_update _ _ _ _ _ _ _ _ Valid Store) as [a [A ->]].
  destruct (Z.eq_dec i j) as [->|Different].
  - eexists; exists (encode_integer (config_byte_order cfg) Store32 w); split; [apply replace_allocation_same|].
    cbn [with_cells allocation_cells].
    pose proof (read_bytes_write_same (allocation_cells a) (4*j) _ (encode_integer_valid (config_byte_order cfg) Store32 w)) as Read.
    rewrite encode_integer_length in Read. exact Read.
  - destruct (Prefix j ltac:(lia)) as [a' [bs [A' Read]]]. rewrite A in A'; injection A' as <-.
    eexists; exists bs; split; [apply replace_allocation_same|]. cbn [with_cells allocation_cells].
    rewrite read_bytes_write_disjoint; [exact Read|rewrite encode_integer_length; change (4*j+4<=4*i \/ 4*i+4<=4*j); lia].
Qed.

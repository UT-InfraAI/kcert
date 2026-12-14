(** * SK pairing for [loop.map_group_pipeline] (#1639, STATUS resume agent 10 (b)).
    Phase A of the group-pipeline kernel stores each kept intermediate word twice: [T[i] := x] in global memory
    (kept, byte-for-byte) and [WT[i - base] := x] in the block's workgroup copy. Phase B reads [WT] instead of [T].
    This file proves the memory facts behind that redirection:
    - [runtime_store_then_load]: a successful store followed by a load of the same view and index in the same
      access context returns the stored value, when the allocation is readable;
    - [dup_store_pair]: after the source store [T[i] := x] (memory [m1]) and the kernel's duplicated store
      [WT[j] := x] (memory [m2]), the source load of [T[i]] and the kernel load of [WT[j]] return the same value;
    - [pair_frame]: that equality survives any later steps that keep the two index cells (and headers);
    - [dup_cover]: the coverage arithmetic: column [k] in [[KA*d, KA*d + KA)] stores at offset [k - KA*d], so
      every offset [t < SZ <= KA] is written by exactly the column [KA*d + t]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence OperationalMemory.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
Import ListNotations.
Open Scope Z_scope.

Theorem runtime_store_then_load : forall iw cfg ctx m binding view args value final a,
  runtime_view_layout binding = Some view ->
  m (view_allocation view) = Some a -> allocation_readable a = true ->
  eval_runtime_memref_store iw cfg ctx m binding args value = Returned final ->
  eval_runtime_memref_load iw cfg ctx final binding args = Returned value.
Proof.
  intros iw cfg ctx m binding view args value final a Layout Alloc Readable Store.
  rewrite runtime_store_erasure_equation, Layout in Store.
  destruct (runtime_view_check binding) eqn:Check; [|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r] eqn:Scalar; cbn [bind_execution] in Store;
  try discriminate.
  unfold eval_memref_store in Store.
  destruct (admit_descriptor iw cfg m view) as [[]|r| |r|r] eqn:Admit; cbn [bind_execution] in Store; try discriminate.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r] eqn:Offset; cbn [bind_execution] in Store;
  try discriminate.
  unfold eval_byte_store in Store; destruct scalar as [ty bits|ty]; [|discriminate].
  destruct (scalar_type_eqb ty (storage_type (view_element view)) && value_wfb iw (Bits ty bits)) eqn:Checks;
  [|discriminate].
  apply andb_true_iff in Checks as [Typed Wf]; apply scalar_type_eqb_spec in Typed; apply value_wfb_spec in Wf.
  rewrite Alloc in Store.
  destruct (allocation_validb cfg a) eqn:Valid; [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a offset (view_element view)) eqn:Access; [|discriminate].
  injection Store as <-.
  set (a' := with_cells a (write_bytes (allocation_cells a) offset
                             (encode_integer (config_byte_order cfg) (view_element view) bits))).
  assert (Header : allocation_header a' = allocation_header a) by reflexivity.
  rewrite runtime_load_erasure_equation, Check, Layout.
  unfold eval_memref_load.
  assert (Admit' : admit_descriptor iw cfg (replace_allocation m (view_allocation view) a') view = Returned tt).
  { unfold admit_descriptor in Admit |- *; rewrite replace_allocation_same; rewrite Alloc in Admit.
    destruct (descriptor_shape_check iw view); [|discriminate].
    destruct (allocation_header_checks cfg ctx ReadAccess 0 Store8 a' a Header) as [V _]; rewrite V, Valid.
    rewrite Valid in Admit.
    rewrite (descriptor_allocation_header_check iw a' a view Header).
    destruct (descriptor_allocation_check iw a view); [reflexivity|discriminate]. }
  rewrite Admit'; cbn [bind_execution]; rewrite Offset; cbn [bind_execution].
  unfold eval_byte_load; rewrite replace_allocation_same.
  destruct (allocation_header_checks cfg ctx ReadAccess offset (view_element view) a' a Header) as [V R].
  rewrite V, Valid, R.
  assert (RA : byte_access_check cfg ctx ReadAccess a offset (view_element view) = true).
  { unfold byte_access_check in Access |- *; cbn [access_permission] in Access |- *.
    apply andb_true_iff in Access as [Access A7]; apply andb_true_iff in Access as [Access A6];
    apply andb_true_iff in Access as [Access A5]; apply andb_true_iff in Access as [Access A4];
    apply andb_true_iff in Access as [Access _]; apply andb_true_iff in Access as [A1 A2].
    rewrite A1, A2, Readable, A4, A5, A6, A7; reflexivity. }
  rewrite RA.
  unfold a'; cbn [with_cells allocation_cells].
  rewrite <- (encode_integer_length (config_byte_order cfg) (view_element view) bits).
  rewrite read_bytes_write_same by apply encode_integer_valid.
  cbn [bind_execution]; subst ty.
  rewrite (decode_encode_integer iw _ _ _ Wf); unfold make_bits; rewrite normalize_bits_small by exact Wf.
  destruct binding as [scalar|layout|floating|format layout]; cbn [runtime_store_value runtime_load_value] in Scalar |- *;
  try discriminate.
  - destruct value as [scalar|layout'|floating|format' layout']; try discriminate; injection Scalar as ->; reflexivity.
  - destruct value as [scalar|layout'|[actual raw|actual]|format' layout']; try discriminate.
    destruct (floating_format_eqb actual format && floating_raw_validb actual raw) eqn:Checks; [|discriminate].
    injection Scalar as _ Raw; subst raw; apply andb_true_iff in Checks as [Format _].
    apply floating_format_eqb_spec in Format; subst actual; reflexivity.
Qed.

(** The source store and the kernel's duplicated workgroup store of the same value pair up. *)
Theorem dup_store_pair : forall iw cfg ctx m1 m1' m2 m2' bT vT aT bW vW aW argsT argsW value,
  runtime_view_layout bT = Some vT -> m1 (view_allocation vT) = Some aT -> allocation_readable aT = true ->
  runtime_view_layout bW = Some vW -> m2 (view_allocation vW) = Some aW -> allocation_readable aW = true ->
  eval_runtime_memref_store iw cfg ctx m1 bT argsT value = Returned m1' ->
  eval_runtime_memref_store iw cfg ctx m2 bW argsW value = Returned m2' ->
  eval_runtime_memref_load iw cfg ctx m1' bT argsT = eval_runtime_memref_load iw cfg ctx m2' bW argsW.
Proof.
  intros iw cfg ctx m1 m1' m2 m2' bT vT aT bW vW aW argsT argsW value LT AT RT LW AW RW S1 S2.
  rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LT AT RT S1).
  rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LW AW RW S2).
  reflexivity.
Qed.

(** A pair survives later steps that keep the two index cells and the two headers. *)
Theorem pair_frame : forall iw cfg ctx m1 m1' m2 m2' bT vT bW vW argsT argsW,
  runtime_view_layout bT = Some vT -> runtime_view_layout bW = Some vW ->
  index_view_agree iw vT argsT m1 m1' -> index_view_agree iw vW argsW m2 m2' ->
  eval_runtime_memref_load iw cfg ctx m1 bT argsT = eval_runtime_memref_load iw cfg ctx m2 bW argsW ->
  eval_runtime_memref_load iw cfg ctx m1' bT argsT = eval_runtime_memref_load iw cfg ctx m2' bW argsW.
Proof.
  intros iw cfg ctx m1 m1' m2 m2' bT vT bW vW argsT argsW LT LW AT AW Pair.
  rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LT AT).
  rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LW AW).
  exact Pair.
Qed.

(** A store to another allocation keeps every index of a view (headers included). *)
Theorem runtime_store_other_view : forall iw cfg ctx m binding view args value final other args',
  runtime_view_layout binding = Some view -> view_allocation other <> view_allocation view ->
  m (view_allocation other) <> None ->
  eval_runtime_memref_store iw cfg ctx m binding args value = Returned final ->
  index_view_agree iw other args' m final.
Proof.
  intros iw cfg ctx m binding view args value final other args' Layout Diff Present Store.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [o [a [ty [bits [_ [_ [_ [_ [_ ->]]]]]]]]].
  apply index_view_agree_of_agree; [exact Present|].
  apply allocation_agree_eq; unfold replace_allocation.
  destruct (Nat.eqb (view_allocation other) (view_allocation view)) eqn:E;
  [apply Nat.eqb_eq in E; contradiction|reflexivity].
Qed.

(** ** Coverage arithmetic. Column [k] of group [d] stores at offset [k - KA*d]. *)
Lemma dup_cover : forall KA d SZ t, 0 < KA -> SZ <= KA -> 0 <= t < SZ ->
  KA * d <= KA * d + t < KA * d + KA /\ (KA * d + t) - KA * d = t.
Proof. intros KA d SZ t K S T; clear - K S T; lia. Qed.

Lemma dup_offset_injective : forall KA d k k', (k - KA * d) = (k' - KA * d) -> k = k'.
Proof. intros KA d k k' E; clear - E; lia. Qed.

(** The group base plus the column offset is the store index [CR*r + k] (the checker's exact affine fact
    [{CR, 1, 0}] with [CD = KA]). *)
Lemma dup_index_offset : forall CR KA r d k, (CR * r + k) - (CR * r + KA * d) = k - KA * d.
Proof. intros; clear; lia. Qed.

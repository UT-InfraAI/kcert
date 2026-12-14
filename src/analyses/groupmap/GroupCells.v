(** * Cell frames of unit-stride views for [loop.map_group_pipeline] (#1639).
    A store through a rank-one unit-stride view at index [i] keeps the load of every other index [j], and a
    store to another allocation keeps every load of a view. Used by the SK pairing invariant of phase A
    ([GroupRedirect.dup_pairs]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
Import ListNotations.
Open Scope Z_scope.

Lemma unit_stride_offset : forall iw view z offset,
  view_strides view = [1] -> resolve_memref_access iw view [Bits Index z] = Returned offset ->
  offset = Z.of_nat (storage_bytes (view_element view)) * (view_offset view + z).
Proof.
  intros iw view z offset Str R; unfold resolve_memref_access in R; cbn [decode_indices] in R.
  destruct (value_wfb iw (Bits Index z)); [|discriminate].
  destruct (indices_check (view_extents view) [z]); [|discriminate].
  destruct (nonnegative_indexb iw (view_offset view + dot_indices [z] (view_strides view))); [|discriminate].
  injection R as <-; unfold memref_byte_offset; rewrite Str; cbn [dot_indices]; f_equal; lia.
Qed.

Theorem unit_stride_store_other : forall iw cfg ctx m binding view i j value final,
  runtime_view_layout binding = Some view -> view_strides view = [1] -> i <> j ->
  eval_runtime_memref_store iw cfg ctx m binding [Bits Index i] value = Returned final ->
  eval_runtime_memref_load iw cfg ctx final binding [Bits Index j] =
  eval_runtime_memref_load iw cfg ctx m binding [Bits Index j].
Proof.
  intros iw cfg ctx m binding view i j value final Layout Str Ne Store.
  symmetry; apply (runtime_load_index_agree _ _ _ _ _ _ _ _ Layout).
  destruct (resolve_memref_access iw view [Bits Index j]) as [oj|r| |r|r] eqn:Rj.
  1: { destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [oi [a [ty [bits [Ri _]]]]].
    eapply runtime_store_disjoint_view; [exact Layout|exact Store|exact Rj|exact Ri|].
    rewrite (unit_stride_offset _ _ _ _ Str Ri), (unit_stride_offset _ _ _ _ Str Rj).
    pose proof (storage_bytes_positive (view_element view)) as Pos.
    destruct (Z.lt_total i j) as [Lt|[Eq|Gt]]; [left|contradiction|right]; nia. }
  all: destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [oi [a [ty [bits [Ri [Alloc [_ [_ [_ Final]]]]]]]]];
      subst final; eexists a, _; split; [exact Alloc|split; [apply replace_allocation_same|split; [reflexivity|]]];
      intros o O; rewrite Rj in O; discriminate O.
Qed.

Theorem store_other_allocation_load : forall iw cfg ctx m binding view args value final other bview args',
  runtime_view_layout binding = Some view -> runtime_view_layout other = Some bview ->
  view_allocation bview <> view_allocation view ->
  eval_runtime_memref_store iw cfg ctx m binding args value = Returned final ->
  eval_runtime_memref_load iw cfg ctx final other args' = eval_runtime_memref_load iw cfg ctx m other args'.
Proof.
  intros iw cfg ctx m binding view args value final other bview args' Layout Other Diff Store.
  apply (runtime_load_agree _ _ _ _ _ _ _ _ Other); apply allocation_agree_eq.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [o [a [ty [bits [_ [_ [_ [_ [_ ->]]]]]]]]].
  apply replace_allocation_other; exact Diff.
Qed.

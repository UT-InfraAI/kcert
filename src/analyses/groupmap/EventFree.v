(** * Conflict freedom of recorded events from allocations and cells (#1639 part B, step 3b).
    The phase plan's footprint obligations are stated with [byte_conflict] (same domain, overlapping byte
    intervals, one write). Recorded events are valid in the memory they ran in, and every memory of a run has the
    initial memory's headers, so:
    - [distinct_allocations_free]: events on different allocations never conflict when the initial memory's live
      allocations are disjoint per domain ([allocations_disjoint]);
    - [same_allocation_cells_free]: two events on one allocation with one element width at offsets
      [n*(c + i)] and [n*(c + j)], [i <> j], never overlap;
    - [resolve_unit_stride]: a single index [i] of a unit-stride view resolves to [n*(offset + i)]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering MemoryEquivalence AddressBinding.
Import ListNotations.
Open Scope Z_scope.

Lemma event_inside : forall iw cfg m e, event_valid iw cfg m e ->
  exists a, m (event_allocation e) = Some a /\ event_domain e = allocation_domain a /\ allocation_live a = true /\
    allocation_base a <= event_address e /\ event_end e <= allocation_base a + allocation_size a.
Proof.
  intros iw cfg m e [a [Ea [Dom [Base [_ [[Live [_ [_ [Lo [Hi _]]]]] _]]]]]].
  exists a; split; [exact Ea|split; [exact Dom|split; [exact Live|]]].
  unfold event_end, event_address; rewrite Base; lia.
Qed.

Lemma header_same : forall m0 m id a, memory_headers_equal m0 m -> m id = Some a ->
  exists a0, m0 id = Some a0 /\ allocation_header a0 = allocation_header a.
Proof.
  intros m0 m id a H E; specialize (H id); rewrite E in H.
  destruct (m0 id) as [a0|] eqn:E0; cbn in H; [|discriminate]; exists a0; split; [reflexivity|congruence].
Qed.

Theorem distinct_allocations_free : forall iw cfg m0 m1 m2 a b,
  allocations_disjoint m0 -> memory_headers_equal m0 m1 -> memory_headers_equal m0 m2 ->
  event_valid iw cfg m1 a -> event_valid iw cfg m2 b -> event_allocation a <> event_allocation b -> ~ byte_conflict a b.
Proof.
  intros iw cfg m0 m1 m2 a b Disj H1 H2 Va Vb Ne [Dom [[L R] _]].
  destruct (event_inside _ _ _ _ Va) as [x [Ex [Dx [Lx [Bx Tx]]]]].
  destruct (event_inside _ _ _ _ Vb) as [y [Ey [Dy [Ly [By Ty]]]]].
  destruct (header_same _ _ _ _ H1 Ex) as [x0 [Ex0 Hx]].
  destruct (header_same _ _ _ _ H2 Ey) as [y0 [Ey0 Hy]].
  unfold allocation_header in Hx, Hy; injection Hx as Dx0 Bx0 Sx0 Lx0 _ _; injection Hy as Dy0 By0 Sy0 Ly0 _ _.
  destruct (Disj _ _ _ _ Ne Ex0 Ey0 ltac:(congruence) ltac:(congruence) ltac:(congruence)) as [Apart|Apart];
    clear - Apart Bx0 Sx0 By0 Sy0 L R Bx Tx By Ty; lia.
Qed.

Theorem same_allocation_cells_free : forall iw cfg m1 m2 a b n c i j,
  memory_headers_equal m1 m2 -> event_valid iw cfg m1 a -> event_valid iw cfg m2 b ->
  event_allocation a = event_allocation b -> event_width a = event_width b ->
  n = Z.of_nat (storage_bytes (event_width a)) ->
  event_offset a = n * (c + i) -> event_offset b = n * (c + j) -> i <> j -> ~ intervals_overlap a b.
Proof.
  intros iw cfg m1 m2 a b n c i j H Va Vb Alloc Width En Oa Ob Nij [L R].
  destruct Va as [x [Ex [_ [Bx _]]]]; destruct Vb as [y [Ey [_ [By _]]]].
  rewrite <- Alloc in Ey; specialize (H (event_allocation a)); rewrite Ex, Ey in H.
  cbn [option_map] in H; unfold allocation_header in H; injection H as _ Bxy _ _ _ _.
  unfold event_end, event_address in L, R; try rewrite <- Width in L; try rewrite <- Width in R;
  try rewrite <- En in L; try rewrite <- En in R.
  rewrite Bx, By, Oa, Ob, <- Bxy in *.
  assert (Pos : 0 < n) by (rewrite En; destruct (event_width a); cbn; lia).
  destruct (Z.lt_total i j) as [Lt|[Eq|Lt]]; [|contradiction|]; clear - L R Lt Pos; nia.
Qed.

Lemma resolve_unit_stride : forall iw d z o,
  view_strides d = [1] -> resolve_memref_access iw d [Bits Index z] = Returned o ->
  o = Z.of_nat (storage_bytes (view_element d)) * (view_offset d + z) /\ 0 <= z.
Proof.
  intros iw d z o S R; unfold resolve_memref_access in R; cbn [decode_indices] in R.
  destruct (value_wfb iw (Bits Index z)); [|discriminate].
  destruct (indices_check (view_extents d) [z]) eqn:C; [|discriminate].
  destruct (nonnegative_indexb _ _); [|discriminate].
  injection R as <-; unfold memref_byte_offset; rewrite S; cbn [dot_indices]; split; [f_equal; ring|].
  destruct (view_extents d) as [|e [|e' es]]; cbn [indices_check] in C; rewrite ?andb_false_r in C; try discriminate.
  apply andb_true_iff in C as [[C _]%andb_true_iff _]; apply Z.leb_le in C; exact C.
Qed.

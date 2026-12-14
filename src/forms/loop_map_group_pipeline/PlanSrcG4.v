(** * Generic dense FP32 loads with a view offset, for [GroupRedirect.zslice] in srcA / srcB (#1639 step 4).
    ViewAccess.view_ready requires offset 0 (flat views); source parameter views (kept intermediates) may have any
    element offset. [gp_dense_ready] is view_ready for a dense view ([StoreEvents.gp_dense32]) with offset [view_offset].
    - [gp_dense_eval_load]: element [i] loads the decoding of [read_bytes] of cells [4*(off+i) .. +3];
    - [gp_dense_load_cells]: two ready dense views whose element cells agree load the same outcome;
    - [gp_dense_ready_headers]: readiness moves across equal allocation headers;
    - [gp_flat_dense_ready]: a flat ready view is dense-ready;
    - [gp_zslice_dense]: [zslice] from dense-ready views with slice-wise equal cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes RuntimeMemory
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref LaunchContext ThreadStep
  AccessEvents Trace MemoryEquivalence.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import StoreEvents PlanSrcG1.
Import ListNotations.
Open Scope Z_scope.

Record gp_dense_ready iw cfg (owner:access_context) mode memory descriptor extent allocation : Prop := {
  dr_dense : gp_dense32 descriptor extent;
  dr_offset : 0 <= view_offset descriptor;
  dr_admitted : admit_descriptor iw cfg memory descriptor = Returned tt;
  dr_found : memory (view_allocation descriptor) = Some allocation;
  dr_live : allocation_live allocation = true;
  dr_visible : domain_visible owner (allocation_domain allocation);
  dr_permission : access_permission mode allocation = true;
  dr_alignment : config_alignment cfg Store32 = 4;
  dr_base : allocation_base allocation mod 4 = 0;
  dr_extent : 4 * (view_offset descriptor + extent) < scalar_half iw Index;
}.

Lemma gp_dense_resolve : forall iw d E i, gp_dense32 d E -> 0 <= view_offset d -> 0 <= i < E ->
  4 * (view_offset d + E) < scalar_half iw Index ->
  resolve_memref_access iw d [Bits Index i] = Returned (4 * (view_offset d + i)).
Proof.
  intros iw d E i [Element [Extents Strides]] Off Range Half.
  assert (Modulus : scalar_half iw Index <= scalar_modulus iw Index)
    by (unfold scalar_half, scalar_modulus; destruct iw; cbn; lia).
  unfold resolve_memref_access; cbn [decode_indices].
  replace (value_wfb iw (Bits Index i)) with true by (symmetry; unfold value_wfb; apply Bool.andb_true_iff;
    split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  rewrite Extents, Strides; cbn [indices_check dot_indices].
  replace ((0 <=? i) && (i <? E) && true) with true by (symmetry; rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt; tauto).
  replace (nonnegative_indexb iw (view_offset d + (i * 1 + 0))) with true
    by (symmetry; apply nonnegative_indexb_spec; unfold nonnegative_index; lia).
  unfold memref_byte_offset; rewrite Element, Strides; cbn [storage_bytes dot_indices]; f_equal; change (Z.of_nat 4) with 4; lia.
Qed.

Lemma gp_dense_bytes_inside : forall iw cfg owner mode m d E a i,
  gp_dense_ready iw cfg owner mode m d E a -> 0 <= i < E -> 4 * (view_offset d + i) + 4 <= allocation_size a.
Proof.
  intros iw cfg owner mode m d E a i R Range.
  pose proof (dr_admitted _ _ _ _ _ _ _ _ R) as Adm; pose proof (dr_found _ _ _ _ _ _ _ _ R) as Found.
  destruct (dr_dense _ _ _ _ _ _ _ _ R) as [Element [Extents Strides]].
  unfold admit_descriptor in Adm; destruct (descriptor_shape_check iw d); [|discriminate].
  rewrite Found in Adm; destruct (allocation_validb cfg a); [|discriminate].
  destruct (descriptor_allocation_check iw a d) eqn:Check; [|discriminate].
  unfold descriptor_allocation_check in Check; rewrite !Bool.andb_true_iff in Check; destruct Check as [_ Bytes].
  apply Z.leb_le in Bytes; unfold view_byte_end, view_last_element, view_empty in Bytes.
  rewrite Element, Extents, Strides in Bytes; cbn [storage_bytes existsb view_span] in Bytes.
  destruct (Z.eqb_spec E 0) as [Zero|Nonzero]; [lia|]; cbn [orb] in Bytes; change (Z.of_nat 4) with 4 in Bytes; lia.
Qed.

Lemma gp_dense_valid : forall iw cfg owner mode m d E a,
  gp_dense_ready iw cfg owner mode m d E a -> allocation_validb cfg a = true.
Proof.
  intros iw cfg owner mode m d E a R.
  pose proof (dr_admitted _ _ _ _ _ _ _ _ R) as Adm; pose proof (dr_found _ _ _ _ _ _ _ _ R) as Found.
  unfold admit_descriptor in Adm; destruct (descriptor_shape_check iw d); [|discriminate].
  rewrite Found in Adm; destruct (allocation_validb cfg a); [reflexivity|discriminate].
Qed.

Lemma gp_dense_access_check : forall iw cfg owner mode m d E a i,
  gp_dense_ready iw cfg owner mode m d E a -> 0 <= i < E ->
  byte_access_check cfg owner mode a (4 * (view_offset d + i)) Store32 = true.
Proof.
  intros iw cfg owner mode m d E a i R Range.
  pose proof (gp_dense_bytes_inside _ _ _ _ _ _ _ _ i R Range) as Inside.
  pose proof (dr_offset _ _ _ _ _ _ _ _ R) as Off.
  apply byte_access_check_spec; unfold byte_access_valid; cbn [storage_bytes].
  split; [exact (dr_live _ _ _ _ _ _ _ _ R)|]; split; [exact (dr_visible _ _ _ _ _ _ _ _ R)|].
  split; [exact (dr_permission _ _ _ _ _ _ _ _ R)|]; split; [lia|]; split; [lia|].
  rewrite (dr_alignment _ _ _ _ _ _ _ _ R); split; [lia|].
  rewrite Z.add_mod, (dr_base _ _ _ _ _ _ _ _ R) by lia.
  replace (4 * (view_offset d + i)) with ((view_offset d + i) * 4) by ring; rewrite Z.mod_mul by lia; reflexivity.
Qed.

Lemma gp_dense_eval_load : forall iw cfg owner m d E a i,
  gp_dense_ready iw cfg owner ReadAccess m d E a -> 0 <= i < E ->
  eval_runtime_memref_load iw cfg owner m (FloatingMemrefBinding Binary32 d) [Bits Index i] =
  bind_execution (read_bytes (allocation_cells a) (4 * (view_offset d + i)) 4)
    (fun bytes => Returned (flat_load_binding iw cfg bytes)).
Proof.
  intros iw cfg owner m d E a i R Range.
  destruct (dr_dense _ _ _ _ _ _ _ _ R) as [Element [Extents Strides]].
  pose proof (gp_dense_resolve iw d E i (dr_dense _ _ _ _ _ _ _ _ R) (dr_offset _ _ _ _ _ _ _ _ R) Range
    (dr_extent _ _ _ _ _ _ _ _ R)) as Resolve.
  unfold eval_runtime_memref_load, erase_access, traced_runtime_memref_load, runtime_view_check, runtime_view_layout, typed_view_check.
  cbn [typed_view_kind typed_view_layout storage_representation]; rewrite Element; cbn [storage_eqb].
  unfold traced_memref_load, eval_memref_load; rewrite (dr_admitted _ _ _ _ _ _ _ _ R); cbn [bind_execution].
  rewrite Resolve; cbn [bind_execution].
  unfold eval_byte_load; rewrite (dr_found _ _ _ _ _ _ _ _ R), (gp_dense_valid _ _ _ _ _ _ _ _ R), Element.
  rewrite (gp_dense_access_check _ _ _ _ _ _ _ _ i R Range); cbn [storage_bytes].
  destruct (read_bytes (allocation_cells a) (4 * (view_offset d + i)) 4) as [bytes| | | |] eqn:Bytes;
    cbn [bind_execution]; try reflexivity.
  unfold record_load; rewrite (dr_found _ _ _ _ _ _ _ _ R); cbn [storage_bytes]; rewrite Bytes; cbn [bind_execution].
  unfold runtime_load_value, storage_from_container, flat_load_binding, make_bits; cbn [bind_execution typed_storage_bits].
  reflexivity.
Qed.

Lemma gp_dense_load_cells : forall iw cfg owner1 owner2 m1 m2 d1 d2 E1 E2 a1 a2 i j,
  gp_dense_ready iw cfg owner1 ReadAccess m1 d1 E1 a1 -> gp_dense_ready iw cfg owner2 ReadAccess m2 d2 E2 a2 ->
  0 <= i < E1 -> 0 <= j < E2 ->
  (forall q, 0 <= q < 4 -> allocation_cells a1 (4 * (view_offset d1 + i) + q) = allocation_cells a2 (4 * (view_offset d2 + j) + q)) ->
  eval_runtime_memref_load iw cfg owner1 m1 (FloatingMemrefBinding Binary32 d1) [Bits Index i] =
  eval_runtime_memref_load iw cfg owner2 m2 (FloatingMemrefBinding Binary32 d2) [Bits Index j].
Proof.
  intros iw cfg owner1 owner2 m1 m2 d1 d2 E1 E2 a1 a2 i j R1 R2 I J C.
  rewrite (gp_dense_eval_load _ _ _ _ _ _ _ _ R1 I), (gp_dense_eval_load _ _ _ _ _ _ _ _ R2 J).
  rewrite (gp_read_bytes_ext 4 _ (allocation_cells a2) _ (4 * (view_offset d2 + j))); [reflexivity|].
  intros q Q; apply C; cbn in Q; lia.
Qed.

Lemma gp_dense_ready_headers : forall iw cfg owner mode m n d E a a',
  gp_dense_ready iw cfg owner mode m d E a -> n (view_allocation d) = Some a' -> allocation_header a = allocation_header a' ->
  gp_dense_ready iw cfg owner mode n d E a'.
Proof.
  intros iw cfg owner mode m n d E a a' R Found H.
  destruct a as [dm bs sz lv rd wr cs], a' as [dm' bs' sz' lv' rd' wr' cs']; unfold allocation_header in H; cbn in H.
  injection H as <- <- <- <- <- <-.
  destruct R as [Dn Of Adm Fd Lv Vis Perm Al Base Ext]; constructor; try assumption.
  unfold admit_descriptor in Adm |- *; rewrite Fd in Adm; rewrite Found; exact Adm.
Qed.

Lemma gp_flat_dense_ready : forall iw cfg owner mode m d E a,
  view_ready iw cfg owner mode m d E a -> gp_dense_ready iw cfg owner mode m d E a.
Proof.
  intros iw cfg owner mode m d E a [[El [Of [Ex St]]] Adm Fd Lv Vis Perm Al Base Ext].
  constructor; try assumption; [split; [exact El|split; assumption]|lia|rewrite Of; lia].
Qed.

(** [GroupRedirect.zslice] from dense-ready views whose cells agree slice-wise. *)
Lemma gp_zslice_dense : forall iw cfg context entries Etop Etop2 r d m1 m2,
  (forall e, In e entries -> forall bZ bW, Etop (ge_view e) = Some bZ -> Etop2 (ge_wview e) = Some bW ->
     exists dZ EZ aZ dW EW aW,
       bZ = FloatingMemrefBinding Binary32 dZ /\ bW = FloatingMemrefBinding Binary32 dW /\
       gp_dense_ready iw cfg (execution_access_context context) ReadAccess m1 dZ EZ aZ /\
       gp_dense_ready iw cfg (execution_access_context context) ReadAccess m2 dW EW aW /\
       0 <= ge_base_value r d e /\ ge_base_value r d e + ge_sz e <= EZ /\ ge_sz e <= EW /\
       forall t q, 0 <= t < ge_sz e -> 0 <= q < 4 ->
         phase_cell m1 (view_allocation dZ) (4 * (view_offset dZ + (ge_base_value r d e + t)) + q) =
         phase_cell m2 (view_allocation dW) (4 * (view_offset dW + t) + q)) ->
  zslice iw cfg context entries Etop Etop2 r d m1 m2.
Proof.
  intros iw cfg context entries Etop Etop2 r d m1 m2 H e I bZ bW BZ BW t Ht.
  destruct (H e I bZ bW BZ BW) as [dZ [EZ [aZ [dW [EW [aW [-> [-> [RZ [RW [B0 [BZE [BWE C]]]]]]]]]]]]].
  apply (gp_dense_load_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ RZ RW); [lia|lia|].
  intros q Q; pose proof (C t q Ht Q) as Cq; unfold phase_cell in Cq.
  rewrite (dr_found _ _ _ _ _ _ _ _ RZ), (dr_found _ _ _ _ _ _ _ _ RW) in Cq; exact Cq.
Qed.

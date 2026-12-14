(** * Generic flat FP32 loads, for [GroupRedirect.zslice] in srcA / srcB (#1639 step 4).
    - [gp_flat_eval_load]: on a ready flat view (ViewAccess.view_ready), the load of element [i] is exactly the decoding
      of [read_bytes] of the four cells [4*i .. 4*i+3], whatever their state (initialized or not).
    - [gp_read_bytes_ext]: [read_bytes] depends only on the cells it reads.
    - [gp_flat_load_cells]: two ready flat views whose cells agree on element [i] / [j] give the same load outcome.
    - [gp_ready_headers]: readiness moves to any memory whose allocation at the view has the same header.
    - [gp_zslice_of]: [GroupRedirect.zslice] from ready flat views whose cells agree slice-wise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes RuntimeMemory
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref LaunchContext ThreadStep
  AccessEvents Trace MemoryEquivalence.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_flat_eval_load : forall iw cfg owner m dsc E a index,
  view_ready iw cfg owner ReadAccess m dsc E a -> 0 <= index < E ->
  eval_runtime_memref_load iw cfg owner m (FloatingMemrefBinding Binary32 dsc) [Bits Index index] =
  bind_execution (read_bytes (allocation_cells a) (4 * index) 4) (fun bytes => Returned (flat_load_binding iw cfg bytes)).
Proof.
  intros iw cfg owner m dsc E a index Ready Range.
  destruct (read_bytes (allocation_cells a) (4 * index) 4) eqn:Bytes.
  1: unfold eval_runtime_memref_load; rewrite (flat_traced_load _ _ _ _ _ _ _ _ _ Ready Range Bytes); reflexivity.
  all: pose proof (ready_flat _ _ _ _ _ _ _ _ Ready) as Flat; destruct Flat as [Element [Offset [Extents Strides]]];
    pose proof (flat_resolve iw dsc E index (ready_flat _ _ _ _ _ _ _ _ Ready) Range (ready_extent _ _ _ _ _ _ _ _ Ready)) as Resolve;
    unfold eval_runtime_memref_load, erase_access, traced_runtime_memref_load, runtime_view_check, runtime_view_layout, typed_view_check;
    cbn [typed_view_kind typed_view_layout storage_representation]; rewrite Element; cbn [storage_eqb];
    unfold traced_memref_load, eval_memref_load; rewrite (ready_admitted _ _ _ _ _ _ _ _ Ready); cbn [bind_execution];
    rewrite Resolve; cbn [bind_execution];
    unfold eval_byte_load; rewrite (ready_found _ _ _ _ _ _ _ _ Ready), (ready_valid _ _ _ _ _ _ _ _ Ready), Element;
    rewrite (ready_access_check _ _ _ _ _ _ _ _ index Ready Range); cbn [storage_bytes]; rewrite Bytes; reflexivity.
Qed.

Lemma gp_read_bytes_ext : forall n c1 c2 o1 o2, (forall i, 0 <= i < Z.of_nat n -> c1 (o1 + i) = c2 (o2 + i)) ->
  read_bytes c1 o1 n = read_bytes c2 o2 n.
Proof.
  induction n as [|n IH]; intros c1 c2 o1 o2 C; [reflexivity|].
  cbn [read_bytes].
  replace (c1 o1) with (c2 o2) by (pose proof (C 0 ltac:(lia)) as C0; rewrite !Z.add_0_r in C0; symmetry; exact C0).
  destruct (c2 o2) as [b|]; [|reflexivity]; destruct (byte_validb b); [|reflexivity].
  rewrite (IH c1 c2 (o1 + 1) (o2 + 1)); [reflexivity|].
  intros i Hi; rewrite <- !Z.add_assoc; apply C; lia.
Qed.

Lemma gp_flat_load_cells : forall iw cfg owner1 owner2 m1 m2 d1 d2 E1 E2 a1 a2 i j,
  view_ready iw cfg owner1 ReadAccess m1 d1 E1 a1 -> view_ready iw cfg owner2 ReadAccess m2 d2 E2 a2 ->
  0 <= i < E1 -> 0 <= j < E2 ->
  (forall q, 0 <= q < 4 -> allocation_cells a1 (4 * i + q) = allocation_cells a2 (4 * j + q)) ->
  eval_runtime_memref_load iw cfg owner1 m1 (FloatingMemrefBinding Binary32 d1) [Bits Index i] =
  eval_runtime_memref_load iw cfg owner2 m2 (FloatingMemrefBinding Binary32 d2) [Bits Index j].
Proof.
  intros iw cfg owner1 owner2 m1 m2 d1 d2 E1 E2 a1 a2 i j R1 R2 I J C.
  rewrite (gp_flat_eval_load _ _ _ _ _ _ _ _ R1 I), (gp_flat_eval_load _ _ _ _ _ _ _ _ R2 J).
  rewrite (gp_read_bytes_ext 4 _ (allocation_cells a2) _ (4 * j)); [reflexivity|].
  intros q Q; apply C; cbn in Q; lia.
Qed.

Lemma gp_ready_headers : forall iw cfg owner mode m n d E a a',
  view_ready iw cfg owner mode m d E a -> n (view_allocation d) = Some a' -> allocation_header a = allocation_header a' ->
  view_ready iw cfg owner mode n d E a'.
Proof.
  intros iw cfg owner mode m n d E a a' R Found H.
  destruct a as [dm bs sz lv rd wr cs], a' as [dm' bs' sz' lv' rd' wr' cs']; unfold allocation_header in H; cbn in H.
  injection H as <- <- <- <- <- <-.
  destruct R as [Fl Adm Fd Lv Vis Perm Al Base Ext]; constructor; try assumption.
  unfold admit_descriptor in Adm |- *; rewrite Fd in Adm; rewrite Found; exact Adm.
Qed.


(** [GroupRedirect.zslice] from ready flat views whose cells agree slice-wise. *)
Lemma gp_zslice_of : forall iw cfg context entries Etop Etop2 r d m1 m2,
  (forall e, In e entries -> forall bZ bW, Etop (ge_view e) = Some bZ -> Etop2 (ge_wview e) = Some bW ->
     exists dZ EZ aZ dW EW aW,
       bZ = FloatingMemrefBinding Binary32 dZ /\ bW = FloatingMemrefBinding Binary32 dW /\
       view_ready iw cfg (execution_access_context context) ReadAccess m1 dZ EZ aZ /\
       view_ready iw cfg (execution_access_context context) ReadAccess m2 dW EW aW /\
       0 <= ge_base_value r d e /\ ge_base_value r d e + ge_sz e <= EZ /\ ge_sz e <= EW /\
       forall t q, 0 <= t < ge_sz e -> 0 <= q < 4 ->
         phase_cell m1 (view_allocation dZ) (4 * (ge_base_value r d e + t) + q) =
         phase_cell m2 (view_allocation dW) (4 * t + q)) ->
  zslice iw cfg context entries Etop Etop2 r d m1 m2.
Proof.
  intros iw cfg context entries Etop Etop2 r d m1 m2 H e I bZ bW BZ BW t Ht.
  destruct (H e I bZ bW BZ BW) as [dZ [EZ [aZ [dW [EW [aW [-> [-> [RZ [RW [B0 [BZE [BWE C]]]]]]]]]]]]].
  apply (gp_flat_load_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ RZ RW); [lia|lia|].
  intros q Q; pose proof (C t q Ht Q) as Cq; unfold phase_cell in Cq.
  rewrite (ready_found _ _ _ _ _ _ _ _ RZ), (ready_found _ _ _ _ _ _ _ _ RW) in Cq; exact Cq.
Qed.

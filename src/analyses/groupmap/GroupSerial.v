(** * Serial schedule pieces of one group for [loop.map_group_pipeline] (#1639, design 6.1.d step 6, serial half).
    In the canonical schedule a block runs its copy loop, phase A and phase B iteration by iteration in
    increasing order, each iteration in the context of the thread that owns it. This file proves the pieces
    that only need that serial order:
    - [copy_phase_pairs]: after the copy iterations [e = 0 .. n-1] ([WZ[e] := z[base + e]]), the kernel memory
      pairs [z[base + t]] with [WZ[t]] for every [t < n], and nothing outside [WZ] changed;
    - [pair_persist]: a pair survives every later kernel run with [dup_pairs] (GroupRedirect.v);
    - [zslice_of_kernel_pairs]: the source/kernel slice relation [zslice] of [gr_region_effect] follows from
      the kernel-internal pairs and agreement of the two memories outside the workgroup allocations.
    Together with [GroupRedirect.gr_phase_run] (phases A and B as iteration sequences) and
    [GroupContext.global_region_context] (the source run moved to the thread context), these give the serial
    group step; the remaining serial piece is the creation of each phase-A pair by its column (STATUS). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Analyses.groupmap Require Import GroupCells GroupPairing GroupRedirect GroupCopy.
Import ListNotations.
Open Scope Z_scope.

(** A three-instruction body run splits into its instruction runs. *)
Lemma three_region_run : forall fuel iw cfg context i1 i2 i3 L m values final,
  check_execution_context iw context = Returned tt ->
  eval_region_in_context fuel iw cfg context YieldExit [] (RegionDo i1 (RegionDo i2 (RegionDo i3 (RegionEnd YieldExit []))))
    L m = Returned (values, final) ->
  exists f1 f2 f3 L1 m1 L2 m2 L3,
    eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) i1 L m = Returned (L1, m1) /\
    eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) i2 L1 m1 = Returned (L2, m2) /\
    eval_instruction_in_context iw cfg context f3 (eval_region_in_context f3 iw cfg context) i3 L2 m2 = Returned (L3, final).
Proof.
  intros fuel iw cfg context i1 i2 i3 L m values final C Run.
  destruct fuel as [|f1]; cbn [eval_region_in_context] in Run; rewrite C in Run; cbn [bind_execution] in Run; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f1 _ i1 L m) as [[L1 m1]|x| |x|x] eqn:E1;
    cbn [bind_execution] in Run; try discriminate.
  destruct f1 as [|f2]; cbn [eval_region_in_context] in Run; rewrite C in Run; cbn [bind_execution] in Run; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f2 _ i2 L1 m1) as [[L2 m2]|x| |x|x] eqn:E2;
    cbn [bind_execution] in Run; try discriminate.
  destruct f2 as [|f3]; cbn [eval_region_in_context] in Run; rewrite C in Run; cbn [bind_execution] in Run; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f3 _ i3 L2 m2) as [[L3 m3]|x| |x|x] eqn:E3;
    cbn [bind_execution] in Run; try discriminate.
  destruct f3 as [|f4]; cbn [eval_region_in_context] in Run; rewrite C in Run; cbn [bind_execution] in Run; [discriminate|].
  cbn [exit_eqb lookup_bindings] in Run; unfold check_runtime_region_result, check_typed_region_result in Run.
  cbn in Run; injection Run as _ <-.
  exists (S (S (S f4))), (S (S f4)), (S f4), L1, m1, L2, m2, L3; auto.
Qed.

Definition copy_body g v base e z W : structured_region :=
  RegionDo (ScalarInstruction g gc_add_op [base; e])
    (RegionDo (LoadInstruction v z [g]) (RegionDo (StoreInstruction W v [e]) (RegionEnd YieldExit []))).

Section Copy.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Let ld (m:byte_memory) b i := eval_runtime_memref_load iw cfg (execution_access_context context) m b [Bits Index i].

Theorem copy_phase_pairs : forall n (s:nat -> byte_memory) (Ls:nat -> runtime_environment) g v base e z W b bz vz bW vW,
  0 <= b -> b + Z.of_nat n <= scalar_modulus iw Index ->
  runtime_view_layout bz = Some vz -> runtime_view_layout bW = Some vW -> view_strides vW = [1] ->
  view_allocation vz <> view_allocation vW -> s 0%nat (view_allocation vz) <> None ->
  (exists aW, s 0%nat (view_allocation vW) = Some aW /\ allocation_readable aW = true) ->
  (forall o, (o < n)%nat ->
     Ls o base = Some (ScalarBinding (Bits Index b)) /\ Ls o e = Some (ScalarBinding (Bits Index (Z.of_nat o))) /\
     Ls o z = Some bz /\ Ls o W = Some bW /\
     exists f values, eval_region_in_context f iw cfg context YieldExit [] (copy_body g v base e z W) (Ls o) (s o) =
       Returned (values, s (S o))) ->
  (forall t, 0 <= t < Z.of_nat n -> ld (s n) bz (b + t) = ld (s n) bW t) /\
  (forall id, id <> view_allocation vW -> s n id = s 0%nat id) /\
  (exists aW, s n (view_allocation vW) = Some aW /\ allocation_readable aW = true) /\
  (forall id, mem_hdr (s n) id = mem_hdr (s 0%nat) id).
Proof.
  induction n as [|n IH]; intros s Ls g v base e z W b bz vz bW vW B0 BM LZ LW SW Diff ZP WP Iter.
  - split; [intros t Ht; cbn in Ht; lia|split; [reflexivity|split; [exact WP|reflexivity]]].
  - destruct (IH s Ls g v base e z W b bz vz bW vW B0 ltac:(clear - BM; lia) LZ LW SW Diff ZP WP
      (fun o Ho => Iter o ltac:(clear - Ho; lia))) as [Pairs [Same [[aW [AW RW]] Hdr]]].
    destruct (Iter n ltac:(clear; lia)) as [EB [EE [EZ [EW [f [values Run]]]]]].
    destruct (three_region_run _ _ _ _ _ _ _ _ _ _ _ Context Run) as [f1 [f2 [f3 [L1 [m1 [L2 [m2 [L3 [R1 [R2 R3]]]]]]]]]].
    assert (ZPn : s n (view_allocation vz) <> None) by (rewrite (Same _ Diff); exact ZP).
    destruct (copy_step iw cfg context f1 f2 f3 _ _ _ g v base e z W (Ls n) (s n) L1 m1 L2 m2 L3 (s (S n))
      b (Z.of_nat n) bz vz bW vW aW Context EB EE B0 ltac:(clear; lia) ltac:(clear - BM; lia) EZ LZ EW LW Diff ZPn AW RW R1 R2 R3)
      as [_ [_ [_ [Pair [Other [Frame [Rest [aW' [AW' [RW' HW']]]]]]]]]].
    split; [|split; [intros id Ne; rewrite (Rest id Ne); exact (Same id Ne)|split; [exists aW'; split; assumption|]]].
    2: { intros id; rewrite <- (Hdr id); unfold mem_hdr.
         destruct (Nat.eq_dec id (view_allocation vW)) as [->|Ne]; [rewrite AW', AW; cbn; rewrite HW'; reflexivity|].
         rewrite (Rest id Ne); reflexivity. }
    intros t Ht; destruct (Z.eq_dec t (Z.of_nat n)) as [->|Ne]; [exact Pair|].
    unfold ld; rewrite (Frame SW t Ne).
    rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LZ (Other vz _ Diff ZPn)).
    apply Pairs; lia.
Qed.
End Copy.

(** A kernel pair survives a later kernel run that keeps every pair or leaves it unchanged. *)
Lemma pair_persist : forall iw cfg context dups Etop Etop2 r d m m' e t bT bW,
  dup_pairs iw cfg context dups Etop Etop2 r d m m' -> In e dups -> 0 <= t < ge_sz e ->
  Etop (ge_view e) = Some bT -> Etop2 (ge_wview e) = Some bW ->
  gr_load iw cfg context m bT (ge_base_value r d e + t) = gr_load iw cfg context m bW t ->
  gr_load iw cfg context m' bT (ge_base_value r d e + t) = gr_load iw cfg context m' bW t.
Proof.
  intros iw cfg context dups Etop Etop2 r d m m' e t bT bW P In Ht ET EW Pair.
  destruct (P e In t Ht bT bW ET EW) as [Pair'|[UT UW]]; [exact Pair'|rewrite UT, UW; exact Pair].
Qed.

(** The slice relation of [gr_region_effect] from kernel-internal pairs: the source and kernel memories agree
    outside the workgroup allocations [WG], every staged view is outside [WG], and the kernel pairs each
    staged word with its workgroup copy. *)
Theorem zslice_of_kernel_pairs : forall iw cfg context entries (Etop Etop2:runtime_environment) r d (WG:nat->Prop) m1 m2,
  mem_agree (fun a => ~ WG a) m1 m2 ->
  (forall e, In e entries -> forall bZ, Etop (ge_view e) = Some bZ ->
     exists dZ, runtime_view_layout bZ = Some dZ /\ ~ WG (view_allocation dZ)) ->
  (forall e, In e entries -> forall bZ bW, Etop (ge_view e) = Some bZ -> Etop2 (ge_wview e) = Some bW ->
     forall t, 0 <= t < ge_sz e -> gr_load iw cfg context m2 bZ (ge_base_value r d e + t) = gr_load iw cfg context m2 bW t) ->
  zslice iw cfg context entries Etop Etop2 r d m1 m2.
Proof.
  intros iw cfg context entries Etop Etop2 r d WG m1 m2 Agree Out Pairs e In bZ bW EZ EW t Ht.
  destruct (Out e In bZ EZ) as [dZ [LZ NW]].
  rewrite (load_mem_agree _ _ _ _ _ _ _ _ _ LZ Agree NW).
  exact (Pairs e In bZ bW EZ EW t Ht).
Qed.

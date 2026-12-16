(** * Derived theory for PTX atomic and Hopper TMA Reduce contracts
    Proves over [Kcert.Spec.target.PtxAtomics] and
    [Kcert.Analyses.staged.AtomicReductionTheory]:
    1. Reflection lemmas for PTX atomic address spaces, capabilities,
       instruction contracts, target regions, and TMA box extents.
    2. Conformance bridge theorems ([ptx_atom_global_conforms],
       [ptx_atom_shared_conforms], [ptx_tma_reduce_conforms]) connecting valid
       PTX emissions to deterministic [AtomicReduction] epoch final states.
    3. Architecture, operator, completion, and box-bound rejection lemmas for
       Hopper TMA Reduce, plus joint satisfiability witnesses for both
       hardware conformance premises.

    Zero custom axioms: every theorem is [Closed under the global context]. *)

From Stdlib Require Import Strings.String Lists.List Sorting.Permutation
  ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AtomicReduction.
From Kcert.Spec.target Require Import Capabilities TmaBulkStore PtxAtomics.
From Kcert.Analyses.staged Require Import AtomicReductionTheory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Reflection lemmas for PTX atomic spaces, capabilities, and contracts *)

Lemma ptx_atomic_space_eqb_spec : forall a b,
  ptx_atomic_space_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; discriminate.
Qed.

Lemma ptx_tma_reduce_cap_okb_spec : forall caps arch,
  ptx_tma_reduce_cap_okb caps arch = true <->
  arch = "sm_90a"%string /\
  capability_tma_bulk_tensor caps = true /\
  capability_architecture caps = "sm_90a"%string.
Proof.
  intros caps arch. unfold ptx_tma_reduce_cap_okb.
  rewrite Bool.andb_true_iff, String.eqb_eq, capability_selectedb_spec.
  split; intros H; destruct H as [Ha [Hc Hb]]; repeat split; congruence.
Qed.

Definition ptx_atom_inst_valid (arch : string) (inst : ptx_atom_inst) : Prop :=
  ptx_atom_arch_supportedb arch = true /\
  ptx_space_matches_domain (pai_space inst) (pai_domain inst) = true /\
  ptx_atom_scope_validb (pai_space inst) (pai_scope inst) = true /\
  0 <= pai_base inst /\ 0 <= pai_offset inst /\
  pai_offset inst + 4 <= pai_alloc_size inst /\
  (pai_base inst + pai_offset inst) mod 4 = 0 /\
  pai_offset inst mod 4 = 0.

Theorem ptx_atom_inst_validb_spec : forall arch inst,
  ptx_atom_inst_validb arch inst = true <-> ptx_atom_inst_valid arch inst.
Proof.
  intros arch inst. unfold ptx_atom_inst_validb, ptx_atom_inst_valid.
  assert (Hop : ptx_atom_op_supportedb (pai_space inst) (pai_op inst) = true).
  { destruct (pai_space inst), (pai_op inst); reflexivity. }
  rewrite Hop, Bool.andb_true_r.
  rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.eqb_eq.
  tauto.
Qed.

Lemma ptx_atom_targets_regionb_spec : forall inst r,
  ptx_atom_targets_regionb inst r = true <->
  word_in_region (pai_alloc inst) (pai_offset inst) r /\
  pai_op inst = rr_op r /\
  ptx_space_matches_domain (pai_space inst) (rr_scope r) = true.
Proof.
  intros inst r. unfold ptx_atom_targets_regionb.
  rewrite !Bool.andb_true_iff, word_in_regionb_spec, atomic_op_eqb_spec.
  tauto.
Qed.

(** ** 2. PTX [atom.global] / [atom.shared] conformance bridges and satisfiability *)

Lemma atomic_updates_at_map_perm : forall a o s1 s2,
  Permutation s1 s2 ->
  Permutation (atomic_updates_at a o (map ptx_atom_to_event s1))
              (atomic_updates_at a o (map ptx_atom_to_event s2)).
Proof.
  intros a o s1 s2 Hperm.
  induction Hperm; cbn.
  - constructor.
  - destruct (Nat.eqb (pai_alloc (pas_inst x)) a && Z.eqb (pai_offset (pas_inst x)) o);
      [constructor |]; exact IHHperm.
  - destruct (Nat.eqb (pai_alloc (pas_inst x)) a && Z.eqb (pai_offset (pas_inst x)) o);
      destruct (Nat.eqb (pai_alloc (pas_inst y)) a && Z.eqb (pai_offset (pas_inst y)) o);
      try constructor; try apply Permutation_refl.
  - eapply perm_trans; eassumption.
Qed.

Lemma regular_writes_at_map_atomics : forall a o subs,
  regular_writes_at a o (map ptx_atom_to_event subs) = [].
Proof.
  intros a o subs. induction subs as [|s rest IH]; cbn; [reflexivity | exact IH].
Qed.

Lemma active_trace_wf_from_ptx_subs : forall arch active subs,
  Forall (fun s =>
    ptx_atom_inst_validb arch (pas_inst s) = true /\
    exists r, In r active /\
      ptx_atom_targets_regionb (pas_inst s) r = true /\
      domain_visible (pas_ctx s) (rr_scope r) /\
      atomic_op_is_int_commutative (rr_op r) = true) subs ->
  active_trace_wf active (map ptx_atom_to_event subs).
Proof.
  intros arch active subs H.
  unfold active_trace_wf.
  induction subs as [|s rest IH]; cbn; constructor.
  - inversion H as [|? ? [_ [r [Hin [Htgt [Hvis Hcomm]]]]] _]; subst.
    apply ptx_atom_targets_regionb_spec in Htgt as [Hword [Hop _]].
    exists r. split; [exact Hin | split; [exact Hword | split; [exact Hvis | split; [symmetry; exact Hop | rewrite Hop; exact Hcomm]]]].
  - inversion H as [|? ? _ Hrest]; subst. apply IH. exact Hrest.
Qed.

(** Conformance bridge theorem for PTX [atom.global] emissions:
    Any compliant device executing valid [atom.global] submissions targeting
    active integer reduction regions produces the exact deterministic
    [AtomicReduction] epoch final state, independent of CTA/warp arrival order. *)
Theorem ptx_atom_global_conforms :
  forall device arch m0 active subs final,
    ptx_atom_device_conformance arch PtxGlobal device ->
    (forall a o, 0 <= m0 a o < u32_modulus) ->
    regions_pairwise_disjoint active ->
    Forall (fun r => rr_scope r = GlobalDomain /\
                     atomic_op_is_int_commutative (rr_op r) = true) active ->
    Forall (fun s =>
      pai_space (pas_inst s) = PtxGlobal /\
      ptx_atom_inst_validb arch (pas_inst s) = true /\
      exists r, In r active /\ ptx_atom_targets_regionb (pas_inst s) r = true) subs ->
    device m0 active subs final ->
    let st0 := {| res_mem := m0; res_active := active; res_closed := false |} in
    let canonical := run_epoch_events (map ptx_atom_to_event subs ++ [EvFenceRelease]) st0 in
    res_closed canonical = true /\
    res_active canonical = [] /\
    (forall a o, final a o = res_mem canonical a o) /\
    (forall r a o,
      In r active -> word_in_region a o r ->
      final a o = fold_atomic_int (rr_op r) (m0 a o)
                    (atomic_updates_at a o (map ptx_atom_to_event subs))).
Proof.
  intros device arch m0 active subs final Hconf Hm0 Hpw Hact Hsubs Hrun st0 canonical.
  assert (Hsubs_conf : Forall (fun s =>
    pai_space (pas_inst s) = PtxGlobal /\
    ptx_atom_inst_validb arch (pas_inst s) = true /\
    exists r, In r active /\
      ptx_atom_targets_regionb (pas_inst s) r = true /\
      domain_visible (pas_ctx s) (rr_scope r)) subs).
  { rewrite Forall_forall in Hsubs, Hact |- *.
    intros s Hin.
    destruct (Hsubs s Hin) as [Hsp [Hv [r [Hrin Htgt]]]].
    destruct (Hact r Hrin) as [Hglob _].
    split; [exact Hsp | split; [exact Hv |]].
    exists r. split; [exact Hrin | split; [exact Htgt | rewrite Hglob; exact I]]. }
  destruct (Hconf m0 active subs final Hsubs_conf Hrun) as [perm_subs [Hperm Hfin]].
  assert (Hcomm : Forall (fun r => atomic_op_is_int_commutative (rr_op r) = true) active).
  { rewrite Forall_forall in Hact |- *. intros r Hin. exact (proj2 (Hact r Hin)). }
  assert (Hsubs_ext : Forall (fun s =>
    ptx_atom_inst_validb arch (pas_inst s) = true /\
    exists r, In r active /\
      ptx_atom_targets_regionb (pas_inst s) r = true /\
      domain_visible (pas_ctx s) (rr_scope r) /\
      atomic_op_is_int_commutative (rr_op r) = true) subs).
  { rewrite Forall_forall in Hsubs_conf, Hcomm |- *.
    intros s Hin. destruct (Hsubs_conf s Hin) as [_ [Hv [r [Hrin [Htgt Hvis]]]]].
    split; [exact Hv|]. exists r. repeat split; [exact Hrin | exact Htgt | exact Hvis | apply Hcomm; exact Hrin]. }
  assert (Hwf1 : active_trace_wf active (map ptx_atom_to_event perm_subs)).
  { apply (active_trace_wf_from_ptx_subs arch active perm_subs).
    eapply Permutation_Forall; eassumption. }
  assert (Hwf2 : active_trace_wf active (map ptx_atom_to_event subs)).
  { apply (active_trace_wf_from_ptx_subs arch active subs). exact Hsubs_ext. }
  pose proof (phase_separated_reduction_deterministic m0 active
                (map ptx_atom_to_event perm_subs)
                (map ptx_atom_to_event subs)
                Hm0 Hpw Hcomm Hwf1 Hwf2) as Hdet.
  destruct Hdet as [_ [Hcl2 [_ [Hact2 Hmem]]]].
  - intros a o. rewrite !regular_writes_at_map_atomics. reflexivity.
  - intros a o. apply atomic_updates_at_map_perm. apply Permutation_sym. exact Hperm.
  - repeat split; try assumption.
    + intros a o. rewrite Hfin. apply Hmem.
    + intros r a o Hrin Hword.
      rewrite Hfin, Hmem.
      unfold canonical.
      assert (Happ : forall evs ev s,
        run_epoch_events (evs ++ [ev]) s = step_epoch_event ev (run_epoch_events evs s)).
      { induction evs as [|e rest IH]; intros ev s; cbn; [reflexivity | apply IH]. }
      rewrite Happ. cbn [step_epoch_event res_mem].
      erewrite (run_epoch_in_reduction_region active (map ptx_atom_to_event subs) _ r a o
                  Hpw Hwf2 Hrin Hword).
      cbn [res_mem]. unfold fold_atomic_int. rewrite wrap_u32_small by (apply Hm0). reflexivity.
Qed.

(** Conformance bridge theorem for PTX [atom.shared] emissions within a CTA
    ([WorkgroupDomain blk]) followed by [bar.sync]. *)
Theorem ptx_atom_shared_conforms :
  forall device arch blk m0 active subs final,
    ptx_atom_device_conformance arch PtxShared device ->
    (forall a o, 0 <= m0 a o < u32_modulus) ->
    regions_pairwise_disjoint active ->
    Forall (fun r => rr_scope r = WorkgroupDomain blk /\
                     atomic_op_is_int_commutative (rr_op r) = true) active ->
    Forall (fun s =>
      pai_space (pas_inst s) = PtxShared /\
      context_block (pas_ctx s) = blk /\
      ptx_atom_inst_validb arch (pas_inst s) = true /\
      exists r, In r active /\ ptx_atom_targets_regionb (pas_inst s) r = true) subs ->
    device m0 active subs final ->
    let st0 := {| res_mem := m0; res_active := active; res_closed := false |} in
    let canonical := run_epoch_events (map ptx_atom_to_event subs ++ [EvFenceRelease]) st0 in
    forall a o, final a o = res_mem canonical a o.
Proof.
  intros device arch blk m0 active subs final Hconf Hm0 Hpw Hact Hsubs Hrun st0 canonical.
  assert (Hsubs_conf : Forall (fun s =>
    pai_space (pas_inst s) = PtxShared /\
    ptx_atom_inst_validb arch (pas_inst s) = true /\
    exists r, In r active /\
      ptx_atom_targets_regionb (pas_inst s) r = true /\
      domain_visible (pas_ctx s) (rr_scope r)) subs).
  { rewrite Forall_forall in Hsubs, Hact |- *.
    intros s Hin.
    destruct (Hsubs s Hin) as [Hsp [Hblk [Hv [r [Hrin Htgt]]]]].
    destruct (Hact r Hrin) as [Hwg _].
    split; [exact Hsp | split; [exact Hv |]].
    exists r. split; [exact Hrin | split; [exact Htgt | rewrite Hwg; cbn; symmetry; exact Hblk]]. }
  destruct (Hconf m0 active subs final Hsubs_conf Hrun) as [perm_subs [Hperm Hfin]].
  assert (Hcomm : Forall (fun r => atomic_op_is_int_commutative (rr_op r) = true) active).
  { rewrite Forall_forall in Hact |- *. intros r Hin. exact (proj2 (Hact r Hin)). }
  assert (Hsubs_ext : Forall (fun s =>
    ptx_atom_inst_validb arch (pas_inst s) = true /\
    exists r, In r active /\
      ptx_atom_targets_regionb (pas_inst s) r = true /\
      domain_visible (pas_ctx s) (rr_scope r) /\
      atomic_op_is_int_commutative (rr_op r) = true) subs).
  { rewrite Forall_forall in Hsubs_conf, Hcomm |- *.
    intros s Hin. destruct (Hsubs_conf s Hin) as [_ [Hv [r [Hrin [Htgt Hvis]]]]].
    split; [exact Hv|]. exists r. repeat split; [exact Hrin | exact Htgt | exact Hvis | apply Hcomm; exact Hrin]. }
  assert (Hwf1 : active_trace_wf active (map ptx_atom_to_event perm_subs)).
  { apply (active_trace_wf_from_ptx_subs arch active perm_subs).
    eapply Permutation_Forall; eassumption. }
  assert (Hwf2 : active_trace_wf active (map ptx_atom_to_event subs)).
  { apply (active_trace_wf_from_ptx_subs arch active subs). exact Hsubs_ext. }
  pose proof (phase_separated_reduction_deterministic m0 active
                (map ptx_atom_to_event perm_subs)
                (map ptx_atom_to_event subs)
                Hm0 Hpw Hcomm Hwf1 Hwf2) as Hdet.
  destruct Hdet as [_ [_ [_ [_ Hmem]]]].
  - intros a o. rewrite !regular_writes_at_map_atomics. reflexivity.
  - intros a o. apply atomic_updates_at_map_perm. apply Permutation_sym. exact Hperm.
  - intros a o. rewrite Hfin. apply Hmem.
Qed.

(** Non-vacuity witness: [ptx_atom_device_conformance] and the preconditions of
    [ptx_atom_global_conforms] are jointly satisfiable by a concrete device model. *)
Theorem ptx_atom_global_conformance_satisfiable :
  exists device m0 active subs final,
    ptx_atom_device_conformance "sm_80"%string PtxGlobal device /\
    (forall a o, 0 <= m0 a o < u32_modulus) /\
    regions_pairwise_disjoint active /\
    Forall (fun r => rr_scope r = GlobalDomain /\
                     atomic_op_is_int_commutative (rr_op r) = true) active /\
    Forall (fun s =>
      pai_space (pas_inst s) = PtxGlobal /\
      ptx_atom_inst_validb "sm_80"%string (pas_inst s) = true /\
      exists r, In r active /\ ptx_atom_targets_regionb (pas_inst s) r = true) subs /\
    device m0 active subs final.
Proof.
  set (ref_dev := fun (m0 : word_memory) (active : list reduction_region)
                      (subs : list ptx_atom_submission) (final : word_memory) =>
    let st0 := {| res_mem := m0; res_active := active; res_closed := false |} in
    let ref := run_epoch_events (map ptx_atom_to_event subs ++ [EvFenceRelease]) st0 in
    forall a o, final a o = res_mem ref a o).
  set (m0 := fun (_ : nat) (_ : Z) => 0).
  set (r0 := {| rr_alloc := 0%nat; rr_offset := 0; rr_length := 64;
                rr_op := AtomAddI32; rr_scope := GlobalDomain |}).
  set (inst0 := {| pai_space := PtxGlobal; pai_scope := ScopeGpu; pai_sem := SemRelaxed;
                   pai_op := AtomAddI32; pai_alloc := 0%nat; pai_base := 0;
                   pai_offset := 0; pai_alloc_size := 64; pai_domain := GlobalDomain |}).
  set (sub0 := {| pas_ctx := {| context_block := 0%N; context_thread := 0%N |};
                  pas_inst := inst0; pas_val := 7 |}).
  set (st0 := {| res_mem := m0; res_active := [r0]; res_closed := false |}).
  set (fin := res_mem (run_epoch_events (map ptx_atom_to_event [sub0] ++ [EvFenceRelease]) st0)).
  exists ref_dev, m0, [r0], [sub0], fin.
  split; [| split; [| split; [| split; [| split]]]].
  - intros m active subs final _ Hrun.
    exists subs. split; [apply Permutation_refl | exact Hrun].
  - intros al of_. unfold m0, u32_modulus. lia.
  - intros r1 r2 al of_ H1 H2 _ _.
    destruct H1 as [-> | []]; destruct H2 as [-> | []]; reflexivity.
  - constructor; [split; reflexivity | constructor].
  - constructor; [| constructor].
    repeat split; try reflexivity.
    exists r0. split; [left; reflexivity | reflexivity].
  - intros al of_. reflexivity.
Qed.

(** ** 3. Hopper TMA Reduce contract properties, rejections, and conformance bridge *)

Lemma tma_box_dim_validb_spec : forall d,
  tma_box_dim_validb d = true <-> (1 <= d <= 256)%nat.
Proof.
  intro d. unfold tma_box_dim_validb.
  rewrite Bool.andb_true_iff, !Nat.leb_le. tauto.
Qed.

Theorem ptx_tma_reduce_inst_validb_requires_sm90a : forall caps arch inst,
  ptx_tma_reduce_inst_validb caps arch inst = true ->
  arch = "sm_90a"%string /\
  capability_tma_bulk_tensor caps = true /\
  tri_completion inst = TmaBulkGroup /\
  tri_global_base inst mod 16 = 0 /\
  tri_smem_addr inst mod 16 = 0 /\
  (4 <= bb_d0 (tri_box inst) <= 256)%nat /\
  (1 <= bb_d1 (tri_box inst) <= 256)%nat /\
  (1 <= bb_d2 (tri_box inst) <= 256)%nat /\
  tri_proxy_fenced inst = true /\
  tri_drained inst = true.
Proof.
  intros caps arch inst H.
  unfold ptx_tma_reduce_inst_validb in H.
  rewrite !Bool.andb_true_iff, ptx_tma_reduce_cap_okb_spec,
          !tma_box_dim_validb_spec, !Z.eqb_eq in H.
  destruct H as [[[[[[[[[[[[[[[Ha [Hcap _]] _] Hcomp] _] Hgb] _] _] _] Hsm] Hd0] Hd1] Hd2] Hmod] Hpf] Hdr].
  assert (Hc_eq : tri_completion inst = TmaBulkGroup).
  { destruct (tri_completion inst); [reflexivity | discriminate]. }
  assert (Hd0_ge4 : (4 <= bb_d0 (tri_box inst) <= 256)%nat).
  { pose proof (Z.div_mod (Z.of_nat (bb_d0 (tri_box inst)) * 4) 16 ltac:(lia)) as Hdm.
    lia. }
  repeat split; try assumption; lia.
Qed.

Theorem ptx_tma_reduce_rejects_sm80 : forall caps inst,
  ptx_tma_reduce_inst_validb caps "sm_80"%string inst = false.
Proof.
  intros caps inst. reflexivity.
Qed.

Theorem ptx_tma_reduce_rejects_cas : forall caps arch inst,
  tri_op inst = AtomCasI32 ->
  ptx_tma_reduce_inst_validb caps arch inst = false.
Proof.
  intros caps arch inst Hcas.
  unfold ptx_tma_reduce_inst_validb. rewrite Hcas. cbn.
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem ptx_tma_reduce_rejects_mbarrier : forall caps arch inst,
  tri_completion inst = TmaMbarrierTxComplete ->
  ptx_tma_reduce_inst_validb caps arch inst = false.
Proof.
  intros caps arch inst Hmb.
  unfold ptx_tma_reduce_inst_validb. rewrite Hmb. cbn.
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem ptx_tma_reduce_rejects_zero_box : forall caps arch inst,
  (bb_d0 (tri_box inst) = 0%nat \/ bb_d1 (tri_box inst) = 0%nat \/ bb_d2 (tri_box inst) = 0%nat) ->
  ptx_tma_reduce_inst_validb caps arch inst = false.
Proof.
  intros caps arch inst [H0 | [H1 | H2]];
    destruct (ptx_tma_reduce_inst_validb caps arch inst) eqn:E; try reflexivity;
    apply ptx_tma_reduce_inst_validb_requires_sm90a in E; lia.
Qed.

Theorem ptx_tma_reduce_rejects_oversized_box : forall caps arch inst,
  (256 < bb_d0 (tri_box inst) \/ 256 < bb_d1 (tri_box inst) \/ 256 < bb_d2 (tri_box inst))%nat ->
  ptx_tma_reduce_inst_validb caps arch inst = false.
Proof.
  intros caps arch inst [H0 | [H1 | H2]];
    destruct (ptx_tma_reduce_inst_validb caps arch inst) eqn:E; try reflexivity;
    apply ptx_tma_reduce_inst_validb_requires_sm90a in E; lia.
Qed.

Lemma tma_reduce_updates_at_perm : forall gw p1 p2,
  Permutation p1 p2 ->
  Permutation (tma_reduce_updates_at gw p1) (tma_reduce_updates_at gw p2).
Proof.
  intros gw p1 p2 Hperm.
  induction Hperm; cbn.
  - constructor.
  - destruct (tma_reduce_epoch_value x gw); [constructor |]; exact IHHperm.
  - destruct (tma_reduce_epoch_value x gw), (tma_reduce_epoch_value y gw);
      try constructor; apply Permutation_refl.
  - eapply perm_trans; eassumption.
Qed.

(** Conformance bridge theorem for Hopper TMA Reduce ([sm_90a]):
    If every tile submission passes [ptx_tma_reduce_inst_validb] with a single
    commutative integer reduction operator [op] on [sm_90a], and the device
    satisfies [ptx_tma_reduce_device_conformance caps arch], then:
    1. Every global tensor element [gw] with one or more tile reductions equals
       the exact permutation-invariant [AtomicReduction.fold_atomic_int] result
       [fold_atomic_int op (init gw) (tma_reduce_updates_at gw prog)].
    2. Every clipped / untouched element satisfies [final gw = init gw].
    3. For [AtomAddI32] under the signed no-overflow bound
       [|init gw| + sum_abs_Z (updates) <= 2^31 - 1], [to_s32 (final gw)] equals
       the exact mathematical signed sum [init gw + sum_Z (updates)]. *)
Theorem ptx_tma_reduce_conforms :
  forall device caps arch op prog init final,
    ptx_tma_reduce_device_conformance caps arch device ->
    atomic_op_is_int_commutative op = true ->
    Forall (fun ep =>
      ptx_tma_reduce_inst_validb caps arch (tre_inst ep) = true /\
      tri_op (tre_inst ep) = op) prog ->
    device op prog init final ->
    (forall gw,
      tma_reduce_updates_at gw prog = [] -> final gw = init gw) /\
    (forall gw,
      tma_reduce_updates_at gw prog <> [] ->
      final gw = fold_atomic_int op (init gw) (tma_reduce_updates_at gw prog)) /\
    (op = AtomAddI32 ->
      forall gw,
        tma_reduce_updates_at gw prog <> [] ->
        Z.abs (init gw) + sum_abs_Z (tma_reduce_updates_at gw prog) <= i32_max ->
        to_s32 (final gw) = init gw + sum_Z (tma_reduce_updates_at gw prog)).
Proof.
  intros device caps arch op prog init final Hconf Hcomm Hvalid Hrun.
  destruct (Hconf op prog init final Hvalid Hrun) as [Hclip Hland].
  repeat split.
  - exact Hclip.
  - intros gw Hne.
    destruct (Hland gw Hne) as [perm_prog [Hperm Hfin]].
    rewrite Hfin.
    apply atomic_int_reduction_perm_invariant; [exact Hcomm|].
    apply tma_reduce_updates_at_perm. apply Permutation_sym. exact Hperm.
  - intros -> gw Hne Hbound.
    destruct (Hland gw Hne) as [perm_prog [Hperm Hfin]].
    rewrite Hfin.
    eapply atomic_add_s32_exact_no_overflow.
    + apply tma_reduce_updates_at_perm. exact Hperm.
    + exact Hbound.
Qed.

(** Non-vacuity witness: [ptx_tma_reduce_device_conformance] and the preconditions
    of [ptx_tma_reduce_conforms] are jointly satisfiable on [sm_90a]. *)
Theorem ptx_tma_reduce_conformance_satisfiable :
  exists device caps prog init final,
    ptx_tma_reduce_device_conformance caps "sm_90a"%string device /\
    atomic_op_is_int_commutative AtomAddI32 = true /\
    Forall (fun ep =>
      ptx_tma_reduce_inst_validb caps "sm_90a"%string (tre_inst ep) = true /\
      tri_op (tre_inst ep) = AtomAddI32) prog /\
    device AtomAddI32 prog init final.
Proof.
  set (caps90 := {| capability_architecture := "sm_90a"%string;
                    capability_dp4a := true;
                    capability_readonly_cache := true;
                    capability_ordered_shared_tree := true;
                    capability_tf32_mma_m16n8k8 := true;
                    capability_f16_mma_m16n8k16 := true;
                    capability_bf16_mma_m16n8k16 := true;
                    capability_bf16_wgmma := true;
                    capability_fp8_wgmma := true;
                    capability_mma_policy_profiles := [];
                    capability_wgmma := true;
                    capability_tma_bulk_tensor := true;
                    capability_mbarrier := true;
                    capability_clusters := true;
                    capability_stmatrix := true;
                    capability_redux_sync := true;
                    capability_fp16_wgmma := true;
                    capability_native_optin_workgroup_bytes := 232448 |}).
  set (ref_dev := fun (op : atomic_op) (prog : list ptx_tma_reduce_epoch)
                      (init final : nat -> Z) =>
    forall gw,
      match tma_reduce_updates_at gw prog with
      | [] => final gw = init gw
      | us => final gw = fold_atomic_int op (init gw) us
      end).
  set (box0 := {| bb_o0 := 0%nat; bb_o1 := 0%nat; bb_o2 := 0%nat;
                  bb_d0 := 16%nat; bb_d1 := 16%nat; bb_d2 := 1%nat;
                  bb_n0 := 24%nat; bb_n1 := 24%nat; bb_n2 := 1%nat |}).
  set (inst0 := {| tri_op := AtomAddI32; tri_alloc := 0%nat;
                   tri_global_base := 0; tri_global_stride := 96;
                   tri_smem_addr := 0; tri_box := box0;
                   tri_proxy_fenced := true; tri_completion := TmaBulkGroup;
                   tri_drained := true |}).
  set (ep0 := {| tre_inst := inst0; tre_buffer := fun _ => 1 |}).
  set (init0 := fun (_ : nat) => 0).
  set (fin0 := fun gw =>
    match tma_reduce_updates_at gw [ep0] with
    | [] => init0 gw
    | us => fold_atomic_int AtomAddI32 (init0 gw) us
    end).
  exists ref_dev, caps90, [ep0], init0, fin0.
  split; [| split; [| split]].
  - intros op prog init final _ Hrun. split.
    + intros gw Hemp. specialize (Hrun gw). rewrite Hemp in Hrun. exact Hrun.
    + intros gw Hne. exists prog. split; [apply Permutation_refl|].
      specialize (Hrun gw). destruct (tma_reduce_updates_at gw prog); [contradiction | exact Hrun].
  - reflexivity.
  - constructor; [split; reflexivity | constructor].
  - intro gw. unfold ref_dev, fin0. destruct (tma_reduce_updates_at gw [ep0]); reflexivity.
Qed.

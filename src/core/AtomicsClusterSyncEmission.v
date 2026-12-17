(** * Proved Atomics / TMA-Reduce, 2..16-CTA Cluster DSMEM & DRF-RA Scoped Sync Emission Certificates

    Certifies [Kcert.Emit.AtomicsClusterSyncPrinter] against:
    1. [AtomicReduceProtocol.atomic_reduce_protocol_sound]: phase-separated
       global atomics ([atom.global.{add,min,max}]) and Hopper TMA Reduce
       ([cp.reduce.async.bulk.tensor...reduce.add], refused on [a100@v0]);
    2. [ClusterDsmemProtocol.cluster_dsmem_protocol_sound],
       [cluster_ring_exchange_sound], [cluster_reduction_sound]: 2..16-CTA
       Hopper cluster DSMEM ring exchange & tree reduction with [CLUSTER_EXIT]
       barrier bracketing (refused on [a100@v0]);
    3. [PtxScopedSyncTheory.ptx_scoped_mp_conforms],
       [ptx_scoped_fence_mp_conforms], [a100_rejects_cluster_scope], and
       [Fp64AndAtsTheory.gh200_cpu_gpu_ats_mp_sound]: DRF-RA scoped sync
       refusing [.cluster] scope on [a100@v0].

    Zero custom axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AtomicReduction ReadFrom ScopedAcquireRelease.
From Kcert.Spec.target Require Import Baseline Capabilities PtxAtomics PtxClusterDsmem PtxScopedSync MmaFp64AndAts.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities.
From Kcert.Analyses.staged Require Import AtomicReduceProtocol ClusterDsmemProtocol
  ScopedAcquireReleaseTheory PtxScopedSyncTheory Fp64AndAtsTheory.
From Kcert.Emit Require Import NormalizedPrinter AtomicsClusterSyncPrinter.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Phase-separated global atomics & Hopper TMA Reduce certificates *)

Definition atomic_reduce_emit (target : baseline_target) (entry : string)
    (op : atomic_op) (n_elems out_len block : nat) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_atomic_reduce_kernel arch entry op n_elems out_len block.

Definition tma_reduce_emit (target : baseline_target) (entry : string)
    (op : atomic_op) (box_d0 : nat) : option string :=
  let caps := baseline_capabilities (selected_contract target) in
  let arch := capability_architecture caps in
  print_tma_reduce_kernel caps arch entry op box_d0.

Definition atomic_reduce_protocol_stmt (op : atomic_op) (out_len : nat)
    : staged_reduce_stmt :=
  let reg := {|
    rr_alloc := 0%nat; rr_offset := 0; rr_length := Z.of_nat out_len * 4;
    rr_op := op; rr_scope := GlobalDomain
  |} in
  SrSeq (SrOpenReduction reg)
    (SrSeq (SrFor (SrAtomicUpdate PtxGlobal PtxAtomics.ScopeGpu 0%nat 0 0 (Z.of_nat out_len * 4) op))
           (SrFenceClose GlobalDomain)).

Lemma atomic_reduce_protocol_stmt_ok : forall arch caps op out_len,
  ptx_atom_arch_supportedb arch = true ->
  atomic_op_is_reduction op = true ->
  (0 < out_len)%nat ->
  atomic_reduce_protocol_ok arch caps (atomic_reduce_protocol_stmt op out_len) = true.
Proof.
  intros arch caps op out_len Harch Hop Hlen.
  unfold atomic_reduce_protocol_ok, atomic_reduce_protocol_stmt, check_reduce_stmt; cbn.
  assert (Hpos : (0 <? Z.of_nat out_len * 4) = true) by (apply Z.ltb_lt; lia).
  assert (Hmod : ((Z.of_nat out_len * 4) mod 4 =? 0) = true)
    by (apply Z.eqb_eq; apply Z.mod_mul; lia).
  assert (Hle4 : (4 <=? Z.of_nat out_len * 4) = true) by (apply Z.leb_le; lia).
  unfold reduction_region_validb, range_in_regionb, ptx_atom_inst_validb,
    ptx_atom_targets_regionb, word_in_regionb, atomic_op_eqb; cbn.
  rewrite Hpos, Hmod, Hop, Harch, !Hle4; cbn.
  rewrite !Hle4; cbn.
  destruct op; cbn in *; try discriminate;
    rewrite !Hle4; cbn;
    unfold protocol_state_eqb, region_list_eqb, reduction_region_eqb, atomic_op_eqb; cbn;
    try rewrite !Z.eqb_refl; reflexivity.
Qed.

Theorem atomic_reduce_emit_proved_sound :
  forall arch caps entry op n_elems out_len block text out,
    print_atomic_reduce_kernel arch entry op n_elems out_len block = Some text ->
    exec_stmt arch caps (atomic_reduce_protocol_stmt op out_len) protocol_state_init out ->
    exists st_end tr,
      out = ExecOk st_end tr /\
      ps_active st_end = [] /\
      ps_pending_tma_read st_end = 0%nat /\
      ps_pending_tma_global st_end = 0%nat /\
      Forall (trace_event_safe arch caps) tr.
Proof.
  intros arch caps entry op n_elems out_len block text out Hem Hexec.
  unfold print_atomic_reduce_kernel in Hem.
  destruct (atomic_reduce_params_okb arch entry op n_elems out_len block) eqn:Hok;
    [|discriminate].
  unfold atomic_reduce_params_okb in Hok.
  rewrite !Bool.andb_true_iff, !Nat.ltb_lt, Nat.leb_le in Hok.
  destruct Hok as [[[[[[Harch Hop] _] _] Hlen] _] _].
  eapply atomic_reduce_protocol_sound; [|exact Hexec].
  apply atomic_reduce_protocol_stmt_ok; assumption.
Qed.

Definition tma_reduce_protocol_stmt (op : atomic_op) (box_d0 : nat)
    : staged_reduce_stmt :=
  let bytes := Z.of_nat box_d0 * 4 in
  let reg := {|
    rr_alloc := 0%nat; rr_offset := 0; rr_length := bytes;
    rr_op := op; rr_scope := GlobalDomain
  |} in
  SrSeq (SrOpenReduction reg)
    (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 1%nat 0 bytes)
      (SrSeq SrFenceProxyAsync
        (SrSeq (SrTmaReduce 0%nat 0 16 0 0 bytes (Z.of_nat box_d0) op)
          (SrSeq SrBulkWaitGroup0
            (SrFenceClose GlobalDomain))))).

Lemma tma_reduce_protocol_stmt_ok : forall arch caps op box_d0,
  ptx_tma_reduce_cap_okb caps arch = true ->
  ptx_tma_reduce_op_supportedb op = true ->
  (4 <= box_d0 <= 256)%nat ->
  Nat.modulo (box_d0 * 4) 16 = 0%nat ->
  atomic_reduce_protocol_ok arch caps (tma_reduce_protocol_stmt op box_d0) = true.
Proof.
  intros arch caps op box_d0 Hcap Hop [Hlo Hhi] Hmod16.
  unfold atomic_reduce_protocol_ok, tma_reduce_protocol_stmt, check_reduce_stmt; cbn.
  assert (Hpos : (0 <? Z.of_nat box_d0 * 4) = true) by (apply Z.ltb_lt; lia).
  assert (Hmod4 : ((Z.of_nat box_d0 * 4) mod 4 =? 0) = true)
    by (apply Z.eqb_eq; apply Z.mod_mul; lia).
  assert (Hmod16z : ((Z.of_nat box_d0 * 4) mod 16 =? 0) = true).
  { apply Z.eqb_eq.
    replace (Z.of_nat box_d0 * 4) with (Z.of_nat (box_d0 * 4)) by lia.
    change 16 with (Z.of_nat 16).
    rewrite <- Nat2Z.inj_mod by lia. rewrite Hmod16. reflexivity. }
  assert (Hloz : (4 <=? Z.of_nat box_d0) = true) by (apply Z.leb_le; lia).
  assert (Hhiz : (Z.of_nat box_d0 <=? 256) = true) by (apply Z.leb_le; lia).
  assert (Hle : (Z.of_nat box_d0 * 4 <=? Z.of_nat box_d0 * 4) = true) by (apply Z.leb_le; lia).
  assert (Hred : atomic_op_is_reduction op = true) by (destruct op; cbn in *; congruence).
  unfold reduction_region_validb, range_in_regionb, ptx_tma_reduce_inst_validb,
    tma_box_dim_validb, atomic_op_eqb; cbn.
  assert (Hb1 : Nat.leb 1 (Z.to_nat (Z.of_nat box_d0)) = true) by (apply Nat.leb_le; lia).
  assert (Hb2 : Nat.leb (Z.to_nat (Z.of_nat box_d0)) 256 = true) by (apply Nat.leb_le; lia).
  destruct op; cbn in *; try discriminate;
    repeat (unfold range_in_regionb, memory_domain_eqb; cbn;
            rewrite ?Hpos, ?Hmod4, ?Hcap, ?Hloz, ?Hhiz, ?Hmod16z, ?Hle, ?Hb1, ?Hb2, ?Nat2Z.id; cbn);
    reflexivity.
Qed.

Theorem tma_reduce_emit_proved_sound :
  forall caps arch entry op box_d0 text out,
    print_tma_reduce_kernel caps arch entry op box_d0 = Some text ->
    exec_stmt arch caps (tma_reduce_protocol_stmt op box_d0) protocol_state_init out ->
    arch = "sm_90a"%string /\
    capability_tma_bulk_tensor caps = true /\
    exists st_end tr,
      out = ExecOk st_end tr /\
      ps_active st_end = [] /\
      ps_pending_tma_read st_end = 0%nat /\
      ps_pending_tma_global st_end = 0%nat /\
      Forall (trace_event_safe arch caps) tr.
Proof.
  intros caps arch entry op box_d0 text out Hem Hexec.
  unfold print_tma_reduce_kernel in Hem.
  destruct (tma_reduce_params_okb caps arch entry op box_d0) eqn:Hok; [|discriminate].
  unfold tma_reduce_params_okb in Hok.
  rewrite !Bool.andb_true_iff, !Nat.leb_le, Nat.eqb_eq in Hok.
  destruct Hok as [[[[[Hcap Hop] _] Hlo] Hhi] Hmod16].
  assert (Hcap_unfold : arch = "sm_90a"%string /\ capability_tma_bulk_tensor caps = true).
  { unfold ptx_tma_reduce_cap_okb, capability_selectedb in Hcap.
    rewrite !Bool.andb_true_iff, !String.eqb_eq in Hcap.
    destruct Hcap as [Ha [Htma _]]; split; assumption. }
  destruct Hcap_unfold as [Ha Htma].
  split; [exact Ha | split; [exact Htma|]].
  eapply atomic_reduce_protocol_sound; [|exact Hexec].
  apply tma_reduce_protocol_stmt_ok; [exact Hcap | exact Hop | lia | exact Hmod16].
Qed.

Theorem tma_reduce_emit_refused_on_a100 : forall arch entry op box_d0,
  print_tma_reduce_kernel a100_target_capabilities arch entry op box_d0 = None.
Proof.
  intros arch entry op box_d0.
  unfold print_tma_reduce_kernel, tma_reduce_params_okb, ptx_tma_reduce_cap_okb,
    capability_selectedb.
  cbn [capability_tma_bulk_tensor a100_target_capabilities].
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

(** ** 2. Hopper 2..16-CTA Cluster DSMEM certificates *)

Definition cluster_dsmem_emit (target : baseline_target) (entry : string)
    (mode : cluster_dsmem_mode) (n_ctas : nat) : option string :=
  let caps := baseline_capabilities (selected_contract target) in
  let arch := capability_architecture caps in
  print_cluster_dsmem_kernel caps arch entry mode n_ctas.

Lemma cluster_size_pow2_ge2b_valid_N : forall n,
  cluster_size_pow2_ge2b n = true -> valid_protocol_N n.
Proof.
  intros n H. unfold cluster_size_pow2_ge2b, valid_protocol_N in *.
  rewrite !Bool.orb_true_iff, !Nat.eqb_eq in H. tauto.
Qed.

Lemma cluster_size_pow2_ge2b_log2 : forall n,
  cluster_size_pow2_ge2b n = true ->
  (1 <= cluster_log2_nat n <= 4)%nat /\ Nat.pow 2 (cluster_log2_nat n) = n.
Proof.
  intros n H. unfold cluster_size_pow2_ge2b in H.
  rewrite !Bool.orb_true_iff, !Nat.eqb_eq in H.
  destruct H as [[[->| ->]| ->]| ->]; unfold cluster_log2_nat; cbn; lia.
Qed.

Theorem cluster_dsmem_ring_emit_proved_sound :
  forall caps arch entry n_ctas text payload m0 tr st rem,
    print_cluster_dsmem_kernel caps arch entry ClusterModeRing n_ctas = Some text ->
    prog_steps (cp_N (ring_exchange_protocol n_ctas payload))
               (cp_smem_bytes (ring_exchange_protocol n_ctas payload))
               (dsmem_init_state m0, rem_init (ring_exchange_protocol n_ctas payload))
               tr (st, rem) ->
    arch = "sm_90a"%string /\
    capability_clusters caps = true /\
    cluster_dsmem_protocol_ok (ring_exchange_protocol n_ctas payload) = true /\
    (protocol_done n_ctas rem \/
     exists ev st' rem', prog_step n_ctas 1 (st, rem) ev (st', rem')) /\
    trace_race_free 1 tr.
Proof.
  intros caps arch entry n_ctas text payload m0 tr st rem Hem Hsteps.
  unfold print_cluster_dsmem_kernel in Hem.
  destruct (cluster_dsmem_params_okb caps arch entry n_ctas) eqn:Hok; [|discriminate].
  unfold cluster_dsmem_params_okb, capability_selectedb in Hok.
  rewrite !Bool.andb_true_iff, !String.eqb_eq in Hok.
  destruct Hok as [[[Ha [Hcl _]] _] Hpow].
  pose proof (cluster_size_pow2_ge2b_valid_N n_ctas Hpow) as Hvn.
  pose proof (cluster_ring_exchange_sound n_ctas payload m0 tr st rem Hvn Hsteps)
    as (Hpok & _ & Hprog & Hrf & _).
  repeat split; assumption.
Qed.

Theorem cluster_dsmem_tree_emit_proved_sound :
  forall caps arch entry n_ctas text partial_val m0 tr st rem,
    print_cluster_dsmem_kernel caps arch entry ClusterModeTreeReduce n_ctas = Some text ->
    let k := cluster_log2_nat n_ctas in
    prog_steps (cp_N (cluster_reduction_protocol k partial_val))
               (cp_smem_bytes (cluster_reduction_protocol k partial_val))
               (dsmem_init_state m0, rem_init (cluster_reduction_protocol k partial_val))
               tr (st, rem) ->
    arch = "sm_90a"%string /\
    capability_clusters caps = true /\
    Nat.pow 2 k = n_ctas /\
    cluster_dsmem_protocol_ok (cluster_reduction_protocol k partial_val) = true /\
    (protocol_done (Nat.pow 2 k) rem \/
     exists ev st' rem', prog_step (Nat.pow 2 k) (S k) (st, rem) ev (st', rem')) /\
    trace_race_free (S k) tr.
Proof.
  intros caps arch entry n_ctas text partial_val m0 tr st rem Hem k Hsteps.
  unfold print_cluster_dsmem_kernel in Hem.
  destruct (cluster_dsmem_params_okb caps arch entry n_ctas) eqn:Hok; [|discriminate].
  unfold cluster_dsmem_params_okb, capability_selectedb in Hok.
  rewrite !Bool.andb_true_iff, !String.eqb_eq in Hok.
  destruct Hok as [[[Ha [Hcl _]] _] Hpow].
  destruct (cluster_size_pow2_ge2b_log2 n_ctas Hpow) as [Hk Hpoweq].
  pose proof (cluster_reduction_sound k partial_val m0 tr st rem Hk Hsteps)
    as (Hpok & Hprog & Hrf & _).
  repeat split; assumption.
Qed.

Theorem cluster_dsmem_emit_refused_on_a100 : forall arch entry mode n_ctas,
  print_cluster_dsmem_kernel a100_target_capabilities arch entry mode n_ctas = None.
Proof.
  intros arch entry mode n_ctas.
  unfold print_cluster_dsmem_kernel, cluster_dsmem_params_okb, capability_selectedb.
  cbn [capability_clusters a100_target_capabilities].
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

(** ** 3. DRF-RA Scoped Sync certificates (refusing [.cluster] on [a100@v0]) *)

Definition scoped_sync_emit (target : baseline_target) (entry : string)
    (sc : sync_scope) (style : scoped_sync_style) (n_words : nat) : option string :=
  let caps := baseline_capabilities (selected_contract target) in
  let arch := capability_architecture caps in
  print_scoped_sync_kernel caps arch entry sc style n_words.

Definition scoped_sync_style_protocol_sound
    (sc : sync_scope) (style : scoped_sync_style)
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  match style with
  | SyncDirectRelAcq =>
      forall initial trace rf flag_addr prod cons i_pw i_rel i_acq i_pr ew erel eacq er,
        device initial trace rf ->
        drf_ra_race_free trace rf ->
        ptx_flag_aligned SyncW32 flag_addr ->
        nth_error trace i_pw = Some ew ->
        nth_error trace i_rel = Some erel ->
        nth_error trace i_acq = Some eacq ->
        nth_error trace i_pr = Some er ->
        event_implements_ptx_instr (PtxStRelease sc SyncW32 flag_addr) erel ->
        event_implements_ptx_instr (PtxLdAcquire sc SyncW32 flag_addr) eacq ->
        se_thread ew = prod ->
        se_thread erel = prod ->
        se_op ew = OpPlainStore ->
        (i_pw < i_rel)%nat ->
        se_thread eacq = cons ->
        se_thread er = cons ->
        se_op er = OpPlainLoad ->
        (i_acq < i_pr)%nat ->
        rf_observes trace rf i_rel i_acq ->
        threads_in_scope sc prod cons ->
        scoped_same_location ew er ->
        List.length (se_bytes ew) = storage_bytes (se_width ew) ->
        List.length (se_bytes er) = storage_bytes (se_width er) ->
        no_intervening_payload_write trace i_pw i_pr er ->
        scoped_hb trace rf i_pw i_pr /\
        ~ data_race trace rf i_pw i_pr /\
        ~ data_race trace rf i_pr i_pw /\
        se_bytes er = se_bytes ew
  | SyncFenceAcqRel =>
      forall initial trace rf flag_addr prod cons
             i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er,
        device initial trace rf ->
        drf_ra_race_free trace rf ->
        ptx_flag_aligned SyncW32 flag_addr ->
        nth_error trace i_pw = Some ew ->
        nth_error trace i_fr = Some efr ->
        nth_error trace i_fw = Some efw ->
        nth_error trace i_fl = Some efl ->
        nth_error trace i_fa = Some efa ->
        nth_error trace i_pr = Some er ->
        event_implements_ptx_instr (PtxFenceAcqRel sc) efr ->
        event_implements_ptx_instr (PtxStRelaxed sc SyncW32 flag_addr) efw ->
        event_implements_ptx_instr (PtxLdRelaxed sc SyncW32 flag_addr) efl ->
        event_implements_ptx_instr (PtxFenceAcqRel sc) efa ->
        se_thread ew = prod ->
        se_thread efr = prod ->
        se_thread efw = prod ->
        se_op ew = OpPlainStore ->
        (i_pw < i_fr)%nat ->
        (i_fr < i_fw)%nat ->
        se_thread efl = cons ->
        se_thread efa = cons ->
        se_thread er = cons ->
        se_op er = OpPlainLoad ->
        (i_fl < i_fa)%nat ->
        (i_fa < i_pr)%nat ->
        rf_observes trace rf i_fw i_fl ->
        threads_in_scope sc prod cons ->
        scoped_same_location ew er ->
        List.length (se_bytes ew) = storage_bytes (se_width ew) ->
        List.length (se_bytes er) = storage_bytes (se_width er) ->
        no_intervening_payload_write trace i_pw i_pr er ->
        scoped_hb trace rf i_pw i_pr /\
        ~ data_race trace rf i_pw i_pr /\
        ~ data_race trace rf i_pr i_pw /\
        se_bytes er = se_bytes ew
  end.

Theorem scoped_sync_emit_proved_sound :
  forall caps arch entry sc style n_words text device,
    print_scoped_sync_kernel caps arch entry sc style n_words = Some text ->
    ptx_scoped_sync_conformance caps arch device ->
    ptx_scope_supported caps arch sc /\
    normalized_symbol entry = true /\
    (0 < n_words <= 256)%nat /\
    (sc = ScopedAcquireRelease.ScopeCluster -> arch = "sm_90a"%string /\ capability_clusters caps = true) /\
    scoped_sync_style_protocol_sound sc style device.
Proof.
  intros caps arch entry sc style n_words text device Hem Hconf.
  unfold print_scoped_sync_kernel in Hem.
  destruct (scoped_sync_params_okb caps arch entry sc n_words) eqn:Hok; [|discriminate].
  unfold scoped_sync_params_okb in Hok.
  rewrite !Bool.andb_true_iff, Nat.ltb_lt, Nat.leb_le in Hok.
  destruct Hok as [[[Hsc Hsym] Hn0] Hn256].
  apply ptx_scope_supportedb_spec in Hsc.
  split; [exact Hsc|].
  split; [exact Hsym|].
  split; [split; assumption|].
  split; [intros ->; destruct (ptx_scoped_cluster_requires_hopper caps arch Hsc) as (Ha & _ & Hcl); split; assumption|].
  destruct style; cbn [scoped_sync_style_protocol_sound].
  - intros initial trace rf flag_addr prod cons i_pw i_rel i_acq i_pr ew erel eacq er
           Hdev Hdrf Halign Hw Hrel Hacq Hr Himpl_rel Himpl_acq
           Htw Htrel Hopw Hlt1 Htacq Htr Hopr Hlt2 Hrf Hinsc Hloc Hlw Hlr Hno.
    assert (Hadm_rel : ptx_scoped_instr_admitted caps arch (PtxStRelease sc SyncW32 flag_addr))
      by (split; assumption).
    assert (Hadm_acq : ptx_scoped_instr_admitted caps arch (PtxLdAcquire sc SyncW32 flag_addr))
      by (split; assumption).
    pose proof (ptx_scoped_mp_conforms caps arch device initial trace rf sc SyncW32 flag_addr
                  prod cons i_pw i_rel i_acq i_pr ew erel eacq er
                  Hconf Hdev Hdrf Hadm_rel Hadm_acq Hw Hrel Hacq Hr Himpl_rel Himpl_acq
                  Htw Htrel Hopw Hlt1 Htacq Htr Hopr Hlt2 Hrf Hinsc Hloc Hlw Hlr Hno)
      as (_ & _ & Hhb & Hnr1 & Hnr2 & Hbytes).
    repeat split; assumption.
  - intros initial trace rf flag_addr prod cons
           i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
           Hdev Hdrf Halign Hw Hfr Hfw Hfl Hfa Hr
           Himpl_fr Himpl_fw Himpl_fl Himpl_fa
           Htw Htfr Htfw Hopw Hlt1 Hlt2 Htfl Htfa Htr Hopr Hlt3 Hlt4
           Hrf Hinsc Hloc Hlw Hlr Hno.
    assert (Hadm_f : ptx_scoped_instr_admitted caps arch (PtxFenceAcqRel sc))
      by (split; [exact Hsc | exact I]).
    assert (Hadm_w : ptx_scoped_instr_admitted caps arch (PtxStRelaxed sc SyncW32 flag_addr))
      by (split; assumption).
    assert (Hadm_l : ptx_scoped_instr_admitted caps arch (PtxLdRelaxed sc SyncW32 flag_addr))
      by (split; assumption).
    assert (Hms : morally_strong sc sc prod cons) by (split; exact Hinsc).
    pose proof (ptx_scoped_fence_mp_conforms caps arch device initial trace rf
                  sc sc sc SyncW32 flag_addr prod cons
                  i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
                  Hconf Hdev Hdrf Hadm_f Hadm_w Hadm_l
                  Hw Hfr Hfw Hfl Hfa Hr Himpl_fr Himpl_fw Himpl_fl Himpl_fa
                  Htw Htfr Htfw Hopw Hlt1 Hlt2 Htfl Htfa Htr Hopr Hlt3 Hlt4
                  Hrf Hinsc Hms Hloc Hlw Hlr Hno)
      as (_ & _ & _ & _ & Hhb & Hnr1 & Hnr2 & Hbytes).
    repeat split; assumption.
Qed.

Theorem scoped_sync_cluster_refused_on_a100 : forall arch entry style n_words,
  print_scoped_sync_kernel a100_target_capabilities arch entry ScopedAcquireRelease.ScopeCluster style n_words = None.
Proof.
  intros arch entry style n_words.
  unfold print_scoped_sync_kernel, scoped_sync_params_okb.
  rewrite a100_rejects_cluster_scope. reflexivity.
Qed.

Definition scoped_sync_gh200_ats_style_sound
    (style : scoped_sync_style)
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  match style with
  | SyncDirectRelAcq =>
      forall initial trace rf prod cons i_pw i_rel i_acq i_pr ew erel eacq er,
        device initial trace rf ->
        gh200_ats_unified_trace trace ->
        drf_ra_race_free trace rf ->
        nth_error trace i_pw = Some ew ->
        nth_error trace i_rel = Some erel ->
        se_thread ew = prod ->
        se_thread erel = prod ->
        se_op ew = OpPlainStore ->
        se_op erel = OpReleaseStore ScopedAcquireRelease.ScopeSys ->
        (i_pw < i_rel)%nat ->
        nth_error trace i_acq = Some eacq ->
        nth_error trace i_pr = Some er ->
        se_thread eacq = cons ->
        se_thread er = cons ->
        se_op eacq = OpAcquireLoad ScopedAcquireRelease.ScopeSys ->
        se_op er = OpPlainLoad ->
        (i_acq < i_pr)%nat ->
        rf_observes trace rf i_rel i_acq ->
        scoped_same_location ew er ->
        List.length (se_bytes ew) = storage_bytes (se_width ew) ->
        List.length (se_bytes er) = storage_bytes (se_width er) ->
        no_intervening_payload_write trace i_pw i_pr er ->
        scoped_hb trace rf i_pw i_pr /\
        ~ data_race trace rf i_pw i_pr /\
        ~ data_race trace rf i_pr i_pw /\
        se_bytes er = se_bytes ew
  | SyncFenceAcqRel =>
      forall initial trace rf prod cons
             i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er,
        device initial trace rf ->
        gh200_ats_unified_trace trace ->
        drf_ra_race_free trace rf ->
        nth_error trace i_pw = Some ew ->
        nth_error trace i_fr = Some efr ->
        nth_error trace i_fw = Some efw ->
        se_thread ew = prod ->
        se_thread efr = prod ->
        se_thread efw = prod ->
        se_op ew = OpPlainStore ->
        se_op efr = OpFenceAcqRel ScopedAcquireRelease.ScopeSys ->
        op_is_strong_write (se_op efw) ScopedAcquireRelease.ScopeSys ->
        (i_pw < i_fr)%nat ->
        (i_fr < i_fw)%nat ->
        nth_error trace i_fl = Some efl ->
        nth_error trace i_fa = Some efa ->
        nth_error trace i_pr = Some er ->
        se_thread efl = cons ->
        se_thread efa = cons ->
        se_thread er = cons ->
        op_is_strong_read (se_op efl) ScopedAcquireRelease.ScopeSys ->
        se_op efa = OpFenceAcqRel ScopedAcquireRelease.ScopeSys ->
        se_op er = OpPlainLoad ->
        (i_fl < i_fa)%nat ->
        (i_fa < i_pr)%nat ->
        rf_observes trace rf i_fw i_fl ->
        scoped_same_location ew er ->
        List.length (se_bytes ew) = storage_bytes (se_width ew) ->
        List.length (se_bytes er) = storage_bytes (se_width er) ->
        no_intervening_payload_write trace i_pw i_pr er ->
        scoped_hb trace rf i_pw i_pr /\
        ~ data_race trace rf i_pw i_pr /\
        ~ data_race trace rf i_pr i_pw /\
        se_bytes er = se_bytes ew
  end.

Theorem scoped_sync_sys_gh200_ats_proved_sound :
  forall caps entry style n_words text device,
    print_scoped_sync_kernel caps "sm_90a"%string entry ScopedAcquireRelease.ScopeSys style n_words = Some text ->
    gh200_nvlink_c2c_ats_conformance device ->
    ptx_scope_supported caps "sm_90a"%string ScopedAcquireRelease.ScopeSys /\
    normalized_symbol entry = true /\
    (0 < n_words <= 256)%nat /\
    scoped_sync_gh200_ats_style_sound style device.
Proof.
  intros caps entry style n_words text device Hem Hats.
  unfold print_scoped_sync_kernel in Hem.
  destruct (scoped_sync_params_okb caps "sm_90a"%string entry ScopedAcquireRelease.ScopeSys n_words) eqn:Hok;
    [|discriminate].
  unfold scoped_sync_params_okb in Hok.
  rewrite !Bool.andb_true_iff, Nat.ltb_lt, Nat.leb_le in Hok.
  destruct Hok as [[[Hsc Hsym] Hn0] Hn256].
  apply ptx_scope_supportedb_spec in Hsc.
  split; [exact Hsc|].
  split; [exact Hsym|].
  split; [split; assumption|].
  destruct style; cbn [scoped_sync_gh200_ats_style_sound].
  - intros initial trace rf prod cons i_pw i_rel i_acq i_pr ew erel eacq er
           Hdev Hunif Hdrf Hw Hrel Htw Htrel Hopw Hoprel Hlt1
           Hacq Hr Htacq Htr Hopacq Hopr Hlt2 Hrf Hloc Hlw Hlr Hno.
    exact (gh200_cpu_gpu_ats_mp_sound device initial trace rf prod cons
             i_pw i_rel i_acq i_pr ew erel eacq er
             Hats Hdev Hunif Hdrf Hw Hrel Htw Htrel Hopw Hoprel Hlt1
             Hacq Hr Htacq Htr Hopacq Hopr Hlt2 Hrf Hloc Hlw Hlr Hno).
  - intros initial trace rf prod cons
           i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
           Hdev Hunif Hdrf Hw Hfr Hfw Htw Htfr Htfw Hopw Hopfr Hopfw Hlt1 Hlt2
           Hfl Hfa Hr Htfl Htfa Htr Hopfl Hopfa Hopr Hlt3 Hlt4
           Hrf Hloc Hlw Hlr Hno.
    exact (gh200_cpu_gpu_ats_fence_mp_sound device initial trace rf prod cons
             i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
             Hats Hdev Hunif Hdrf Hw Hfr Hfw Htw Htfr Htfw Hopw Hopfr Hopfw Hlt1 Hlt2
             Hfl Hfa Hr Htfl Htfa Htr Hopfl Hopfa Hopr Hlt3 Hlt4
             Hrf Hloc Hlw Hlr Hno).
Qed.

(** * PTX Scoped Acquire/Release Lowering Theory (Phase 4B)

    Derived capability proofs, alignment/disjointness reflection lemmas,
    DRF-RA conformance bridges for direct release/acquire, fence-based message
    passing, and multi-hop ownership chains, plus concrete satisfiability and
    refutation witnesses over [Kcert.Spec.target.PtxScopedSync].

    All theorems are closed under the global context (zero custom axioms). *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ReadFrom ScopedAcquireRelease.
From Kcert.Spec.target Require Import Capabilities PtxScopedSync.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities.
From Kcert.Spec.profiles.h100_v0 Require Import Capabilities.
From Kcert.Analyses.staged Require Import ScopedAcquireReleaseTheory.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** ** Alignment, architecture, and capability lemmas *)

Lemma ptx_sync_alignment_bytes : forall w,
  ptx_sync_alignment w = Z.of_nat (storage_bytes (ptx_sync_storage_width w)).
Proof. intros []; reflexivity. Qed.

Lemma ptx_arch_admittedb_spec : forall arch,
  ptx_arch_admittedb arch = true <-> ptx_arch_admitted arch.
Proof.
  intro arch. unfold ptx_arch_admittedb, ptx_arch_admitted.
  rewrite Bool.orb_true_iff, !String.eqb_eq. tauto.
Qed.

Lemma ptx_scope_supportedb_spec : forall caps arch sc,
  ptx_scope_supportedb caps arch sc = true <-> ptx_scope_supported caps arch sc.
Proof.
  intros caps arch []; unfold ptx_scope_supportedb, ptx_scope_supported;
    rewrite !Bool.andb_true_iff, ptx_arch_admittedb_spec, !String.eqb_eq; tauto.
Qed.

Theorem ptx_scoped_cluster_requires_hopper : forall caps arch,
  ptx_scope_supported caps arch ScopeCluster ->
  arch = "sm_90a" /\
  capability_architecture caps = "sm_90a" /\
  capability_clusters caps = true.
Proof.
  intros caps arch (_ & Harch & [Hcl Hsm90]).
  repeat split; congruence.
Qed.

Theorem a100_scoped_sync_capabilities :
  ptx_scope_supportedb a100_target_capabilities "sm_80" ScopeCta = true /\
  ptx_scope_supportedb a100_target_capabilities "sm_80" ScopeCluster = false /\
  ptx_scope_supportedb a100_target_capabilities "sm_80" ScopeGpu = true /\
  ptx_scope_supportedb a100_target_capabilities "sm_80" ScopeSys = true.
Proof.
  repeat split; reflexivity.
Qed.

Theorem a100_rejects_cluster_scope : forall arch,
  ptx_scope_supportedb a100_target_capabilities arch ScopeCluster = false.
Proof.
  intro arch. unfold ptx_scope_supportedb. cbn.
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem h100_scoped_sync_capabilities :
  ptx_scope_supportedb h100_target_capabilities "sm_90a" ScopeCta = true /\
  ptx_scope_supportedb h100_target_capabilities "sm_90a" ScopeCluster = true /\
  ptx_scope_supportedb h100_target_capabilities "sm_90a" ScopeGpu = true /\
  ptx_scope_supportedb h100_target_capabilities "sm_90a" ScopeSys = true.
Proof.
  repeat split; reflexivity.
Qed.

Lemma ptx_flag_alignedb_spec : forall w addr,
  ptx_flag_alignedb w addr = true <-> ptx_flag_aligned w addr.
Proof.
  intros w addr. unfold ptx_flag_alignedb, ptx_flag_aligned.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.eqb_eq. tauto.
Qed.

Lemma ptx_scoped_instr_cluster_requires_hopper : forall caps arch instr,
  ptx_instr_scope instr = ScopeCluster ->
  ptx_scoped_instr_admitted caps arch instr ->
  arch = "sm_90a" /\ capability_clusters caps = true.
Proof.
  intros caps arch instr Hsc [Hsup _].
  rewrite Hsc in Hsup.
  destruct (ptx_scoped_cluster_requires_hopper _ _ Hsup) as (Ha & _ & Hcl).
  auto.
Qed.

Lemma ptx_flag_disjoint_implies_events_disjoint :
  forall instr sc flag_addr fw e_flag e_pay,
    (instr = PtxStRelaxed sc fw flag_addr \/
     instr = PtxLdRelaxed sc fw flag_addr \/
     instr = PtxStRelease sc fw flag_addr \/
     instr = PtxLdAcquire sc fw flag_addr) ->
    event_implements_ptx_instr instr e_flag ->
    ptx_flag_disjoint_from_payload flag_addr fw (se_address e_pay)
      (Z.of_nat (storage_bytes (se_width e_pay))) ->
    scoped_intervals_disjoint e_pay e_flag.
Proof.
  intros instr sc flag_addr fw e_flag e_pay [H|[H|[H|H]]] [_ Himpl] Hdisj;
    subst instr; cbn in Himpl; destruct Himpl as (_ & Haddr & Hwid);
    unfold scoped_intervals_disjoint, se_end, ptx_flag_disjoint_from_payload in *;
    rewrite Haddr, Hwid, <- ptx_sync_alignment_bytes; tauto.
Qed.

(** ** Conformance bridge theorems *)

Theorem ptx_scoped_mp_conforms :
  forall caps arch device initial trace rf sc w flag_addr prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er,
    ptx_scoped_sync_conformance caps arch device ->
    device initial trace rf ->
    drf_ra_race_free trace rf ->
    ptx_scoped_instr_admitted caps arch (PtxStRelease sc w flag_addr) ->
    ptx_scoped_instr_admitted caps arch (PtxLdAcquire sc w flag_addr) ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_rel = Some erel ->
    nth_error trace i_acq = Some eacq ->
    nth_error trace i_pr = Some er ->
    event_implements_ptx_instr (PtxStRelease sc w flag_addr) erel ->
    event_implements_ptx_instr (PtxLdAcquire sc w flag_addr) eacq ->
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
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    ptx_scope_supported caps arch sc /\
    ptx_flag_aligned w flag_addr /\
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros caps arch device initial trace rf sc w flag_addr prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er
         Hconf Hdev Hdrf [Hsup Hal] _ Hw Hrel Hacq Hr [Hoprel _] [Hopacq _]
         Htw Htrel Hopw Hpo_p Htacq Htr Hopr Hpo_c
         Hrf Hsc Hloc Hlenw Hlenr Hnointerv.
  destruct (Hconf _ _ _ Hdev) as [_ [sources Hvis]].
  cbn in Hoprel, Hopacq.
  split; [exact Hsup|split; [exact Hal|]].
  exact (drf_ra_message_passing_sound initial trace rf sources sc prod cons
           i_pw i_rel i_acq i_pr ew erel eacq er
           Hvis Hdrf Hw Hrel Htw Htrel Hopw Hoprel Hpo_p
           Hacq Hr Htacq Htr Hopacq Hopr Hpo_c
           Hrf Hsc Hloc Hlenw Hlenr Hnointerv).
Qed.

Theorem ptx_scoped_fence_mp_conforms :
  forall caps arch device initial trace rf sc sc_w sc_l w flag_addr prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er,
    ptx_scoped_sync_conformance caps arch device ->
    device initial trace rf ->
    drf_ra_race_free trace rf ->
    ptx_scoped_instr_admitted caps arch (PtxFenceAcqRel sc) ->
    ptx_scoped_instr_admitted caps arch (PtxStRelaxed sc_w w flag_addr) ->
    ptx_scoped_instr_admitted caps arch (PtxLdRelaxed sc_l w flag_addr) ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_fr = Some efr ->
    nth_error trace i_fw = Some efw ->
    nth_error trace i_fl = Some efl ->
    nth_error trace i_fa = Some efa ->
    nth_error trace i_pr = Some er ->
    event_implements_ptx_instr (PtxFenceAcqRel sc) efr ->
    event_implements_ptx_instr (PtxStRelaxed sc_w w flag_addr) efw ->
    event_implements_ptx_instr (PtxLdRelaxed sc_l w flag_addr) efl ->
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
    morally_strong sc_w sc_l prod cons ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    ptx_scope_supported caps arch sc /\
    ptx_scope_supported caps arch sc_w /\
    ptx_scope_supported caps arch sc_l /\
    ptx_flag_aligned w flag_addr /\
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros caps arch device initial trace rf sc sc_w sc_l w flag_addr prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
         Hconf Hdev Hdrf [Hsup _] [Hsup_w Hal_w] [Hsup_l _]
         Hw Hfr Hfw Hfl Hfa Hr [Hopfr _] [Hopfw _] [Hopfl _] [Hopfa _]
         Htw Htfr Htfw Hopw Hlt1 Hlt2
         Htfl Htfa Htr Hopr Hlt3 Hlt4
         Hrf Hsc Hms_wl Hloc Hlenw Hlenr Hnointerv.
  destruct (Hconf _ _ _ Hdev) as [_ [sources Hvis]].
  cbn in Hopfr, Hopfw, Hopfl, Hopfa.
  split; [exact Hsup|split; [exact Hsup_w|split; [exact Hsup_l|split; [exact Hal_w|]]]].
  exact (drf_ra_fence_message_passing_sound initial trace rf sources sc sc_w sc_l prod cons
           i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
           Hvis Hdrf Hw Hfr Hfw Htw Htfr Htfw Hopw Hopfr (or_introl Hopfw) Hlt1 Hlt2
           Hfl Hfa Hr Htfl Htfa Htr (or_introl Hopfl) Hopfa Hopr Hlt3 Hlt4
           Hrf Hsc Hms_wl Hloc Hlenw Hlenr Hnointerv).
Qed.

Theorem ptx_scoped_ownership_chain_conforms :
  forall caps arch device initial trace rf hops i_pw i_pr ew er,
    ptx_scoped_sync_conformance caps arch device ->
    device initial trace rf ->
    drf_ra_race_free trace rf ->
    ownership_chain trace rf i_pw i_pr hops ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_pr = Some er ->
    se_op ew = OpPlainStore ->
    se_op er = OpPlainLoad ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros caps arch device initial trace rf hops i_pw i_pr ew er
         Hconf Hdev Hdrf Hchain Hw Hr Hopw Hopr Hloc Hlenw Hlenr Hnointerv.
  destruct (Hconf _ _ _ Hdev) as [_ [sources Hvis]].
  exact (drf_ra_ownership_chain_sound initial trace rf sources hops i_pw i_pr ew er
           Hvis Hdrf Hchain Hw Hr Hopw Hopr Hloc Hlenw Hlenr Hnointerv).
Qed.

(** ** Non-vacuity: satisfiability and refutability of the conformance premise *)

Definition ideal_scoped_device (caps : target_capabilities) (arch : string)
    (initial : byte_memory) (trace : list scoped_event) (rf : nat -> nat -> Prop) : Prop :=
  trace_ptx_admitted caps arch trace /\
  exists sources, scoped_causal_visibility initial trace rf sources.

Theorem ptx_scoped_sync_conformance_satisfiable :
  forall caps arch initial,
    ptx_scope_supported caps arch ScopeGpu ->
    ptx_scoped_sync_conformance caps arch (ideal_scoped_device caps arch) /\
    ideal_scoped_device caps arch initial fence_mp_trace fence_mp_rf /\
    fence_mp_trace <> [].
Proof.
  intros caps arch initial Hgpu.
  split; [intros init tr rf H; exact H|].
  split; [|discriminate].
  split.
  - unfold trace_ptx_admitted, fence_mp_trace, fence_mp_trace_with.
    repeat apply Forall_cons; [exact I | exact Hgpu | | | exact Hgpu | exact I | apply Forall_nil];
      (split; [exact Hgpu | split; [reflexivity | exists SyncW32; split; [reflexivity | unfold ptx_flag_aligned, se_address; cbn; lia]]]).
  - destruct (fence_mp_nonvacuous_witness initial) as (_ & Hvis & _).
    exists fence_mp_sources. exact Hvis.
Qed.

Definition stale_mp_trace : list scoped_event :=
  [ {| se_thread := cta0_gpu0; se_op := OpPlainStore; se_domain := GlobalDomain;
       se_allocation := 0%nat; se_base := 0; se_offset := 0;
       se_width := Store32; se_bytes := [42; 0; 0; 0] |};
    {| se_thread := cta0_gpu0; se_op := OpReleaseStore ScopeGpu; se_domain := GlobalDomain;
       se_allocation := 1%nat; se_base := 128; se_offset := 0;
       se_width := Store32; se_bytes := [1; 0; 0; 0] |};
    {| se_thread := cta1_other_cluster; se_op := OpAcquireLoad ScopeGpu; se_domain := GlobalDomain;
       se_allocation := 1%nat; se_base := 128; se_offset := 0;
       se_width := Store32; se_bytes := [1; 0; 0; 0] |};
    {| se_thread := cta1_other_cluster; se_op := OpPlainLoad; se_domain := GlobalDomain;
       se_allocation := 0%nat; se_base := 0; se_offset := 0;
       se_width := Store32; se_bytes := [0; 0; 0; 0] |} ].

Lemma stale_mp_hb_0_3 : scoped_hb stale_mp_trace mp_rf 0%nat 3%nat.
Proof.
  assert (Hsw : scoped_sw stale_mp_trace mp_rf 1%nat 2%nat).
  { eapply SwRelAcq; try reflexivity.
    - split; [lia|]. split; [split; reflexivity|].
      eexists _, _. repeat split; reflexivity.
    - split; cbn; reflexivity. }
  eapply HbTrans with (k := 1%nat).
  - apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
  - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
    apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
Qed.

Theorem ptx_scoped_sync_conformance_refutes : forall device initial,
  device initial stale_mp_trace mp_rf ->
  ~ a100_ptx_scoped_sync_conformance device.
Proof.
  intros device initial Hdev Hconf.
  destruct (Hconf initial stale_mp_trace mp_rf Hdev) as [_ [sources Hvis]].
  specialize (Hvis 3%nat
    {| se_thread := cta1_other_cluster; se_op := OpPlainLoad; se_domain := GlobalDomain;
       se_allocation := 0%nat; se_base := 0; se_offset := 0;
       se_width := Store32; se_bytes := [0; 0; 0; 0] |}
    0%nat 0 eq_refl eq_refl ltac:(cbn; lia) eq_refl).
  destruct Hvis as [[|src] [_ Hsrc]]; cbn in Hsrc.
  - destruct Hsrc as [_ Hno].
    eapply Hno; [|exact stale_mp_hb_0_3].
    eexists. repeat split; try reflexivity; unfold se_address, se_end; cbn; lia.
  - destruct Hsrc as (Hwb & _ & _).
    destruct Hwb as (w & Hw & Hisw & _ & Hrng & Hval).
    unfold stale_mp_trace in Hw.
    destruct src as [|[|[|[|[|src']]]]]; cbn in Hw; try discriminate;
      inversion Hw; subst w; cbn in *.
    + discriminate Hval.
    + unfold se_address, se_end in Hrng; cbn in Hrng; lia.
    + discriminate Hisw.
    + discriminate Hisw.
Qed.

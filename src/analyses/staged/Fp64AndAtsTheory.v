(** * Derived theory for FP64 [mma.sync.m8n8k4] DMMA and GH200 NVLink-C2C ATS

    Proves over [Kcert.Spec.target.MmaFp64AndAts] and
    [Kcert.Analyses.staged.ScopedAcquireReleaseTheory]:
    1. Exact warp fragment bijectivity for [mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64]:
       - [dmma_f64_a_lane_bijective] (32 lanes <-> 8x4 A tile)
       - [dmma_f64_b_lane_bijective] (32 lanes <-> 4x8 B tile)
       - [dmma_f64_d_lane_bijective] (32 lanes x 2 regs <-> 8x8 C/D tile)
    2. Exact matrix FMA equivalence for conforming A100 and H100 DMMA devices
       ([dmma_f64_step_matrix_exact], [a100_dmma_f64_matrix_sound],
        [h100_dmma_f64_matrix_sound]).
    3. Grace-Hopper (GH200) NVLink-C2C coherent CPU<->GPU message-passing
       soundness over [ScopeSys] ([gh200_cpu_gpu_ats_mp_sound],
       [gh200_cpu_gpu_ats_fence_mp_sound]), composing directly with
       [ScopedAcquireReleaseTheory.drf_ra_message_passing_sound] and
       [drf_ra_fence_message_passing_sound].
    4. Exact scope separation across the CPU (`st_gpu = 0`) <-> GPU (`st_gpu = 1`)
       boundary: [ScopeGpu] fails with a data race while [ScopeSys] succeeds
       ([gh200_cpu_gpu_scope_gpu_fails], [gh200_cpu_gpu_scope_gpu_vs_sys_witness]).

    Zero custom axioms: every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ReadFrom ScopedAcquireRelease.
From Kcert.Spec.target Require Import MmaFp64AndAts.
From Kcert.Analyses.staged Require Import ScopedAcquireReleaseTheory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Exact [mma.sync.m8n8k4.f64] warp fragment lane bijections *)

Theorem dmma_f64_a_lane_bijective :
  (forall lane, 0 <= lane < 32 ->
    let '(r, k) := dmma_f64_a_lane lane in
    0 <= r < 8 /\ 0 <= k < 4 /\ dmma_f64_a_inv r k = lane) /\
  (forall r k, 0 <= r < 8 -> 0 <= k < 4 ->
    0 <= dmma_f64_a_inv r k < 32 /\ dmma_f64_a_lane (dmma_f64_a_inv r k) = (r, k)).
Proof.
  split.
  - intros lane Hl. unfold dmma_f64_a_lane, dmma_f64_a_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)) as Hmod.
    repeat split; lia.
  - intros r k Hr Hk. unfold dmma_f64_a_lane, dmma_f64_a_inv.
    split; [lia|].
    assert (Hdiv : (4 * r + k) / 4 = r).
    { rewrite Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hmod : (4 * r + k) mod 4 = k).
    { rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hdiv, Hmod. reflexivity.
Qed.

Theorem dmma_f64_b_lane_bijective :
  (forall lane, 0 <= lane < 32 ->
    let '(k, c) := dmma_f64_b_lane lane in
    0 <= k < 4 /\ 0 <= c < 8 /\ dmma_f64_b_inv k c = lane) /\
  (forall k c, 0 <= k < 4 -> 0 <= c < 8 ->
    0 <= dmma_f64_b_inv k c < 32 /\ dmma_f64_b_lane (dmma_f64_b_inv k c) = (k, c)).
Proof.
  split.
  - intros lane Hl. unfold dmma_f64_b_lane, dmma_f64_b_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)) as Hmod.
    repeat split; lia.
  - intros k c Hk Hc. unfold dmma_f64_b_lane, dmma_f64_b_inv.
    split; [lia|].
    assert (Hdiv : (4 * c + k) / 4 = c).
    { rewrite Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hmod : (4 * c + k) mod 4 = k).
    { rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hdiv, Hmod. reflexivity.
Qed.

Theorem dmma_f64_d_lane_bijective :
  (forall lane reg, 0 <= lane < 32 -> 0 <= reg < 2 ->
    let '(r, c) := dmma_f64_d_lane lane reg in
    0 <= r < 8 /\ 0 <= c < 8 /\ dmma_f64_d_inv r c = (lane, reg)) /\
  (forall r c, 0 <= r < 8 -> 0 <= c < 8 ->
    let '(lane, reg) := dmma_f64_d_inv r c in
    0 <= lane < 32 /\ 0 <= reg < 2 /\ dmma_f64_d_lane lane reg = (r, c)).
Proof.
  split.
  - intros lane reg Hl Hr. unfold dmma_f64_d_lane, dmma_f64_d_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)) as Hmod.
    assert (Hcdiv : (2 * (lane mod 4) + reg) / 2 = lane mod 4).
    { rewrite Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hcmod : (2 * (lane mod 4) + reg) mod 2 = reg).
    { rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hcdiv, Hcmod. repeat split; try lia. f_equal; lia.
  - intros r c Hr Hc. unfold dmma_f64_d_lane, dmma_f64_d_inv.
    pose proof (Z.div_mod c 2 ltac:(lia)) as Hcdm.
    pose proof (Z.mod_pos_bound c 2 ltac:(lia)) as Hcmod.
    assert (Hldiv : (4 * r + c / 2) / 4 = r).
    { rewrite Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hlmod : (4 * r + c / 2) mod 4 = c / 2).
    { rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hldiv, Hlmod. repeat split; try lia. f_equal; lia.
Qed.

(** ** 2. Matrix-level DMMA step equivalence & A100/H100 conformance soundness *)

Definition dmma_f64_matrix_dot4 (ops : f64_scalar_ops) (A B C : Z -> Z -> Z)
    (row col : Z) : Z :=
  f64_fma ops (A row 3) (B 3 col)
    (f64_fma ops (A row 2) (B 2 col)
      (f64_fma ops (A row 1) (B 1 col)
        (f64_fma ops (A row 0) (B 0 col) (C row col)))).

Theorem dmma_f64_step_matrix_exact : forall ops A B C lane reg,
  0 <= lane < 32 -> 0 <= reg < 2 ->
  let '(row, col) := dmma_f64_d_lane lane reg in
  dmma_f64_step ops (dmma_f64_load_a A) (dmma_f64_load_b B) (dmma_f64_load_c C) lane reg =
  dmma_f64_matrix_dot4 ops A B C row col.
Proof.
  intros ops A B C lane reg Hl Hr.
  destruct dmma_f64_a_lane_bijective as [_ Ha_inv].
  destruct dmma_f64_b_lane_bijective as [_ Hb_inv].
  destruct dmma_f64_d_lane_bijective as [Hd_fwd _].
  specialize (Hd_fwd lane reg Hl Hr).
  unfold dmma_f64_step, dmma_f64_load_c, dmma_f64_dot4, dmma_f64_matrix_dot4,
         dmma_f64_load_a, dmma_f64_load_b.
  destruct (dmma_f64_d_lane lane reg) as [row col].
  destruct Hd_fwd as (Hrow & Hcol & _).
  destruct (Ha_inv row 0 Hrow ltac:(lia)) as [_ Ha0].
  destruct (Ha_inv row 1 Hrow ltac:(lia)) as [_ Ha1].
  destruct (Ha_inv row 2 Hrow ltac:(lia)) as [_ Ha2].
  destruct (Ha_inv row 3 Hrow ltac:(lia)) as [_ Ha3].
  destruct (Hb_inv 0 col ltac:(lia) Hcol) as [_ Hb0].
  destruct (Hb_inv 1 col ltac:(lia) Hcol) as [_ Hb1].
  destruct (Hb_inv 2 col ltac:(lia) Hcol) as [_ Hb2].
  destruct (Hb_inv 3 col ltac:(lia) Hcol) as [_ Hb3].
  rewrite Ha0, Ha1, Ha2, Ha3, Hb0, Hb1, Hb2, Hb3.
  reflexivity.
Qed.

Theorem a100_dmma_f64_matrix_sound : forall ops dev A B C row col,
  a100_dmma_f64_conformance ops dev ->
  (forall r k, 0 <= r < 8 -> 0 <= k < 4 -> f64_raw_valid (A r k)) ->
  (forall k c, 0 <= k < 4 -> 0 <= c < 8 -> f64_raw_valid (B k c)) ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 8 -> f64_raw_valid (C r c)) ->
  0 <= row < 8 -> 0 <= col < 8 ->
  let '(lane, reg) := dmma_f64_d_inv row col in
  dev (dmma_f64_load_a A) (dmma_f64_load_b B) (dmma_f64_load_c C) lane reg =
  Some (dmma_f64_matrix_dot4 ops A B C row col).
Proof.
  intros ops dev A B C row col Hconf HA HB HC Hrow Hcol.
  destruct dmma_f64_a_lane_bijective as [Ha_fwd _].
  destruct dmma_f64_b_lane_bijective as [Hb_fwd _].
  destruct dmma_f64_d_lane_bijective as [Hd_fwd Hd_inv].
  specialize (Hd_inv row col Hrow Hcol).
  destruct (dmma_f64_d_inv row col) as [lane reg].
  destruct Hd_inv as (Hl & Hr & Hback).
  rewrite Hconf; [| | |exact Hl|exact Hr].
  - f_equal.
    pose proof (dmma_f64_step_matrix_exact ops A B C lane reg Hl Hr) as Hstep.
    rewrite Hback in Hstep. exact Hstep.
  - intros l Hl'. unfold dmma_f64_load_a, dmma_f64_load_b.
    specialize (Ha_fwd l Hl'); specialize (Hb_fwd l Hl').
    destruct (dmma_f64_a_lane l) as [ra ka]; destruct Ha_fwd as (Hra & Hka & _).
    destruct (dmma_f64_b_lane l) as [kb cb]; destruct Hb_fwd as (Hkb & Hcb & _).
    split; [apply HA | apply HB]; assumption.
  - intros l r Hl' Hr'. unfold dmma_f64_load_c.
    specialize (Hd_fwd l r Hl' Hr').
    destruct (dmma_f64_d_lane l r) as [rd cd]; destruct Hd_fwd as (Hrd & Hcd & _).
    apply HC; assumption.
Qed.

Theorem h100_dmma_f64_matrix_sound : forall ops dev A B C row col,
  h100_dmma_f64_conformance ops dev ->
  (forall r k, 0 <= r < 8 -> 0 <= k < 4 -> f64_raw_valid (A r k)) ->
  (forall k c, 0 <= k < 4 -> 0 <= c < 8 -> f64_raw_valid (B k c)) ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 8 -> f64_raw_valid (C r c)) ->
  0 <= row < 8 -> 0 <= col < 8 ->
  let '(lane, reg) := dmma_f64_d_inv row col in
  dev (dmma_f64_load_a A) (dmma_f64_load_b B) (dmma_f64_load_c C) lane reg =
  Some (dmma_f64_matrix_dot4 ops A B C row col).
Proof.
  intros ops dev A B C row col Hconf.
  exact (a100_dmma_f64_matrix_sound ops dev A B C row col Hconf).
Qed.

(** ** 3. GH200 NVLink-C2C Coherent CPU<->GPU ATS Message Passing Soundness *)

(** Direct release/acquire CPU<->GPU coherent message passing over GH200
    NVLink-C2C ATS using [ScopeSys]. Composes directly with
    [ScopedAcquireReleaseTheory.drf_ra_message_passing_sound] and works
    symmetrically for both CPU->GPU and GPU->CPU handoffs. *)
Theorem gh200_cpu_gpu_ats_mp_sound :
  forall device initial trace rf prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er,
    gh200_nvlink_c2c_ats_conformance device ->
    device initial trace rf ->
    gh200_ats_unified_trace trace ->
    drf_ra_race_free trace rf ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_rel = Some erel ->
    se_thread ew = prod ->
    se_thread erel = prod ->
    se_op ew = OpPlainStore ->
    se_op erel = OpReleaseStore ScopeSys ->
    (i_pw < i_rel)%nat ->
    nth_error trace i_acq = Some eacq ->
    nth_error trace i_pr = Some er ->
    se_thread eacq = cons ->
    se_thread er = cons ->
    se_op eacq = OpAcquireLoad ScopeSys ->
    se_op er = OpPlainLoad ->
    (i_acq < i_pr)%nat ->
    rf_observes trace rf i_rel i_acq ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros device initial trace rf prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er
         Hats Hdev Hunif Hdrf Hw Hrel Htw Htrel Hopw Hoprel Hpo_p
         Hacq Hr Htacq Htr Hopacq Hopr Hpo_c
         Hrf Hloc Hlenw Hlenr Hnointerv.
  destruct (Hats initial trace rf Hdev Hunif) as [sources Hvis].
  eapply drf_ra_message_passing_sound with
    (initial := initial) (sources := sources) (sc := ScopeSys)
    (prod := prod) (cons := cons)
    (i_rel := i_rel) (i_acq := i_acq)
    (erel := erel) (eacq := eacq);
    try eassumption; exact I.
Qed.

(** Fence-based release/acquire CPU<->GPU coherent message passing over GH200
    NVLink-C2C ATS using [OpFenceAcqRel ScopeSys]. *)
Theorem gh200_cpu_gpu_ats_fence_mp_sound :
  forall device initial trace rf prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er,
    gh200_nvlink_c2c_ats_conformance device ->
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
    se_op efr = OpFenceAcqRel ScopeSys ->
    op_is_strong_write (se_op efw) ScopeSys ->
    (i_pw < i_fr)%nat ->
    (i_fr < i_fw)%nat ->
    nth_error trace i_fl = Some efl ->
    nth_error trace i_fa = Some efa ->
    nth_error trace i_pr = Some er ->
    se_thread efl = cons ->
    se_thread efa = cons ->
    se_thread er = cons ->
    op_is_strong_read (se_op efl) ScopeSys ->
    se_op efa = OpFenceAcqRel ScopeSys ->
    se_op er = OpPlainLoad ->
    (i_fl < i_fa)%nat ->
    (i_fa < i_pr)%nat ->
    rf_observes trace rf i_fw i_fl ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros device initial trace rf prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
         Hats Hdev Hunif Hdrf Hw Hfr Hfw Htw Htfr Htfw Hopw Hopfr Hopfw Hlt1 Hlt2
         Hfl Hfa Hr Htfl Htfa Htr Hopfl Hopfa Hopr Hlt3 Hlt4
         Hrf Hloc Hlenw Hlenr Hnointerv.
  destruct (Hats initial trace rf Hdev Hunif) as [sources Hvis].
  eapply drf_ra_fence_message_passing_sound with
    (initial := initial) (sources := sources)
    (sc := ScopeSys) (sc_w := ScopeSys) (sc_l := ScopeSys)
    (prod := prod) (cons := cons)
    (i_fr := i_fr) (i_fw := i_fw) (i_fl := i_fl) (i_fa := i_fa)
    (efr := efr) (efw := efw) (efl := efl) (efa := efa);
    try eassumption; try exact I; split; exact I.
Qed.

(** ** 4. Scope separation: [ScopeGpu] fails across CPU<->GPU while [ScopeSys] succeeds *)

Theorem gh200_cpu_gpu_scope_gpu_fails :
  forall trace rf i j ei ej cpu_tid gpu_cl gpu_cta gpu_tid,
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    ((se_thread ei = gh200_cpu_agent cpu_tid /\ se_thread ej = gh200_gpu_agent gpu_cl gpu_cta gpu_tid) \/
     (se_thread ei = gh200_gpu_agent gpu_cl gpu_cta gpu_tid /\ se_thread ej = gh200_cpu_agent cpu_tid)) ->
    (op_scope (se_op ei) = Some ScopeGpu \/ op_scope (se_op ej) = Some ScopeGpu) ->
    ~ scoped_sw trace rf i j.
Proof.
  intros trace rf i j ei ej cpu_tid gpu_cl gpu_cta gpu_tid Hi Hj Hagents Hsc.
  eapply scope_gpu_no_cross_gpu_sync; [exact Hi | exact Hj | | exact Hsc].
  destruct Hagents as [[H1 H2] | [H1 H2]]; rewrite H1, H2; cbn; discriminate.
Qed.

(** Concrete CPU<->GPU separation witness on GH200:
    - Under [ScopeGpu]: no [scoped_sw], no [scoped_hb], and a genuine [data_race]
      on the payload bytes between the CPU agent ([st_gpu = 0]) and GPU agent ([st_gpu = 1]).
    - Under [ScopeSys]: [scoped_sw] and [scoped_hb] hold and eliminate the data race. *)
Theorem gh200_cpu_gpu_scope_gpu_vs_sys_witness :
  let cpu := gh200_cpu_agent 0%N in
  let gpu := gh200_gpu_agent 0%N 0%N 0%N in
  (~ scoped_sw (mp_trace ScopeGpu cpu gpu) mp_rf 1%nat 2%nat /\
   ~ scoped_hb (mp_trace ScopeGpu cpu gpu) mp_rf 0%nat 3%nat /\
   data_race (mp_trace ScopeGpu cpu gpu) mp_rf 0%nat 3%nat) /\
  (scoped_sw (mp_trace ScopeSys cpu gpu) mp_rf 1%nat 2%nat /\
   scoped_hb (mp_trace ScopeSys cpu gpu) mp_rf 0%nat 3%nat /\
   ~ data_race (mp_trace ScopeSys cpu gpu) mp_rf 0%nat 3%nat).
Proof.
  intros cpu gpu.
  split.
  - assert (Hmax : trace_max_scope ScopeGpu (mp_trace ScopeGpu cpu gpu)).
    { unfold trace_max_scope, mp_trace. repeat constructor; cbn; apply scope_le_refl. }
    assert (Hnosw : ~ scoped_sw (mp_trace ScopeGpu cpu gpu) mp_rf 1%nat 2%nat).
    { eapply gh200_cpu_gpu_scope_gpu_fails with (cpu_tid := 0%N) (gpu_cl := 0%N) (gpu_cta := 0%N) (gpu_tid := 0%N);
        cbn; try reflexivity; [left; split; reflexivity | left; reflexivity]. }
    assert (Hnohb : ~ scoped_hb (mp_trace ScopeGpu cpu gpu) mp_rf 0%nat 3%nat).
    { intro Hhb.
      destruct (scoped_hb_within_max_scope ScopeGpu (mp_trace ScopeGpu cpu gpu) mp_rf 0%nat 3%nat Hmax Hhb)
        as (ei & ej & Hi & Hj & Hsame).
      cbn in Hi, Hj. inversion Hi; subst ei. inversion Hj; subst ej.
      cbn in Hsame. discriminate. }
    split; [exact Hnosw | split; [exact Hnohb |]].
    split; [discriminate|].
    eexists _, _. split; [reflexivity | split; [reflexivity|]].
    split.
    + unfold scoped_byte_conflict, scoped_intervals_overlap, se_address, se_end; cbn.
      repeat split; try reflexivity; try lia.
    + split; [left; reflexivity|].
      split; [exact Hnohb | intro Hrev; apply scoped_hb_strict in Hrev; lia].
  - assert (Hsw : scoped_sw (mp_trace ScopeSys cpu gpu) mp_rf 1%nat 2%nat).
    { eapply SwRelAcq with (sc_r := ScopeSys) (sc_a := ScopeSys); cbn; try reflexivity.
      - split; [lia | split; [split; reflexivity|]].
        eexists _, _. cbn. repeat split; reflexivity.
      - split; exact I. }
    assert (Hhb : scoped_hb (mp_trace ScopeSys cpu gpu) mp_rf 0%nat 3%nat).
    { eapply HbTrans with (k := 1%nat).
      - apply HbPo. split; [lia|]. eexists _, _. cbn. repeat split; reflexivity.
      - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
        apply HbPo. split; [lia|]. eexists _, _. cbn. repeat split; reflexivity. }
    split; [exact Hsw | split; [exact Hhb |]].
    exact (proj1 (hb_eliminates_data_race _ _ _ _ Hhb)).
Qed.

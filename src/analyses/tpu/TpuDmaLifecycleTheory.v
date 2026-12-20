(** * Derived Soundness, Schedule, and Forward-Compatibility Proofs for Google TPU
      VMEM & Async DMA Semaphore Lifecycle.

    All theorems in this module are derived without axioms or admitted proofs:
    - Exact 1D VMEM byte-interval disjointness equivalence ([tpu_vmem_disjointb_spec])
    - Lifecycle step and trace invariant preservation ([tpu_dma_checkb_sound]):
      proves VMEM pairwise disjointness, 4096-byte tile alignment, VMEM bounds,
      and all 8 DMA semaphores [DmaIdle] at end of trace
    - Concrete 2-stage VMEM double-buffered GEMM schedule passing [tpu_dma_checkb]
      and [tpu_stage_alternatesb]
    - Forward-compatibility theorem ([tpu_v5e_valid_lifecycle_valid_on_v6e]):
      any valid TPU v5e (16 MiB VMEM) lifecycle trace is valid on TPU v6e (32 MiB)
    - 5 negative-control theorems rejecting overlapping VMEM, [OpVmemUse] while
      [DmaInFlight], [OpVmemUse] with [require_zeroed=true] on an unzeroed buffer,
      [OpDmaWait] on [DmaIdle], and undrained [DmaInFlight] at end of trace. *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TpuScratchpad TpuDmaLifecycle.
Import ListNotations.
Open Scope Z_scope.

(** ** 1D VMEM byte-interval disjointness specification *)

Definition tpu_vmem_contains (b : tpu_vmem_buf) (addr : Z) : Prop :=
  tvb_byte_start b <= addr < tvb_byte_start b + tvb_byte_len b.

Theorem tpu_vmem_disjointb_sym : forall b1 b2,
  tpu_vmem_disjointb b1 b2 = tpu_vmem_disjointb b2 b1.
Proof.
  intros b1 b2. unfold tpu_vmem_disjointb.
  destruct (tvb_byte_start b1 + tvb_byte_len b1 <=? tvb_byte_start b2),
           (tvb_byte_start b2 + tvb_byte_len b2 <=? tvb_byte_start b1);
    reflexivity.
Qed.

Theorem tpu_vmem_disjointb_spec : forall b1 b2,
  0 < tvb_byte_len b1 ->
  0 < tvb_byte_len b2 ->
  tpu_vmem_disjointb b1 b2 = true <->
  (forall addr, ~ (tpu_vmem_contains b1 addr /\ tpu_vmem_contains b2 addr)).
Proof.
  intros b1 b2 Hl1 Hl2.
  unfold tpu_vmem_disjointb, tpu_vmem_contains.
  split.
  - intros Hdisj addr [H1 H2].
    rewrite Bool.orb_true_iff, !Z.leb_le in Hdisj. lia.
  - intros Hno.
    destruct (tvb_byte_start b1 + tvb_byte_len b1 <=? tvb_byte_start b2) eqn:E1; [reflexivity|].
    destruct (tvb_byte_start b2 + tvb_byte_len b2 <=? tvb_byte_start b1) eqn:E2; [reflexivity|].
    apply Z.leb_gt in E1, E2.
    exfalso.
    apply (Hno (Z.max (tvb_byte_start b1) (tvb_byte_start b2))).
    lia.
Qed.

(** ** Lifecycle state invariant and trace soundness *)

Definition tpu_vmem_buf_valid_prop (vmem_bytes : Z) (b : tpu_vmem_buf) : Prop :=
  0 <= tvb_byte_start b /\
  0 < tvb_byte_len b /\
  Z.modulo (tvb_byte_start b) tpu_vreg_bytes = 0 /\
  Z.modulo (tvb_byte_len b) tpu_vreg_bytes = 0 /\
  tvb_byte_start b + tvb_byte_len b <= vmem_bytes.

Lemma tpu_vmem_buf_validb_spec : forall vmem_bytes b,
  tpu_vmem_buf_validb vmem_bytes b = true <-> tpu_vmem_buf_valid_prop vmem_bytes b.
Proof.
  intros vmem_bytes b.
  unfold tpu_vmem_buf_validb, tpu_vmem_buf_valid_prop.
  repeat rewrite Bool.andb_true_iff.
  rewrite Z.leb_le, Z.ltb_lt, !Z.eqb_eq, Z.leb_le.
  tauto.
Qed.

Definition tpu_dma_inv (vmem_bytes : Z) (st : tpu_dma_state) : Prop :=
  Forall (fun entry => match entry with (_, b, _) => tpu_vmem_buf_valid_prop vmem_bytes b end)
         (tds_vmem_live st) /\
  ForallOrdPairs
    (fun e1 e2 =>
      match e1, e2 with
      | (i1, b1, _), (i2, b2, _) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true
      end)
    (tds_vmem_live st).

Lemma tpu_dma_init_inv : forall vmem_bytes,
  tpu_dma_inv vmem_bytes tpu_dma_init.
Proof.
  intro vmem_bytes. split; constructor.
Qed.

Local Lemma ForallOrdPairs_map_z : forall (f : nat * tpu_vmem_buf * bool -> nat * tpu_vmem_buf * bool) l,
  (forall i b z, exists z', f (i, b, z) = (i, b, z')) ->
  ForallOrdPairs
    (fun e1 e2 => match e1, e2 with (i1, b1, _), (i2, b2, _) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true end) l ->
  ForallOrdPairs
    (fun e1 e2 => match e1, e2 with (i1, b1, _), (i2, b2, _) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true end) (map f l).
Proof.
  intros f l Hf Hord.
  induction Hord as [| [[i1 b1] z1] rest Hall Hord IH]; cbn; constructor.
  - destruct (Hf i1 b1 z1) as [z1' ->].
    apply Forall_map. eapply Forall_impl; [|exact Hall].
    intros [[i2 b2] z2] Hpair. destruct (Hf i2 b2 z2) as [z2' ->]. exact Hpair.
  - exact IH.
Qed.

Local Lemma ForallOrdPairs_filter : forall A (P : A -> A -> Prop) (p : A -> bool) l,
  ForallOrdPairs P l ->
  ForallOrdPairs P (filter p l).
Proof.
  intros A P p l Hord.
  induction Hord as [| x rest Hall Hord IH]; cbn; [constructor|].
  destruct (p x); [|exact IH].
  constructor; [|exact IH].
  apply Forall_forall. intros y Hy.
  apply filter_In in Hy as [Hin _].
  eapply Forall_forall in Hall; eassumption.
Qed.

Theorem tpu_dma_stepb_preserves_inv : forall vmem_bytes st op st',
  tpu_dma_inv vmem_bytes st ->
  tpu_dma_stepb vmem_bytes st op = Some st' ->
  tpu_dma_inv vmem_bytes st'.
Proof.
  intros vmem_bytes st op st' [Hval Hord] Hstep.
  destruct op as [id b zeroed | id | id req_zero | id | sem buf_id bytes | sem];
    cbn [tpu_dma_stepb] in Hstep.
  - destruct (tpu_vmem_buf_validb vmem_bytes b) eqn:Hb;
    destruct (vmem_id_liveb id (tds_vmem_live st)) eqn:Hid;
    destruct (vmem_disjoint_allb b (tds_vmem_live st)) eqn:Hdisj;
    cbn in Hstep; try discriminate.
    injection Hstep as <-. split; cbn.
    + constructor; [apply tpu_vmem_buf_validb_spec; exact Hb | exact Hval].
    + constructor; [|exact Hord].
      apply Forall_forall. intros [[i2 b2] z2] Hin. split.
      * intro Heq. subst i2.
        unfold vmem_id_liveb in Hid.
        assert (Hex : existsb (fun entry => match entry with (i, _, _) => Nat.eqb i id end) (tds_vmem_live st) = true).
        { apply existsb_exists. exists (id, b2, z2). split; [exact Hin|apply Nat.eqb_refl]. }
        congruence.
      * unfold vmem_disjoint_allb in Hdisj.
        rewrite forallb_forall in Hdisj.
        exact (Hdisj (i2, b2, z2) Hin).
  - destruct (vmem_id_liveb id (tds_vmem_live st) && negb (dma_buf_in_flightb id (tds_sems st)));
      [|discriminate].
    injection Hstep as <-. split; cbn.
    + unfold vmem_mark_zeroed. apply Forall_map.
      eapply Forall_impl; [|exact Hval]. intros [[i b] z] H. exact H.
    + unfold vmem_mark_zeroed. apply ForallOrdPairs_map_z; [|exact Hord].
      intros i b z. eexists. reflexivity.
  - destruct (vmem_find id (tds_vmem_live st)) as [[b zeroed]|]; [|discriminate].
    destruct (negb (dma_buf_in_flightb id (tds_sems st)) && (negb req_zero || zeroed)); [|discriminate].
    injection Hstep as <-. split; assumption.
  - destruct (vmem_id_liveb id (tds_vmem_live st) && negb (dma_buf_in_flightb id (tds_sems st)));
      [|discriminate].
    injection Hstep as <-. split; cbn.
    + unfold vmem_remove_id. apply Forall_forall. intros x Hx.
      apply filter_In in Hx as [Hin _].
      eapply Forall_forall in Hval; eassumption.
    + unfold vmem_remove_id. apply ForallOrdPairs_filter. exact Hord.
  - destruct (tpu_dma_sem_validb sem); [|discriminate].
    destruct (tds_sems st sem); [|discriminate].
    destruct (vmem_find buf_id (tds_vmem_live st)) as [[b z]|]; [|discriminate].
    destruct ((0 <? bytes) && (bytes <=? tvb_byte_len b) && negb (dma_buf_in_flightb buf_id (tds_sems st)));
      [|discriminate].
    injection Hstep as <-. split; assumption.
  - destruct (tpu_dma_sem_validb sem); [|discriminate].
    destruct (tds_sems st sem); [discriminate|].
    injection Hstep as <-. split; assumption.
Qed.

Theorem tpu_dma_run_preserves_inv : forall vmem_bytes ops st st',
  tpu_dma_inv vmem_bytes st ->
  tpu_dma_run vmem_bytes st ops = Some st' ->
  tpu_dma_inv vmem_bytes st'.
Proof.
  intros vmem_bytes ops.
  induction ops as [|op ops IH]; intros st st' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. exact Hinv.
  - destruct (tpu_dma_stepb vmem_bytes st op) as [st1|] eqn:Hstep; [|discriminate].
    eapply IH; [eapply tpu_dma_stepb_preserves_inv; eassumption | exact Hrun].
Qed.

Lemma tpu_dma_all_idleb_spec : forall sems,
  tpu_dma_all_idleb sems = true ->
  forall sem, tpu_dma_sem_validb sem = true -> sems sem = DmaIdle.
Proof.
  intros sems Hall sem Hsem.
  unfold tpu_dma_sem_validb, tpu_dma_sems in Hsem.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Hsem.
  unfold tpu_dma_all_idleb, tpu_dma_sem_ids in Hall.
  rewrite forallb_forall in Hall.
  assert (Hin : In sem [0; 1; 2; 3; 4; 5; 6; 7]) by (cbn; lia).
  specialize (Hall sem Hin).
  destruct (sems sem); [reflexivity | discriminate].
Qed.

Theorem tpu_dma_checkb_sound : forall vmem_bytes ops,
  tpu_dma_checkb vmem_bytes tpu_dma_init ops = true ->
  exists st',
    tpu_dma_run vmem_bytes tpu_dma_init ops = Some st' /\
    tpu_dma_inv vmem_bytes st' /\
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle).
Proof.
  intros vmem_bytes ops Hchk.
  unfold tpu_dma_checkb in Hchk.
  destruct (tpu_dma_run vmem_bytes tpu_dma_init ops) as [st'|] eqn:Hrun; [|discriminate].
  exists st'. split; [reflexivity | split].
  - eapply tpu_dma_run_preserves_inv; [apply tpu_dma_init_inv | exact Hrun].
  - eapply tpu_dma_all_idleb_spec; exact Hchk.
Qed.

(** ** Forward compatibility: any valid TPU v5e lifecycle is valid on TPU v6e *)

Lemma tpu_vmem_buf_validb_mono : forall v1 v2 b,
  v1 <= v2 ->
  tpu_vmem_buf_validb v1 b = true ->
  tpu_vmem_buf_validb v2 b = true.
Proof.
  intros v1 v2 b Hle Hv.
  apply tpu_vmem_buf_validb_spec in Hv.
  apply tpu_vmem_buf_validb_spec.
  unfold tpu_vmem_buf_valid_prop in *. lia.
Qed.

Lemma tpu_dma_stepb_mono : forall v1 v2 st op st',
  v1 <= v2 ->
  tpu_dma_stepb v1 st op = Some st' ->
  tpu_dma_stepb v2 st op = Some st'.
Proof.
  intros v1 v2 st op st' Hle Hstep.
  destruct op as [id b zeroed | id | id req_zero | id | sem buf_id bytes | sem];
    cbn [tpu_dma_stepb] in *; try exact Hstep.
  destruct (tpu_vmem_buf_validb v1 b) eqn:Hb; [|cbn in Hstep; discriminate].
  rewrite (tpu_vmem_buf_validb_mono v1 v2 b Hle Hb).
  exact Hstep.
Qed.

Lemma tpu_dma_run_mono : forall v1 v2 ops st st',
  v1 <= v2 ->
  tpu_dma_run v1 st ops = Some st' ->
  tpu_dma_run v2 st ops = Some st'.
Proof.
  intros v1 v2 ops.
  induction ops as [|op ops IH]; intros st st' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (tpu_dma_stepb v1 st op) as [st1|] eqn:Hstep; [|discriminate].
  rewrite (tpu_dma_stepb_mono v1 v2 st op st1 Hle Hstep).
  eapply IH; eassumption.
Qed.

Theorem tpu_dma_checkb_mono : forall v1 v2 st ops,
  v1 <= v2 ->
  tpu_dma_checkb v1 st ops = true ->
  tpu_dma_checkb v2 st ops = true.
Proof.
  intros v1 v2 st ops Hle Hchk.
  unfold tpu_dma_checkb in *.
  destruct (tpu_dma_run v1 st ops) as [st'|] eqn:Hrun; [|discriminate].
  rewrite (tpu_dma_run_mono v1 v2 ops st st' Hle Hrun).
  exact Hchk.
Qed.

Theorem tpu_v5e_valid_lifecycle_valid_on_v6e : forall ops,
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init ops = true ->
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV6e) tpu_dma_init ops = true.
Proof.
  intros ops Hchk.
  eapply tpu_dma_checkb_mono; [|exact Hchk].
  cbn. lia.
Qed.

(** ** Concrete 2-stage VMEM double-buffered GEMM schedule *)

Definition tpu_gemm_buf_a0 : tpu_vmem_buf := {| tvb_byte_start := 0;      tvb_byte_len := 32768 |}.
Definition tpu_gemm_buf_b0 : tpu_vmem_buf := {| tvb_byte_start := 32768;  tvb_byte_len := 32768 |}.
Definition tpu_gemm_buf_a1 : tpu_vmem_buf := {| tvb_byte_start := 65536;  tvb_byte_len := 32768 |}.
Definition tpu_gemm_buf_b1 : tpu_vmem_buf := {| tvb_byte_start := 98304;  tvb_byte_len := 32768 |}.
Definition tpu_gemm_buf_c  : tpu_vmem_buf := {| tvb_byte_start := 131072; tvb_byte_len := 65536 |}.

Definition tpu_gemm_double_buf_trace : list tpu_dma_op :=
  [ OpVmemAlloc 0%nat tpu_gemm_buf_a0 true;
    OpVmemAlloc 1%nat tpu_gemm_buf_b0 true;
    OpVmemAlloc 2%nat tpu_gemm_buf_a1 true;
    OpVmemAlloc 3%nat tpu_gemm_buf_b1 true;
    OpVmemAlloc 4%nat tpu_gemm_buf_c  false;
    OpVmemZero  4%nat;
    (* Prefetch stage 0 into A0, B0 *)
    OpDmaStart 0 0%nat 32768;
    OpDmaStart 1 1%nat 32768;
    OpDmaWait 0;
    OpDmaWait 1;
    (* Overlap stage 1 prefetch (A1, B1) with stage 0 compute (A0, B0 -> C) *)
    OpDmaStart 2 2%nat 32768;
    OpDmaStart 3 3%nat 32768;
    OpVmemUse 0%nat true;
    OpVmemUse 1%nat true;
    OpVmemUse 4%nat true;
    OpDmaWait 2;
    OpDmaWait 3;
    (* Stage 1 compute (A1, B1 -> C) *)
    OpVmemUse 2%nat true;
    OpVmemUse 3%nat true;
    OpVmemUse 4%nat true;
    (* Async DMA store of output tile C *)
    OpDmaStart 4 4%nat 65536;
    OpDmaWait 4;
    OpVmemFree 4%nat;
    OpVmemFree 3%nat;
    OpVmemFree 2%nat;
    OpVmemFree 1%nat;
    OpVmemFree 0%nat ].

Definition tpu_gemm_stages : list Z := [0; 1; 0; 1; 0; 1].

Theorem tpu_gemm_double_buf_v5e_ok :
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init tpu_gemm_double_buf_trace = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tpu_gemm_double_buf_v6e_ok :
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV6e) tpu_dma_init tpu_gemm_double_buf_trace = true.
Proof.
  apply tpu_v5e_valid_lifecycle_valid_on_v6e.
  exact tpu_gemm_double_buf_v5e_ok.
Qed.

Theorem tpu_gemm_stage_alternates_ok :
  tpu_stage_alternatesb tpu_gemm_stages = true.
Proof. vm_compute. reflexivity. Qed.

(** ** 5 Negative-control theorems *)

(** (1) Overlapping VMEM buffers are rejected. *)
Theorem neg_vmem_overlap_rejected :
  let b1 := {| tvb_byte_start := 0; tvb_byte_len := 8192 |} in
  let b2 := {| tvb_byte_start := 4096; tvb_byte_len := 8192 |} in
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
    [OpVmemAlloc 0%nat b1 true; OpVmemAlloc 1%nat b2 true] = false.
Proof. vm_compute. reflexivity. Qed.

(** (2) Using a VMEM buffer while a DMA is in flight on it is rejected. *)
Theorem neg_vmem_use_while_dma_in_flight_rejected :
  let b0 := {| tvb_byte_start := 0; tvb_byte_len := 4096 |} in
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
    [OpVmemAlloc 0%nat b0 true;
     OpDmaStart 0 0%nat 4096;
     OpVmemUse 0%nat true;
     OpDmaWait 0] = false.
Proof. vm_compute. reflexivity. Qed.

(** (3) Using an unzeroed VMEM buffer with [require_zeroed = true] is rejected. *)
Theorem neg_vmem_use_unzeroed_rejected :
  let b0 := {| tvb_byte_start := 0; tvb_byte_len := 4096 |} in
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
    [OpVmemAlloc 0%nat b0 false;
     OpVmemUse 0%nat true] = false.
Proof. vm_compute. reflexivity. Qed.

(** (4) Waiting on an idle DMA semaphore is rejected. *)
Theorem neg_dma_wait_on_idle_rejected :
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
    [OpDmaWait 0] = false.
Proof. vm_compute. reflexivity. Qed.

(** (5) Leaving a DMA semaphore in flight at the end of a trace is rejected. *)
Theorem neg_undrained_dma_rejected :
  let b0 := {| tvb_byte_start := 0; tvb_byte_len := 4096 |} in
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
    [OpVmemAlloc 0%nat b0 true;
     OpDmaStart 0 0%nat 4096] = false.
Proof. vm_compute. reflexivity. Qed.

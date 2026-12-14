(** * The 2-CTA cluster premises H0 to H5 (KCert #1702 Part 2). H0 to H3 and H5 APPROVED 2026-12-08; H4 PROPOSED

    A 2-CTA cluster runs as one epoch state with doubled ids (D1): roles [0 .. n) are CTA 0 and [n .. 2n) CTA 1, and
    the same for slots, mbarriers and [bar.sync] ids ([clayout], PtxClusterWf.v). A multicast is two adjacent
    [ActMbarTmaIssue] legs. A remote arrive by every warp's lead after [bar.warp.sync] is [ActMbarArriveWarps] on the
    peer's mbarrier (D2). The cluster barrier is [ActClusterSync]. The one-CTA premises say nothing about these
    programs (PtxClusterPhases.v). Each premise below is a parameter of the theorems that would use it, never an
    axiom. Each has a satisfying model ([_satisfiable]). H0 to H3 also have a device that refutes them ([_refutes]); H4 and H5
    have theirs in analyses/staged/ClusterPremiseRefutes.v.

    - H0 [ptx_cluster_launch_shape] (APPROVED 2026-12-08 as a launch precondition, unchecked until the #1699
      launch glue checks it): a launch of a kernel that requires 2-CTA clusters, if it runs, runs clusters of 2
      CTAs ranked 0 and 1, each with the block of the one-CTA role layout. P5 ([ptx_launch_shape]) is stated for one
      CTA, and [%cluster_ctarank] is not uniform over the cluster under P6, so H0 is what ties a launched cluster to
      the doubled lists. It is a launch precondition, like P3a and P5 (#1699). Wrong-cluster-dim control: a launch
      with cluster size 1 of a kernel compiled with [__cluster_dims__(2,1,1)] was refused
      (CUDA_ERROR_INVALID_CLUSTER_SIZE). A kernel without the compiled dims trapped when launched with no cluster
      (illegal instruction) and aborted its waits with clusters of 4; with clusters of 2 it was clean.
    - H1 [ptx_cluster_remote_arrive] (APPROVED 2026-12-08): [mapa] of a CTA-relative mbarrier address to the peer rank, then
      [mbarrier.arrive.shared::cluster.b64] by each warp's lead, is one arrival per warp on the peer's mbarrier at
      the same offset, and on nothing else. Counting and addressing only; ordering is H4 and H5.
    - H2 [ptx_tma_multicast_tx] (APPROVED 2026-12-08): a multicast tile load signals its bytes on the same-offset mbarrier of every CTA of
      the mask, and no other. A phase that receives the bytes before its own [expect_tx] does not complete before
      that [expect_tx]. This is what lets the schedules list such a landing after the [expect_tx] ([cluster_ready],
      PtxClusterSched.v, and its commutation note). It extends [mc_completes] of TmaMulticast.v, which states it for
      the convolution's map class, to the cluster machine's legs.
    - H3 [ptx_cluster_barrier] (APPROVED 2026-12-08): [barrier.cluster.arrive] (.release) and [barrier.cluster.wait] (.acquire), done by
      every thread of both CTAs, release only once all of them have arrived. They order every arrived thread's
      earlier accesses, [fence.mbarrier_init.release.cluster] included, before every arrived thread's later accesses,
      in both CTAs. After a CTA has passed its last cluster barrier, no access of the peer reaches its shared memory.
      The machine's [ActClusterSync] is [ActBarSync] over all roles, guarded by [tma_quiet] (ClusterErasure.v).
    - H4 [ptx_epoch_bridge_cluster] (PROPOSED; review 011 keeps it so): the bridge restated over the doubled state, for programs whose remote arrives
      are [.release.cluster] ([RelCluster]). If the launch is [cluster_wf], [cluster_safe] and either settled
      ([cluster_settled]) or phased ([cluster_phased]), then every word of the four clauses below that a run reads is
      the assigned word. The four clauses are (TMA, wgmma), (TMA, generic), (store, generic) and (store, wgmma). It
      covers no [cp.async] or bulk-store clause, because no litmus reached one. It is not an edit of the approved
      one-CTA premise (D4).
    - H5 [ptx_remote_release_cta] (APPROVED 2026-12-08, review 011): the same for the printed form, whose remote arrives are [.release.cta]
      ([RelCta]) and whose producer waits are [.acquire.cluster]. It covers the TMA clauses only (write-after-read
      across the CTAs). It relies on [ro_release] (part of [cluster_wf]): the remote edge carries only reads, each
      completed by [wgmma.wait_group] or, for a generic read, by the role's proxy fence (Option A).

    GH200 litmus (docs/validation/war_proxy_fence/README.md, v3, 3 processes): MC_TX, CLUSTER_INIT, CLUSTER_EXIT and
    H0 had their clean forms at 0, and every hazard was observed (wrong words, aborted waits or traps). H5 had its
    clean forms at 0 in both arms. Its hazards were observed: early arrive about 150M, unfenced LDS about 25.6M and
    no warp sync about 340M per process. That is evidence, not proof. The user approved H0 to H3 on 2026-12-08
    (review 008), and H5 on 2026-12-08 (review 011). The three conditions of review 008 hold for both H4 and H5:
    [cluster_phased] is sound ([cluster_phase_sound_holds], analyses/staged/ClusterPhaseSound.v); both have refuting
    devices ([ptx_epoch_bridge_cluster_refutes] and [ptx_remote_release_cta_refutes],
    analyses/staged/ClusterPremiseRefutes.v: an accepted, settled 2-CTA launch whose read misses a multicast word);
    and [cluster_wf] requires positive layout sizes. H4 stays PROPOSED (review 011): no printer emits [.release.cluster]
    remote arrives, and no litmus isolates H4 (the v3 cluster forms use H5's scopes).

    Gaps, recorded in TRUST_BOUNDARY: the lowering of printed cluster kernels to these lists (validator arms) is not
    written; the validator still refuses remote arrives and multicast loads (#1741).

    Definitions and proofs only; no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge PtxClusterSched PtxClusterPhases PtxClusterWf.
Import ListNotations.

(** ** H0: the cluster launch shape *)
(** [cl_req]: the kernel's required CTAs per cluster ([.reqnctapercluster]); [cl_dim]: the launch's cluster size;
    [cl_block]: the launch's [blockDim.x]; [cl_ran]: the launch ran (a launch the driver refuses has [false]);
    [cl_ranks], [cl_blocks]: the [%cluster_ctarank] and [blockDim.x] each CTA of one cluster observes, in CTA order. *)
Record cluster_launch := mk_cluster_launch {
  cl_req : nat; cl_dim : nat; cl_block : nat; cl_ran : bool; cl_ranks : list nat; cl_blocks : list nat }.
Definition ptx_cluster_launch_shape (total : nat) (device : cluster_launch -> Prop) : Prop :=
  forall o, device o -> cl_req o = 2 -> cl_block o = total -> cl_ran o = true ->
    cl_dim o = 2 /\ cl_ranks o = [0; 1] /\ cl_blocks o = [total; total].

Definition launch_model (o : cluster_launch) : Prop :=
  cl_ran o = true -> cl_dim o = cl_req o /\ cl_ranks o = seq 0 (cl_req o) /\ cl_blocks o = repeat (cl_block o) (cl_req o).
Theorem ptx_cluster_launch_shape_satisfiable : forall total, ptx_cluster_launch_shape total launch_model.
Proof.
  intros total o D R B Ran. destruct (D Ran) as (Dm & Rk & Bl). rewrite R in Dm, Rk, Bl. rewrite B in Bl. auto.
Qed.
(** A device that runs a kernel requiring 2-CTA clusters with clusters of 4 refutes H0. *)
Theorem ptx_cluster_launch_shape_refutes : forall total (device : cluster_launch -> Prop),
  device (mk_cluster_launch 2 4 total true [0; 1; 2; 3] [total; total; total; total]) ->
  ~ ptx_cluster_launch_shape total device.
Proof. intros total device D H. destruct (H _ D eq_refl eq_refl eq_refl) as [E _]. discriminate E. Qed.

(** ** H1: the remote arrive *)
(** One remote arrive of [ra_warps] warp leads of CTA [ra_rank] to the mbarrier at offset [ra_off];
    [ra_before k off] / [ra_after k off]: the pending count of arrivals done on CTA [k]'s mbarrier at [off]. *)
Record ra_obs := mk_ra_obs { ra_rank : nat; ra_off : nat; ra_warps : nat; ra_before : nat -> nat -> nat; ra_after : nat -> nat -> nat }.
Definition ra_effect (o : ra_obs) (k off : nat) : nat :=
  ra_before o k off + (if (k =? 1 - ra_rank o) && (off =? ra_off o) then ra_warps o else 0).
Definition ptx_cluster_remote_arrive (device : ra_obs -> Prop) : Prop :=
  forall o, device o -> ra_rank o < 2 -> forall k off, k < 2 -> ra_after o k off = ra_effect o k off.

Theorem ptx_cluster_remote_arrive_satisfiable :
  ptx_cluster_remote_arrive (fun o => forall k off, ra_after o k off = ra_effect o k off).
Proof. intros o D _ k off _. apply D. Qed.
(** A device that counts the arrivals on the arriving CTA's own mbarrier (what the one-CTA lowering would model:
    [cex_remote_arrive_counted_locally], AsyncOpExamples.v) refutes H1. *)
Definition ra_local : ra_obs := mk_ra_obs 0 0 4 (fun _ _ => 0) (fun k off => if (k =? 0) && (off =? 0) then 4 else 0).
Theorem ptx_cluster_remote_arrive_refutes : forall device, device ra_local -> ~ ptx_cluster_remote_arrive device.
Proof. intros device D H. specialize (H _ D ltac:(cbn; lia) 1 0 ltac:(lia)). cbn in H. discriminate H. Qed.

(** ** H2: the multicast bytes *)
(** One multicast tile load issued by CTA [mc_issuer] with CTA mask [mc_mask] (ranks), [mc_bytes] bytes, mbarrier
    offset [mc_off]; [mc_signalled k off]: the bytes signalled on CTA [k]'s mbarrier at [off];
    [mc_early_done k]: CTA [k]'s phase completed before CTA [k]'s own [expect_tx] for it. *)
Record mc_obs := mk_mc_obs { mc_issuer : nat; mc_mask : list nat; mc_off : nat; mc_bytes : nat;
  mc_signalled : nat -> nat -> nat; mc_early_done : nat -> bool }.
Definition mc_expected (o : mc_obs) (k off : nat) : nat :=
  if nat_in_list k (mc_mask o) && (off =? mc_off o) then mc_bytes o else 0.
Definition ptx_tma_multicast_tx (device : mc_obs -> Prop) : Prop :=
  forall o, device o -> mc_issuer o < 2 -> incl (mc_mask o) [0; 1] -> forall k, k < 2 ->
    (forall off, mc_signalled o k off = mc_expected o k off) /\ mc_early_done o k = false.

Theorem ptx_tma_multicast_tx_satisfiable :
  ptx_tma_multicast_tx (fun o => forall k, (forall off, mc_signalled o k off = mc_expected o k off) /\ mc_early_done o k = false).
Proof. intros o D _ _ k _. apply D. Qed.
(** A device whose [expect_tx] would be met by the issuer's own bytes only (the MC_TX hazard: the peer is not
    signalled) refutes H2. *)
Definition mc_own_only : mc_obs :=
  mk_mc_obs 0 [0; 1] 0 4096 (fun k off => if (k =? 0) && (off =? 0) then 4096 else 0) (fun _ => false).
Theorem ptx_tma_multicast_tx_refutes : forall device, device mc_own_only -> ~ ptx_tma_multicast_tx device.
Proof.
  intros device D H. destruct (H _ D ltac:(cbn; lia) ltac:(intros x I; exact I) 1 ltac:(lia)) as [S _].
  specialize (S 0). cbn in S. discriminate S.
Qed.

(** ** H3: the cluster barrier *)
(** A generation of the cluster barrier in a cluster of 2 CTAs of [cg_threads] threads each: the threads
    [(cta, tid)] that have arrived. [cbd_releases g]: the device released [g]. [cbd_ordered g t u]: every access of
    [t] before its arrival (mbarrier-init fences included) is ordered before every access of [u] after the release,
    whichever CTAs they are in. [cbd_late k]: some access of the peer reached CTA [k]'s shared memory after CTA [k]
    passed its last cluster barrier. *)
Record cbar_gen := mk_cbar_gen { cg_threads : nat; cg_arrived : list (nat * nat) }.
Record cbar_device := mk_cbar_device {
  cbd_releases : cbar_gen -> Prop; cbd_ordered : cbar_gen -> nat * nat -> nat * nat -> Prop; cbd_late : nat -> Prop }.
Definition cbar_all (g : cbar_gen) : Prop :=
  NoDup (cg_arrived g) /\ forall k t, k < 2 -> t < cg_threads g -> In (k, t) (cg_arrived g).
Definition ptx_cluster_barrier (device : cbar_device) : Prop :=
  (forall g, cbd_releases device g -> cbar_all g /\
     forall t u, In t (cg_arrived g) -> In u (cg_arrived g) -> cbd_ordered device g t u) /\
  (forall k, k < 2 -> ~ cbd_late device k).

Theorem ptx_cluster_barrier_satisfiable : ptx_cluster_barrier (mk_cbar_device cbar_all (fun _ _ _ => True) (fun _ => False)).
Proof. split; [intros g R; cbn in *; split; [exact R|auto]|intros k _ F; exact F]. Qed.
(** A device that releases a generation before CTA 1 has arrived (the CLUSTER_INIT hazard) refutes H3. *)
Definition cbar_one_cta : cbar_gen := mk_cbar_gen 1 [(0, 0)].
Theorem ptx_cluster_barrier_refutes : forall device, cbd_releases device cbar_one_cta -> ~ ptx_cluster_barrier device.
Proof.
  intros device R [H _]. destruct (H _ R) as [[_ A] _]. specialize (A 1 0 ltac:(lia) ltac:(cbn; lia)).
  destruct A as [E|[]]. discriminate E.
Qed.
(** A device where the peer reaches CTA 0 after its last cluster barrier (the CLUSTER_EXIT hazard) refutes H3. *)
Theorem ptx_cluster_barrier_exit_refutes : forall device, cbd_late device 0 -> ~ ptx_cluster_barrier device.
Proof. intros device L [_ H]. exact (H 0 ltac:(lia) L). Qed.

(** ** H4 and H5: the bridge over the doubled state *)
(** The scope of the printed remote arrives. *)
Inductive remote_scope := RelCta | RelCluster.

Section Bridge.
Context {V : Type}.
(** [device sc L threads ls tr]: in some launch of a 2-CTA cluster with layout [L], role threads [threads] and the
    role lists [ls] (doubled ids), whose remote arrives have scope [sc] and whose producers wait with
    [.acquire.cluster], the device did the actions of [tr], which stored, copied and read the words [tr] records. [tr]
    keeps each role's program order and the device's synchronisation order. *)
Definition cluster_device := remote_scope -> clayout -> (role_id -> nat) -> list (list epoch_action) -> list (@hw_event V) -> Prop.
Definition cl_progs (ls : list (list epoch_action)) : role_progs := fun r => nth r ls [].
Definition cluster_init (L : clayout) (threads : role_id -> nat) : epoch_state :=
  init_epoch_state (2 * cl_n L) (2 * cl_S L) threads.

Definition cluster_bridge_clause (sc : remote_scope) (device : cluster_device) (c : bridge_clause) : Prop :=
  forall L threads ls tr st' p',
  let st0 := cluster_init L threads in
  device sc L threads ls tr -> length ls = 2 * cl_n L -> cluster_wf L ls ->
  cluster_safe st0 (cl_progs ls) ->
  ((forall r, r < 2 * cl_n L -> cluster_settled (cl_progs ls r)) \/ cluster_phased st0 (cl_progs ls)) ->
  cluster_sched st0 (cl_progs ls) (map ev_act tr) st' p' ->
  trace_observes c st0 assigned0 tr.

Definition cluster_clauses : list bridge_clause :=
  [(SrcTma, RdWgmma); (SrcTma, RdGeneric); (SrcStore, RdGeneric); (SrcStore, RdWgmma)].
(** H4: [.release.cluster] remote arrives. *)
Definition ptx_epoch_bridge_cluster (device : cluster_device) : Prop :=
  forall c, In c cluster_clauses -> cluster_bridge_clause RelCluster device c.
(** H5: the printed [.release.cta] remote arrives, TMA clauses only. *)
Definition ptx_remote_release_cta (device : cluster_device) : Prop :=
  forall c, In c cluster_clauses -> fst c = SrcTma -> cluster_bridge_clause RelCta device c.

(** Both are satisfied by one flat memory (PtxEpochBridge.v, [plain_device]). *)
Definition plain_cluster_device : cluster_device := fun _ L threads ls tr => plain_device (cluster_init L threads) (cl_progs ls) tr.
Lemma plain_cluster_clause : forall sc c, cluster_bridge_clause sc plain_cluster_device c.
Proof.
  intros sc c L threads ls tr st' p' st0 Dev _ _ _ _ _. apply (plain_observes c tr st0 assigned0 (fun _ _ => None)); [|exact Dev].
  intros s src img. unfold st0, cluster_init, in_flight, assigned0. cbn. discriminate.
Qed.
Theorem ptx_epoch_bridge_cluster_satisfiable : ptx_epoch_bridge_cluster plain_cluster_device.
Proof. intros c _. apply plain_cluster_clause. Qed.
Theorem ptx_remote_release_cta_satisfiable : ptx_remote_release_cta plain_cluster_device.
Proof. intros c _ _. apply plain_cluster_clause. Qed.
End Bridge.

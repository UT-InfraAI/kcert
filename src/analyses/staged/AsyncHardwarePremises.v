(** * The staged composites under the PTX synchronisation premises (KCert #1649 PR C)

    Consumers of the premises of spec/target/Ptx*.v (approved 2026-12-07; each file states
    its evidence) for the staged validator and protocol semantics. Every theorem takes the premises it uses
    as explicit hypotheses; nothing here is an axiom, and no existing statement is changed.

    - [async_tma_expect_tx_completes] (P4, [ptx_tma_box_bytes]): for an [mbarrier.arrive.expect_tx] of a program
      accepted by [async_cfg_consistent], whose TMA loads' boxes carry their printed [kcert.box_bytes], the
      mbarrier's transaction count is met exactly when every one of those loads has completed, and the machine's
      expect-tx actions count exactly that many tokens.
    - [async_gpu_barrier_sound] (P1, P2, P5): a [gpu.barrier] the protocol semantics accepts is, on a launch of
      the layout's shape, a generation of barrier 0 with the whole block as its count; once every thread of the
      launch is waiting in it, the device releases it and orders shared memory between every two threads.
    - [async_branch_conds_uniform] (P6): every branch condition of an accepted program is block-uniform.
    - [wgmma_launch_block_x], [cp_async_launch_block_x] (P5): the composites' launches have 384 and 128 threads. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool Sorting.Permutation Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxRoleLayout PtxBarSync PtxGpuBarrier PtxLaunchShape PtxTmaBoxBytes
  PtxUniformBranch.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncWgmmaTwoRingBase AsyncOpConsistency.
Import ListNotations.
Local Open Scope nat_scope.

(** ** P4: expect-tx byte counts *)
Lemma sum_tma_box_bytes_map : forall (box_of : nvvm_op -> tma_box_load) ops,
  (forall op, In op ops -> tb_box_bytes (box_of op) = nvvm_op_tma_box_bytes op) ->
  sum_box_bytes (map box_of ops) = sum_tma_box_bytes ops.
Proof.
  intros box_of ops; induction ops as [|op rest IH]; intros H; [reflexivity|].
  unfold sum_box_bytes, sum_tma_box_bytes in *. cbn [map fold_right].
  rewrite (H op (or_introl eq_refl)), IH by (intros o Ho; apply H; right; exact Ho). reflexivity.
Qed.

Theorem async_tma_expect_tx_completes : forall device, ptx_tma_box_bytes device ->
  forall rs threads uc prog mbar tx bytes ctx blk (box_of : nvvm_op -> tma_box_load) txs done,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmMbarArriveExpectTx mbar tx bytes, ctx, blk) (prog_occs prog) ->
  (forall op, In op (tma_loads_on blk mbar) ->
     tma_box_admitted (box_of op) /\ tb_box_bytes (box_of op) = nvvm_op_tma_box_bytes op) ->
  Forall2 device (map box_of (tma_loads_on blk mbar)) txs ->
  List.length done = List.length (tma_loads_on blk mbar) ->
  (done_bytes done txs = bytes <-> forallb (fun d => d) done = true) /\
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el (ctx_it ctx it) (NvvmMbarArriveExpectTx mbar tx bytes) =
    map (fun r => ActMbarExpectTx r (ix_eval it (mbar_ix rs ctx mbar)) (List.length txs) el) roles.
Proof.
  intros device Premise rs threads uc prog mbar tx bytes ctx blk box_of txs done Hok Hin Hbox Hdev Hlen.
  destruct (lower_expect_tx_from_print _ _ _ _ _ _ _ _ _ Hok Hin) as (_ & Hbytes & Hlower).
  assert (Hadm : Forall tma_box_admitted (map box_of (tma_loads_on blk mbar))).
  { apply Forall_forall. intros b Hb. apply in_map_iff in Hb as [op [<- Hop]]. exact (proj1 (Hbox op Hop)). }
  assert (Hsum : sum_box_bytes (map box_of (tma_loads_on blk mbar)) = bytes).
  { rewrite Hbytes. apply sum_tma_box_bytes_map. intros op Hop. exact (proj2 (Hbox op Hop)). }
  split.
  - rewrite <- Hsum. apply (ptx_tma_expect_tx_completes device Premise); [exact Hadm|exact Hdev|].
    rewrite length_map. exact Hlen.
  - intros roles el it. rewrite Hlower. rewrite <- (Forall2_length Hdev), length_map. reflexivity.
Qed.

(** ** P1, P2, P5: gpu.barrier *)
Theorem async_gpu_barrier_sound : forall device lowered launch,
  ptx_bar_sync_warp_granular device -> ptx_gpu_barrier_is_bar0 lowered ->
  forall st roles site st' o g,
  ptx_launch_shape (es_n_roles st) (es_role_threads st) launch -> launch o ->
  exec_barrier_opt st roles site = Some st' ->
  lowered (lo_block_x o) g -> Permutation (lo_tids o) (bg_arrived g) -> bsd_waiting device g ->
  bg_id g = 0 /\ bg_count g = lo_block_x o /\ bsd_releases device g /\
  (forall t u, In t (lo_tids o) -> In u (lo_tids o) -> bsd_ordered device g t u) /\
  (forall t, In t (bar_thread_ids st roles) <-> In t (lo_tids o)).
Proof.
  intros device lowered launch P1 P2 st roles site st' o g P5 Ho Hexec Hg Harr Hwait.
  destruct (exec_barrier_opt_inv _ _ _ _ Hexec) as [Hroles Hstep]. subst roles.
  pose proof (ptx_launch_block_threads _ _ launch P5 o st Ho eq_refl eq_refl) as Hx.
  destruct (P5 o Ho) as (_ & Hle & _ & _ & Hnd & Htids).
  destruct (ptx_launch_role_partition _ _ launch P5 o Ho) as [Hpart Hcover].
  assert (Same : forall t, In t (bar_thread_ids st (seq 0 (es_n_roles st))) <-> In t (lo_tids o)).
  { intros t. unfold bar_thread_ids, roles_thread_ids. rewrite in_flat_map. split.
    - intros [r [Hr Ht]]. apply in_seq in Hr. exact (Hcover r t ltac:(lia) Ht).
    - intros Ht. destruct (Hpart t Ht) as [r [Hr [Hin _]]]. exists r. split; [apply in_seq; lia|exact Hin]. }
  destruct (bar_sync_step_threads _ _ _ _ _ Hstep) as (Hnd' & _).
  pose proof (Permutation_trans (NoDup_Permutation Hnd' Hnd Same) Harr) as Harr'.
  rewrite Hx in Hg, Hle |- *.
  destruct (ptx_gpu_barrier_step_sound device lowered P1 P2 st st' g Hstep Hle Hg Harr' Hwait) as (Hid & Hc & Hrel & Hord).
  split; [exact Hid|]. split; [exact Hc|]. split; [exact Hrel|]. split; [|exact Same].
  intros t u Ht Hu. apply Hord; apply Same; assumption.
Qed.

(** ** P6: branch conditions *)
Theorem async_branch_conds_uniform : forall uc eval, ptx_block_uniform_branch uc eval ->
  forall rs threads prog, async_cfg_consistent rs threads uc prog = true ->
  forall c, In c (stmt_branch_conds prog) -> forall k t u v w, eval c k t v -> eval c k u w -> v = w.
Proof.
  intros uc eval Premise rs threads prog Hok.
  exact (ptx_block_uniform_branch_incl uc eval Premise _ (async_cfg_consistent_uniform rs threads uc prog Hok)).
Qed.

(** ** P5: the composites' block sizes *)
Theorem wgmma_launch_block_x : forall launch, ptx_launch_shape 3 wgmma_threads launch ->
  forall o, launch o -> lo_block_x o = 384.
Proof. intros launch Premise o Ho. destruct (Premise o Ho) as [Hx _]. rewrite Hx. reflexivity. Qed.
Theorem cp_async_launch_block_x : forall launch, ptx_launch_shape 2 cp_async_threads launch ->
  forall o, launch o -> lo_block_x o = 128.
Proof. intros launch Premise o Ho. destruct (Premise o Ho) as [Hx _]. rewrite Hx. reflexivity. Qed.

(** * Statement-Level Two-Ring WGMMA Kernel ADT & Gate Soundness (KCert #1706 Wave 3 Slice 4)

    Bridges typed [async_mlir_stmt] two-ring producer/consumer kernels to
    [TwoRingKnow.tr_program_sound_one_cta] (1-CTA, [bridge_safe /\ thread_phased]) and
    [TwoRingKnow.tr_program_sound_cluster] (2-CTA cluster,
    [cluster_wf /\ cluster_safe /\ cluster_phased_mc /\ phase-soundness]).

    Covers all 7 modes of [emit/WgmmaWideGemmPrinter.v] (NN/TN [wide], [wide-pair],
    [wide-n128], [wide-n128-store], [wide-split], 2-CTA cluster [wide-n128-multicast],
    2-CTA cluster [wide-n128-multicast-store]) and [core/WgmmaWidePointwiseFusion.v]
    ([wide_pointwise]).

    Canonical local buffer layout matching [TwoRingDef.tr_params] 1-to-1:
    - [0]: rawA (depth [SR], base [0]);
    - [1]: rawB0 (depth [SR], base [SR]); [2]: logical rawB1 peer half (depth [SR], base [2*SR]);
    - [3], [4]: opA0, opA1 (depth [OP], bases [3*SR], [3*SR + OP]);
    - [5]: opB (depth [OP], base [3*SR + 2*OP]); [6]: logical opB1 upper half (depth [OP], base [3*SR + 3*OP]);
    - [7..10]: voteA0, voteB0, voteA1, voteB1 (depth [2], bases [3*SR + 4*OP + {0,2,4,6}]);
    - [11], [12]: bulk0, bulk1 (depth [1], bases [3*SR + 4*OP + {8,9}]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat NArith.BinNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge
  PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel PhasedRingDef AsyncWgmmaPhasedKernel AsyncWgmmaPhasedExt ClusterShift
  ClusterLower ClusterPhaseSoundMc TwoRingDef TwoRingSafe TwoRingKnow.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** 1. Sequence helper lemmas *)

Section TrExt.
  Lemma flat_map_seq_shift : forall {A : Type} (f : nat -> list A) base len,
    flat_map (fun i => f (base + i)) (seq 0 len) = flat_map f (seq base len).
  Proof.
    intros A f base len; revert base; induction len as [|len IH]; intro base; [reflexivity|].
    cbn [seq flat_map]; rewrite Nat.add_0_r; f_equal.
    rewrite <- seq_shift, flat_map_concat_map, map_map, <- flat_map_concat_map, <- (IH (S base)).
    apply flat_map_ext; intro i; f_equal; lia.
  Qed.

  Lemma flat_map_seq_mul : forall {A : Type} (f : nat -> list A) T C,
    flat_map (fun t => flat_map (fun ck => f (t * C + ck)) (seq 0 C)) (seq 0 T) =
    flat_map f (seq 0 (T * C)).
  Proof.
    intros A f T C; induction T as [|T IH]; [reflexivity|].
    replace (S T) with (T + 1) by lia.
    replace ((T + 1) * C) with (T * C + C) by lia.
    rewrite !seq_app, !flat_map_app, IH; cbn [seq flat_map]; rewrite app_nil_r; f_equal.
    rewrite Nat.add_0_l, flat_map_seq_shift; reflexivity.
  Qed.
End TrExt.

(** ** 2. Two-Ring Kernel ADT *)

Inductive trk_epi_stmt : Type :=
| TkEpiSc (s : async_mlir_stmt)
| TkEpiBulk (pre : async_mlir_stmt) (slead : string) (bid bcnt : string)
            (wr_pre : async_mlir_stmt) (store_op : nvvm_op)
            (bulk_op : nvvm_op) (post : async_mlir_stmt).

(** A consumer rounding step writes one operand buffer ([opA_c] or [opB_c]),
    either unconditionally or via a vector/scalar [AsyncBranchIfV] dispatch. *)
Inductive trk_round_step : Type :=
| TkRoundDirect (pre : async_mlir_stmt) (wr_op : nvvm_op)
| TkRoundBranch (cond : string) (res : list br_res)
                (vec_pre : async_mlir_stmt) (vec_wr : nvvm_op)
                (sc_pre : async_mlir_stmt) (sc_wr : nvvm_op).

(** Unified consumer body record (shared across consumers [0] and [1] under
    [AsyncRoleIf is_cons [0; 1] false], with per-consumer vote/epilogue dispatch
    via [AsyncRoleIf is_c0 [0] false] after the K-loop). *)
Record trk_cons_rec : Type := mk_trk_cons_rec {
  trc_ctiv : string;
  trc_tC : string;
  trc_grp_iv : string;
  trc_grp_step : string;
  trc_grp_accs : list loop_arg;
  trc_grp_pre : async_mlir_stmt;
  trc_grp_end : string;
  trc_grp_g : string;
  trc_ck : string;
  trc_cg : string;
  trc_tt : string;
  trc_cons_par : string;
  trc_arr_tok : string;
  trc_rem_tag : string;
  trc_pre : async_mlir_stmt;
  trc_tile_pre : async_mlir_stmt;
  trc_accs : list loop_arg;
  trc_chunk_pre : async_mlir_stmt;
  trc_after_w1 : async_mlir_stmt;
  trc_round_a : trk_round_step;
  trc_round_b : trk_round_step;
  trc_rd_post : async_mlir_stmt;
  trc_pre_wg : async_mlir_stmt;
  trc_iss : async_mlir_stmt;
  trc_post_wg : async_mlir_stmt;
  trc_promo : async_mlir_stmt;
  trc_vote_pre : async_mlir_stmt;
  trc_vote_ga : string;
  trc_vote_gb : string;
  trc_vote_vall : nat -> string;
  trc_vote_post : nat -> async_mlir_stmt;
  trc_epi : nat -> list trk_epi_stmt;
  trc_post_slead : nat -> string;
  trc_post : async_mlir_stmt
}.

Record trkernel : Type := mk_trkernel {
  trk_init : async_mlir_stmt;
  trk_init_lead : string;
  trk_init_one : string;
  trk_init_cons : string;
  trk_is_cons : string;
  trk_is_c0 : string;
  trk_prod_lead : string;
  trk_bar1_id : string;
  trk_bar1_cnt : string;
  trk_prod_regs : nat;
  trk_cons_regs : nat;
  trk_ptiv : string;
  trk_mt : string;
  trk_tC_p : string;
  trk_total_c : string;
  trk_sr_up : string;
  trk_pk : string;
  trk_pd : string;
  trk_pg : string;
  trk_pdg : string;
  trk_chunks : string;
  trk_ticks : string;
  trk_prod_par : string;
  trk_tail_par : string;
  trk_warp_mask : string;
  trk_warp_lead : string;
  trk_other_rank : string;
  trk_tx_ssa : string;
  trk_tx_bytes : nat;
  (* Producer *)
  trk_prod_pre : async_mlir_stmt;
  trk_prod_tile_pre : async_mlir_stmt;
  trk_prod_chunk_pre : async_mlir_stmt;
  trk_prod_chunk_mid : async_mlir_stmt;
  trk_prod_tma_a : nvvm_op;
  trk_prod_tma_b : nvvm_op;
  trk_prod_chunk_post : async_mlir_stmt;
  trk_prod_tail_pre : async_mlir_stmt;
  trk_prod_tail_post : async_mlir_stmt;
  trk_prod_post : async_mlir_stmt;
  (* Unified consumer arm (consumers 0 and 1) *)
  trk_cons : trk_cons_rec
}.

Section TrkStmt.
  Variable clustered : bool.
  Variables SR OP : nat.
  Variables split store : bool.

  Definition trk_round_to_async (st : trk_round_step) : async_mlir_stmt :=
    match st with
    | TkRoundDirect pre wr => AsyncSeq pre (AsyncNvvm wr)
    | TkRoundBranch cond res vp vw sp sw =>
        AsyncBranchIfV cond res (AsyncSeq vp (AsyncNvvm vw)) (AsyncSeq sp (AsyncNvvm sw))
    end.

  Definition trk_epi_stmt_to_async (c : nat) (it : trk_epi_stmt) : async_mlir_stmt :=
    let bar_id := 2 + c in
    match it with
    | TkEpiSc s => s
    | TkEpiBulk pre slead bid bcnt wr_pre store_op bulk_op post =>
        async_seq
          [pre;
           AsyncRoleIf slead [c] true (AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 true)) None;
           AsyncNvvm (NvvmNamedBarrier bid bcnt bar_id 128);
           wr_pre;
           AsyncNvvm store_op;
           AsyncNvvm (NvvmFenceProxyAsync "cta"%string);
           AsyncNvvm (NvvmNamedBarrier bid bcnt bar_id 128);
           AsyncRoleIf slead [c] true
             (AsyncSeq (AsyncNvvm bulk_op) (AsyncNvvm NvvmCpAsyncBulkCommitGroup)) None;
           post]
    end.

  Definition trk_epi_list_to_async (c : nat) (its : list trk_epi_stmt) : async_mlir_stmt :=
    async_seq (map (trk_epi_stmt_to_async c) its).

  Definition trk_mbar_inits (k : trkernel) : async_mlir_stmt :=
    AsyncRoleIf (trk_init_lead k) [2] true
      (AsyncSeq
         (async_seq (flat_map (fun r =>
            [AsyncNvvm (NvvmMbarInit (mk_mbar_ref r) (trk_init_one k) 1);
             AsyncNvvm (NvvmMbarInit (mk_mbar_ref (SR + r)) (trk_init_cons k) (if clustered then 264 else 256))])
            (seq 0 SR)))
         (AsyncNvvm NvvmFenceMbarInit))
      None.

  Definition trk_prod_chunk (k : trkernel) : async_mlir_stmt :=
    AsyncSeq (trk_prod_chunk_pre k)
      (AsyncSeq
         (AsyncRoleIf (trk_prod_lead k) [2] true
            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref SR) (trk_prod_par k) (trk_ticks k))) None)
         (AsyncSeq (trk_prod_chunk_mid k)
            (AsyncSeq
               (AsyncRoleIf (trk_prod_lead k) [2] true
                  (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (trk_tx_ssa k) (trk_tx_bytes k)))
                     (AsyncSeq (AsyncNvvm (trk_prod_tma_a k)) (AsyncNvvm (trk_prod_tma_b k)))) None)
               (trk_prod_chunk_post k)))).

  Definition trk_prod_arm (k : trkernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (trk_prod_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "decrease"%string (trk_prod_regs k)))
      (AsyncSeq (trk_prod_pre k)
         (AsyncSeq
            (AsyncFor (trk_ptiv k) "%c0"%string (trk_mt k) "%c1"%string []
               (AsyncSeq (trk_prod_tile_pre k)
                  (AsyncFor (trk_pk k) "%c0"%string (trk_chunks k) "%c1"%string
                     [LaCounter (trk_pg k) (trk_tC_p k)]
                     (trk_prod_chunk k))))
            (AsyncSeq
               (AsyncFor (trk_pd k) "%c0"%string (trk_sr_up k) "%c1"%string
                  [LaCounter (trk_pdg k) (trk_total_c k)]
                  (AsyncSeq (trk_prod_tail_pre k)
                     (AsyncSeq
                        (AsyncRoleIf (trk_prod_lead k) [2] true
                           (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref SR) (trk_tail_par k) (trk_ticks k))) None)
                        (trk_prod_tail_post k))))
               (trk_prod_post k)))).

  Definition trk_cons_chunk (k : trkernel) : async_mlir_stmt :=
    let cr := trk_cons k in
    AsyncSeq (trc_chunk_pre cr)
      (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 1))
         (AsyncSeq (if negb split then AsyncNvvm (NvvmNamedBarrier (trk_bar1_id k) (trk_bar1_cnt k) 1 256) else AsyncSkip)
            (AsyncSeq (trc_after_w1 cr)
               (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (trc_cons_par cr) (trk_ticks k)))
                  (AsyncSeq (trk_round_to_async (trc_round_a cr))
                     (AsyncSeq (trk_round_to_async (trc_round_b cr))
                        (AsyncSeq (trc_rd_post cr)
                           (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync "cta"%string))
                              (AsyncSeq (AsyncNvvm (NvvmMbarArrive (trc_arr_tok cr) (mk_mbar_ref SR) None))
                                 (AsyncSeq (if clustered then
                                              AsyncNvvm (NvvmMbarArriveRemoteWarps (trc_rem_tag cr) (mk_mbar_ref SR) 0
                                                           (trk_warp_mask k) (trk_warp_lead k) (trk_other_rank k))
                                            else AsyncSkip)
                                    (AsyncSeq (AsyncNvvm (NvvmNamedBarrier (trk_bar1_id k) (trk_bar1_cnt k) 1 256))
                                       (AsyncSeq (trc_pre_wg cr)
                                          (AsyncSeq (AsyncNvvm NvvmWgmmaFenceAligned)
                                             (AsyncSeq (trc_iss cr)
                                                (AsyncSeq (AsyncNvvm NvvmWgmmaCommitGroup)
                                                   (trc_post_wg cr)))))))))))))))).

  Definition trk_vote_for (k : trkernel) (c : nat) : async_mlir_stmt :=
    let cr := trk_cons k in
    let va := mk_smem_slot_ref (7 + 2 * c) 0 in
    let vb := mk_smem_slot_ref (8 + 2 * c) 0 in
    let ta := if Nat.eqb c 0 then "%tr_va0"%string else "%tr_va1"%string in
    let tb := if Nat.eqb c 0 then "%tr_vb0"%string else "%tr_vb1"%string in
    AsyncSeq (AsyncNvvm (NvvmVoteStore ta va 4 (trc_vote_ga cr)))
      (AsyncNvvm (NvvmVoteStore tb vb 4 (trc_vote_gb cr))).

  Definition trk_vote_read_for (k : trkernel) (c : nat) : async_mlir_stmt :=
    let cr := trk_cons k in
    let va := mk_smem_slot_ref (7 + 2 * c) 0 in
    let vb0 := mk_smem_slot_ref 8 0 in
    let vb1 := mk_smem_slot_ref 10 0 in
    AsyncNvvm (NvvmVoteRead (trc_vote_vall cr c) [(va, 4); (vb0, 4); (vb1, 4)]).

  Definition trk_cons_tile (k : trkernel) : async_mlir_stmt :=
    let cr := trk_cons k in
    AsyncSeq (trc_tile_pre cr)
      (AsyncSeq
         (if split then
            AsyncFor (trc_grp_iv cr) "%c0"%string (trc_grp_step cr) "%c1"%string
              (trc_grp_accs cr)
              (AsyncSeq (trc_grp_pre cr)
                 (AsyncSeq
                    (AsyncFor (trc_ck cr) "%c0"%string (trc_grp_end cr) "%c1"%string
                       (LaCounter (trc_cg cr) (trc_grp_g cr) :: trc_accs cr)
                       (trk_cons_chunk k))
                    (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0)) (trc_promo cr))))
          else
            AsyncSeq
              (AsyncFor (trc_ck cr) "%c0"%string (trk_chunks k) "%c1"%string
                 (LaCounter (trc_cg cr) (trc_tC cr) :: trc_accs cr)
                 (trk_cons_chunk k))
              (AsyncNvvm (NvvmWgmmaWaitGroup 0)))
         (AsyncSeq (trc_vote_pre cr)
            (AsyncSeq
               (AsyncRoleIf (trk_is_c0 k) [0] false (trk_vote_for k 0) (Some (trk_vote_for k 1)))
               (AsyncSeq (AsyncNvvm (NvvmNamedBarrier (trk_bar1_id k) (trk_bar1_cnt k) 1 256))
                  (AsyncRoleIf (trk_is_c0 k) [0] false
                     (AsyncSeq (trk_vote_read_for k 0)
                        (AsyncSeq (trc_vote_post cr 0)
                           (trk_epi_list_to_async 0 (trc_epi cr 0))))
                     (Some (AsyncSeq (trk_vote_read_for k 1)
                              (AsyncSeq (trc_vote_post cr 1)
                                 (trk_epi_list_to_async 1 (trc_epi cr 1)))))))))).

  Definition trk_cons_arm (k : trkernel) : async_mlir_stmt :=
    let cr := trk_cons k in
    AsyncSeq (if Nat.eqb (trk_cons_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "increase"%string (trk_cons_regs k)))
      (AsyncSeq (trc_pre cr)
         (AsyncSeq
            (AsyncFor (trc_ctiv cr) "%c0"%string (trk_mt k) "%c1"%string
               [LaCounter (trc_tt cr) "%c0"%string]
               (trk_cons_tile k))
            (AsyncSeq
               (if store then
                  AsyncRoleIf (trk_is_c0 k) [0] false
                    (AsyncRoleIf (trc_post_slead cr 0) [0] true
                       (AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 false)) None)
                    (Some (AsyncRoleIf (trc_post_slead cr 1) [1] true
                             (AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 false)) None))
                else AsyncSkip)
               (trc_post cr)))).

  Definition trk_prog (k : trkernel) : async_mlir_stmt :=
    AsyncSeq (trk_init k)
      (AsyncSeq (trk_mbar_inits k)
         (AsyncSeq (AsyncBarrier 0%N)
            (AsyncSeq (if clustered then AsyncNvvm NvvmClusterSync else AsyncSkip)
               (AsyncSeq (AsyncRoleIf (trk_is_cons k) [0; 1] false (trk_cons_arm k) (Some (trk_prod_arm k)))
                  (if clustered then AsyncNvvm NvvmClusterSync else AsyncSkip))))).
End TrkStmt.

(** ** 3. Decidable Checkers, Trace Projection, and Soundness via [TwoRingKnow] *)

Section TrkCheck.
  Variable rs : ring_spec.
  Variable clustered : bool.
  Variables SR OP : nat.
  Variables split store : bool.
  Variable AR : list reg_id.

  Definition trk_tp : tr_params := mk_tr_params clustered SR OP split store AR.
  Definition trk_cfg : async_check_cfg := ring_spec_cfg rs.

  Definition trk_sh (k : nat) (a : epoch_action) : epoch_action :=
    sh_act tr_n_roles_cta (tr_S trk_tp) (tr_n_mbars_cta trk_tp) tr_n_bars_cta k a.

  Definition trk_mc_slot (k : nat) (r : smem_slot_ref) (it : nat) : slot_id :=
    let b := if (ssr_buf r =? 1) && negb (k =? 0) then 2 else ssr_buf r in
    rs_slot_base rs b + (it + ssr_stage r) mod SR.

  Definition trk_cs (mask_ssa : string) (peer_legs peer_bytes : mbar_id -> nat) : cluster_spec :=
    mk_cluster_spec rs (tr_layout trk_tp) mask_ssa trk_mc_slot peer_legs peer_bytes.

  Definition trk_lay_okb : bool :=
    (2 <=? SR) &&
    Nat.eqb OP (if split then 3 else 2) &&
    nat_list_eqb (rs_roles rs) [0; 1; 2] &&
    Nat.eqb (rs_num_stages rs) SR &&
    Nat.eqb (rs_mbar_depth rs) SR &&
    rs_parity_phased rs &&
    negb (rs_parity_flip rs 0) && rs_parity_flip rs SR &&
    Nat.eqb (rs_slot_depth rs 0) SR && Nat.eqb (rs_slot_base rs 0) 0 &&
    Nat.eqb (rs_slot_depth rs 1) SR && Nat.eqb (rs_slot_base rs 1) SR &&
    Nat.eqb (rs_slot_depth rs 2) SR && Nat.eqb (rs_slot_base rs 2) (2 * SR) &&
    Nat.eqb (rs_slot_depth rs 3) OP && Nat.eqb (rs_slot_base rs 3) (3 * SR) &&
    Nat.eqb (rs_slot_depth rs 4) OP && Nat.eqb (rs_slot_base rs 4) (3 * SR + OP) &&
    Nat.eqb (rs_slot_depth rs 5) OP && Nat.eqb (rs_slot_base rs 5) (3 * SR + 2 * OP) &&
    Nat.eqb (rs_slot_depth rs 6) OP && Nat.eqb (rs_slot_base rs 6) (3 * SR + 3 * OP) &&
    Nat.eqb (rs_slot_depth rs 7) 2 && Nat.eqb (rs_slot_base rs 7) (3 * SR + 4 * OP) &&
    Nat.eqb (rs_slot_depth rs 8) 2 && Nat.eqb (rs_slot_base rs 8) (3 * SR + 4 * OP + 2) &&
    Nat.eqb (rs_slot_depth rs 9) 2 && Nat.eqb (rs_slot_base rs 9) (3 * SR + 4 * OP + 4) &&
    Nat.eqb (rs_slot_depth rs 10) 2 && Nat.eqb (rs_slot_base rs 10) (3 * SR + 4 * OP + 6) &&
    Nat.eqb (rs_slot_depth rs 11) 1 && Nat.eqb (rs_slot_base rs 11) (3 * SR + 4 * OP + 8) &&
    Nat.eqb (rs_slot_depth rs 12) 1 && Nat.eqb (rs_slot_base rs 12) (3 * SR + 4 * OP + 9) &&
    forallb (fun r => Nat.eqb (rs_tokens rs r) (if clustered then 3 else 2)) (seq 0 SR).

  Definition trk_no_ar (l : list nat) : bool := forallb (fun r => negb (nat_in_list r AR)) l.

  Fixpoint trk_sc_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip | AsyncPrim _ => true
    | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _) | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
    | AsyncNvvm (NvvmGlobalAligned16 _ _ _ _ _)
    | AsyncNvvm (NvvmTmapPtr _ _) | AsyncNvvm (NvvmSmemDescSw128 _ _ _ _)
    | AsyncNvvm (NvvmWgmmaAccZero _ _ _) | AsyncNvvm (NvvmWgmmaAccRead _ _ _ _ _)
    | AsyncNvvm (NvvmShflSyncBfly _ _ _ _ _) | AsyncNvvm (NvvmShflSyncIdx _ _ _ _ _)
    | AsyncNvvm (NvvmHwEx2Approx _ _) | AsyncNvvm (NvvmHwRcpApprox _ _)
    | AsyncNvvm (NvvmHwTanhApprox _ _) | AsyncNvvm (NvvmHwRsqrtApprox _ _)
    | AsyncNvvm (NvvmClusterCtaRankReg _) => true
    | AsyncSeq x y => trk_sc_okb x && trk_sc_okb y
    | AsyncLocalIf _ x => trk_sc_okb x
    | AsyncBranchIf _ x eo => trk_sc_okb x && match eo with Some y => trk_sc_okb y | None => true end
    | AsyncBranchIfV _ _ x y => trk_sc_okb x && trk_sc_okb y
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) ia && trk_sc_okb b
    | _ => false
    end.

  Fixpoint trk_scx_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSkip => true
    | AsyncPrim p =>
        trk_no_ar (map fst (primitive_operands p)) && trk_no_ar (map fst (primitive_results p))
    | AsyncNvvm (NvvmGlobalPtr dst mref _ _ off) => trk_no_ar [mref; off; dst]
    | AsyncNvvm (NvvmGlobalVecStore _ vals mref _ _ ix _) => trk_no_ar (vals ++ [mref; ix])
    | AsyncNvvm (NvvmGlobalAligned16 _ dst mref _ _) => trk_no_ar [mref; dst]
    | AsyncNvvm (NvvmTmapPtr dst mref) => trk_no_ar [mref; dst]
    | AsyncNvvm (NvvmSmemDescSw128 dst _ off _) => trk_no_ar [off; dst]
    | AsyncNvvm (NvvmShflSyncBfly dst mask val off cl)
    | AsyncNvvm (NvvmShflSyncIdx dst mask val off cl) => trk_no_ar [mask; val; off; cl; dst]
    | AsyncNvvm (NvvmHwEx2Approx dst src) | AsyncNvvm (NvvmHwRcpApprox dst src)
    | AsyncNvvm (NvvmHwTanhApprox dst src) | AsyncNvvm (NvvmHwRsqrtApprox dst src) => trk_no_ar [src; dst]
    | AsyncNvvm (NvvmClusterCtaRankReg dst) => trk_no_ar [dst]
    | AsyncSeq x y => trk_scx_okb x && trk_scx_okb y
    | AsyncLocalIf _ x => trk_scx_okb x
    | AsyncBranchIf _ x eo => trk_scx_okb x && match eo with Some y => trk_scx_okb y | None => true end
    | AsyncBranchIfV _ r x y =>
        trk_scx_okb x && trk_scx_okb y && trk_no_ar (map br_then r ++ map br_else r ++ map br_out r)
    | AsyncFor _ _ _ _ ia b =>
        forallb (fun a => match a with LaAcc arg init nx out _ => trk_no_ar [arg; init; nx; out] | _ => false end) ia && trk_scx_okb b
    | _ => false
    end.

  (** Raw stage read checker: allows [trk_scx_okb] plus [NvvmSmemLoadAt]/[NvvmSmemLoadVec4At] on raw buffers [0, 1]. *)
  Definition trk_raw_ref_okb (r : smem_slot_ref) : bool :=
    Nat.eqb (ssr_stage r) 0 && ((ssr_buf r =? 0) || (ssr_buf r =? 1)).

  Fixpoint trk_rd_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSeq x y => trk_rd_okb x && trk_rd_okb y
    | AsyncLocalIf _ x => trk_rd_okb x
    | AsyncBranchIf _ x eo => trk_rd_okb x && match eo with Some y => trk_rd_okb y | None => true end
    | AsyncBranchIfV _ r x y =>
        trk_rd_okb x && trk_rd_okb y && trk_no_ar (map br_then r ++ map br_else r ++ map br_out r)
    | AsyncNvvm (NvvmSmemLoadAt _ dst sr _) => trk_raw_ref_okb sr && trk_no_ar [dst]
    | AsyncNvvm (NvvmSmemLoadVec4At _ d0 d1 d2 d3 sr _) => trk_raw_ref_okb sr && trk_no_ar [d0; d1; d2; d3]
    | _ => trk_scx_okb s
    end.

  (** Operand write op checker: [NvvmSmemStoreN], [NvvmSmemStoreVec4N], or [NvvmSmemStoreCondN] on [buf_id] stage 0, no AR reads. *)
  Definition trk_op_wr_okb (buf_id : nat) (op : nvvm_op) : bool :=
    match op with
    | NvvmSmemStoreN _ sr w0 ws =>
        Nat.eqb (ssr_buf sr) buf_id && Nat.eqb (ssr_stage sr) 0 &&
        trk_no_ar (map fst (smem_store_words w0 ws))
    | NvvmSmemStoreVec4N _ sr w0 ws =>
        Nat.eqb (ssr_buf sr) buf_id && Nat.eqb (ssr_stage sr) 0 &&
        forallb (fun x => let '(v0, v1, v2, v3) := fst x in trk_no_ar [v0; v1; v2; v3]) (w0 :: ws)
    | NvvmSmemStoreCondN _ cond sr w0 ws =>
        Nat.eqb (ssr_buf sr) buf_id && Nat.eqb (ssr_stage sr) 0 &&
        trk_no_ar (cond :: map fst (smem_store_words w0 ws))
    | _ => false
    end.

  Definition trk_round_step_okb (buf_id : nat) (st : trk_round_step) : bool :=
    match st with
    | TkRoundDirect pre wr => trk_rd_okb pre && trk_op_wr_okb buf_id wr
    | TkRoundBranch _ res vp vw sp sw =>
        trk_no_ar (map br_then res ++ map br_else res ++ map br_out res) &&
        trk_rd_okb vp && trk_op_wr_okb buf_id vw &&
        trk_rd_okb sp && trk_op_wr_okb buf_id sw
    end.

  (** Unified consumer WGMMA issue checker: [sa = (3, 0)], [sb = (5, 0)], acc in [AR]. *)
  Fixpoint trk_iss_okb (s : async_mlir_stmt) : bool :=
    match s with
    | AsyncSeq x y => trk_iss_okb x && trk_iss_okb y
    | AsyncNvvm (NvvmWgmmaMmaAsyncDesc acc da db sa sb _ _ _ _ _ _) =>
        Nat.eqb (ssr_buf sa) 3 && Nat.eqb (ssr_stage sa) 0 &&
        Nat.eqb (ssr_buf sb) 5 && Nat.eqb (ssr_stage sb) 0 &&
        nat_in_list (arr_reg_group acc) AR && trk_no_ar [da; db]
    | _ => trk_scx_okb s
    end.

  (** Producer TMA op checkers: A is local buf 0; B is local buf 1 (1-CTA) or multicast buf 1 (2-CTA). *)
  Definition trk_tma_a_okb (op : nvvm_op) : bool :=
    match op with
    | NvvmCpAsyncBulkTensorLoad r _ m _ None _
    | NvvmCpAsyncBulkTensorLoadOff _ r _ _ m _ None _ =>
        Nat.eqb (ssr_buf r) 0 && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
    | _ => false
    end.

  Definition trk_tma_b_okb (op : nvvm_op) : bool :=
    if clustered then
      match op with
      | NvvmCpAsyncBulkTensorLoad r _ m _ (Some _) _
      | NvvmCpAsyncBulkTensorLoadOff _ r _ _ m _ (Some _) _ =>
          Nat.eqb (ssr_buf r) 1 && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
      | _ => false
      end
    else
      match op with
      | NvvmCpAsyncBulkTensorLoad r _ m _ None _
      | NvvmCpAsyncBulkTensorLoadOff _ r _ _ m _ None _ =>
          Nat.eqb (ssr_buf r) 1 && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) 0
      | _ => false
      end.

  Definition trk_epi_item_okb (c : nat) (it : trk_epi_stmt) : bool :=
    match it with
    | TkEpiSc s => trk_sc_okb s
    | TkEpiBulk pre _ _ _ wr_pre store_op bulk_op post =>
        store && trk_sc_okb pre && trk_sc_okb wr_pre && trk_sc_okb post &&
        match store_op, bulk_op with
        | NvvmSmemStoreN _ sr _ _, NvvmCpAsyncBulkTensorStore _ br _
        | NvvmSmemStoreVec2N _ sr _ _, NvvmCpAsyncBulkTensorStore _ br _ =>
            Nat.eqb (ssr_buf sr) (11 + c) && Nat.eqb (ssr_stage sr) 0 &&
            Nat.eqb (ssr_buf br) (11 + c) && Nat.eqb (ssr_stage br) 0
        | _, _ => false
        end
    end.

  Definition trk_cons_okb (cr : trk_cons_rec) : bool :=
    trk_sc_okb (trc_pre cr) &&
    trk_sc_okb (trc_tile_pre cr) &&
    trk_scx_okb (trc_grp_pre cr) &&
    trk_scx_okb (trc_chunk_pre cr) &&
    trk_scx_okb (trc_after_w1 cr) &&
    trk_round_step_okb 3 (trc_round_a cr) &&
    trk_round_step_okb 5 (trc_round_b cr) &&
    trk_rd_okb (trc_rd_post cr) &&
    trk_scx_okb (trc_pre_wg cr) &&
    trk_iss_okb (trc_iss cr) &&
    trk_scx_okb (trc_post_wg cr) &&
    trk_sc_okb (trc_promo cr) &&
    trk_sc_okb (trc_vote_pre cr) &&
    trk_sc_okb (trc_vote_post cr 0) &&
    trk_sc_okb (trc_vote_post cr 1) &&
    forallb (trk_epi_item_okb 0) (trc_epi cr 0) &&
    forallb (trk_epi_item_okb 1) (trc_epi cr 1) &&
    trk_sc_okb (trc_post cr).

  Definition trk_okb (k : trkernel) : bool :=
    trk_lay_okb &&
    trk_sc_okb (trk_init k) &&
    trk_sc_okb (trk_prod_pre k) &&
    trk_sc_okb (trk_prod_tile_pre k) &&
    trk_sc_okb (trk_prod_chunk_pre k) &&
    trk_sc_okb (trk_prod_chunk_mid k) &&
    trk_tma_a_okb (trk_prod_tma_a k) &&
    trk_tma_b_okb (trk_prod_tma_b k) &&
    trk_sc_okb (trk_prod_chunk_post k) &&
    trk_sc_okb (trk_prod_tail_pre k) &&
    trk_sc_okb (trk_prod_tail_post k) &&
    trk_sc_okb (trk_prod_post k) &&
    trk_cons_okb (trk_cons k).

  (** ** 4. Trace Projection (1-CTA and 2-CTA Doubled-ID) *)

  Section Trace.
    Variable bo : list nat -> bool.
    Variable tc : list nat -> nat.
    Variables T C : nat.

    Definition trk_str (k lr : nat) (el : bool) (it : nat) (p : list nat) (s : async_mlir_stmt)
        : list epoch_action :=
      map (trk_sh k) (stmt_trace (fun _ => 128) bo tc trk_cfg [lr] el it p s).

    (** Lowering of a consumer rounding write op onto logical slot [tr_opA_loc]/[tr_opB_loc]. *)
    Definition trk_op_wr_reads (k c : nat) (op : nvvm_op) : list epoch_action :=
      let rid := tr_role k c in
      match op with
      | NvvmSmemStoreN _ _ w0 ws => map (ActScalarRegRead rid) (map fst (smem_store_words w0 ws))
      | NvvmSmemStoreVec4N _ _ w0 ws =>
          flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
            [ActScalarRegRead rid v0; ActScalarRegRead rid v1; ActScalarRegRead rid v2; ActScalarRegRead rid v3]) (w0 :: ws)
      | NvvmSmemStoreCondN _ cond _ w0 ws =>
          ActScalarRegRead rid cond :: map (ActScalarRegRead rid) (map fst (smem_store_words w0 ws))
      | _ => []
      end.

    Definition trk_round_pre_acts (k c g : nat) (p : list nat) (st : trk_round_step) : list epoch_action :=
      match st with
      | TkRoundDirect pre wr => trk_str k c false g (p ++ [0]) pre ++ trk_op_wr_reads k c wr
      | TkRoundBranch _ res vp vw sp sw =>
          if bo p then
            trk_str k c false g (p ++ [0; 0]) vp ++ trk_op_wr_reads k c vw ++
            flat_map (fun x => [ActScalarRegRead (tr_role k c) (br_then x); ActScalarRegWrite (tr_role k c) (br_out x)]) res
          else
            trk_str k c false g (p ++ [1; 0]) sp ++ trk_op_wr_reads k c sw ++
            flat_map (fun x => [ActScalarRegRead (tr_role k c) (br_else x); ActScalarRegWrite (tr_role k c) (br_out x)]) res
      end.

    (** Note: [br_res] copies in [AsyncBranchIfV] happen right after the write op, so place them in [post] (pure scx). *)
    Definition trk_round_pre_only (k c g : nat) (p : list nat) (st : trk_round_step) : list epoch_action :=
      match st with
      | TkRoundDirect pre wr => trk_str k c false g (p ++ [0]) pre ++ trk_op_wr_reads k c wr
      | TkRoundBranch _ _ vp vw sp sw =>
          if bo p then trk_str k c false g (p ++ [0; 0]) vp ++ trk_op_wr_reads k c vw
          else trk_str k c false g (p ++ [1; 0]) sp ++ trk_op_wr_reads k c sw
      end.

    Definition trk_round_post_only (k c : nat) (p : list nat) (st : trk_round_step) : list epoch_action :=
      match st with
      | TkRoundDirect _ _ => []
      | TkRoundBranch _ res _ _ _ _ =>
          if bo p then
            flat_map (fun x => [ActScalarRegRead (tr_role k c) (br_then x); ActScalarRegWrite (tr_role k c) (br_out x)]) res
          else
            flat_map (fun x => [ActScalarRegRead (tr_role k c) (br_else x); ActScalarRegWrite (tr_role k c) (br_out x)]) res
      end.

    Definition trk_round_step_trace (k c g : nat) (loc_slot : slot_id) (p : list nat) (st : trk_round_step)
        : list epoch_action :=
      trk_round_pre_only k c g p st ++ [ActGenericWrite (tr_role k c) (tr_slot trk_tp k loc_slot)] ++
      trk_round_post_only k c p st.

    (** Consumer WGMMA issue trace: [NvvmWgmmaMmaAsyncDesc] on [(3+c, 5)] projects to [tr_op_wgmma_slots]. *)
    Fixpoint trk_iss_trace (k c g : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
      let rid := tr_role k c in
      match s with
      | AsyncSeq x y => trk_iss_trace k c g (p ++ [0]) x ++ trk_iss_trace k c g (p ++ [1]) y
      | AsyncNvvm (NvvmWgmmaMmaAsyncDesc acc da db _ _ _ _ _ _ _ _) =>
          [ActScalarRegRead rid da; ActScalarRegRead rid db;
           ActWgmmaIssue rid (map (tr_slot trk_tp k) (tr_op_wgmma_slots trk_tp c (g mod OP))) [arr_reg_group acc]]
      | _ => trk_str k c false g p s
      end.

    Definition trk_epi_wr_reads (k c : nat) (op : nvvm_op) : list epoch_action :=
      let rid := tr_role k c in
      match op with
      | NvvmSmemStoreN _ _ w0 ws => map (ActScalarRegRead rid) (map fst (smem_store_words w0 ws))
      | NvvmSmemStoreVec2N _ _ w0 ws =>
          flat_map (fun x => [ActScalarRegRead rid (fst (fst x)); ActScalarRegRead rid (snd (fst x))]) (w0 :: ws)
      | _ => []
      end.

    Definition lower_trk_epi_item (k c : nat) (p : list nat) (it : trk_epi_stmt) : tr_epi_item :=
      match it with
      | TkEpiSc s => TrEpiSc (trk_str k c false 0 p s)
      | TkEpiBulk pre _ _ _ wr_pre store_op _ post =>
          TrEpiBulk
            (trk_str k c false 0 (p ++ [0]) pre)
            (trk_str k c false 0 (p ++ [1]) wr_pre ++ trk_epi_wr_reads k c store_op)
            (trk_str k c false 0 (p ++ [2]) post)
      end.

    Definition lower_trk_epi_list (k c : nat) (p : list nat) (its : list trk_epi_stmt) : list tr_epi_item :=
      map (fun '(idx, it) => lower_trk_epi_item k c (p ++ [idx]) it)
          (combine (seq 0 (length its)) its).

    Definition trk_epi_trace (k c : nat) (p : list nat) (its : list trk_epi_stmt) : list epoch_action :=
      flat_map (tr_epi_item_acts trk_tp k c) (lower_trk_epi_list k c p its).

    Definition trk_prod_chunk_trace (k g : nat) (kr : trkernel) : list epoch_action :=
      let pr := tr_prod k in
      let r := g mod SR in
      let q := g / SR in
      (if g mod C =? 0 then trk_str k 2 false g [1; 0; g / C] (trk_prod_tile_pre kr) else []) ++
      trk_str k 2 false g [1; 1; g] (trk_prod_chunk_pre kr) ++
      [ActMbarTryWait pr (tr_mempty trk_tp k r) (negb (Nat.odd q)) true] ++
      trk_str k 2 false g [1; 3; g] (trk_prod_chunk_mid kr) ++
      [ActMbarExpectTx pr (tr_mfull trk_tp k r) (tr_full_tx trk_tp) true] ++
      tr_prod_tma_acts trk_tp k r ++
      trk_str k 2 false g [1; 5; g] (trk_prod_chunk_post kr).

    Definition trk_cons_chunk_trace (k c t ck : nat) (kr : trkernel) : list epoch_action :=
      let cr := trk_cons kr in
      let rid := tr_role k c in
      let g := t * C + ck in
      let r := g mod SR in
      let s := g mod OP in
      let q := g / SR in
      (if split && (ck mod 8 =? 0) then trk_str k c false g [2; 14; t; ck] (trc_grp_pre cr) else []) ++
      trk_str k c false g [2; 1; t; ck] (trc_chunk_pre cr) ++
      [ActWgmmaWait rid 1] ++
      (if negb split then [tr_bar1 k] else []) ++
      trk_str k c false g [2; 2; t; ck] (trc_after_w1 cr) ++
      [ActMbarTryWait rid (tr_mfull trk_tp k r) (Nat.odd q) false] ++
      trk_round_step_trace k c g (tr_opA_loc trk_tp c s) [2; 3; t; ck] (trc_round_a cr) ++
      trk_round_step_trace k c g (tr_opB_loc trk_tp c s) [2; 4; t; ck] (trc_round_b cr) ++
      trk_str k c false g [2; 5; t; ck] (trc_rd_post cr) ++
      [ActFenceProxyAsync rid false; ActMbarArrive rid (tr_mempty trk_tp k r) 1 false] ++
      (if clustered then [ActMbarArriveWarps rid (tr_mempty trk_tp (1 - k) r)] else []) ++
      [tr_bar1 k] ++
      trk_str k c false g [2; 6; t; ck] (trc_pre_wg cr) ++
      [ActWgmmaFence rid] ++
      trk_iss_trace k c g [2; 7; t; ck] (trc_iss cr) ++
      [ActWgmmaCommit rid] ++
      trk_str k c false g [2; 8; t; ck] (trc_post_wg cr) ++
      (if tr_do_promo trk_tp C ck then
         [ActWgmmaWait rid 0] ++ trk_str k c false g [2; 9; t; ck] (trc_promo cr)
       else []).

    Definition trk_role_list (k lr : nat) (kr : trkernel) : list epoch_action :=
      trk_str k lr false 0 [0; 0] (trk_init kr) ++
      (if lr =? 2 then tr_mbar_init_acts trk_tp k else []) ++
      [tr_bar0 k] ++
      (if clustered then [csync (tr_layout trk_tp)] else []) ++
      (if lr <? 2 then
         let cr := trk_cons kr in
         trk_str k lr false 0 [2] (trc_pre cr) ++
         flat_map (fun t =>
           let p := t mod 2 in let gen := S t in let rid := tr_role k lr in
           trk_str k lr false t [2; 0; t] (trc_tile_pre cr) ++
           flat_map (fun ck => trk_cons_chunk_trace k lr t ck kr) (seq 0 C) ++
           (if negb split then [ActWgmmaWait rid 0] else []) ++
           trk_str k lr false t [2; 10; t] (trc_vote_pre cr) ++
           [ActVoteStore rid (tr_slot trk_tp k (tr_voteA_loc trk_tp lr p)) 4 gen false;
            ActVoteStore rid (tr_slot trk_tp k (tr_voteB_loc trk_tp lr p)) 4 gen false;
            tr_bar1 k;
            ActVoteRead rid (tr_slot trk_tp k (tr_voteA_loc trk_tp lr p)) 4 gen;
            ActVoteRead rid (tr_slot trk_tp k (tr_voteB0_loc trk_tp p)) 4 gen;
            ActVoteRead rid (tr_slot trk_tp k (tr_voteB1_loc trk_tp p)) 4 gen] ++
           trk_str k lr false t [2; 11; t] (trc_vote_post cr lr) ++
           trk_epi_trace k lr [2; 12; t] (trc_epi cr lr)) (seq 0 T) ++
         (if store then [ActBulkWait (tr_role k lr) 0] else []) ++
         trk_str k lr false 0 [2; 13] (trc_post cr)
       else
         trk_str k 2 false 0 [1] (trk_prod_pre kr) ++
         flat_map (fun t => flat_map (fun pk => trk_prod_chunk_trace k (t * C + pk) kr) (seq 0 C)) (seq 0 T) ++
         flat_map (fun d =>
           let qg := T * C + d in
           trk_str k 2 false qg [1; 6; d] (trk_prod_tail_pre kr) ++
           [ActMbarTryWait (tr_prod k) (tr_mempty trk_tp k (qg mod SR)) (negb (Nat.odd (qg / SR))) true] ++
           trk_str k 2 false qg [1; 7; d] (trk_prod_tail_post kr)) (seq 0 SR) ++
         trk_str k 2 false 0 [1; 8] (trk_prod_post kr)) ++
      (if clustered then [csync (tr_layout trk_tp)] else []).

    Definition trk_role_lists (kr : trkernel) : list (list epoch_action) :=
      map (fun r => trk_role_list (r / tr_n_roles_cta) (r mod tr_n_roles_cta) kr)
          (seq 0 (tr_n_ctas trk_tp * tr_n_roles_cta)).

    Definition trk_trace (kr : trkernel) : role_progs :=
      progs_of_lists (trk_role_lists kr).
  End Trace.

  (** ** 5. Soundness Proof: [trk_okb] -> [TwoRingKnow] *)

  Section Sound.
    Hypothesis Hlay : trk_lay_okb = true.

    Lemma trk_tp_wf : tr_wf trk_tp.
    Proof.
      unfold trk_lay_okb in Hlay.
      do 33 (apply andb_prop in Hlay as [Hlay _]).
      apply andb_prop in Hlay as [Hsr Hop].
      constructor; [apply Nat.leb_le; exact Hsr | apply Nat.eqb_eq; exact Hop].
    Qed.

    Lemma trk_raw_slots_depth :
      rs_slot_depth rs 0 = SR /\ rs_slot_base rs 0 = 0 /\
      rs_slot_depth rs 1 = SR /\ rs_slot_base rs 1 = SR.
    Proof.
      unfold trk_lay_okb in Hlay.
      do 23 (apply andb_prop in Hlay as [Hlay _]).
      apply andb_prop in Hlay as [Hlay B1].
      apply andb_prop in Hlay as [Hlay D1].
      apply andb_prop in Hlay as [Hlay B0].
      apply andb_prop in Hlay as [_ D0].
      repeat split; apply Nat.eqb_eq; assumption.
    Qed.

    Lemma trk_sc_sh_ok : forall k lr bo tc el it p s,
      k < tr_n_ctas trk_tp -> lr < 3 -> trk_sc_okb s = true ->
      forallb (is_sc_r (tr_role k lr)) (trk_str bo tc k lr el it p s) = true.
    Proof.
      intros k lr bo tc el it p s Hk Hlr Hs.
      revert it p Hs; induction s using async_stmt_ind'; intros it p0 Hs; cbn [trk_sc_okb] in Hs; try discriminate;
        unfold trk_str; cbn [stmt_trace map forallb].
      - (* AsyncPrim *)
        clear Hs; unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, map_app, forallb_app; apply andb_true_iff; split;
          apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]]; apply in_map_iff in Ha0 as [x [<- _]];
          cbn [trk_sh sh_act is_sc_r sr]; apply Nat.eqb_refl.
      - (* AsyncNvvm *)
        apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          destruct op; try discriminate; cbn [lower_nvvm_op flat_map map app] in Ha0; rewrite ?app_nil_r in Ha0;
          repeat match goal with
          | H : In _ (_ ++ _) |- _ => apply in_app_iff in H as [H | H]
          | H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- _]]
          | H : In _ (_ :: _) |- _ => destruct H as [<- | H]
          | H : In _ [] |- _ => contradiction
          end; unfold trk_sh; cbn [sh_act is_sc_r sr]; apply Nat.eqb_refl.
      - (* AsyncFor *)
        apply andb_prop in Hs as [_ Hb]; rewrite forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          apply in_concat in Ha0 as [xs [Hxs Ha0]]; apply in_map_iff in Hxs as [j [<- _]];
          exact (proj1 (forallb_forall _ _) (IHs j (p0 ++ [j]) Hb) _ (in_map _ _ _ Ha0)).
      - (* AsyncBranchIf *)
        apply andb_prop in Hs as [Ht He]; destruct (bo p0); [exact (IHs it (p0 ++ [0]) Ht)|];
          destruct eo; [match goal with H : forall _ _, _ = true -> _ |- _ => exact (H it (p0 ++ [1]) He) end | reflexivity].
      - (* AsyncSeq *)
        apply andb_prop in Hs as [Ha Hb]; rewrite map_app, forallb_app;
          apply andb_true_iff; split; [exact (IHs1 it (p0 ++ [0]) Ha) | exact (IHs2 it (p0 ++ [1]) Hb)].
      - (* AsyncSkip *) reflexivity.
      - (* AsyncLocalIf *) exact (IHs it (p0 ++ [0]) Hs).
      - (* AsyncBranchIfV *)
        apply andb_prop in Hs as [Ht He]; destruct (bo p0); rewrite map_app, forallb_app; apply andb_true_iff; split;
          try exact (IHs1 it ((p0 ++ [0]) ++ [0]) Ht); try exact (IHs2 it ((p0 ++ [1]) ++ [0]) He);
          apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          unfold lower_prim_actions in Ha0; cbn [flat_map] in Ha0; rewrite ?app_nil_r in Ha0;
          apply in_app_or in Ha0 as [Ha0 | Ha0]; apply in_map_iff in Ha0 as [? [<- _]];
          cbn [trk_sh sh_act is_sc_r sr]; apply Nat.eqb_refl.
    Qed.

    Lemma trk_scx_sh_ok : forall k lr bo tc el it p s,
      k < tr_n_ctas trk_tp -> lr < 3 -> trk_scx_okb s = true ->
      forallb (is_scx_r AR (tr_role k lr)) (trk_str bo tc k lr el it p s) = true.
    Proof.
      intros k lr bo tc el it p s Hk Hlr Hs.
      assert (Hnar : forall l, trk_no_ar l = true -> forall x, In x l -> negb (nat_in_list x AR) = true)
        by (intros l H x Hx; unfold trk_no_ar in H; rewrite forallb_forall in H; exact (H x Hx)).
      revert it p Hs; induction s using async_stmt_ind'; intros it p0 Hs; cbn [trk_scx_okb] in Hs; try discriminate;
        unfold trk_str; cbn [stmt_trace map forallb].
      - (* AsyncPrim *)
        apply andb_prop in Hs as [Ho Hr]; unfold lower_prim_actions; cbn [flat_map]; rewrite app_nil_r, map_app, forallb_app;
          apply andb_true_iff; split; apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          apply in_map_iff in Ha0 as [x [<- Hx]]; cbn [trk_sh sh_act is_scx_r sr];
          rewrite Nat.eqb_refl; [exact (Hnar _ Ho _ (in_map fst _ _ Hx)) | exact (Hnar _ Hr _ (in_map fst _ _ Hx))].
      - (* AsyncNvvm *)
        apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          destruct op; try discriminate; cbn [lower_nvvm_op flat_map map app] in Ha0; rewrite ?app_nil_r in Ha0;
          repeat match goal with
          | H : In _ (_ ++ _) |- _ => apply in_app_iff in H as [H | H]
          | H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- ?]]
          | H : In _ (_ :: _) |- _ => destruct H as [<- | H]
          | H : In _ [] |- _ => contradiction
          end; unfold trk_sh; cbn [sh_act is_scx_r sr]; rewrite Nat.eqb_refl;
          apply (Hnar _ Hs); cbn [In]; auto 10;
          try (apply in_or_app; left; assumption);
          try (apply in_or_app; right; cbn [In]; auto).
      - (* AsyncFor *)
        apply andb_prop in Hs as [_ Hb]; rewrite forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          apply in_concat in Ha0 as [xs [Hxs Ha0]]; apply in_map_iff in Hxs as [j [<- _]];
          exact (proj1 (forallb_forall _ _) (IHs j (p0 ++ [j]) Hb) _ (in_map _ _ _ Ha0)).
      - (* AsyncBranchIf *)
        apply andb_prop in Hs as [Ht He]; destruct (bo p0); [exact (IHs it (p0 ++ [0]) Ht)|];
          destruct eo; [match goal with H : forall _ _, _ = true -> _ |- _ => exact (H it (p0 ++ [1]) He) end | reflexivity].
      - (* AsyncSeq *)
        apply andb_prop in Hs as [Ha Hb]; rewrite map_app, forallb_app;
          apply andb_true_iff; split; [exact (IHs1 it (p0 ++ [0]) Ha) | exact (IHs2 it (p0 ++ [1]) Hb)].
      - (* AsyncSkip *) reflexivity.
      - (* AsyncLocalIf *) exact (IHs it (p0 ++ [0]) Hs).
      - (* AsyncBranchIfV *)
        apply andb_prop in Hs as [Htb Hnr]; apply andb_prop in Htb as [Ht He];
          destruct (bo p0); rewrite map_app, forallb_app; apply andb_true_iff; split;
          try exact (IHs1 it ((p0 ++ [0]) ++ [0]) Ht); try exact (IHs2 it ((p0 ++ [1]) ++ [0]) He);
          apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          unfold lower_prim_actions in Ha0; cbn [flat_map] in Ha0; rewrite ?app_nil_r in Ha0;
          apply in_app_or in Ha0 as [Ha0 | Ha0]; apply in_map_iff in Ha0 as [x [<- Hx]];
          apply in_map_iff in Hx as [br [<- Hbr]];
          cbn [trk_sh sh_act is_scx_r sr fst]; rewrite Nat.eqb_refl; apply (Hnar _ Hnr); rewrite !in_app_iff;
          [left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr
          |right; left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr].
    Qed.

    Lemma trk_scx_to_round_rd : forall k c r l,
      forallb (is_scx_r AR (tr_role k c)) l = true ->
      forallb (tr_is_round_rd trk_tp k c r) l = true.
    Proof.
      intros k c r l H; rewrite forallb_forall in *; intros a Ha; unfold tr_is_round_rd; cbn [tr_AR trk_tp];
        rewrite (H a Ha); reflexivity.
    Qed.

    Lemma trk_rd_sh_ok : forall k c bo tc g p s,
      k < tr_n_ctas trk_tp -> c < 2 -> trk_rd_okb s = true ->
      forallb (tr_is_round_rd trk_tp k c (g mod SR)) (trk_str bo tc k c false g p s) = true.
    Proof.
      intros k c bo tc g p s Hk Hc Hs.
      destruct trk_raw_slots_depth as (D0 & B0 & D1 & B1).
      assert (Hnar : forall l, trk_no_ar l = true -> forall x, In x l -> negb (nat_in_list x AR) = true)
        by (intros l H x Hx; unfold trk_no_ar in H; rewrite forallb_forall in H; exact (H x Hx)).
      assert (Hraw_in : forall sr, trk_raw_ref_okb sr = true ->
        nat_in_list (ss (tr_S trk_tp) k (acc_slot_index trk_cfg sr g))
          (map (tr_slot trk_tp k) (tr_raw_stage_slots trk_tp (g mod SR))) = true).
      { intros sr Hsr; unfold trk_raw_ref_okb in Hsr; apply andb_prop in Hsr as [Hst Hbuf];
          apply Nat.eqb_eq in Hst; apply orb_prop in Hbuf as [Hb | Hb]; apply Nat.eqb_eq in Hb;
          cbn [acc_slot_index trk_cfg ring_spec_cfg]; unfold rs_slot_index;
          rewrite Hb, Hst, Nat.add_0_r; [rewrite D0, B0 | rewrite D1, B1];
          apply nat_in_list_true_iff, in_map_iff;
          [exists (tr_rawA_loc trk_tp (g mod SR)); split; [unfold tr_slot, ss, tr_rawA_loc, trk_tp; cbn; lia | unfold tr_raw_stage_slots, trk_tp; cbn; destruct clustered; cbn; auto]
          |exists (tr_rawB0_loc trk_tp (g mod SR)); split; [unfold tr_slot, ss, tr_rawB0_loc, trk_tp; cbn; lia | unfold tr_raw_stage_slots, trk_tp; cbn; destruct clustered; cbn; auto]]. }
      revert p Hs; induction s using async_stmt_ind'; intros p0 Hs;
        try (apply trk_scx_to_round_rd; exact (trk_scx_sh_ok k c bo tc false g p0 _ Hk ltac:(lia) Hs)).
      - (* AsyncNvvm *)
        destruct op; try (apply trk_scx_to_round_rd; exact (trk_scx_sh_ok k c bo tc false g p0 _ Hk ltac:(lia) Hs)).
        + (* NvvmSmemLoadAt *)
          cbn [trk_rd_okb] in Hs; apply andb_prop in Hs as [Hsr Hnr].
          unfold trk_str, trk_sh; cbn [stmt_trace lower_nvvm_op map flat_map app forallb sh_act sr];
            unfold tr_is_round_rd, tr_role, tr_n_roles_cta; cbn [is_scx_r trk_tp tr_AR];
            rewrite !Nat.eqb_refl, (Hraw_in _ Hsr), (Hnar _ Hnr dst ltac:(left; reflexivity)); reflexivity.
        + (* NvvmSmemLoadVec4At *)
          cbn [trk_rd_okb] in Hs; apply andb_prop in Hs as [Hsr Hnr].
          unfold trk_str, trk_sh; cbn [stmt_trace lower_nvvm_op map flat_map app forallb sh_act sr];
            unfold tr_is_round_rd, tr_role, tr_n_roles_cta; cbn [is_scx_r trk_tp tr_AR];
            rewrite !Nat.eqb_refl, (Hraw_in _ Hsr),
              (Hnar _ Hnr d0 ltac:(cbn; auto)), (Hnar _ Hnr d1 ltac:(cbn; auto)),
              (Hnar _ Hnr d2 ltac:(cbn; auto)), (Hnar _ Hnr d3 ltac:(cbn; auto)); reflexivity.
      - (* AsyncBranchIf *)
        cbn [trk_rd_okb] in Hs; apply andb_prop in Hs as [Ht He]; unfold trk_str; cbn [stmt_trace];
          destruct (bo p0); [exact (IHs (p0 ++ [0]) Ht)|];
          destruct eo; [match goal with H : forall _, _ = true -> _ |- _ => exact (H (p0 ++ [1]) He) end | reflexivity].
      - (* AsyncSeq *)
        cbn [trk_rd_okb] in Hs; apply andb_prop in Hs as [Ha Hb]; unfold trk_str; cbn [stmt_trace];
          rewrite map_app, forallb_app; apply andb_true_iff; split; [exact (IHs1 (p0 ++ [0]) Ha) | exact (IHs2 (p0 ++ [1]) Hb)].
      - (* AsyncLocalIf *)
        cbn [trk_rd_okb] in Hs; exact (IHs (p0 ++ [0]) Hs).
      - (* AsyncBranchIfV *)
        cbn [trk_rd_okb] in Hs; apply andb_prop in Hs as [Htb Hnr]; apply andb_prop in Htb as [Ht He];
          unfold trk_str; cbn [stmt_trace]; destruct (bo p0); rewrite map_app, forallb_app; apply andb_true_iff; split;
          try exact (IHs1 ((p0 ++ [0]) ++ [0]) Ht); try exact (IHs2 ((p0 ++ [1]) ++ [0]) He);
          apply trk_scx_to_round_rd; apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [a0 [<- Ha0]];
          unfold lower_prim_actions in Ha0; cbn [flat_map] in Ha0; rewrite ?app_nil_r in Ha0;
          apply in_app_or in Ha0 as [Ha0 | Ha0]; apply in_map_iff in Ha0 as [x [<- Hx]];
          apply in_map_iff in Hx as [br [<- Hbr]];
          cbn [trk_sh sh_act is_scx_r sr fst]; rewrite Nat.eqb_refl; apply (Hnar _ Hnr); rewrite !in_app_iff;
          [left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr
          |right; left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr].
    Qed.

    Lemma trk_op_wr_reads_ok : forall k c r buf_id op,
      trk_op_wr_okb buf_id op = true ->
      forallb (tr_is_round_rd trk_tp k c r) (trk_op_wr_reads k c op) = true.
    Proof.
      intros k c r buf_id op Hop; apply trk_scx_to_round_rd.
      unfold trk_op_wr_okb in Hop; destruct op; try discriminate; cbn [trk_op_wr_reads].
      - apply andb_prop in Hop as [_ Hnar]; apply forallb_forall; intros a Ha;
          apply in_map_iff in Ha as [x [<- Hx]]; cbn [is_scx_r]; rewrite Nat.eqb_refl;
          unfold trk_no_ar in Hnar; rewrite forallb_forall in Hnar; exact (Hnar x Hx).
      - apply andb_prop in Hop as [_ Hnar]; revert Hnar; generalize (w0 :: ws) as l; intros l;
          induction l as [|[[[[v0 v1] v2] v3] ?] xs IH]; [intro; reflexivity|];
          cbn [forallb flat_map]; intro H; apply andb_prop in H as [H1 H2];
          unfold trk_no_ar in H1; cbn [forallb] in H1;
          apply andb_prop in H1 as [Hv0 H1]; apply andb_prop in H1 as [Hv1 H1];
          apply andb_prop in H1 as [Hv2 H1]; apply andb_prop in H1 as [Hv3 _];
          cbn [fst app is_scx_r forallb]; rewrite !Nat.eqb_refl, Hv0, Hv1, Hv2, Hv3; exact (IH H2).
      - apply andb_prop in Hop as [_ Hnar]; cbn [trk_no_ar forallb] in Hnar;
          apply andb_prop in Hnar as [Hc Hws]; cbn [is_scx_r forallb]; rewrite Nat.eqb_refl, Hc; cbn [andb];
          apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [x [<- Hx]];
          cbn [is_scx_r]; rewrite Nat.eqb_refl; rewrite forallb_forall in Hws; exact (Hws x Hx).
    Qed.

    Lemma trk_round_pre_ok : forall k c bo tc g p buf_id st,
      k < tr_n_ctas trk_tp -> c < 2 -> trk_round_step_okb buf_id st = true ->
      forallb (tr_is_round_rd trk_tp k c (g mod SR)) (trk_round_pre_only bo tc k c g p st) = true.
    Proof.
      intros k c bo tc g p buf_id st Hk Hc Hst; destruct st; cbn [trk_round_step_okb] in Hst; cbn [trk_round_pre_only].
      - apply andb_prop in Hst as [Hp Hw]; rewrite forallb_app, (trk_rd_sh_ok k c bo tc g _ _ Hk Hc Hp), (trk_op_wr_reads_ok k c _ _ _ Hw); reflexivity.
      - repeat rewrite andb_true_iff in Hst; destruct Hst as ((((_ & Hv) & Hvw) & Hs) & Hsw);
          destruct (bo p); rewrite forallb_app, ?(trk_rd_sh_ok k c bo tc g _ _ Hk Hc Hv), ?(trk_op_wr_reads_ok k c _ _ _ Hvw),
            ?(trk_rd_sh_ok k c bo tc g _ _ Hk Hc Hs), ?(trk_op_wr_reads_ok k c _ _ _ Hsw); reflexivity.
    Qed.

    Lemma trk_round_post_ok : forall k c bo p buf_id st,
      trk_round_step_okb buf_id st = true ->
      forallb (tr_is_round_rd trk_tp k c (0)) (trk_round_post_only bo k c p st) = true /\
      forall r, forallb (tr_is_round_rd trk_tp k c r) (trk_round_post_only bo k c p st) = true.
    Proof.
      intros k c bo p buf_id st Hst;
        assert (H : forall r, forallb (tr_is_round_rd trk_tp k c r) (trk_round_post_only bo k c p st) = true).
      { intro r; apply trk_scx_to_round_rd; destruct st; cbn [trk_round_post_only]; [reflexivity|].
        cbn [trk_round_step_okb] in Hst; repeat rewrite andb_true_iff in Hst; destruct Hst as ((((Hnr & _) & _) & _) & _).
        assert (Hnar : forall x, In x (map br_then res ++ map br_else res ++ map br_out res) -> negb (nat_in_list x AR) = true)
          by (intros x Hx; unfold trk_no_ar in Hnr; rewrite forallb_forall in Hnr; exact (Hnr x Hx)).
        destruct (bo p); apply forallb_forall; intros a Ha; apply in_flat_map in Ha as [br [Hbr Ha]]; cbn in Ha;
          destruct Ha as [<- | [<- | []]]; cbn [is_scx_r]; rewrite Nat.eqb_refl; apply Hnar; rewrite !in_app_iff;
          [left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr
          |right; left; apply in_map; exact Hbr
          |right; right; apply in_map; exact Hbr]. }
      split; [exact (H 0) | exact H].
    Qed.

    Lemma trk_iss_sh_ok : forall k c bo tc g p s,
      k < tr_n_ctas trk_tp -> c < 2 -> trk_iss_okb s = true ->
      forallb (tr_is_iss trk_tp k c (g mod OP)) (trk_iss_trace bo tc k c g p s) = true.
    Proof.
      intros k c bo tc g p s Hk Hc Hs.
      pose proof trk_tp_wf as Hwf; pose proof (tr_HSR trk_tp Hwf) as HSR; pose proof (tr_OP_bounds trk_tp Hwf) as [HOP1 HOP2].
      assert (Hscx : forall l, forallb (is_scx_r AR (tr_role k c)) l = true ->
                               forallb (tr_is_iss trk_tp k c (g mod OP)) l = true)
        by (intros l H; rewrite forallb_forall in *; intros a Ha; unfold tr_is_iss; cbn [tr_AR trk_tp]; rewrite (H a Ha); reflexivity).
      revert p Hs; induction s; intros p Hs;
        try (apply Hscx; exact (trk_scx_sh_ok k c bo tc false g p _ Hk ltac:(lia) Hs)).
      - (* AsyncNvvm *)
        destruct op; try (apply Hscx; exact (trk_scx_sh_ok k c bo tc false g p _ Hk ltac:(lia) Hs)).
        cbn [trk_iss_okb] in Hs; repeat rewrite andb_true_iff in Hs; destruct Hs as (((((_ & _) & _) & _) & Har) & Hdab).
        unfold trk_no_ar in Hdab; cbn [forallb] in Hdab; repeat rewrite andb_true_iff in Hdab; destruct Hdab as [Hda [Hdb _]].
        cbn [trk_iss_trace forallb]; unfold tr_is_iss; cbn [is_scx_r trk_tp tr_AR forallb]; rewrite !Nat.eqb_refl, Hda, Hdb, Har; cbn [andb orb].
        assert (Hnd : nodupb (map (tr_slot trk_tp k) (tr_op_wgmma_slots trk_tp c (g mod OP))) = true).
        { cbn [tr_SR tr_OP trk_tp] in HSR, HOP1, HOP2.
          unfold tr_op_wgmma_slots, tr_opA_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base, tr_slot, trk_tp;
            destruct (c =? 0); unfold nodupb, nat_in_list; cbn [map existsb orb andb tr_OP tr_SR];
            repeat match goal with |- context [?x =? ?y] => rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia)) end;
            reflexivity. }
        assert (Hmem : forallb (fun x => nat_in_list x (map (tr_slot trk_tp k) (tr_op_wgmma_slots trk_tp c (g mod OP))))
                               (map (tr_slot trk_tp k) (tr_op_wgmma_slots trk_tp c (g mod OP))) = true)
          by (apply forallb_forall; intros x Hx; apply nat_in_list_true_iff; exact Hx).
        rewrite Hnd, Hmem; reflexivity.
      - (* AsyncSeq *)
        cbn [trk_iss_okb] in Hs; apply andb_prop in Hs as [Ha Hb]; cbn [trk_iss_trace];
          rewrite forallb_app, (IHs1 (p ++ [0]) Ha), (IHs2 (p ++ [1]) Hb); reflexivity.
    Qed.

    Lemma trk_epi_list_ok : forall k c bo tc p its,
      k < tr_n_ctas trk_tp -> c < 2 ->
      forallb (trk_epi_item_okb c) its = true ->
      Forall (tr_epi_item_ok trk_tp k c) (lower_trk_epi_list bo tc k c p its).
    Proof.
      intros k c bo tc p its Hk Hc H; unfold lower_trk_epi_list; apply Forall_forall; intros y Hy.
      apply in_map_iff in Hy as [[idx it] [<- Hin]]; apply in_combine_r in Hin.
      rewrite forallb_forall in H; pose proof (H it Hin) as Hit; destruct it; cbn [lower_trk_epi_item tr_epi_item_ok].
      - exact (trk_sc_sh_ok k c bo tc false 0 _ _ Hk ltac:(lia) Hit).
      - cbn [trk_epi_item_okb] in Hit; repeat rewrite andb_true_iff in Hit;
          destruct Hit as ((((Hst & Hpre) & Hwr) & Hpost) & Hops).
        repeat split; try exact Hst; try (apply trk_sc_sh_ok; [exact Hk | lia | assumption]).
        rewrite forallb_app; apply andb_true_iff; split; [apply trk_sc_sh_ok; [exact Hk | lia | exact Hwr]|].
        destruct store_op; try discriminate; cbn [trk_epi_wr_reads].
        + apply forallb_forall; intros a Ha; apply in_map_iff in Ha as [? [<- _]]; cbn; apply Nat.eqb_refl.
        + generalize (w0 :: ws) as l; clear; intro l; induction l as [|x xs IH]; [reflexivity | cbn; rewrite !Nat.eqb_refl; exact IH].
    Qed.

    Definition trk_program_of (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (kr : trkernel)
        : tr_program :=
      mk_tr_program
        T C
        (fun k lr => trk_str bo tc k lr false 0 [0; 0] (trk_init kr))
        (fun k => trk_str bo tc k 2 false 0 [1] (trk_prod_pre kr))
        (fun k g => (if g mod C =? 0 then trk_str bo tc k 2 false g [1; 0; g / C] (trk_prod_tile_pre kr) else []) ++
                    trk_str bo tc k 2 false g [1; 1; g] (trk_prod_chunk_pre kr))
        (fun k g => trk_str bo tc k 2 false g [1; 3; g] (trk_prod_chunk_mid kr))
        (fun k g => trk_str bo tc k 2 false g [1; 5; g] (trk_prod_chunk_post kr))
        (fun k d => trk_str bo tc k 2 false (T * C + d) [1; 6; d] (trk_prod_tail_pre kr))
        (fun k d => trk_str bo tc k 2 false (T * C + d) [1; 7; d] (trk_prod_tail_post kr))
        (fun k => trk_str bo tc k 2 false 0 [1; 8] (trk_prod_post kr))
        (fun k c => trk_str bo tc k c false 0 [2] (trc_pre (trk_cons kr)))
        (fun k c t => trk_str bo tc k c false t [2; 0; t] (trc_tile_pre (trk_cons kr)))
        (fun k c t ck => (if split && (ck mod 8 =? 0) then trk_str bo tc k c false (t * C + ck) [2; 14; t; ck] (trc_grp_pre (trk_cons kr)) else []) ++
                         trk_str bo tc k c false (t * C + ck) [2; 1; t; ck] (trc_chunk_pre (trk_cons kr)))
        (fun k c t ck => trk_str bo tc k c false (t * C + ck) [2; 2; t; ck] (trc_after_w1 (trk_cons kr)))
        (fun k c t ck => trk_round_pre_only bo tc k c (t * C + ck) [2; 3; t; ck] (trc_round_a (trk_cons kr)))
        (fun k c t ck => trk_round_post_only bo k c [2; 3; t; ck] (trc_round_a (trk_cons kr)) ++
                         trk_round_pre_only bo tc k c (t * C + ck) [2; 4; t; ck] (trc_round_b (trk_cons kr)))
        (fun k c t ck => trk_round_post_only bo k c [2; 4; t; ck] (trc_round_b (trk_cons kr)) ++
                         trk_str bo tc k c false (t * C + ck) [2; 5; t; ck] (trc_rd_post (trk_cons kr)))
        (fun k c t ck => trk_str bo tc k c false (t * C + ck) [2; 6; t; ck] (trc_pre_wg (trk_cons kr)))
        (fun k c t ck => trk_iss_trace bo tc k c (t * C + ck) [2; 7; t; ck] (trc_iss (trk_cons kr)))
        (fun k c t ck => trk_str bo tc k c false (t * C + ck) [2; 8; t; ck] (trc_post_wg (trk_cons kr)))
        (fun k c t ck => trk_str bo tc k c false (t * C + ck) [2; 9; t; ck] (trc_promo (trk_cons kr)))
        (fun k c t => trk_str bo tc k c false t [2; 10; t] (trc_vote_pre (trk_cons kr)))
        (fun k c t => trk_str bo tc k c false t [2; 11; t] (trc_vote_post (trk_cons kr) c))
        (fun k c t => lower_trk_epi_list bo tc k c [2; 12; t] (trc_epi (trk_cons kr) c))
        (fun k c => trk_str bo tc k c false 0 [2; 13] (trc_post (trk_cons kr))).

    Lemma trk_okb_progs : forall kr,
      trk_okb kr = true ->
      forall bo tc T C, 1 <= C ->
        let P := trk_program_of bo tc T C kr in
        tr_program_ok trk_tp P /\
        trk_role_lists bo tc T C kr = tr_role_lists trk_tp P.
    Proof.
      intros kr Hok bo tc T C HC P.
      unfold trk_okb in Hok.
      apply andb_prop in Hok as [Hok Hcons];
      apply andb_prop in Hok as [Hok Hppst]; apply andb_prop in Hok as [Hok Hptlpst];
      apply andb_prop in Hok as [Hok Hptlpre]; apply andb_prop in Hok as [Hok Hpcpst];
      apply andb_prop in Hok as [Hok _]; apply andb_prop in Hok as [Hok _];
      apply andb_prop in Hok as [Hok Hpcmid]; apply andb_prop in Hok as [Hok Hpcpre];
      apply andb_prop in Hok as [Hok Hptpre]; apply andb_prop in Hok as [Hok Hppre];
      apply andb_prop in Hok as [_ Hinit].
      unfold trk_cons_okb in Hcons.
      apply andb_prop in Hcons as [Hcons Hcpst];
      apply andb_prop in Hcons as [Hcons Hepi1]; apply andb_prop in Hcons as [Hcons Hepi0];
      apply andb_prop in Hcons as [Hcons Hvpst1]; apply andb_prop in Hcons as [Hcons Hvpst0];
      apply andb_prop in Hcons as [Hcons Hvpre];
      apply andb_prop in Hcons as [Hcons Hpromo]; apply andb_prop in Hcons as [Hcons Hcpostwg];
      apply andb_prop in Hcons as [Hcons Hiss]; apply andb_prop in Hcons as [Hcons Hcpwg];
      apply andb_prop in Hcons as [Hcons Hrdpst]; apply andb_prop in Hcons as [Hcons Hrb];
      apply andb_prop in Hcons as [Hcons Hra]; apply andb_prop in Hcons as [Hcons Hcaw1];
      apply andb_prop in Hcons as [Hcons Hccpre]; apply andb_prop in Hcons as [Hcons Hcgpre];
      apply andb_prop in Hcons as [Hcpre Hctpre].
      assert (Hvpst : forall c, c < 2 -> trk_sc_okb (trc_vote_post (trk_cons kr) c) = true) by
        (intros [|[|?]] Hc; try lia; assumption).
      assert (Hepi : forall c, c < 2 -> forallb (trk_epi_item_okb c) (trc_epi (trk_cons kr) c) = true) by
        (intros [|[|?]] Hc; try lia; assumption).
      split.
      - constructor; unfold P, trk_program_of;
          cbn [trp_T trp_C trp_init_sc trp_prod_pre trp_prod_chunk_pre trp_prod_chunk_mid trp_prod_chunk_post
               trp_prod_tail_pre trp_prod_tail_post trp_prod_post trp_cons_pre trp_cons_tile_pre
               trp_cons_chunk_pre trp_cons_chunk_after_w1 trp_cons_rd_pre trp_cons_rd_mid trp_cons_rd_post
               trp_cons_chunk_pre_wg trp_cons_chunk_iss trp_cons_chunk_post_wg trp_cons_chunk_promo
               trp_cons_vote_pre trp_cons_vote_post trp_cons_tile_epi trp_cons_post
               trk_tp tr_SR tr_OP tr_AR tr_split tr_store tr_clustered];
          try exact HC;
          try (intros; unfold tr_prod, tr_n_roles_cta in *; apply trk_sc_sh_ok; [assumption | lia | assumption]).
        + intros k g Hk _; unfold tr_prod; rewrite forallb_app, (trk_sc_sh_ok k 2 bo tc false g _ _ Hk ltac:(lia) Hpcpre), andb_true_r;
            destruct (g mod C =? 0); [exact (trk_sc_sh_ok k 2 bo tc false g _ _ Hk ltac:(lia) Hptpre) | reflexivity].
        + intros k c t ck Hk Hc _ _;
            rewrite forallb_app, (trk_scx_sh_ok k c bo tc false _ _ _ Hk ltac:(lia) Hccpre), andb_true_r;
            destruct (split && (ck mod 8 =? 0)); [apply trk_scx_sh_ok; [exact Hk | lia | exact Hcgpre] | reflexivity].
        + intros k c t ck Hk Hc _ _; apply trk_scx_sh_ok; [exact Hk | lia | exact Hcaw1].
        + intros k c t ck Hk Hc _ _; exact (trk_round_pre_ok k c bo tc _ _ 3 _ Hk Hc Hra).
        + intros k c t ck Hk Hc _ _;
            rewrite forallb_app, (proj2 (trk_round_post_ok k c bo _ 3 _ Hra)),
              (trk_round_pre_ok k c bo tc _ _ 5 _ Hk Hc Hrb); reflexivity.
        + intros k c t ck Hk Hc _ _;
            rewrite forallb_app, (proj2 (trk_round_post_ok k c bo _ 5 _ Hrb)),
              (trk_rd_sh_ok k c bo tc _ _ _ Hk Hc Hrdpst); reflexivity.
        + intros k c t ck Hk Hc _ _; apply trk_scx_sh_ok; [exact Hk | lia | exact Hcpwg].
        + intros k c t ck Hk Hc _ _; exact (trk_iss_sh_ok k c bo tc _ _ _ Hk Hc Hiss).
        + intros k c t ck Hk Hc _ _; apply trk_scx_sh_ok; [exact Hk | lia | exact Hcpostwg].
        + intros k c t Hk Hc _; apply trk_sc_sh_ok; [exact Hk | lia | exact (Hvpst c Hc)].
        + intros k c t Hk Hc _; exact (trk_epi_list_ok k c bo tc _ _ Hk Hc (Hepi c Hc)).
      - unfold trk_role_lists, tr_role_lists; apply map_ext_in; intros r Hr.
        unfold trk_role_list, tr_role_list, tr_role_init, tr_role_body, P, trk_program_of.
        cbn [trp_T trp_C trp_init_sc trp_prod_pre trp_prod_chunk_pre trp_prod_chunk_mid trp_prod_chunk_post
             trp_prod_tail_pre trp_prod_tail_post trp_prod_post trp_cons_pre trp_cons_tile_pre
             trp_cons_chunk_pre trp_cons_chunk_after_w1 trp_cons_rd_pre trp_cons_rd_mid trp_cons_rd_post
             trp_cons_chunk_pre_wg trp_cons_chunk_iss trp_cons_chunk_post_wg trp_cons_chunk_promo
             trp_cons_vote_pre trp_cons_vote_post trp_cons_tile_epi trp_cons_post
             trk_tp tr_clustered tr_SR tr_OP tr_split tr_store tr_AR].
        repeat rewrite <- app_assoc; f_equal; f_equal; f_equal; f_equal.
        destruct (r mod tr_n_roles_cta <? 2).
        + unfold tr_cons_body;
            cbn [trp_T trp_C trp_cons_pre trp_cons_post trk_tp tr_store];
            repeat rewrite <- app_assoc; f_equal; f_equal.
          apply flat_map_ext; intro t; unfold tr_cons_tile_acts, tr_cons_vote_acts, trk_epi_trace;
            cbn [trp_C trp_cons_tile_pre trp_cons_vote_pre trp_cons_vote_post trp_cons_tile_epi trk_tp tr_split];
            repeat rewrite <- app_assoc; f_equal; f_equal.
          apply flat_map_ext; intro ck; unfold trk_cons_chunk_trace, tr_cons_chunk_acts, trk_round_step_trace;
            cbn [trp_cons_chunk_pre trp_cons_chunk_after_w1 trp_cons_rd_pre trp_cons_rd_mid trp_cons_rd_post
                 trp_cons_chunk_pre_wg trp_cons_chunk_iss trp_cons_chunk_post_wg trp_cons_chunk_promo
                 trk_tp tr_clustered tr_SR tr_OP tr_split];
            repeat rewrite <- app_assoc; reflexivity.
        + unfold tr_prod_body;
            cbn [trp_T trp_C trp_prod_pre trp_prod_tail_pre trp_prod_tail_post trp_prod_post trk_tp tr_SR];
            rewrite (flat_map_seq_mul (fun g => trk_prod_chunk_trace bo tc C (r / tr_n_roles_cta) g kr));
            repeat rewrite <- app_assoc; f_equal; f_equal.
          apply flat_map_ext; intro g; unfold trk_prod_chunk_trace, tr_prod_chunk_acts;
            cbn [trp_prod_chunk_pre trp_prod_chunk_mid trp_prod_chunk_post trk_tp tr_SR];
            repeat rewrite <- app_assoc; reflexivity.
    Qed.

    (** Full gate combining [trk_okb] with [AsyncKernelExt] + [cluster_cfg_consistent] (when clustered). *)
    Definition trk_gate (mask_ssa : string) (peer_legs peer_bytes : mbar_id -> nat)
        (uc : list string) (sig : list (string * string)) (plan : smem_plan) (kr : trkernel) : bool :=
      let prog := trk_prog clustered SR split store kr in
      let fp := ext_flatten prog in
      let vp := ext_erase fp in
      trk_okb kr &&
      stmt_prims_okb prog && stmt_local_ifs_ok prog &&
      stmt_elected_ok false fp &&
      (if clustered then cluster_cfg_consistent (trk_cs mask_ssa peer_legs peer_bytes) (fun _ => 128) uc vp
       else vk_cfg_okb rs (fun _ => 128) uc vp) &&
      ext_names_fastb rs sig vp prog && ext_sig_fastb rs sig vp prog &&
      ext_plan_okb rs plan vp && ext_accs_okb prog.

    Theorem trk_gate_sound_one_cta : forall mask_ssa peer_legs peer_bytes uc sig plan kr,
      clustered = false ->
      trk_gate mask_ssa peer_legs peer_bytes uc sig plan kr = true ->
      forall bo tc T C, 1 <= C ->
        bridge_safe (tr_st0 trk_tp) (trk_trace bo tc T C kr) /\
        thread_phased (tr_st0 trk_tp) (trk_trace bo tc T C kr).
    Proof.
      intros mask_ssa peer_legs peer_bytes uc sig plan kr Hcl Hg bo tc T C HC.
      unfold trk_gate in Hg; do 8 (apply andb_prop in Hg as [Hg _]).
      destruct (trk_okb_progs kr Hg bo tc T C HC) as [Hpok Heq].
      unfold trk_trace; rewrite Heq.
      exact (tr_program_sound_one_cta trk_tp _ Hcl trk_tp_wf Hpok).
    Qed.

    Theorem trk_gate_sound_cluster : forall mask_ssa peer_legs peer_bytes uc sig plan kr,
      clustered = true ->
      trk_gate mask_ssa peer_legs peer_bytes uc sig plan kr = true ->
      forall bo tc T C, 1 <= C ->
        cluster_wf (tr_layout trk_tp) (trk_role_lists bo tc T C kr) /\
        cluster_safe (tr_st0 trk_tp) (trk_trace bo tc T C kr) /\
        cluster_phased_mc (tr_st0 trk_tp) (trk_trace bo tc T C kr) /\
        exists tr, cluster_phased_run_mc (tr_st0 trk_tp) (trk_trace bo tc T C kr) tr /\
          forall t r i a m, ctreach tr_threads (trk_trace bo tc T C kr) t ->
            i < tr_threads r -> nth_error (trk_trace bo tc T C kr r) (tm_pc t r i) = Some a ->
            lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
            match a with
            | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
            | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
            end.
    Proof.
      intros mask_ssa peer_legs peer_bytes uc sig plan kr Hcl Hg bo tc T C HC.
      unfold trk_gate in Hg; do 8 (apply andb_prop in Hg as [Hg _]).
      destruct (trk_okb_progs kr Hg bo tc T C HC) as [Hpok Heq].
      unfold trk_trace; rewrite Heq.
      exact (tr_program_sound_cluster trk_tp _ Hcl trk_tp_wf Hpok).
    Qed.
  End Sound.
End TrkCheck.


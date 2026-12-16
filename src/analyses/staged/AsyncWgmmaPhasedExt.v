(** * Extended S3 multi-role phased [wgmma] composite kernel ADT (KCert #1706 Wave 3 Slice 3)

    Generalizes [AsyncWgmmaPhasedKernel.pckernel] on top of [PhasedKnow.pc_program_sound] with:
    - Consumer-private vote banks ([EpiVote], 4-warp [NvvmVoteStore] + [NvvmNamedBarrier] + [NvvmVoteRead]);
    - Consumer-private folded TMA bulk-store buffers ([EpiBulk], [NvvmSmemStoreN] + [NvvmFenceProxyAsync] +
      [NvvmNamedBarrier] + elected [NvvmCpAsyncBulkTensorStore]/[Commit]/[Wait 0] + [NvvmNamedBarrier]);
    - Producer converter mode ([conv_mode = true]: [m_raw] mbarriers, raw TMA into [raw_ob], converter
      steps [ConvSc]/[ConvRead]/[ConvWrite]/[ConvBar], [NvvmFenceProxyAsync], [NvvmMbarArrive m_full]);
    - 4-chunk promotion group loop ([group_mode = true]: 3-deep [tile -> group -> chunk] loop draining
      every 4th chunk and tile end, [pcp_drain P g = (g mod C mod 4 =? 3) || (g mod C =? C - 1)]).

    All modes are proved [bridge_safe /\ thread_phased] by [pckx_gate_sound] via [PhasedKnow.pc_program_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel
  PhasedRingDef PhasedKnow AsyncWgmmaPhasedKernel.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint lookup_nat {A : Type} (k : nat) (xs : list (nat * A)) : option A :=
  match xs with
  | [] => None
  | (k0, v) :: rest => if Nat.eqb k k0 then Some v else lookup_nat k rest
  end.

Lemma lookup_nat_in : forall A k (v : A) xs,
  lookup_nat k xs = Some v -> In (k, v) xs.
Proof.
  intros A k v xs; induction xs as [|[k0 v0] rest IH]; cbn; [discriminate|].
  destruct (Nat.eqb_spec k k0) as [->|Hne]; intro H.
  - injection H as ->; left; reflexivity.
  - right; exact (IH H).
Qed.

Lemma lookup_nat_in_snd : forall A k (v : A) xs,
  lookup_nat k xs = Some v -> In v (map snd xs).
Proof.
  intros A k v xs H; apply lookup_nat_in in H; apply in_map_iff; exists (k, v); split; auto.
Qed.

Lemma lookup_nat_nodup_inj : forall A k1 k2 (v : A) xs,
  NoDup (map snd xs) ->
  lookup_nat k1 xs = Some v ->
  lookup_nat k2 xs = Some v ->
  k1 = k2.
Proof.
  intros A k1 k2 v xs; induction xs as [|[k0 v0] rest IH]; cbn; [intros _ H; discriminate H|].
  intros Hnd H1 H2; inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct (Nat.eqb_spec k1 k0) as [->|Hne1]; destruct (Nat.eqb_spec k2 k0) as [->|Hne2].
  - reflexivity.
  - injection H1 as ->; apply lookup_nat_in_snd in H2; contradiction.
  - injection H2 as ->; apply lookup_nat_in_snd in H1; contradiction.
  - exact (IH Hnd' H1 H2).
Qed.

(** ** Extended phased kernel ADT *)

Record pckx_kernel : Type := mk_pckx_kernel {
  pckx_init : async_mlir_stmt;
  pckx_init_lead : string;
  pckx_init_one : string;
  pckx_init_cons : string;
  pckx_init_prod : string;
  pckx_is_cons : string;
  pckx_prod_lead : string;
  pckx_prod_regs : nat;
  pckx_cons_regs : nat;
  pckx_ctiv : string;
  pckx_ptiv : string;
  pckx_tlo : string;
  pckx_tup : string;
  pckx_tst : string;
  pckx_ctg : string;
  pckx_cg : string;
  pckx_ptg : string;
  pckx_pg : string;
  pckx_pk : string;
  pckx_ck : string;
  pckx_chunks : string;
  pckx_ticks : string;
  pckx_prod_par : string;
  pckx_raw_par : string;
  pckx_cons_par : string;
  pckx_prod_full_tok : string;
  pckx_prev_tok : string;
  pckx_last_tok : string;
  pckx_tx_ssa : string;
  pckx_tx_bytes : nat;
  pckx_prod_pre : async_mlir_stmt;
  pckx_prod_tile_pre : async_mlir_stmt;
  pckx_prod_chunk_pre : async_mlir_stmt;
  pckx_prod_chunk_mid : async_mlir_stmt;
  pckx_prod_tmas : list nvvm_op;
  pckx_prod_conv : async_mlir_stmt;
  pckx_prod_chunk_post : async_mlir_stmt;
  pckx_cons_pre : async_mlir_stmt;
  pckx_cons_tile_pre : async_mlir_stmt;
  pckx_gi : string;
  pckx_ngr : string;
  pckx_gg : string;
  pckx_group_accs : list loop_arg;
  pckx_cons_group_pre : async_mlir_stmt;
  pckx_gcnt : string;
  pckx_cons_group_post : async_mlir_stmt;
  pckx_cons_accs : list loop_arg;
  pckx_cons_chunk_pre : async_mlir_stmt;
  pckx_cons_chunk_rd : async_mlir_stmt;
  pckx_cons_chunk_iss : async_mlir_stmt;
  pckx_cons_chunk_mid : async_mlir_stmt;
  pckx_pending_cond : string;
  pckx_last_cond : string;
  pckx_cons_tile_epi : async_mlir_stmt;
  pckx_tail_pre : async_mlir_stmt;
  pckx_tail_post : async_mlir_stmt
}.

Section PckxStmt.
  Variables n_cons prod_threads R : nat.
  Variables read_mode trailing_bar conv_mode group_mode : bool.

  Definition pckx_mbar_inits (k : pckx_kernel) : async_mlir_stmt :=
    AsyncRoleIf (pckx_init_lead k) [n_cons] true
      (AsyncSeq
         (async_seq (flat_map (fun s =>
            [AsyncNvvm (NvvmMbarInit (mk_mbar_ref s)
                          (if conv_mode then pckx_init_prod k else pckx_init_one k)
                          (if conv_mode then prod_threads else 1));
             AsyncNvvm (NvvmMbarInit (mk_mbar_ref (R + s)) (pckx_init_cons k) (128 * n_cons))] ++
            (if conv_mode then [AsyncNvvm (NvvmMbarInit (mk_mbar_ref (2 * R + s)) (pckx_init_one k) 1)] else []))
            (seq 0 R)))
         (AsyncNvvm NvvmFenceMbarInit))
      None.

  Definition pckx_prod_inner (k : pckx_kernel) : async_mlir_stmt :=
    let m_tma := mk_mbar_ref (if conv_mode then 2 * R else 0) in
    AsyncSeq (pckx_prod_chunk_pre k)
      (AsyncSeq
        (AsyncRoleIf (pckx_prod_lead k) [n_cons] true
           (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pckx_prod_par k) (pckx_ticks k))) None)
        (AsyncSeq (pckx_prod_chunk_mid k)
          (AsyncSeq
            (AsyncRoleIf (pckx_prod_lead k) [n_cons] true
               (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx m_tma (pckx_tx_ssa k) (pckx_tx_bytes k)))
                         (async_seq (map AsyncNvvm (pckx_prod_tmas k)))) None)
            (AsyncSeq
              (if conv_mode then
                 AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (pckx_raw_par k) (pckx_ticks k)))
                   (AsyncSeq (pckx_prod_conv k)
                     (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync "cta"%string))
                               (AsyncNvvm (NvvmMbarArrive (pckx_prod_full_tok k) (mk_mbar_ref 0) None))))
               else AsyncSkip)
              (pckx_prod_chunk_post k))))).

  Definition pckx_cons_inner (k : pckx_kernel) : async_mlir_stmt :=
    AsyncSeq (pckx_cons_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pckx_cons_par k) (pckx_ticks k)))
        (AsyncSeq (pckx_cons_chunk_rd k)
          (AsyncSeq (AsyncNvvm NvvmWgmmaFenceAligned)
            (AsyncSeq (pckx_cons_chunk_iss k)
              (AsyncSeq (AsyncNvvm NvvmWgmmaCommitGroup)
                (AsyncSeq (if read_mode then AsyncNvvm (NvvmFenceProxyAsync "cta"%string) else AsyncSkip)
                  (AsyncSeq (pckx_cons_chunk_mid k)
                    (AsyncSeq
                      (AsyncBranchIf (pckx_pending_cond k)
                         (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 1))
                                   (AsyncNvvm (NvvmMbarArriveStage (pckx_prev_tok k) (mk_mbar_ref R) (R - 1) None)))
                         None)
                      (AsyncBranchIf (pckx_last_cond k)
                         (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0))
                                   (AsyncNvvm (NvvmMbarArrive (pckx_last_tok k) (mk_mbar_ref R) None)))
                         None))))))))).

  Definition pckx_prod_arm (tlo tst : string) (k : pckx_kernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (pckx_prod_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "decrease"%string (pckx_prod_regs k)))
      (AsyncSeq (pckx_prod_pre k)
        (AsyncFor (pckx_ptiv k) tlo (pckx_tup k) tst [LaCounter (pckx_ptg k) "%c0"%string]
          (AsyncSeq (pckx_prod_tile_pre k)
            (AsyncSeq (AsyncFor (pckx_pk k) "%c0"%string (pckx_chunks k) "%c1"%string
                         [LaCounter (pckx_pg k) (pckx_ptg k)] (pckx_prod_inner k))
                      AsyncSkip)))).

  Definition pckx_cons_tile_body (k : pckx_kernel) : async_mlir_stmt :=
    if group_mode then
      AsyncSeq (pckx_cons_tile_pre k)
        (AsyncSeq
          (AsyncFor (pckx_gi k) "%c0"%string (pckx_ngr k) "%c1"%string
             (LaCounter (pckx_gg k) (pckx_ctg k) :: pckx_group_accs k)
             (AsyncSeq (pckx_cons_group_pre k)
               (AsyncSeq
                 (AsyncFor (pckx_ck k) "%c0"%string (pckx_gcnt k) "%c1"%string
                    (LaCounter (pckx_cg k) (pckx_gg k) :: pckx_cons_accs k)
                    (pckx_cons_inner k))
                 (pckx_cons_group_post k))))
          (pckx_cons_tile_epi k))
    else
      AsyncSeq (pckx_cons_tile_pre k)
        (AsyncSeq
          (AsyncFor (pckx_ck k) "%c0"%string (pckx_chunks k) "%c1"%string
             (LaCounter (pckx_cg k) (pckx_ctg k) :: pckx_cons_accs k)
             (pckx_cons_inner k))
          (pckx_cons_tile_epi k)).

  Definition pckx_cons_arm (tlo tst : string) (k : pckx_kernel) : async_mlir_stmt :=
    AsyncSeq (if Nat.eqb (pckx_cons_regs k) 0 then AsyncSkip
              else AsyncNvvm (NvvmSetMaxRegister "increase"%string (pckx_cons_regs k)))
      (AsyncSeq (pckx_cons_pre k)
        (AsyncFor (pckx_ctiv k) tlo (pckx_tup k) tst [LaCounter (pckx_ctg k) "%c0"%string]
          (pckx_cons_tile_body k))).

  Definition pckx_body_with (tlo tst : string) (k : pckx_kernel) : async_mlir_stmt :=
    AsyncSeq (pckx_init k)
      (AsyncSeq (pckx_mbar_inits k)
        (AsyncSeq (AsyncBarrier 0%N)
          (AsyncSeq (AsyncRoleIf (pckx_is_cons k) (seq 0 n_cons) false
                       (pckx_cons_arm tlo tst k) (Some (pckx_prod_arm tlo tst k)))
            (AsyncSeq (pckx_tail_pre k)
              (AsyncSeq (if trailing_bar then AsyncBarrier 0%N else AsyncSkip)
                        (pckx_tail_post k)))))).

  Definition pckx_print_prog (k : pckx_kernel) : async_mlir_stmt := pckx_body_with (pckx_tlo k) (pckx_tst k) k.
  Definition pckx_prog (k : pckx_kernel) : async_mlir_stmt := pckx_body_with "%c0"%string "%c1"%string k.
End PckxStmt.

(** ** Printing hook defining direct slot/mbar refs for outer counter loops too *)

Fixpoint strip_inner_loops (s : async_mlir_stmt) : async_mlir_stmt :=
  match s with
  | AsyncFor _ _ _ _ _ _ => AsyncSkip
  | AsyncSeq a b => AsyncSeq (strip_inner_loops a) (strip_inner_loops b)
  | AsyncRoleIf p act el tb eo =>
      AsyncRoleIf p act el (strip_inner_loops tb) (option_map strip_inner_loops eo)
  | AsyncBranchIf c tb eo =>
      AsyncBranchIf c (strip_inner_loops tb) (option_map strip_inner_loops eo)
  | AsyncLocalIf c body => AsyncLocalIf c (strip_inner_loops body)
  | AsyncBranchIfV c rs tb eb => AsyncBranchIfV c rs (strip_inner_loops tb) (strip_inner_loops eb)
  | other => other
  end.

Definition pckx_kernel_hook (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (rs : ring_spec) : async_print_hook :=
  mk_async_print_hook kslot kslot_cl kmbar (kernel_op_pre rs)
    (fun ind k body => ext_print_ref_defs rs ind (Some k) (strip_inner_loops body))
    (ext_prim_line rp) (ext_ty_text rt) false.

(** ** Decidable checks, trace projection, and soundness via [PhasedKnow.pc_program_sound] *)

Section PckxCheck.
  Variable rs : ring_spec.
  Variables n_cons prod_threads R : nat.
  Variables read_mode trailing_bar conv_mode group_mode : bool.
  Variables ob raw_ob : list nat.
  Variables vote_bufs bulk_bufs : list (role_id * nat).
  Variable AR : list reg_id.

  Notation base := (rs_slot_base rs).
  Notation depth := (rs_slot_depth rs).

  Definition pckx_threads : role_id -> nat := fun r => if r <? n_cons then 128 else prod_threads.
  Definition pckx_cfg : async_check_cfg := ring_spec_cfg rs.
  Definition pckx_all_bufs : list nat := ob ++ map snd vote_bufs ++ map snd bulk_bufs.

  Definition pckx_rp : pc_ring_params :=
    mk_pc_ring_params
      n_cons prod_threads R
      (S (list_max (map (fun b => base b + depth b - 1) pckx_all_bufs)))
      (fun s => map (fun b => base b + s) ob)
      n_cons AR read_mode trailing_bar
      (fun c => option_map (fun vb => base vb) (lookup_nat c vote_bufs))
      (fun c => match lookup_nat c bulk_bufs with Some fb => [base fb] | None => [] end)
      conv_mode
      (fun s => map (fun b => base b + s) raw_ob).

  Definition pckx_priv_nonempty : bool :=
    negb (match vote_bufs with [] => true | _ => false end) ||
    negb (match bulk_bufs with [] => true | _ => false end).

  Definition pckx_lay_okb : bool :=
    (1 <=? n_cons) &&
    (0 <? prod_threads) && Nat.eqb (prod_threads mod 32) 0 &&
    (2 <=? R) &&
    negb (match ob with [] => true | _ => false end) && nodupb pckx_all_bufs &&
    nat_list_eqb (rs_roles rs) (seq 0 (S n_cons)) &&
    Nat.eqb (rs_num_stages rs) R &&
    Nat.eqb (rs_mbar_depth rs) R &&
    rs_parity_phased rs &&
    negb (rs_parity_flip rs 0) && rs_parity_flip rs R &&
    forallb (fun b => Nat.eqb (depth b) R) ob &&
    forallb (fun p => (fst p <? n_cons) && Nat.eqb (depth (snd p)) 1) vote_bufs &&
    forallb (fun p => (fst p <? n_cons) && Nat.eqb (depth (snd p)) 1) bulk_bufs &&
    (negb pckx_priv_nonempty || (2 + n_cons <=? 16)) &&
    forallb (fun a => forallb (fun b =>
      Nat.eqb a b || Nat.leb (base a + depth a) (base b) || Nat.leb (base b + depth b) (base a))
      pckx_all_bufs) pckx_all_bufs &&
    (if conv_mode then
       (2 + n_cons <? 16) &&
       negb (match raw_ob with [] => true | _ => false end) && nodupb raw_ob &&
       forallb (fun b => nat_in_list b ob) raw_ob &&
       negb (rs_parity_flip rs (2 * R)) &&
       forallb (fun s => Nat.eqb (rs_tokens rs (2 * R + s)) (length raw_ob)) (seq 0 R)
     else
       forallb (fun s => Nat.eqb (rs_tokens rs s) (length ob)) (seq 0 R)).

  (** *** Producer TMA op checker *)
  Definition pckx_tma_mbar : nat := if conv_mode then 2 * R else 0.
  Definition pckx_tma_ob : list nat := if conv_mode then raw_ob else ob.

  Definition pckx_tma_op_okb (b : nat) (op : nvvm_op) : bool :=
    match op with
    | NvvmCpAsyncBulkTensorLoad r _ m _ None _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) pckx_tma_mbar
    | NvvmCpAsyncBulkTensorLoadN _ r _ m _ _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) pckx_tma_mbar
    | NvvmTmaIm2colLoad r _ m _ _ _ =>
        Nat.eqb (ssr_buf r) b && Nat.eqb (ssr_stage r) 0 && Nat.eqb (mr_id m) pckx_tma_mbar
    | _ => false
    end.

  Definition pckx_tmas_okb (ops : list nvvm_op) : bool :=
    Nat.eqb (length ops) (length pckx_tma_ob) &&
    forallb (fun bo => pckx_tma_op_okb (fst bo) (snd bo)) (combine pckx_tma_ob ops).

  (** *** Producer converter-step checker and constructive extractor *)
  Fixpoint remove_nat (x : nat) (l : list nat) : list nat :=
    match l with
    | [] => []
    | y :: rest => if Nat.eqb x y then remove_nat x rest else y :: remove_nat x rest
    end.

  Lemma remove_nat_eq : forall x l, remove_nat x l = remove Nat.eq_dec x l.
  Proof.
    intros x l; induction l as [|y l IH]; [reflexivity|].
    cbn; destruct (Nat.eqb_spec x y) as [->|Hne]; destruct (Nat.eq_dec y y);
      try destruct (Nat.eq_dec x y); try congruence; f_equal; exact IH.
  Qed.

  Record conv_track : Type := mk_conv_track {
    ct_ok : bool;
    ct_vis : list nat;
    ct_dr : list nat;
    ct_dw : list nat;
    ct_wr : list nat
  }.

  Definition conv_fail : conv_track := mk_conv_track false [] [] [] [].

  Definition conv_step_read (st : conv_track) (r : smem_slot_ref) : conv_track :=
    if ct_ok st && Nat.eqb (ssr_stage r) 0 &&
       nat_in_list (ssr_buf r) ob && nat_in_list (ssr_buf r) (ct_vis st) &&
       negb (nat_in_list (ssr_buf r) (ct_dw st))
    then mk_conv_track true (ct_vis st) (ssr_buf r :: ct_dr st) (ct_dw st) (remove_nat (ssr_buf r) (ct_wr st))
    else conv_fail.

  Definition conv_step_write (st : conv_track) (r : smem_slot_ref) : conv_track :=
    if ct_ok st && Nat.eqb (ssr_stage r) 0 &&
       nat_in_list (ssr_buf r) ob &&
       negb (nat_in_list (ssr_buf r) (ct_dr st)) &&
       negb (nat_in_list (ssr_buf r) (ct_dw st))
    then mk_conv_track true (ct_vis st) (ct_dr st) (ssr_buf r :: ct_dw st) (ssr_buf r :: ct_wr st)
    else conv_fail.

  Fixpoint pckx_conv_run (st : conv_track) (s : async_mlir_stmt) : conv_track :=
    if negb (ct_ok st) then conv_fail else
    match s with
    | AsyncSeq a b => pckx_conv_run (pckx_conv_run st a) b
    | AsyncNvvm (NvvmSmemLoadAt _ _ r _)
    | AsyncNvvm (NvvmSmemLoadVec2At _ _ _ r _)
    | AsyncNvvm (NvvmSmemLoadVec4At _ _ _ _ _ r _) => conv_step_read st r
    | AsyncNvvm (NvvmSmemStoreN _ r _ _)
    | AsyncNvvm (NvvmSmemStoreVec2At _ _ _ r _)
    | AsyncNvvm (NvvmSmemStoreVec4At _ _ _ _ _ r _)
    | AsyncNvvm (NvvmSmemStoreVec4N _ r _ _) => conv_step_write st r
    | AsyncNvvm (NvvmNamedBarrier _ _ bid th) =>
        if Nat.eqb bid (2 + n_cons) && Nat.eqb th prod_threads
        then mk_conv_track true (ct_dw st ++ ct_vis st) [] [] (ct_wr st)
        else conv_fail
    | _ => if pck_sc_okb s then st else conv_fail
    end.

  Definition pckx_conv_okb (s : async_mlir_stmt) : bool :=
    if conv_mode then
      let fin := pckx_conv_run (mk_conv_track true raw_ob [] [] []) s in
      ct_ok fin && forallb (fun b => nat_in_list b (ct_wr fin)) ob
    else true.

  (** *** Consumer epilogue checker *)
  Definition pckx_is_vote_block (c : role_id) (s : async_mlir_stmt) : bool :=
    match lookup_nat c vote_bufs, s with
    | Some vb,
      AsyncSeq (AsyncNvvm (NvvmVoteStore _ b1 w1 _))
        (AsyncSeq (AsyncNvvm (NvvmNamedBarrier _ _ bid1 th1))
          (AsyncSeq (AsyncNvvm (NvvmVoteRead _ [(b2, w2)]))
            (AsyncNvvm (NvvmNamedBarrier _ _ bid2 th2)))) =>
        Nat.eqb w1 4 && Nat.eqb w2 4 && Nat.eqb th1 128 && Nat.eqb th2 128 &&
        Nat.eqb (ssr_buf b1) vb && Nat.eqb (ssr_stage b1) 0 &&
        Nat.eqb (ssr_buf b2) vb && Nat.eqb (ssr_stage b2) 0 &&
        Nat.eqb bid1 (2 + c) && Nat.eqb bid2 (2 + c)
    | _, _ => false
    end.

  Definition pckx_bulk_store_info (s : async_mlir_stmt) : option (smem_slot_ref * list nat) :=
    match s with
    | AsyncNvvm (NvvmSmemStoreN _ d1 w0 ws) => Some (d1, map fst (smem_store_words w0 ws))
    | AsyncNvvm (NvvmSmemStoreVec2N _ d1 w0 ws) =>
        Some (d1, flat_map (fun x => [fst (fst x); snd (fst x)]) (w0 :: ws))
    | _ => None
    end.

  Definition pckx_is_bulk_block (c : role_id) (s : async_mlir_stmt) : bool :=
    match lookup_nat c bulk_bufs, s with
    | Some fb,
      AsyncSeq pre_sc
        (AsyncSeq s_st
          (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync _))
            (AsyncSeq (AsyncNvvm (NvvmNamedBarrier _ _ bid1 th1))
              (AsyncSeq (AsyncRoleIf _ [c'] true
                           (AsyncSeq (AsyncNvvm (NvvmCpAsyncBulkTensorStore _ d2 _))
                             (AsyncSeq (AsyncNvvm NvvmCpAsyncBulkCommitGroup)
                               (AsyncNvvm (NvvmCpAsyncBulkWaitGroup kp ro))))
                           None)
                (AsyncNvvm (NvvmNamedBarrier _ _ bid2 th2)))))) =>
        match pckx_bulk_store_info s_st with
        | Some (d1, _) =>
            pck_sc_okb pre_sc &&
            Nat.eqb c' c && Nat.eqb kp 0 && negb ro &&
            Nat.eqb th1 128 && Nat.eqb th2 128 &&
            Nat.eqb (ssr_buf d1) fb && Nat.eqb (ssr_stage d1) 0 &&
            Nat.eqb (ssr_buf d2) fb && Nat.eqb (ssr_stage d2) 0 &&
            Nat.eqb bid1 (2 + c) && Nat.eqb bid2 (2 + c)
        | None => false
        end
    | _, _ => false
    end.

  Definition pckx_is_scratch_block (c : role_id) (s : async_mlir_stmt) : bool :=
    match lookup_nat c bulk_bufs, s with
    | Some fb,
      AsyncSeq pre_sc
        (AsyncSeq (AsyncNvvm (NvvmSmemStoreCondN _ _ d1 _ _))
          (AsyncSeq (AsyncNvvm (NvvmNamedBarrier _ _ bid1 th1))
            (AsyncSeq rd_pre
              (AsyncSeq (AsyncFor _ _ _ _ iargs
                           (AsyncSeq rd_sc1 (AsyncSeq (AsyncNvvm (NvvmSmemLoadAt _ _ d2 _)) rd_sc2)))
                (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync _))
                  (AsyncNvvm (NvvmNamedBarrier _ _ bid2 th2))))))) =>
        pck_sc_okb pre_sc && pck_sc_okb rd_pre &&
        forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) iargs &&
        pck_sc_okb rd_sc1 && pck_sc_okb rd_sc2 &&
        Nat.eqb th1 128 && Nat.eqb th2 128 &&
        Nat.eqb (ssr_buf d1) fb && Nat.eqb (ssr_stage d1) 0 &&
        Nat.eqb (ssr_buf d2) fb && Nat.eqb (ssr_stage d2) 0 &&
        Nat.eqb bid1 (2 + c) && Nat.eqb bid2 (2 + c)
    | _, _ => false
    end.

  Fixpoint split_rd_iters (carry : list epoch_action) (iters : list (list epoch_action * list epoch_action))
      : list (list epoch_action) * list epoch_action :=
    match iters with
    | [] => ([], carry)
    | (a, b) :: rest =>
        let '(rds, tail) := split_rd_iters b rest in
        ((carry ++ a) :: rds, tail)
    end.

  Fixpoint pckx_epi_check (c : role_id) (s : async_mlir_stmt) : bool * nat :=
    match s with
    | AsyncSeq a b =>
        if pckx_is_vote_block c (AsyncSeq a b) then (true, 1)
        else if pckx_is_bulk_block c (AsyncSeq a b) then (true, 0)
        else if pckx_is_scratch_block c (AsyncSeq a b) then (true, 0)
        else if pck_sc_okb (AsyncSeq a b) then (true, 0)
        else
          let '(ok1, v1) := pckx_epi_check c a in
          let '(ok2, v2) := pckx_epi_check c b in
          (ok1 && ok2 && (v1 + v2 <=? 1), v1 + v2)
    | AsyncFor _ _ _ _ iargs body =>
        if pck_sc_okb s then (true, 0)
        else if forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) iargs then
          let '(ok, v) := pckx_epi_check c body in (ok && (v =? 0), 0)
        else (false, 0)
    | AsyncRoleIf _ act false tb eo =>
        if nat_in_list c act then pckx_epi_check c tb
        else match eo with Some eb => pckx_epi_check c eb | None => (true, 0) end
    | AsyncRoleIf _ _ true _ _ => (false, 0)
    | AsyncBranchIf _ tb eo =>
        if pck_sc_okb s then (true, 0)
        else
          let '(ok1, v1) := pckx_epi_check c tb in
          match eo with
          | Some eb => let '(ok2, v2) := pckx_epi_check c eb in (ok1 && ok2, Nat.max v1 v2)
          | None => (ok1, v1)
          end
    | AsyncSkip => (true, 0)
    | _ => if pck_sc_okb s then (true, 0) else (false, 0)
    end.

  Definition pckx_epi_okb (s : async_mlir_stmt) : bool :=
    forallb (fun c => let '(ok, v) := pckx_epi_check c s in ok && (v <=? 1)) (seq 0 n_cons).

  Definition pckx_okb (k : pckx_kernel) : bool :=
    pckx_lay_okb &&
    pck_sc_okb (pckx_init k) &&
    pck_sc_okb (pckx_prod_pre k) &&
    pck_sc_okb (pckx_prod_tile_pre k) &&
    pck_sc_okb (pckx_prod_chunk_pre k) &&
    pck_sc_okb (pckx_prod_chunk_mid k) &&
    pckx_tmas_okb (pckx_prod_tmas k) &&
    pckx_conv_okb (pckx_prod_conv k) &&
    pck_sc_okb (pckx_prod_chunk_post k) &&
    pck_sc_okb (pckx_cons_pre k) &&
    pck_sc_okb (pckx_cons_tile_pre k) &&
    (if group_mode then pck_sc_okb (pckx_cons_group_pre k) && pck_sc_okb (pckx_cons_group_post k) else true) &&
    pck_scx_okb AR (pckx_cons_chunk_pre k) &&
    pck_rd_okb read_mode ob AR (pckx_cons_chunk_rd k) &&
    pck_iss_okb ob AR (pckx_cons_chunk_iss k) &&
    pck_scx_okb AR (pckx_cons_chunk_mid k) &&
    pckx_epi_okb (pckx_cons_tile_epi k) &&
    pck_sc_okb (pckx_tail_pre k) &&
    pck_sc_okb (pckx_tail_post k).

  (** *** Per-role trace projection and constructive step/epi extractors *)
  Section Trace.
    Variable bo : list nat -> bool.
    Variable tc : list nat -> nat.
    Variables T C : nat.

    Definition pckx_str (r : role_id) (el : bool) (it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
      stmt_trace pckx_threads bo tc pckx_cfg [r] el it p s.

    Fixpoint pckx_epi_trace (c it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
      match s with
      | AsyncSeq a b => pckx_epi_trace c it (p ++ [0]) a ++ pckx_epi_trace c it (p ++ [1]) b
      | AsyncFor _ _ _ _ _ body =>
          concat (map (fun k => pckx_epi_trace c k (p ++ [k]) body) (seq it (tc p - it)))
      | AsyncRoleIf _ act el' tb eo =>
          if nat_in_list c act then
            if el' then pckx_str c true it (p ++ [0]) tb else pckx_epi_trace c it (p ++ [0]) tb
          else match eo with Some eb => pckx_epi_trace c it (p ++ [1]) eb | None => [] end
      | AsyncBranchIf _ tb eo =>
          if bo p then pckx_epi_trace c it (p ++ [0]) tb
          else match eo with Some eb => pckx_epi_trace c it (p ++ [1]) eb | None => [] end
      | AsyncSkip => []
      | _ => pckx_str c false it p s
      end.

    Fixpoint pckx_conv_extract (it : nat) (p : list nat) (s : async_mlir_stmt) : list pc_conv_step :=
      match s with
      | AsyncSeq a b => pckx_conv_extract it (p ++ [0]) a ++ pckx_conv_extract it (p ++ [1]) b
      | AsyncNvvm (NvvmSmemLoadAt _ dst r _) =>
          [ConvRead (base (ssr_buf r) + it mod R); ConvSc [ActScalarRegWrite n_cons dst]]
      | AsyncNvvm (NvvmSmemLoadVec2At _ d0 d1 r _) =>
          [ConvRead (base (ssr_buf r) + it mod R); ConvSc [ActScalarRegWrite n_cons d0; ActScalarRegWrite n_cons d1]]
      | AsyncNvvm (NvvmSmemLoadVec4At _ d0 d1 d2 d3 r _) =>
          [ConvRead (base (ssr_buf r) + it mod R);
           ConvSc [ActScalarRegWrite n_cons d0; ActScalarRegWrite n_cons d1;
                   ActScalarRegWrite n_cons d2; ActScalarRegWrite n_cons d3]]
      | AsyncNvvm (NvvmSmemStoreN _ r w0 ws) =>
          [ConvSc (map (ActScalarRegRead n_cons) (map fst (smem_store_words w0 ws)));
           ConvWrite (base (ssr_buf r) + it mod R)]
      | AsyncNvvm (NvvmSmemStoreVec2At _ v0 v1 r _) =>
          [ConvSc [ActScalarRegRead n_cons v0; ActScalarRegRead n_cons v1];
           ConvWrite (base (ssr_buf r) + it mod R)]
      | AsyncNvvm (NvvmSmemStoreVec4At _ v0 v1 v2 v3 r _) =>
          [ConvSc [ActScalarRegRead n_cons v0; ActScalarRegRead n_cons v1;
                   ActScalarRegRead n_cons v2; ActScalarRegRead n_cons v3];
           ConvWrite (base (ssr_buf r) + it mod R)]
      | AsyncNvvm (NvvmSmemStoreVec4N _ r w0 ws) =>
          [ConvSc (flat_map (fun x =>
                     let '(v0, v1, v2, v3) := fst x in
                     [ActScalarRegRead n_cons v0; ActScalarRegRead n_cons v1;
                      ActScalarRegRead n_cons v2; ActScalarRegRead n_cons v3]) (w0 :: ws));
           ConvWrite (base (ssr_buf r) + it mod R)]
      | AsyncNvvm (NvvmNamedBarrier _ _ _ _) => [ConvBar]
      | _ => [ConvSc (pckx_str n_cons false it p s)]
      end.

    Fixpoint pckx_epi_extract (c it : nat) (p : list nat) (s : async_mlir_stmt) : list pc_epi_item :=
      match s with
      | AsyncSeq a b =>
          if pckx_is_vote_block c (AsyncSeq a b) then
            match lookup_nat c vote_bufs with
            | Some vb => [EpiVote (base vb) it]
            | None => []
            end
          else if pckx_is_bulk_block c (AsyncSeq a b) then
            match lookup_nat c bulk_bufs, b with
            | Some fb, AsyncSeq s_st _ =>
                match pckx_bulk_store_info s_st with
                | Some (_, rds) =>
                    [EpiBulk [(pckx_str c false it (p ++ [0]) a ++
                               map (ActScalarRegRead c) rds, base fb)] []]
                | None => []
                end
            | _, _ => []
            end
          else if pckx_is_scratch_block c (AsyncSeq a b) then
            match lookup_nat c bulk_bufs, b with
            | Some fb,
              AsyncSeq (AsyncNvvm (NvvmSmemStoreCondN _ cond _ w0 ws))
                (AsyncSeq _
                  (AsyncSeq rd_pre
                    (AsyncSeq (AsyncFor _ _ _ _ _
                                 (AsyncSeq rd_sc1 (AsyncSeq (AsyncNvvm (NvvmSmemLoadAt _ dst _ _)) rd_sc2)))
                              _))) =>
                let p_rdpre := (((p ++ [1]) ++ [1]) ++ [1]) ++ [0] in
                let p_for := ((((p ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [0] in
                let iters := map (fun k =>
                  (pckx_str c false k ((p_for ++ [k]) ++ [0]) rd_sc1,
                   ActScalarRegWrite c dst :: pckx_str c false k (((p_for ++ [k]) ++ [1]) ++ [1]) rd_sc2))
                  (seq it (tc p_for - it)) in
                let '(rds, mid_sc) := split_rd_iters (pckx_str c false it p_rdpre rd_pre) iters in
                [EpiScratch (base fb)
                   (pckx_str c false it (p ++ [0]) a ++
                    ActScalarRegRead c cond :: map (fun w => ActScalarRegRead c (fst w)) (smem_store_words w0 ws))
                   rds mid_sc []]
            | _, _ => []
            end
          else if pck_sc_okb (AsyncSeq a b) then [EpiSc (pckx_str c false it p (AsyncSeq a b))]
          else pckx_epi_extract c it (p ++ [0]) a ++ pckx_epi_extract c it (p ++ [1]) b
      | AsyncFor _ _ _ _ _ body =>
          if pck_sc_okb s then [EpiSc (pckx_str c false it p s)]
          else flat_map (fun k => pckx_epi_extract c k (p ++ [k]) body) (seq it (tc p - it))
      | AsyncRoleIf _ act false tb eo =>
          if nat_in_list c act then pckx_epi_extract c it (p ++ [0]) tb
          else match eo with Some eb => pckx_epi_extract c it (p ++ [1]) eb | None => [] end
      | AsyncBranchIf _ tb eo =>
          if pck_sc_okb s then [EpiSc (pckx_str c false it p s)]
          else if bo p then pckx_epi_extract c it (p ++ [0]) tb
          else match eo with Some eb => pckx_epi_extract c it (p ++ [1]) eb | None => [] end
      | AsyncSkip => []
      | _ => [EpiSc (pckx_str c false it p s)]
      end.

    Definition pckx_prod_tile_trace (t : nat) (k : pckx_kernel) : list epoch_action :=
      let m_tma := mk_mbar_ref (if conv_mode then 2 * R else 0) in
      pckx_str n_cons false (t * C) [1; 0; t] (pckx_prod_tile_pre k) ++
      flat_map (fun pk =>
        let g := t * C + pk in
        pckx_str n_cons false g [1; 1; t; pk] (pckx_prod_chunk_pre k) ++
        pckx_str n_cons true g [1; 2; t; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pckx_prod_par k) (pckx_ticks k))) ++
        pckx_str n_cons false g [1; 3; t; pk] (pckx_prod_chunk_mid k) ++
        pckx_str n_cons true g [1; 4; t; pk]
          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx m_tma (pckx_tx_ssa k) (pckx_tx_bytes k)))
                    (async_seq (map AsyncNvvm (pckx_prod_tmas k)))) ++
        (if conv_mode then
           pckx_str n_cons false g [1; 6; t; pk]
             (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (pckx_raw_par k) (pckx_ticks k))) ++
           pckx_str n_cons false g [1; 7; t; pk] (pckx_prod_conv k) ++
           [ActFenceProxyAsync n_cons false] ++
           pckx_str n_cons false g [1; 8; t; pk]
             (AsyncNvvm (NvvmMbarArrive (pckx_prod_full_tok k) (mk_mbar_ref 0) None))
         else []) ++
        pckx_str n_cons false g [1; 5; t; pk] (pckx_prod_chunk_post k))
        (seq 0 C).

    Definition pckx_cons_chunk_trace (c t ck : nat) (has_prev is_drain : bool) (k : pckx_kernel) : list epoch_action :=
      let g := t * C + ck in
      pckx_str c false g [2; 1; t; ck] (pckx_cons_chunk_pre k) ++
      pckx_str c false g [2; 2; t; ck]
        (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pckx_cons_par k) (pckx_ticks k))) ++
      pckx_str c false g [2; 3; t; ck] (pckx_cons_chunk_rd k) ++
      [ActWgmmaFence c] ++
      pckx_str c false g [2; 4; t; ck] (pckx_cons_chunk_iss k) ++
      [ActWgmmaCommit c] ++
      (if read_mode then [ActFenceProxyAsync c false] else []) ++
      pckx_str c false g [2; 5; t; ck] (pckx_cons_chunk_mid k) ++
      (if has_prev then
         [ActWgmmaWait c 1] ++
         pckx_str c false g [2; 6; t; ck]
           (AsyncNvvm (NvvmMbarArriveStage (pckx_prev_tok k) (mk_mbar_ref R) (R - 1) None))
       else []) ++
      (if is_drain then
         [ActWgmmaWait c 0] ++
         pckx_str c false g [2; 7; t; ck]
           (AsyncNvvm (NvvmMbarArrive (pckx_last_tok k) (mk_mbar_ref R) None))
       else []).

    Definition pckx_cons_tile_trace (c t : nat) (k : pckx_kernel) : list epoch_action :=
      pckx_str c false (t * C) [2; 0; t] (pckx_cons_tile_pre k) ++
      (if group_mode then
         let ngr := (C + 3) / 4 in
         flat_map (fun gi =>
           let gc0 := 4 * gi in
           let gcnt := Nat.min 4 (C - gc0) in
           pckx_str c false (t * C + gc0) [2; 9; t; gi] (pckx_cons_group_pre k) ++
           flat_map (fun ci =>
             pckx_cons_chunk_trace c t (gc0 + ci) (negb (ci =? 0)) (ci =? gcnt - 1) k)
             (seq 0 gcnt) ++
           pckx_str c false (t * C + gc0 + gcnt - 1) [2; 10; t; gi] (pckx_cons_group_post k))
           (seq 0 ngr)
       else
         flat_map (fun ck =>
           pckx_cons_chunk_trace c t ck (negb (ck =? 0)) (ck =? C - 1) k)
           (seq 0 C)) ++
      pckx_epi_trace c (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k).

    Definition pckx_trace (k : pckx_kernel) : role_progs :=
      fun r =>
        if r <? S n_cons then
          pckx_str r false 0 [0; 0] (pckx_init k) ++
          (if r =? n_cons then mbar_init_acts pckx_rp else []) ++
          [pc_bar0 pckx_rp] ++
          (if r <? n_cons then
             pckx_str r false 0 [2] (pckx_cons_pre k) ++
             flat_map (fun t => pckx_cons_tile_trace r t k) (seq 0 T)
           else
             pckx_str n_cons false 0 [1] (pckx_prod_pre k) ++
             flat_map (fun t => pckx_prod_tile_trace t k) (seq 0 T)) ++
          pckx_str r false 0 [3; 0] (pckx_tail_pre k) ++
          (if trailing_bar then [pc_bar0 pckx_rp] else []) ++
          pckx_str r false 0 [3; 1] (pckx_tail_post k)
        else [].
  End Trace.

  (** *** Soundness proof *)
  Section Sound.
    Hypothesis Hlay : pckx_lay_okb = true.

    Lemma pckx_nodup_of_nodupb : forall xs, nodupb xs = true -> NoDup xs.
    Proof.
      induction xs as [|x l IH]; [intros _; constructor|].
      cbn [nodupb]; intros H; apply andb_prop in H as [Hnin H].
      constructor; [|exact (IH H)].
      intros Hin; apply nat_in_list_true_iff in Hin; rewrite Hin in Hnin; discriminate.
    Qed.

    Lemma pckx_lay_parts :
      1 <= n_cons /\ 0 < prod_threads /\ prod_threads mod 32 = 0 /\ 2 <= R /\
      ob <> [] /\ NoDup pckx_all_bufs /\
      rs_roles rs = seq 0 (S n_cons) /\ rs_num_stages rs = R /\ rs_mbar_depth rs = R /\
      rs_parity_phased rs = true /\ rs_parity_flip rs 0 = false /\ rs_parity_flip rs R = true /\
      (forall b, In b ob -> depth b = R) /\
      (forall c vb, In (c, vb) vote_bufs -> c < n_cons /\ depth vb = 1) /\
      (forall c fb, In (c, fb) bulk_bufs -> c < n_cons /\ depth fb = 1) /\
      ((vote_bufs <> [] \/ bulk_bufs <> []) -> 2 + n_cons <= 16) /\
      (forall a b, In a pckx_all_bufs -> In b pckx_all_bufs ->
        a = b \/ base a + depth a <= base b \/ base b + depth b <= base a) /\
      (conv_mode = true ->
        2 + n_cons < 16 /\ raw_ob <> [] /\ NoDup raw_ob /\
        (forall b, In b raw_ob -> In b ob) /\
        rs_parity_flip rs (2 * R) = false /\
        (forall s, s < R -> rs_tokens rs (2 * R + s) = length raw_ob)) /\
      (conv_mode = false ->
        forall s, s < R -> rs_tokens rs s = length ob).
    Proof.
      unfold pckx_lay_okb in Hlay; repeat rewrite andb_true_iff in Hlay.
      destruct Hlay as (((((((((((((((((H1 & H2) & H3) & H4) & H5) & H6) & H7) & H8) & H9) & H10) & H11) & H12) & H13) & H14) & H15) & H16) & H17) & H18).
      apply Nat.leb_le in H1, H4; apply Nat.ltb_lt in H2; apply Nat.eqb_eq in H3, H8, H9; apply negb_true_iff in H11.
      assert (Hob_ne : ob <> []) by (destruct ob; discriminate).
      assert (Hall_nd : NoDup pckx_all_bufs) by (apply pckx_nodup_of_nodupb; exact H6).
      assert (Hroles : rs_roles rs = seq 0 (S n_cons)) by (apply nat_list_eqb_eq; exact H7).
      split; [exact H1|split; [exact H2|split; [exact H3|split; [exact H4|split; [exact Hob_ne|split; [exact Hall_nd|split; [exact Hroles|split; [exact H8|split; [exact H9|split; [exact H10|split; [exact H11|split; [exact H12|]]]]]]]]]]]].
      split; [intros b Hb; apply Nat.eqb_eq; rewrite forallb_forall in H13; exact (H13 b Hb)|].
      split; [intros c vb Hin; rewrite forallb_forall in H14; specialize (H14 (c, vb) Hin); cbn in H14;
              apply andb_prop in H14 as [A B]; apply Nat.ltb_lt in A; apply Nat.eqb_eq in B; split; assumption|].
      split; [intros c fb Hin; rewrite forallb_forall in H15; specialize (H15 (c, fb) Hin); cbn in H15;
              apply andb_prop in H15 as [A B]; apply Nat.ltb_lt in A; apply Nat.eqb_eq in B; split; assumption|].
      split; [intros [Hv|Hb]; unfold pckx_priv_nonempty in H16;
                [destruct vote_bufs; [contradiction|]|destruct bulk_bufs; [contradiction|]];
                cbn [negb orb] in H16; rewrite ?orb_true_r in H16; cbn [negb orb] in H16;
                apply Nat.leb_le; exact H16|].
      split; [intros a b Ha Hb; rewrite forallb_forall in H17; specialize (H17 a Ha);
              rewrite forallb_forall in H17; specialize (H17 b Hb);
              rewrite !orb_true_iff in H17; destruct H17 as [[E|L1]|L2];
              [left; apply Nat.eqb_eq; exact E|right; left; apply Nat.leb_le; exact L1|right; right; apply Nat.leb_le; exact L2]|].
      split.
      - intros Ecm; rewrite Ecm in H18; repeat rewrite andb_true_iff in H18;
        destruct H18 as (((((C1 & C2) & C3) & C4) & C5) & C6);
        apply Nat.ltb_lt in C1; apply negb_true_iff in C5;
        split; [exact C1|split; [destruct raw_ob; discriminate|split; [apply pckx_nodup_of_nodupb; exact C3|split; [intros b Hb; rewrite forallb_forall in C4; apply nat_in_list_true_iff, C4; exact Hb|split; [exact C5|intros s Hs; rewrite forallb_forall in C6; apply Nat.eqb_eq, C6, in_seq; lia]]]]].
      - intros Ecm s Hs; rewrite Ecm in H18; rewrite forallb_forall in H18;
        apply Nat.eqb_eq, H18, in_seq; lia.
    Qed.

    Lemma pckx_nodup_app : forall A (l1 l2 : list A), NoDup (l1 ++ l2) ->
      NoDup l1 /\ NoDup l2 /\ forall x, In x l1 -> ~ In x l2.
    Proof.
      intros A l1; induction l1 as [|a l1 IH]; intros l2 H; cbn in H.
      - repeat split; [constructor|exact H|intros x []].
      - inversion H as [|? ? Hnin Hnd]; subst; destruct (IH l2 Hnd) as (A1 & A2 & A3).
        repeat split; [constructor; [intro Hin; apply Hnin, in_or_app; left; exact Hin|exact A1]
                      |exact A2
                      |intros x [<-|Hx] Hin; [apply Hnin, in_or_app; right; exact Hin|exact (A3 x Hx Hin)]].
    Qed.

    Lemma pckx_list_max_ge : forall xs x, In x xs -> x <= list_max xs.
    Proof.
      induction xs as [|a xs IH]; intros x Hin; [contradiction|].
      unfold list_max; cbn [fold_right]; fold (list_max xs).
      destruct Hin as [<-|Hin]; [lia|specialize (IH x Hin); lia].
    Qed.

    Lemma pckx_rp_wf : pc_ring_wf pckx_rp.
    Proof.
      destruct pckx_lay_parts as (Hnc & Hpt & Hpt32 & HR & Hob_ne & Hall_nd & _ & _ & _ & _ & _ & _ &
                                  Hdep_ob & Hdep_v & Hdep_b & Hpriv & Hdisj & Hconv & _).
      unfold pckx_all_bufs in Hall_nd.
      destruct (pckx_nodup_app _ ob _ Hall_nd) as (Hob_nd & Hvb_nd & Hob_disj_vb).
      destruct (pckx_nodup_app _ (map snd vote_bufs) (map snd bulk_bufs) Hvb_nd) as (Hv_nd & Hb_nd & Hv_disj_b).
      assert (Hin_ob : forall b, In b ob -> In b pckx_all_bufs)
        by (intros b Hb; unfold pckx_all_bufs; apply in_or_app; left; exact Hb).
      assert (Hin_v : forall b, In b (map snd vote_bufs) -> In b pckx_all_bufs)
        by (intros b Hb; unfold pckx_all_bufs; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (Hin_b : forall b, In b (map snd bulk_bufs) -> In b pckx_all_bufs)
        by (intros b Hb; unfold pckx_all_bufs; apply in_or_app; right; apply in_or_app; right; exact Hb).
      assert (Hslot_lt : forall b o, In b pckx_all_bufs -> o < depth b ->
        base b + o < S (list_max (map (fun b0 => base b0 + depth b0 - 1) pckx_all_bufs))).
      { intros b o Hb Ho;
        pose proof (pckx_list_max_ge (map (fun b0 => base b0 + depth b0 - 1) pckx_all_bufs) (base b + depth b - 1)
                      (in_map (fun b0 => base b0 + depth b0 - 1) pckx_all_bufs b Hb)); lia. }
      constructor; cbn [pcr_n_cons pcr_prod_threads pcr_R pcr_init_role pcr_stage_slots pcr_n_slots
                        pcr_vote_slot pcr_bulk_slots pcr_conv_mode pcr_raw_slots pckx_rp];
        try assumption; try lia.
      - intros s Hs; split; [|split].
        + intros Hmap; destruct ob; [contradiction|discriminate Hmap].
        + clear - Hob_nd Hdisj Hin_ob Hdep_ob HR Hs.
          induction ob as [|a l IH]; [constructor|].
          inversion Hob_nd as [|? ? Hnin Hnd']; subst; cbn [map]; constructor.
          * intros Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Ha : In a (a :: l)) by (left; reflexivity); assert (Hb' : In b (a :: l)) by (right; exact Hb).
            pose proof (Hdep_ob a Ha); pose proof (Hdep_ob b Hb').
            destruct (Hdisj a b (Hin_ob a Ha) (Hin_ob b Hb')) as [<-|[L1|L2]]; [contradiction|lia|lia].
          * apply IH; [intros x Hx; apply Hdep_ob; right; exact Hx|exact Hnd'|intros x Hx; apply Hin_ob; right; exact Hx].
        + apply Forall_forall; intros x Hx; apply in_map_iff in Hx as [b [<- Hb]].
          apply Hslot_lt; [apply Hin_ob; exact Hb|rewrite (Hdep_ob b Hb); exact Hs].
      - intros s1 s2 x Hs1 Hs2 Hne Hx1 Hx2.
        apply in_map_iff in Hx1 as [a [Ha1 Ha]]; apply in_map_iff in Hx2 as [b [Hb2 Hb]].
        pose proof (Hdep_ob a Ha); pose proof (Hdep_ob b Hb).
        destruct (Hdisj a b (Hin_ob a Ha) (Hin_ob b Hb)) as [<-|[L1|L2]]; lia.
      - intros [c [Hc [Hv|Hb]]]; apply Hpriv.
        + destruct (lookup_nat c vote_bufs) as [vb|] eqn:Ev; [|contradiction].
          apply lookup_nat_in in Ev; left; destruct vote_bufs; [destruct Ev|discriminate].
        + destruct (lookup_nat c bulk_bufs) as [fb|] eqn:Eb; [|contradiction].
          apply lookup_nat_in in Eb; right; destruct bulk_bufs; [destruct Eb|discriminate].
      - intros c vs Hc Ev; destruct (lookup_nat c vote_bufs) as [vb|] eqn:Elv; [|discriminate].
        cbn [option_map] in Ev; injection Ev as <-.
        pose proof (lookup_nat_in _ _ _ _ Elv) as Hinv; pose proof (lookup_nat_in_snd _ _ _ _ Elv) as Hinv_s.
        destruct (Hdep_v c vb Hinv) as [_ Hdv].
        split; [replace (base vb) with (base vb + 0) by lia; apply Hslot_lt; [apply Hin_v; exact Hinv_s|lia]|].
        split.
        + intros s Hs Hin; apply in_map_iff in Hin as [b [Heq Hb]].
          assert (Hne_b : b <> vb) by (intro E; subst; apply (Hob_disj_vb vb Hb); apply in_or_app; left; exact Hinv_s).
          pose proof (Hdep_ob b Hb); destruct (Hdisj b vb (Hin_ob b Hb) (Hin_v vb Hinv_s)) as [E|[L1|L2]]; [contradiction|lia|lia].
        + split.
          * intros c' Hc' Hne' Ev'; destruct (lookup_nat c' vote_bufs) as [vb'|] eqn:Elv'; [|discriminate].
            cbn [option_map] in Ev'; injection Ev' as Heq.
            pose proof (lookup_nat_in _ _ _ _ Elv') as Hinv'; pose proof (lookup_nat_in_snd _ _ _ _ Elv') as Hinv_s'.
            destruct (Hdep_v c' vb' Hinv') as [_ Hdv'].
            destruct (Hdisj vb vb' (Hin_v vb Hinv_s) (Hin_v vb' Hinv_s')) as [E|[L1|L2]];
              [subst vb'; pose proof (lookup_nat_nodup_inj _ c c' vb vote_bufs Hv_nd Elv Elv'); congruence|lia|lia].
          * intros c' Hc' Hin; destruct (lookup_nat c' bulk_bufs) as [fb|] eqn:Elb; [|destruct Hin].
            destruct Hin as [Heq|[]].
            pose proof (lookup_nat_in _ _ _ _ Elb) as Hinb; pose proof (lookup_nat_in_snd _ _ _ _ Elb) as Hinb_s.
            destruct (Hdep_b c' fb Hinb) as [_ Hdb].
            assert (Hne_fb : vb <> fb) by (intro E; subst; exact (Hv_disj_b fb Hinv_s Hinb_s)).
            destruct (Hdisj vb fb (Hin_v vb Hinv_s) (Hin_b fb Hinb_s)) as [E|[L1|L2]]; [contradiction|lia|lia].
      - intros c Hc; destruct (lookup_nat c bulk_bufs) as [fb|] eqn:Elb;
          [|split; [constructor|split; [constructor|intros x []]]].
        pose proof (lookup_nat_in _ _ _ _ Elb) as Hinb; pose proof (lookup_nat_in_snd _ _ _ _ Elb) as Hinb_s.
        destruct (Hdep_b c fb Hinb) as [_ Hdb].
        split; [constructor; [intros []|constructor]|].
        split; [constructor; [replace (base fb) with (base fb + 0) by lia; apply Hslot_lt; [apply Hin_b; exact Hinb_s|lia]|constructor]|].
        intros x [<-|[]]; split.
        + intros s Hs Hin; apply in_map_iff in Hin as [b [Heq Hb]].
          assert (Hne_b : b <> fb) by (intro E; subst; apply (Hob_disj_vb fb Hb); apply in_or_app; right; exact Hinb_s).
          pose proof (Hdep_ob b Hb); destruct (Hdisj b fb (Hin_ob b Hb) (Hin_b fb Hinb_s)) as [E|[L1|L2]]; [contradiction|lia|lia].
        + intros c' Hc' Hne' Hin; destruct (lookup_nat c' bulk_bufs) as [fb'|] eqn:Elb'; [|destruct Hin].
          destruct Hin as [Heq|[]].
          pose proof (lookup_nat_in _ _ _ _ Elb') as Hinb'; pose proof (lookup_nat_in_snd _ _ _ _ Elb') as Hinb_s'.
          destruct (Hdep_b c' fb' Hinb') as [_ Hdb'].
          destruct (Hdisj fb fb' (Hin_b fb Hinb_s) (Hin_b fb' Hinb_s')) as [E|[L1|L2]];
            [subst fb'; pose proof (lookup_nat_nodup_inj _ c c' fb bulk_bufs Hb_nd Elb Elb'); congruence|lia|lia].
      - intros Ecm; destruct (Hconv Ecm) as (Hbar & Hrne & Hrnd & Hrsub & _).
        split; [exact Hbar|]; intros s Hs; split; [|split].
        + destruct raw_ob; [contradiction|discriminate].
        + clear - Hrnd Hrsub Hdisj Hin_ob Hdep_ob HR Hs.
          induction raw_ob as [|a l IH]; [constructor|].
          inversion Hrnd as [|? ? Hnin Hnd']; subst; cbn [map]; constructor.
          * intros Hin; apply in_map_iff in Hin as [b [Heq Hb]].
            assert (Ha : In a ob) by (apply Hrsub; left; reflexivity); assert (Hb' : In b ob) by (apply Hrsub; right; exact Hb).
            pose proof (Hdep_ob a Ha); pose proof (Hdep_ob b Hb').
            destruct (Hdisj a b (Hin_ob a Ha) (Hin_ob b Hb')) as [<-|[L1|L2]]; [contradiction|lia|lia].
          * apply IH; [exact Hnd'|intros x Hx; apply Hrsub; right; exact Hx].
        + apply Forall_forall; intros x Hx; apply in_map_iff in Hx as [b [<- Hb]].
          apply in_map_iff; exists b; split; [reflexivity|apply Hrsub; exact Hb].
    Qed.

    (** *** Index, parity, token helpers *)

    Lemma pckx_mbar_index_full : forall it, acc_mbar_index pckx_cfg (mk_mbar_ref 0) it = m_full (it mod R).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _);
      cbn [acc_mbar_index pckx_cfg ring_spec_cfg]; unfold rs_mbar_index, mk_mbar_ref, m_full; cbn [mr_id]; rewrite Hmd; lia.
    Qed.

    Lemma pckx_mbar_index_empty : forall it, acc_mbar_index pckx_cfg (mk_mbar_ref R) it = m_empty pckx_rp (it mod R).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _);
      cbn [acc_mbar_index pckx_cfg ring_spec_cfg]; unfold rs_mbar_index, mk_mbar_ref, m_empty; cbn [mr_id pcr_R pckx_rp]; rewrite Hmd; reflexivity.
    Qed.

    Lemma pckx_mbar_index_raw : forall it, acc_mbar_index pckx_cfg (mk_mbar_ref (2 * R)) it = m_raw pckx_rp (it mod R).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & _);
      cbn [acc_mbar_index pckx_cfg ring_spec_cfg]; unfold rs_mbar_index, mk_mbar_ref, m_raw; cbn [mr_id pcr_R pckx_rp]; rewrite Hmd; reflexivity.
    Qed.

    Lemma pckx_parity_full : forall it, acc_mbar_parity pckx_cfg (mk_mbar_ref 0) it = Nat.odd (it / R).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & Hph & Hf0 & _);
      cbn [acc_mbar_parity pckx_cfg ring_spec_cfg]; unfold rs_parity, mk_mbar_ref; cbn [mr_id]; rewrite Hph, Hmd, Hf0;
      destruct (Nat.odd (it / R)); reflexivity.
    Qed.

    Lemma pckx_parity_empty : forall it, acc_mbar_parity pckx_cfg (mk_mbar_ref R) it = negb (Nat.odd (it / R)).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & Hph & _ & HfR & _);
      cbn [acc_mbar_parity pckx_cfg ring_spec_cfg]; unfold rs_parity, mk_mbar_ref; cbn [mr_id]; rewrite Hph, Hmd, HfR;
      destruct (Nat.odd (it / R)); reflexivity.
    Qed.

    Lemma pckx_parity_raw : conv_mode = true -> forall it, acc_mbar_parity pckx_cfg (mk_mbar_ref (2 * R)) it = Nat.odd (it / R).
    Proof.
      intros Ecm it; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & Hmd & Hph & _ & _ & _ & _ & _ & _ & _ & Hconv & _);
      destruct (Hconv Ecm) as (_ & _ & _ & _ & Hfr & _);
      cbn [acc_mbar_parity pckx_cfg ring_spec_cfg]; unfold rs_parity, mk_mbar_ref; cbn [mr_id]; rewrite Hph, Hmd, Hfr;
      destruct (Nat.odd (it / R)); reflexivity.
    Qed.

    Lemma pckx_tokens_tma : forall it,
      acc_mbar_tokens pckx_cfg (if conv_mode then m_raw pckx_rp (it mod R) else m_full (it mod R)) =
      length (if conv_mode then pcr_raw_slots pckx_rp (it mod R) else pcr_stage_slots pckx_rp (it mod R)).
    Proof.
      intros it; destruct pckx_lay_parts as (_ & _ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hconv & Hnc);
      destruct conv_mode; [destruct (Hconv eq_refl) as (_ & _ & _ & _ & _ & Htok);
        cbn [acc_mbar_tokens pckx_cfg ring_spec_cfg pcr_raw_slots pckx_rp]; rewrite length_map; unfold m_raw; cbn [pcr_R pckx_rp];
        apply Htok, Nat.mod_upper_bound; lia
      |cbn [acc_mbar_tokens pckx_cfg ring_spec_cfg pcr_stage_slots pckx_rp]; rewrite length_map; unfold m_full;
        apply (Hnc eq_refl), Nat.mod_upper_bound; lia].
    Qed.

    Lemma pckx_stage_prev_mod : forall g, 1 <= g -> (g + (R - 1)) mod R = (g - 1) mod R.
    Proof.
      intros g Hg; destruct pckx_lay_parts as (_ & _ & _ & HR & _);
      replace (g + (R - 1)) with ((g - 1) + 1 * R) by lia; rewrite Nat.Div0.mod_add by lia; reflexivity.
    Qed.

    Lemma pckx_slot_index_ob : forall b it, In b ob -> acc_slot_index pckx_cfg (mk_smem_slot_ref b 0) it = base b + it mod R.
    Proof.
      intros b it Hb; destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _);
      cbn [acc_slot_index pckx_cfg ring_spec_cfg]; unfold rs_slot_index, mk_smem_slot_ref; cbn [ssr_buf ssr_stage];
      rewrite Nat.add_0_r, (Hdep b Hb); reflexivity.
    Qed.

    Lemma pckx_slot_index_depth1 : forall r it, depth (ssr_buf r) = 1 -> ssr_stage r = 0 -> acc_slot_index pckx_cfg r it = base (ssr_buf r).
    Proof.
      intros r it Hd Hs; cbn [acc_slot_index pckx_cfg ring_spec_cfg]; unfold rs_slot_index; rewrite Hd, Hs, Nat.mod_1_r; lia.
    Qed.

    (** *** Trace checkers *)

    Lemma pckx_sc_trace_ok : forall bo tc r el it p s,
      pck_sc_okb s = true -> forallb (is_sc_r r) (pckx_str bo tc r el it p s) = true.
    Proof.
      intros bo tc r el it p s; revert it p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hok; cbn [pck_sc_okb] in Hok; try discriminate.
      - unfold pckx_str; cbn [stmt_trace lower_prim_actions flat_map app];
        rewrite app_nil_r, forallb_app, andb_true_iff; split;
        apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
      - destruct op; try discriminate; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map map app];
          rewrite ?app_nil_r, ?forallb_app, ?andb_true_iff;
          try (cbn [forallb is_sc_r]; rewrite ?Nat.eqb_refl; reflexivity);
          try (apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl);
          try (cbn [forallb is_sc_r]; rewrite Nat.eqb_refl; cbn [andb];
               apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl).
      - apply andb_prop in Hok as [_ Hok]; unfold pckx_str; cbn [stmt_trace];
        apply forallb_concat; intros l Hl; apply in_map_iff in Hl as [k [<- _]]; apply IH; exact Hok.
      - apply andb_prop in Hok as [Ht He]; unfold pckx_str; cbn [stmt_trace];
        destruct (bo p); [apply IHt; exact Ht|destruct eo as [eb|]; [apply IHe; exact He|reflexivity]].
      - apply andb_prop in Hok as [H1 H2]; unfold pckx_str; cbn [stmt_trace];
        rewrite forallb_app; change (stmt_trace pckx_threads bo tc pckx_cfg [r] el) with (pckx_str bo tc r el);
        rewrite (IH1 _ _ H1), (IH2 _ _ H2); reflexivity.
      - reflexivity.
      - unfold pckx_str; cbn [stmt_trace]; apply IHl; exact Hok.
      - apply andb_prop in Hok as [Ht He]; unfold pckx_str; cbn [stmt_trace];
        change (stmt_trace pckx_threads bo tc pckx_cfg [r] el) with (pckx_str bo tc r el);
        destruct (bo p); rewrite forallb_app;
          [rewrite (IHvt _ _ Ht)|rewrite (IHve _ _ He)]; cbn [andb];
          unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app];
          rewrite app_nil_r, forallb_app, andb_true_iff; split;
          apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
    Qed.

    Lemma pckx_scx_trace_ok : forall bo tc r el it p s,
      pck_scx_okb AR s = true -> forallb (is_scx_r AR r) (pckx_str bo tc r el it p s) = true.
    Proof.
      intros bo tc r el it p s; revert it p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hok; cbn [pck_scx_okb] in Hok; try discriminate.
      - unfold pckx_str; cbn [stmt_trace lower_prim_actions flat_map app];
        rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_map_scx; intros x Hx;
          cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
          apply (pck_no_ar_in AR _ _ Hok); apply in_or_app; [left|right]; apply in_map; exact Hx.
      - destruct op; try discriminate; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map map app];
          rewrite ?app_nil_r;
          try (cbn [forallb is_scx_r]; rewrite !Nat.eqb_refl; cbn [andb];
               unfold pck_no_ar in Hok; cbn [forallb] in Hok; rewrite !andb_true_r in Hok |- *; exact Hok).
        apply forallb_map_scx; intros x Hx; cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
        exact (pck_no_ar_in AR _ _ Hok Hx).
      - apply andb_prop in Hok as [_ Hok]; unfold pckx_str; cbn [stmt_trace];
        apply forallb_concat; intros l Hl; apply in_map_iff in Hl as [k [<- _]]; apply IH; exact Hok.
      - apply andb_prop in Hok as [Ht He]; unfold pckx_str; cbn [stmt_trace];
        destruct (bo p); [apply IHt; exact Ht|destruct eo as [eb|]; [apply IHe; exact He|reflexivity]].
      - apply andb_prop in Hok as [H1 H2]; unfold pckx_str; cbn [stmt_trace];
        rewrite forallb_app; change (stmt_trace pckx_threads bo tc pckx_cfg [r] el) with (pckx_str bo tc r el);
        rewrite (IH1 _ _ H1), (IH2 _ _ H2); reflexivity.
      - reflexivity.
      - unfold pckx_str; cbn [stmt_trace]; apply IHl; exact Hok.
      - apply andb_prop in Hok as [Hte Hbr]; apply andb_prop in Hte as [Ht He];
        unfold pckx_str; cbn [stmt_trace];
        change (stmt_trace pckx_threads bo tc pckx_cfg [r] el) with (pckx_str bo tc r el);
        destruct (bo p); rewrite forallb_app;
          [rewrite (IHvt _ _ Ht)|rewrite (IHve _ _ He)]; cbn [andb];
          unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app];
          rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_map_scx; intros x Hx;
            cbn [is_scx_r]; rewrite Nat.eqb_refl; cbn [andb];
            apply in_map_iff in Hx as [br [<- Hbrin]]; cbn [fst];
            apply (pck_no_ar_in AR _ _ Hbr);
            [apply in_or_app; left; apply in_map; exact Hbrin
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin
            |apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hbrin
            |apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin].
    Qed.

    Lemma pckx_slot_in_stage : forall r it,
      pck_slot_okb ob r = true -> nat_in_list (acc_slot_index pckx_cfg r it) (pcr_stage_slots pckx_rp (it mod R)) = true.
    Proof.
      intros r it H; unfold pck_slot_okb in H; apply andb_prop in H as [Hst Hbuf];
      apply Nat.eqb_eq in Hst; apply nat_in_list_true_iff in Hbuf;
      destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _);
      cbn [acc_slot_index pckx_cfg ring_spec_cfg pcr_stage_slots pckx_rp]; unfold rs_slot_index;
      rewrite Hst, Nat.add_0_r, (Hdep _ Hbuf); apply nat_in_list_true_iff, in_map_iff; exists (ssr_buf r); split; auto.
    Qed.

    Lemma pckx_slot_neq_ob : forall s1 s2 it,
      pck_slot_okb ob s1 = true -> pck_slot_okb ob s2 = true -> ssr_buf s1 <> ssr_buf s2 ->
      acc_slot_index pckx_cfg s1 it <> acc_slot_index pckx_cfg s2 it.
    Proof.
      intros s1 s2 it H1 H2 Hne; unfold pck_slot_okb in H1, H2;
      apply andb_prop in H1 as [Hst1 Hb1]; apply andb_prop in H2 as [Hst2 Hb2];
      apply Nat.eqb_eq in Hst1, Hst2; apply nat_in_list_true_iff in Hb1, Hb2;
      destruct pckx_lay_parts as (_ & _ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _ & _ & _ & Hdisj & _);
      cbn [acc_slot_index pckx_cfg ring_spec_cfg]; unfold rs_slot_index;
      rewrite Hst1, Hst2, !Nat.add_0_r, (Hdep _ Hb1), (Hdep _ Hb2);
      assert (A1 : In (ssr_buf s1) pckx_all_bufs) by (unfold pckx_all_bufs; apply in_or_app; left; exact Hb1);
      assert (A2 : In (ssr_buf s2) pckx_all_bufs) by (unfold pckx_all_bufs; apply in_or_app; left; exact Hb2);
      destruct (Hdisj _ _ A1 A2) as [Heq|[L1|L2]]; rewrite ?(Hdep _ Hb1), ?(Hdep _ Hb2) in *; [contradiction|lia|lia].
    Qed.

    Lemma pckx_rd_trace_ok : forall bo tc c el it p s,
      pck_rd_okb read_mode ob AR s = true ->
      forallb (if read_mode then is_rd_r pckx_rp c (it mod R) else is_scx_r AR c) (pckx_str bo tc c el it p s) = true.
    Proof.
      intros bo tc c el it p s; revert p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros p Hok.
      all: try (
        match goal with
        | |- context [pckx_str _ _ _ _ _ _ ?s0] =>
            pose proof (pckx_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
            destruct read_mode; [|exact Htr];
            apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
            unfold is_rd_r; cbn [pcr_AR pckx_rp]; rewrite (Htr a Ha); reflexivity
        end).
      - destruct op;
        try (cbn [pck_rd_okb pck_scx_okb] in Hok; discriminate);
        try (
          match goal with
          | |- context [pckx_str _ _ _ _ _ _ ?s0] =>
              pose proof (pckx_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
              destruct read_mode; [|exact Htr];
              apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
              unfold is_rd_r; cbn [pcr_AR pckx_rp]; rewrite (Htr a Ha); reflexivity
          end).
        + cbn [pck_rd_okb] in Hok; apply andb_prop in Hok as [Hrm Hno]; apply andb_prop in Hrm as [Hrm Hsl];
          rewrite Hrm; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app forallb];
          unfold is_rd_r; cbn [is_scx_r orb pcr_AR pckx_rp]; rewrite !Nat.eqb_refl; cbn [andb];
          rewrite (pckx_slot_in_stage _ it Hsl); unfold pck_no_ar in Hno; cbn [forallb] in Hno; rewrite andb_true_r in Hno; rewrite Hno; reflexivity.
        + cbn [pck_rd_okb] in Hok; apply andb_prop in Hok as [Hrm Hno]; apply andb_prop in Hrm as [Hrm Hsl];
          rewrite Hrm; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app forallb];
          unfold is_rd_r; cbn [is_scx_r orb pcr_AR pckx_rp]; rewrite !Nat.eqb_refl; cbn [andb];
          rewrite (pckx_slot_in_stage _ it Hsl); unfold pck_no_ar in Hno; cbn [forallb] in Hno; apply andb_prop in Hno as [Hd0 Hd1];
          rewrite andb_true_r in Hd1; rewrite Hd0, Hd1; reflexivity.
        + cbn [pck_rd_okb] in Hok; apply andb_prop in Hok as [Hrm Hno]; apply andb_prop in Hrm as [Hrm Hsl];
          rewrite Hrm; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app forallb];
          unfold is_rd_r; cbn [is_scx_r orb pcr_AR pckx_rp]; rewrite !Nat.eqb_refl; cbn [andb];
          rewrite (pckx_slot_in_stage _ it Hsl); unfold pck_no_ar in Hno; cbn [forallb] in Hno; repeat rewrite andb_true_iff in Hno;
          destruct Hno as (Hd0 & Hd1 & Hd2 & Hd3 & _); rewrite Hd0, Hd1, Hd2, Hd3; reflexivity.
      - cbn [pck_rd_okb] in Hok; apply andb_prop in Hok as [H1 H2];
        unfold pckx_str; cbn [stmt_trace]; rewrite forallb_app;
        change (stmt_trace pckx_threads bo tc pckx_cfg [c] el) with (pckx_str bo tc c el);
        rewrite (IH1 _ H1), (IH2 _ H2); reflexivity.
      - cbn [pck_rd_okb] in Hok; apply andb_prop in Hok as [Hte Hbr]; apply andb_prop in Hte as [H1 H2];
        unfold pckx_str; cbn [stmt_trace];
        change (stmt_trace pckx_threads bo tc pckx_cfg [c] el) with (pckx_str bo tc c el);
        assert (Hcarry : forall f, (forall br, In br vrs -> negb (nat_in_list (f br) AR) = true) ->
          forallb (if read_mode then is_rd_r pckx_rp c (it mod R) else is_scx_r AR c)
            (lower_prim_actions [c] (brv_carry_prim f vrs)) = true);
        [intros f Hf; unfold lower_prim_actions, brv_carry_prim; cbn [flat_map app];
          rewrite app_nil_r, forallb_app, andb_true_iff; split; apply forallb_forall; intros a Ha;
            apply in_map_iff in Ha as [x [<- Hx]]; apply in_map_iff in Hx as [br [<- Hbrin]];
            destruct read_mode; unfold is_rd_r, is_scx_r; cbn [orb andb pcr_AR pckx_rp fst];
            rewrite Nat.eqb_refl; cbn [andb];
            [rewrite (Hf _ Hbrin) | rewrite (Hf _ Hbrin)
            |rewrite (pck_no_ar_in _ _ _ Hbr); [|apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin]
            |rewrite (pck_no_ar_in _ _ _ Hbr); [|apply in_or_app; right; apply in_or_app; right; apply in_map; exact Hbrin]];
            reflexivity|];
        destruct (bo p); rewrite forallb_app; [rewrite (IHvt _ H1) | rewrite (IHve _ H2)]; cbn [andb]; apply Hcarry;
          intros br Hbrin; apply (pck_no_ar_in _ _ _ Hbr);
          [apply in_or_app; left; apply in_map; exact Hbrin
          |apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hbrin].
    Qed.

    Lemma pckx_iss_trace_ok : forall bo tc c el it p s,
      pck_iss_okb ob AR s = true -> forallb (is_iss_r pckx_rp c (it mod R)) (pckx_str bo tc c el it p s) = true.
    Proof.
      intros bo tc c el it p s; revert p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros p Hok.
      all: try (
        match goal with
        | |- context [pckx_str _ _ _ _ _ _ ?s0] =>
            pose proof (pckx_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
            apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
            unfold is_iss_r; cbn [pcr_AR pckx_rp]; rewrite (Htr a Ha); reflexivity
        end).
      - destruct op;
        try (cbn [pck_iss_okb pck_scx_okb] in Hok; discriminate);
        try (
          match goal with
          | |- context [pckx_str _ _ _ _ _ _ ?s0] =>
              pose proof (pckx_scx_trace_ok bo tc c el it p s0 Hok) as Htr;
              apply forallb_forall; intros a Ha; rewrite forallb_forall in Htr;
              unfold is_iss_r; cbn [pcr_AR pckx_rp]; rewrite (Htr a Ha); reflexivity
          end).
        + cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as (((Hs1 & Hs2) & Hne) & Har);
          apply negb_true_iff, Nat.eqb_neq in Hne; unfold pckx_str; cbn [stmt_trace lower_nvvm_op map forallb];
          unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd2 : nodupb [acc_slot_index pckx_cfg desc_a it; acc_slot_index pckx_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pckx_slot_neq_ob; [exact Hs1|exact Hs2|exact Hne|symmetry; exact E]|constructor; [intros []|constructor]]);
          rewrite Nat.eqb_refl, Hnd2, (pckx_slot_in_stage _ it Hs1), (pckx_slot_in_stage _ it Hs2), Har; reflexivity.
        + cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as (((Hs1 & Hs2) & Hne) & Har);
          apply negb_true_iff, Nat.eqb_neq in Hne; unfold pckx_str; cbn [stmt_trace lower_nvvm_op map forallb];
          unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd2 : nodupb [acc_slot_index pckx_cfg desc_a it; acc_slot_index pckx_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pckx_slot_neq_ob; [exact Hs1|exact Hs2|exact Hne|symmetry; exact E]|constructor; [intros []|constructor]]);
          rewrite Nat.eqb_refl, Hnd2, (pckx_slot_in_stage _ it Hs1), (pckx_slot_in_stage _ it Hs2), Har; reflexivity.
        + cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as ((((Hs1 & Hs2) & Hne) & Har) & Hno);
          apply negb_true_iff, Nat.eqb_neq in Hne; unfold pck_no_ar in Hno; cbn [forallb] in Hno; apply andb_prop in Hno as [Hda Hdb]; rewrite andb_true_r in Hdb;
          unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app forallb]; unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd2 : nodupb [acc_slot_index pckx_cfg sa it; acc_slot_index pckx_cfg sb it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pckx_slot_neq_ob; [exact Hs1|exact Hs2|exact Hne|symmetry; exact E]|constructor; [intros []|constructor]]);
          rewrite !Nat.eqb_refl, Hda, Hdb, Hnd2, (pckx_slot_in_stage _ it Hs1), (pckx_slot_in_stage _ it Hs2), Har; reflexivity.
        + cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as ((Hsb & Har) & Hno);
          unfold pck_no_ar in Hno; cbn [forallb] in Hno; repeat rewrite andb_true_iff in Hno; destruct Hno as (Ha0 & Ha1 & Ha2 & Ha3 & Hdb & Hone & _);
          unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app forallb]; unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd1 : nodupb [acc_slot_index pckx_cfg sb it] = true) by (apply nodupb_of_NoDup; constructor; [intros []|constructor]);
          rewrite !Nat.eqb_refl, Ha0, Ha1, Ha2, Ha3, Hdb, Hone, Hnd1, (pckx_slot_in_stage _ it Hsb), Har; reflexivity.
        + (* NvvmWgmmaMmaAsyncFp16 *)
          cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as (((Hs1 & Hs2) & Hne) & Har);
          apply negb_true_iff, Nat.eqb_neq in Hne; unfold pckx_str; cbn [stmt_trace lower_nvvm_op map forallb];
          unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd2 : nodupb [acc_slot_index pckx_cfg desc_a it; acc_slot_index pckx_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pckx_slot_neq_ob; [exact Hs1|exact Hs2|exact Hne|symmetry; exact E]|constructor; [intros []|constructor]]);
          rewrite Nat.eqb_refl, Hnd2, (pckx_slot_in_stage _ it Hs1), (pckx_slot_in_stage _ it Hs2), Har; reflexivity.
        + (* NvvmWgmmaMmaAsyncFp8Fmt *)
          cbn [pck_iss_okb] in Hok; repeat rewrite andb_true_iff in Hok; destruct Hok as (((Hs1 & Hs2) & Hne) & Har);
          apply negb_true_iff, Nat.eqb_neq in Hne; unfold pckx_str; cbn [stmt_trace lower_nvvm_op map forallb];
          unfold is_iss_r; cbn [is_scx_r orb forallb pcr_AR pckx_rp];
          assert (Hnd2 : nodupb [acc_slot_index pckx_cfg desc_a it; acc_slot_index pckx_cfg desc_b it] = true)
            by (apply nodupb_of_NoDup; constructor; [intros [E|[]]; eapply pckx_slot_neq_ob; [exact Hs1|exact Hs2|exact Hne|symmetry; exact E]|constructor; [intros []|constructor]]);
          rewrite Nat.eqb_refl, Hnd2, (pckx_slot_in_stage _ it Hs1), (pckx_slot_in_stage _ it Hs2), Har; reflexivity.
      - cbn [pck_iss_okb] in Hok; apply andb_prop in Hok as [H1 H2];
        unfold pckx_str; cbn [stmt_trace]; rewrite forallb_app;
        change (stmt_trace pckx_threads bo tc pckx_cfg [c] el) with (pckx_str bo tc c el);
        rewrite (IH1 _ H1), (IH2 _ H2); reflexivity.
    Qed.

    Lemma pckx_tmas_trace_eq : forall bo tc it p ops,
      pckx_tmas_okb ops = true ->
      let m_tma := if conv_mode then m_raw pckx_rp (it mod R) else m_full (it mod R) in
      let tma_slots := if conv_mode then pcr_raw_slots pckx_rp (it mod R) else pcr_stage_slots pckx_rp (it mod R) in
      pckx_str bo tc n_cons true it p (async_seq (map AsyncNvvm ops)) =
      flat_map (fun s => [ActMbarTmaIssue n_cons m_tma [s]]) tma_slots.
    Proof.
      intros bo tc it p ops Hops m_tma tma_slots;
      unfold pckx_tmas_okb in Hops; apply andb_prop in Hops as [Hlen Hall]; apply Nat.eqb_eq in Hlen.
      assert (Hsub : forall b, In b pckx_tma_ob -> In b ob).
      { unfold pckx_tma_ob; destruct conv_mode eqn:Ecm; [|intros; assumption];
        destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hconv & _);
        exact (proj1 (proj2 (proj2 (proj2 (Hconv Ecm))))). }
      assert (Htsl : tma_slots = map (fun b => base b + it mod R) pckx_tma_ob) by (unfold tma_slots, pckx_tma_ob; destruct conv_mode; reflexivity).
      rewrite Htsl.
      assert (Hgo : forall bs os q, length os = length bs -> (forall b, In b bs -> In b ob) ->
        forallb (fun bo0 => pckx_tma_op_okb (fst bo0) (snd bo0)) (combine bs os) = true ->
        pckx_str bo tc n_cons true it q (async_seq (map AsyncNvvm os)) =
        flat_map (fun s => [ActMbarTmaIssue n_cons m_tma [s]]) (map (fun b => base b + it mod R) bs)).
      { clear Hlen Hall Hsub Htsl; induction bs as [|b bs IH]; intros [|op os] q Hl Hin Ha; try discriminate; [reflexivity|].
        cbn [combine forallb fst snd map] in Ha |- *; apply andb_prop in Ha as [Hop Ha].
        assert (Hseq : pckx_str bo tc n_cons true it q (async_seq (AsyncNvvm op :: map AsyncNvvm os)) =
                       lower_nvvm_op pckx_cfg [n_cons] true it op ++
                       pckx_str bo tc n_cons true it (q ++ [1]) (async_seq (map AsyncNvvm os))) by reflexivity.
        rewrite Hseq.
        assert (Hm_eq : acc_mbar_index pckx_cfg (mk_mbar_ref pckx_tma_mbar) it = m_tma)
          by (unfold pckx_tma_mbar, m_tma; destruct conv_mode; [apply pckx_mbar_index_raw|apply pckx_mbar_index_full]).
        assert (Hone : lower_nvvm_op pckx_cfg [n_cons] true it op = [ActMbarTmaIssue n_cons m_tma [base b + it mod R]]).
        { destruct op; cbn [pckx_tma_op_okb] in Hop; try discriminate.
          - destruct multicast_mask; [discriminate|]; repeat rewrite andb_true_iff in Hop;
            destruct Hop as [[Hb Hs] Hm]; apply Nat.eqb_eq in Hb, Hs, Hm; cbn [lower_nvvm_op map]; f_equal; f_equal;
            [destruct mbar as [? mid]; cbn in Hm; subst mid; exact Hm_eq
            |f_equal; destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss; apply pckx_slot_index_ob, Hin; left; reflexivity].
          - repeat rewrite andb_true_iff in Hop; destruct Hop as [[Hb Hs] Hm]; apply Nat.eqb_eq in Hb, Hs, Hm; cbn [lower_nvvm_op map]; f_equal; f_equal;
            [destruct mbar as [? mid]; cbn in Hm; subst mid; exact Hm_eq
            |f_equal; destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss; apply pckx_slot_index_ob, Hin; left; reflexivity].
          - repeat rewrite andb_true_iff in Hop; destruct Hop as [[Hb Hs] Hm]; apply Nat.eqb_eq in Hb, Hs, Hm; cbn [lower_nvvm_op map]; f_equal; f_equal;
            [destruct mbar as [? mid]; cbn in Hm; subst mid; exact Hm_eq
            |f_equal; destruct smem_slot as [? sb ss]; cbn in Hb, Hs; subst sb ss; apply pckx_slot_index_ob, Hin; left; reflexivity]. }
        rewrite Hone; cbn [flat_map app]; f_equal; apply IH; [cbn [length] in Hl; lia|intros x Hx; apply Hin; right; exact Hx|exact Ha]. }
      apply Hgo; [exact Hlen|exact Hsub|exact Hall].
    Qed.

    (** *** Converter-step constructive soundness *)

    Lemma pckx_slot_inj_ob : forall s b1 b2, s < R -> In b1 ob -> In b2 ob -> base b1 + s = base b2 + s -> b1 = b2.
    Proof.
      intros s b1 b2 Hs H1 H2 Heq; destruct pckx_lay_parts as (_ & _ & _ & HR & _ & _ & _ & _ & _ & _ & _ & _ & Hdep & _ & _ & _ & Hdisj & _).
      assert (A1 : In b1 pckx_all_bufs) by (unfold pckx_all_bufs; apply in_or_app; left; exact H1).
      assert (A2 : In b2 pckx_all_bufs) by (unfold pckx_all_bufs; apply in_or_app; left; exact H2).
      pose proof (Hdep b1 H1); pose proof (Hdep b2 H2); destruct (Hdisj b1 b2 A1 A2) as [E|[L1|L2]]; [exact E|lia|lia].
    Qed.

    Lemma map_remove_ob : forall s x l,
      s < R -> In x ob -> (forall b, In b l -> In b ob) ->
      map (fun b => base b + s) (remove_nat x l) = remove Nat.eq_dec (base x + s) (map (fun b => base b + s) l).
    Proof.
      intros s x l Hs Hx; induction l as [|y l IH]; intros Hl; [reflexivity|].
      cbn [remove_nat map remove]; assert (Hy : In y ob) by (apply Hl; left; reflexivity).
      destruct (Nat.eqb_spec x y) as [->|Hne];
        [destruct (Nat.eq_dec (base y + s) (base y + s)) as [_|Hne2]; [apply IH; intros b Hb; apply Hl; right; exact Hb|exfalso; apply Hne2; reflexivity]
        |destruct (Nat.eq_dec (base x + s) (base y + s)) as [He|Hne2]; [exfalso; apply Hne; exact (pckx_slot_inj_ob s x y Hs Hx Hy He)|cbn [map]; f_equal; apply IH; intros b Hb; apply Hl; right; exact Hb]].
    Qed.

    Lemma pckx_conv_extract_sound : forall bo tc it p s trk,
      ct_ok trk = true ->
      (forall b, In b (ct_vis trk) -> In b ob) ->
      (forall b, In b (ct_dr trk) -> In b ob) ->
      (forall b, In b (ct_dw trk) -> In b ob) ->
      (forall b, In b (ct_wr trk) -> In b ob) ->
      let slot_of := fun l => map (fun b => base b + it mod R) l in
      let fin := pckx_conv_run trk s in
      ct_ok fin = true ->
      (forall b, In b (ct_vis fin) -> In b ob) /\
      (forall b, In b (ct_dr fin) -> In b ob) /\
      (forall b, In b (ct_dw fin) -> In b ob) /\
      (forall b, In b (ct_wr fin) -> In b ob) /\
      flat_map (conv_step_acts pckx_rp) (pckx_conv_extract bo tc it p s) = pckx_str bo tc n_cons false it p s /\
      (forall tail_steps,
         conv_steps_ok pckx_rp (it mod R) (slot_of (ct_vis fin)) (slot_of (ct_dr fin)) (slot_of (ct_dw fin)) (slot_of (ct_wr fin)) tail_steps ->
         conv_steps_ok pckx_rp (it mod R) (slot_of (ct_vis trk)) (slot_of (ct_dr trk)) (slot_of (ct_dw trk)) (slot_of (ct_wr trk))
           (pckx_conv_extract bo tc it p s ++ tail_steps)).
    Proof.
      intros bo tc it p s; revert p.
      destruct pckx_lay_parts as (_ & _ & _ & HR & _).
      assert (Hmod : it mod R < R) by (apply Nat.mod_upper_bound; lia).
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros p [ok vis dr dw wr] Hok Hv Hdr Hdw Hwr slot_of fin Hfin;
        cbn [ct_ok ct_vis ct_dr ct_dw ct_wr] in Hok, Hv, Hdr, Hdw, Hwr; subst ok;
        unfold fin in *; cbn [pckx_conv_run pckx_conv_extract negb ct_ok ct_vis ct_dr ct_dw ct_wr] in Hfin |- *.
      all: (
        lazymatch type of Hfin with
        | ct_ok (if pck_sc_okb ?s0 then _ else _) = true =>
            destruct (pck_sc_okb s0) eqn:Hsc; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin];
            cbn [ct_vis ct_dr ct_dw ct_wr];
            split; [exact Hv|split; [exact Hdr|split; [exact Hdw|split; [exact Hwr|split]]]];
              [cbn [flat_map conv_step_acts app]; rewrite app_nil_r; reflexivity
              |intros ts Htail; cbn [app conv_steps_ok prod_role pcr_n_cons pckx_rp]; split; [apply pckx_sc_trace_ok; exact Hsc|exact Htail]]
        | _ => idtac
        end).
      - destruct op;
        (lazymatch type of Hfin with
         | ct_ok (if pck_sc_okb ?s0 then _ else _) = true =>
             destruct (pck_sc_okb s0) eqn:Hsc; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin];
             cbn [ct_vis ct_dr ct_dw ct_wr];
             split; [exact Hv|split; [exact Hdr|split; [exact Hdw|split; [exact Hwr|split]]]];
               [cbn [flat_map conv_step_acts app]; rewrite app_nil_r; reflexivity
               |intros ts Htail; cbn [app conv_steps_ok prod_role pcr_n_cons pckx_rp]; split; [apply pckx_sc_trace_ok; exact Hsc|exact Htail]]
         | _ => idtac
         end).
        + (* NvvmNamedBarrier *)
          destruct (Nat.eqb bar_id (2 + n_cons) && Nat.eqb count prod_threads) eqn:Eb; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          apply andb_prop in Eb as [Eb1 Eb2]; apply Nat.eqb_eq in Eb1, Eb2; subst bar_id count.
          cbn [ct_vis ct_dr ct_dw ct_wr];
          split; [intros b Hb; apply in_app_or in Hb as [Hb|Hb]; [apply Hdw|apply Hv]; exact Hb
                 |split; [intros b []
                 |split; [intros b []
                 |split; [exact Hwr
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_bar prod_role pcr_n_cons pcr_prod_threads pckx_rp]; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok map]; unfold slot_of in *; rewrite <- map_app; exact Htail]]]]].
        + (* NvvmSmemLoadAt *)
          unfold conv_step_read in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage src_slot) 0 && nat_in_list (ssr_buf src_slot) ob &&
                    nat_in_list (ssr_buf src_slot) vis && negb (nat_in_list (ssr_buf src_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & hvis) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob, hvis; apply negb_true_iff in Hndw.
          assert (Hni_dw : ~ In (base (ssr_buf src_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf src_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg src_slot it = base (ssr_buf src_slot) + it mod R)
            by (destruct src_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_read; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), (proj2 (nat_in_list_true_iff _ _) hvis), Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdr; exact Hb]
                 |split; [exact Hdw
                 |split; [intros b Hb; rewrite remove_nat_eq in Hb; apply Hwr; eapply in_remove; exact Hb
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob
                                 |split; [apply in_map with (f := fun b => base b + it mod R); exact hvis|split; [exact Hni_dw|]]];
                          split; [cbn [forallb is_sc_r prod_role pcr_n_cons pckx_rp]; rewrite Nat.eqb_refl; reflexivity|];
                          rewrite <- (map_remove_ob (it mod R) (ssr_buf src_slot) wr Hmod Hob Hwr); exact Htail]]]]].
        + (* NvvmSmemStoreN *)
          unfold conv_step_write in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage dst_slot) 0 && nat_in_list (ssr_buf dst_slot) ob &&
                    negb (nat_in_list (ssr_buf dst_slot) dr) && negb (nat_in_list (ssr_buf dst_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & Hndr) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob; apply negb_true_iff in Hndr, Hndw.
          assert (Hni_dr : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dr))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdr b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndr; discriminate).
          assert (Hni_dw : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg dst_slot it = base (ssr_buf dst_slot) + it mod R)
            by (destruct dst_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_write; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), Hndr, Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [exact Hdr
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdw; exact Hb]
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hwr; exact Hb]
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite app_nil_r, Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [cbn [prod_role pcr_n_cons pckx_rp]; apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl|];
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob|split; [exact Hni_dr|split; [exact Hni_dw|exact Htail]]]]]]]].
        + (* NvvmSmemLoadVec2At *)
          unfold conv_step_read in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage src_slot) 0 && nat_in_list (ssr_buf src_slot) ob &&
                    nat_in_list (ssr_buf src_slot) vis && negb (nat_in_list (ssr_buf src_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & hvis) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob, hvis; apply negb_true_iff in Hndw.
          assert (Hni_dw : ~ In (base (ssr_buf src_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf src_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg src_slot it = base (ssr_buf src_slot) + it mod R)
            by (destruct src_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_read; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), (proj2 (nat_in_list_true_iff _ _) hvis), Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdr; exact Hb]
                 |split; [exact Hdw
                 |split; [intros b Hb; rewrite remove_nat_eq in Hb; apply Hwr; eapply in_remove; exact Hb
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob
                                 |split; [apply in_map with (f := fun b => base b + it mod R); exact hvis|split; [exact Hni_dw|]]];
                          split; [cbn [forallb is_sc_r prod_role pcr_n_cons pckx_rp]; rewrite !Nat.eqb_refl; reflexivity|];
                          rewrite <- (map_remove_ob (it mod R) (ssr_buf src_slot) wr Hmod Hob Hwr); exact Htail]]]]].
        + (* NvvmSmemLoadVec4At *)
          unfold conv_step_read in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage src_slot) 0 && nat_in_list (ssr_buf src_slot) ob &&
                    nat_in_list (ssr_buf src_slot) vis && negb (nat_in_list (ssr_buf src_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & hvis) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob, hvis; apply negb_true_iff in Hndw.
          assert (Hni_dw : ~ In (base (ssr_buf src_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf src_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg src_slot it = base (ssr_buf src_slot) + it mod R)
            by (destruct src_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_read; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), (proj2 (nat_in_list_true_iff _ _) hvis), Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdr; exact Hb]
                 |split; [exact Hdw
                 |split; [intros b Hb; rewrite remove_nat_eq in Hb; apply Hwr; eapply in_remove; exact Hb
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob
                                 |split; [apply in_map with (f := fun b => base b + it mod R); exact hvis|split; [exact Hni_dw|]]];
                          split; [cbn [forallb is_sc_r prod_role pcr_n_cons pckx_rp]; rewrite !Nat.eqb_refl; reflexivity|];
                          rewrite <- (map_remove_ob (it mod R) (ssr_buf src_slot) wr Hmod Hob Hwr); exact Htail]]]]].
        + (* NvvmSmemStoreVec2At *)
          unfold conv_step_write in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage dst_slot) 0 && nat_in_list (ssr_buf dst_slot) ob &&
                    negb (nat_in_list (ssr_buf dst_slot) dr) && negb (nat_in_list (ssr_buf dst_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & Hndr) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob; apply negb_true_iff in Hndr, Hndw.
          assert (Hni_dr : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dr))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdr b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndr; discriminate).
          assert (Hni_dw : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg dst_slot it = base (ssr_buf dst_slot) + it mod R)
            by (destruct dst_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_write; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), Hndr, Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [exact Hdr
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdw; exact Hb]
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hwr; exact Hb]
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [cbn [forallb is_sc_r prod_role pcr_n_cons pckx_rp]; rewrite !Nat.eqb_refl; reflexivity|];
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob|split; [exact Hni_dr|split; [exact Hni_dw|exact Htail]]]]]]]].
        + (* NvvmSmemStoreVec4At *)
          unfold conv_step_write in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage dst_slot) 0 && nat_in_list (ssr_buf dst_slot) ob &&
                    negb (nat_in_list (ssr_buf dst_slot) dr) && negb (nat_in_list (ssr_buf dst_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & Hndr) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob; apply negb_true_iff in Hndr, Hndw.
          assert (Hni_dr : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dr))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdr b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndr; discriminate).
          assert (Hni_dw : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg dst_slot it = base (ssr_buf dst_slot) + it mod R)
            by (destruct dst_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_write; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), Hndr, Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [exact Hdr
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdw; exact Hb]
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hwr; exact Hb]
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [cbn [forallb is_sc_r prod_role pcr_n_cons pckx_rp]; rewrite !Nat.eqb_refl; reflexivity|];
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob|split; [exact Hni_dr|split; [exact Hni_dw|exact Htail]]]]]]]].
        + (* NvvmSmemStoreVec4N *)
          unfold conv_step_write in Hfin; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb] in Hfin;
          destruct (Nat.eqb (ssr_stage dst_slot) 0 && nat_in_list (ssr_buf dst_slot) ob &&
                    negb (nat_in_list (ssr_buf dst_slot) dr) && negb (nat_in_list (ssr_buf dst_slot) dw)) eqn:Er; [|cbn [ct_ok conv_fail] in Hfin; discriminate Hfin].
          repeat rewrite andb_true_iff in Er; destruct Er as (((Es & Hob) & Hndr) & Hndw);
          apply Nat.eqb_eq in Es; apply nat_in_list_true_iff in Hob; apply negb_true_iff in Hndr, Hndw.
          assert (Hni_dr : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dr))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdr b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndr; discriminate).
          assert (Hni_dw : ~ In (base (ssr_buf dst_slot) + it mod R) (map (fun b => base b + it mod R) dw))
            by (intros Hin; apply in_map_iff in Hin as [b [Heq Hb]]; pose proof (pckx_slot_inj_ob (it mod R) b (ssr_buf dst_slot) Hmod (Hdw b Hb) Hob Heq); subst b; apply nat_in_list_true_iff in Hb; rewrite Hb in Hndw; discriminate).
          assert (Eidx : acc_slot_index pckx_cfg dst_slot it = base (ssr_buf dst_slot) + it mod R)
            by (destruct dst_slot as [? sb ss]; cbn in Es |- *; subst ss; apply pckx_slot_index_ob; exact Hob).
          unfold conv_step_write; cbn [ct_ok ct_vis ct_dr ct_dw ct_wr andb];
          rewrite Es, (proj2 (nat_in_list_true_iff _ _) Hob), Hndr, Hndw; cbn [Nat.eqb andb negb ct_vis ct_dr ct_dw ct_wr];
          split; [exact Hv
                 |split; [exact Hdr
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hdw; exact Hb]
                 |split; [intros b [<-|Hb]; [exact Hob|apply Hwr; exact Hb]
                 |split; [unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map conv_step_acts app prod_role pcr_n_cons pckx_rp]; rewrite app_nil_r, Eidx; reflexivity
                         |intros ts Htail; cbn [app conv_steps_ok pcr_stage_slots pckx_rp]; unfold slot_of in *;
                          split; [cbn [prod_role pcr_n_cons pckx_rp]; apply forallb_forall; intros a Ha; apply in_flat_map in Ha as [[[[[? ?] ?] ?] ?] [_ [<-|[<-|[<-|[<-|[]]]]]]]; cbn [is_sc_r]; apply Nat.eqb_refl|];
                          split; [apply in_map with (f := fun b => base b + it mod R); exact Hob|split; [exact Hni_dr|split; [exact Hni_dw|exact Htail]]]]]]]].
      - (* AsyncSeq *)
        set (mid := pckx_conv_run (mk_conv_track true vis dr dw wr) s1).
        assert (Hmid_ok : ct_ok mid = true).
        { destruct (ct_ok mid) eqn:Em; [reflexivity|]; destruct s2; cbn [pckx_conv_run] in Hfin; fold mid in Hfin; rewrite Em in Hfin; cbn [negb ct_ok conv_fail] in Hfin; discriminate Hfin. }
        destruct (IH1 (p ++ [0]) (mk_conv_track true vis dr dw wr) eq_refl Hv Hdr Hdw Hwr Hmid_ok) as (Mv & Mdr & Mdw & Mwr & E1 & Hc1).
        destruct (IH2 (p ++ [1]) mid Hmid_ok Mv Mdr Mdw Mwr Hfin) as (Fv & Fdr & Fdw & Fwr & E2 & Hc2).
        split; [exact Fv|split; [exact Fdr|split; [exact Fdw|split; [exact Fwr|split]]]].
        + rewrite flat_map_app, E1, E2; unfold pckx_str; cbn [stmt_trace]; reflexivity.
        + intros ts Htail; rewrite <- app_assoc; apply Hc1, Hc2; exact Htail.
    Qed.

    Lemma pckx_conv_okb_sound : forall bo tc it p s,
      conv_mode = true -> pckx_conv_okb s = true ->
      flat_map (conv_step_acts pckx_rp) (pckx_conv_extract bo tc it p s) = pckx_str bo tc n_cons false it p s /\
      conv_steps_ok pckx_rp (it mod R) (pcr_raw_slots pckx_rp (it mod R)) [] [] [] (pckx_conv_extract bo tc it p s).
    Proof.
      intros bo tc it p s Ecm Hok; unfold pckx_conv_okb in Hok; rewrite Ecm in Hok; apply andb_prop in Hok as [Hfin Hall].
      destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hconv & _).
      destruct (Hconv Ecm) as (_ & _ & _ & Hrsub & _).
      destruct (pckx_conv_extract_sound bo tc it p s (mk_conv_track true raw_ob [] [] [])
                  eq_refl Hrsub (fun _ H => match H with end) (fun _ H => match H with end) (fun _ H => match H with end) Hfin)
        as (_ & _ & _ & _ & E & Hc).
      split; [exact E|]; rewrite <- (app_nil_r (pckx_conv_extract bo tc it p s)); apply Hc; cbn [conv_steps_ok pcr_stage_slots pckx_rp].
      intros x Hx; apply in_map_iff in Hx as [b [<- Hb]]; apply in_map with (f := fun b => base b + it mod R); rewrite forallb_forall in Hall; apply nat_in_list_true_iff, Hall; exact Hb.
    Qed.

    (** *** Consumer epilogue constructive soundness *)

    Lemma split_rd_iters_flat : forall act carry iters,
      let '(rds, tail) := split_rd_iters carry iters in
      flat_map (fun sc => sc ++ [act]) rds ++ tail =
      carry ++ flat_map (fun ab => fst ab ++ act :: snd ab) iters.
    Proof.
      intros act carry iters; revert carry; induction iters as [|[a b] rest IH]; intros carry; [cbn; rewrite app_nil_r; reflexivity|].
      cbn [split_rd_iters flat_map fst snd]; specialize (IH b); destruct (split_rd_iters b rest) as [rds tail].
      cbn [flat_map]; rewrite <- ?app_assoc, IH, <- ?app_assoc; cbn [app]; reflexivity.
    Qed.

    Lemma split_rd_iters_sc : forall c carry iters,
      forallb (is_sc_r c) carry = true ->
      Forall (fun ab => forallb (is_sc_r c) (fst ab) = true /\ forallb (is_sc_r c) (snd ab) = true) iters ->
      let '(rds, tail) := split_rd_iters carry iters in
      Forall (fun sc => forallb (is_sc_r c) sc = true) rds /\ forallb (is_sc_r c) tail = true.
    Proof.
      intros c carry iters; revert carry; induction iters as [|[a b] rest IH]; intros carry Hc Hfl; [split; [constructor|exact Hc]|].
      inversion Hfl as [|? ? [Ha Hb] Hfl']; subst; cbn [split_rd_iters]; cbn [fst snd] in Ha, Hb.
      specialize (IH b Hb Hfl'); destruct (split_rd_iters b rest) as [rds tail]; destruct IH as [Hr Ht].
      split; [constructor; [rewrite forallb_app, Hc, Ha; reflexivity|exact Hr]|exact Ht].
    Qed.

    Lemma pckx_epi_trace_sc : forall bo tc c it p s,
      pck_sc_okb s = true ->
      pckx_epi_trace bo tc c it p s = pckx_str bo tc c false it p s.
    Proof.
      intros bo tc c it p s; revert it p.
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hsc; cbn [pckx_epi_trace]; try reflexivity.
      - cbn [pck_sc_okb] in Hsc; apply andb_prop in Hsc as [_ Hsc]; unfold pckx_str; cbn [stmt_trace]; f_equal; apply map_ext; intro k; apply IH; exact Hsc.
      - cbn [pck_sc_okb] in Hsc; discriminate Hsc.
      - cbn [pck_sc_okb] in Hsc; apply andb_prop in Hsc as [Ht He]; unfold pckx_str; cbn [stmt_trace];
        destruct (bo p); [apply IHt; exact Ht|destruct eo as [eb|]; [apply IHe; exact He|reflexivity]].
      - cbn [pck_sc_okb] in Hsc; apply andb_prop in Hsc as [H1 H2]; unfold pckx_str; cbn [stmt_trace];
        rewrite (IH1 _ _ H1), (IH2 _ _ H2); reflexivity.
    Qed.

    Lemma pckx_epi_extract_sound : forall bo tc c it p s,
      c < n_cons ->
      let '(ok, v) := pckx_epi_check c s in
      ok = true ->
      flat_map (epi_item_acts c) (pckx_epi_extract bo tc c it p s) = pckx_epi_trace bo tc c it p s /\
      Forall (epi_item_ok pckx_rp c) (pckx_epi_extract bo tc c it p s) /\
      epi_vote_count (pckx_epi_extract bo tc c it p s) <= v /\
      (forall vs gen, In (EpiVote vs gen) (pckx_epi_extract bo tc c it p s) -> gen = it).
    Proof.
      intros bo tc c it p s; revert it p.
      destruct pckx_lay_parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdep_v & Hdep_b & _).
      induction s as [pr | op | d ptr slot w | v ptr slot w | site
                     | iv lo hi step iargs body IH | pred active el' tb eo IHt IHe | cond tb eo IHt IHe
                     | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
        intros it p Hc; cbn [pckx_epi_check pckx_epi_extract].
      all: (
        lazymatch goal with
        | |- context [if pck_sc_okb ?s0 then (true, 0) else (false, 0)] =>
            destruct (pck_sc_okb s0) eqn:Hsc; [|intro H; discriminate H];
            intros _; split; [cbn [flat_map epi_item_acts pckx_epi_trace]; rewrite app_nil_r; reflexivity
                            |split; [apply Forall_cons; [apply pckx_sc_trace_ok; exact Hsc|apply Forall_nil]
                                    |split; [cbn; lia|intros vs gen [H|[]]; discriminate H]]]
        | _ => idtac
        end).
      - (* AsyncFor *)
        destruct (pck_sc_okb (AsyncFor iv lo hi step iargs body)) eqn:Hsc.
        + intros _; split; [cbn [flat_map epi_item_acts]; rewrite app_nil_r, (pckx_epi_trace_sc _ _ _ _ _ _ Hsc); reflexivity
                          |split; [apply Forall_cons; [apply pckx_sc_trace_ok; exact Hsc|apply Forall_nil]
                                  |split; [cbn; lia|intros vs gen [H|[]]; discriminate H]]].
        + destruct (forallb (fun a => match a with LaAcc _ _ _ _ _ => true | _ => false end) iargs); [|intro H; discriminate H].
          destruct (pckx_epi_check c body) as [ok v] eqn:Echk; intro Hok; apply andb_prop in Hok as [Hok Hv0]; apply Nat.eqb_eq in Hv0; subst v.
          assert (Hseq : forall ks,
            flat_map (epi_item_acts c) (flat_map (fun k => pckx_epi_extract bo tc c k (p ++ [k]) body) ks) =
            concat (map (fun k => pckx_epi_trace bo tc c k (p ++ [k]) body) ks) /\
            Forall (epi_item_ok pckx_rp c) (flat_map (fun k => pckx_epi_extract bo tc c k (p ++ [k]) body) ks) /\
            epi_vote_count (flat_map (fun k => pckx_epi_extract bo tc c k (p ++ [k]) body) ks) = 0).
          { induction ks as [|k ks IHk]; [repeat split; constructor|].
            cbn [flat_map map concat]; rewrite flat_map_app.
            destruct (IH k (p ++ [k]) Hc Hok) as (E1 & Hf1 & Hv1 & _).
            destruct IHk as (E2 & Hf2 & Hv2).
            split; [rewrite E1, E2; reflexivity|split; [apply Forall_app; split; assumption|]].
            unfold epi_vote_count in *; rewrite filter_app, length_app; lia. }
          destruct (Hseq (seq it (tc p - it))) as (E & Hf & Hv); cbn [pckx_epi_trace]; split; [exact E|split; [exact Hf|split; [lia|]]].
          intros vs gen Hin; exfalso; unfold epi_vote_count in Hv;
          assert (Hinf : In (EpiVote vs gen) (filter (fun it0 => match it0 with EpiVote _ _ => true | _ => false end) (flat_map (fun k => pckx_epi_extract bo tc c k (p ++ [k]) body) (seq it (tc p - it)))))
            by (apply filter_In; split; [exact Hin|reflexivity]);
          destruct (filter _ _) as [|? ?]; [exact Hinf|cbn [length] in Hv; lia].
      - (* AsyncRoleIf *)
        destruct el'; [intro H; discriminate H|].
        destruct (nat_in_list c active) eqn:Ein.
        + specialize (IHt it (p ++ [0]) Hc); destruct (pckx_epi_check c tb) as [ok v]; intro Hok;
          destruct (IHt Hok) as (E & Hf & Hv & Hg);
          split; [cbn [pckx_epi_trace]; rewrite Ein; exact E|repeat split; assumption].
        + destruct eo as [eb|].
          * specialize (IHe it (p ++ [1]) Hc); destruct (pckx_epi_check c eb) as [ok v]; intro Hok;
            destruct (IHe Hok) as (E & Hf & Hv & Hg);
            split; [cbn [pckx_epi_trace]; rewrite Ein; exact E|repeat split; assumption].
          * intros _; split; [cbn [pckx_epi_trace]; rewrite Ein; reflexivity
                            |split; [constructor|split; [cbn; lia|intros vs gen []]]].
      - (* AsyncBranchIf *)
        destruct (pck_sc_okb (AsyncBranchIf cond tb eo)) eqn:Hsc.
        + intros _; split; [cbn [flat_map epi_item_acts]; rewrite app_nil_r, (pckx_epi_trace_sc _ _ _ _ _ _ Hsc); reflexivity
                          |split; [apply Forall_cons; [apply pckx_sc_trace_ok; exact Hsc|apply Forall_nil]
                                  |split; [cbn; lia|intros vs gen [H|[]]; discriminate H]]].
        + specialize (IHt it (p ++ [0]) Hc); destruct (pckx_epi_check c tb) as [ok1 v1].
          destruct eo as [eb|].
          * specialize (IHe it (p ++ [1]) Hc); destruct (pckx_epi_check c eb) as [ok2 v2]; intro Hok;
            apply andb_prop in Hok as [Hok1 Hok2];
            destruct (IHt Hok1) as (E1 & Hf1 & Hv1 & Hg1); destruct (IHe Hok2) as (E2 & Hf2 & Hv2 & Hg2);
            cbn [pckx_epi_trace]; destruct (bo p);
              [split; [exact E1|split; [exact Hf1|split; [lia|exact Hg1]]]
              |split; [exact E2|split; [exact Hf2|split; [lia|exact Hg2]]]].
          * intro Hok; destruct (IHt Hok) as (E1 & Hf1 & Hv1 & Hg1);
            cbn [pckx_epi_trace]; destruct (bo p);
              [split; [exact E1|split; [exact Hf1|split; [lia|exact Hg1]]]
              |split; [reflexivity|split; [constructor|split; [cbn; lia|intros vs gen []]]]].
      - (* AsyncSeq *)
        destruct (pckx_is_vote_block c (AsyncSeq s1 s2)) eqn:Evb.
        + intros _; unfold pckx_is_vote_block in Evb.
          destruct (lookup_nat c vote_bufs) as [vb|] eqn:Elv; [|discriminate Evb].
          destruct s1 as [|op1| | | | | | | | | |]; try discriminate Evb; destruct op1; try discriminate Evb.
          destruct s2 as [| | | | | | | |s2a s2b| | |]; try discriminate Evb.
          destruct s2a as [|op2| | | | | | | | | |]; try discriminate Evb; destruct op2; try discriminate Evb.
          destruct s2b as [| | | | | | | |s3a s3b| | |]; try discriminate Evb.
          destruct s3a as [|op3| | | | | | | | | |]; try discriminate Evb; destruct op3; try discriminate Evb.
          destruct banks as [|[b2 w2] [|]]; try discriminate Evb.
          destruct s3b as [|op4| | | | | | | | | |]; try discriminate Evb; destruct op4; try discriminate Evb.
          repeat rewrite andb_true_iff in Evb;
          destruct Evb as (((((((((Ew1 & Ew2) & Eth1) & Eth2) & Eb1) & Es1) & Eb2) & Es2) & Ebid1) & Ebid2);
          apply Nat.eqb_eq in Ew1, Ew2, Eth1, Eth2, Eb1, Es1, Eb2, Es2, Ebid1, Ebid2;
          subst warps w2 count count0 bar_id bar_id0.
          destruct (Hdep_v c vb (lookup_nat_in _ _ _ _ Elv)) as [_ Hdv].
          assert (Eidx1 : acc_slot_index pckx_cfg bank it = base vb)
            by (rewrite (pckx_slot_index_depth1 bank it ltac:(congruence) Es1), Eb1; reflexivity).
          assert (Eidx2 : acc_slot_index pckx_cfg b2 it = base vb)
            by (rewrite (pckx_slot_index_depth1 b2 it ltac:(congruence) Es2), Eb2; reflexivity).
          split; [cbn [pckx_epi_trace]; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map epi_item_acts app map fst cons_bar]; rewrite Eidx1, Eidx2; reflexivity
                 |split; [constructor; [cbn [epi_item_ok pcr_vote_slot pckx_rp]; rewrite Elv; reflexivity|constructor]
                         |split; [cbn; lia|intros vs gen [H|[]]; injection H as _ ->; reflexivity]]].
        + destruct (pckx_is_bulk_block c (AsyncSeq s1 s2)) eqn:Ebb.
          * intros _; unfold pckx_is_bulk_block in Ebb.
            destruct (lookup_nat c bulk_bufs) as [fb|] eqn:Elb; [|discriminate Ebb].
            destruct s2 as [| | | | | | | |s2a s2b| | |]; try discriminate Ebb.
            destruct s2b as [| | | | | | | |s3a s3b| | |]; try discriminate Ebb.
            destruct s3a as [|op3| | | | | | | | | |]; try discriminate Ebb; destruct op3; try discriminate Ebb.
            destruct s3b as [| | | | | | | |s4a s4b| | |]; try discriminate Ebb.
            destruct s4a as [|op4| | | | | | | | | |]; try discriminate Ebb; destruct op4; try discriminate Ebb.
            destruct s4b as [| | | | | | | |s5a s5b| | |]; try discriminate Ebb.
            destruct s5a as [| | | | | |pred5 act5 el5 tb5 eo5| | | | |]; try discriminate Ebb.
            destruct act5 as [|c' [|]]; try discriminate Ebb; destruct el5; try discriminate Ebb.
            destruct tb5 as [| | | | | | | |t1 t2| | |]; try discriminate Ebb.
            destruct t1 as [|opt1| | | | | | | | | |]; try discriminate Ebb; destruct opt1; try discriminate Ebb.
            destruct t2 as [| | | | | | | |t2a t2b| | |]; try discriminate Ebb.
            destruct t2a as [|opt2| | | | | | | | | |]; try discriminate Ebb; destruct opt2; try discriminate Ebb.
            destruct t2b as [|opt3| | | | | | | | | |]; try discriminate Ebb; destruct opt3; try discriminate Ebb.
            destruct eo5; try discriminate Ebb.
            destruct s5b as [|op6| | | | | | | | | |]; try discriminate Ebb; destruct op6; try discriminate Ebb.
            destruct (pckx_bulk_store_info s2a) as [[d1 rds]|] eqn:Ebs; [|discriminate Ebb].
            repeat rewrite andb_true_iff in Ebb;
            destruct Ebb as (((((((((((Hpre & Ec') & Ekp) & Ero) & Eth1) & Eth2) & Ed1) & Es1) & Ed2) & Es2) & Ebid1) & Ebid2);
            apply Nat.eqb_eq in Ec', Ekp, Eth1, Eth2, Ed1, Es1, Ed2, Es2, Ebid1, Ebid2; apply negb_true_iff in Ero;
            subst c' keep read_only count count0 bar_id bar_id0.
            destruct (Hdep_b c fb (lookup_nat_in _ _ _ _ Elb)) as [_ Hdb].
            assert (Eidx1 : acc_slot_index pckx_cfg d1 it = base fb)
              by (rewrite (pckx_slot_index_depth1 d1 it ltac:(congruence) Es1), Ed1; reflexivity).
            assert (Eidx2 : acc_slot_index pckx_cfg smem_slot it = base fb)
              by (rewrite (pckx_slot_index_depth1 smem_slot it ltac:(congruence) Es2), Ed2; reflexivity).
            assert (Es2a : pckx_epi_trace bo tc c it ((p ++ [1]) ++ [0]) s2a =
                           map (ActScalarRegRead c) rds ++ [ActGenericWrite c (base fb)]).
            { destruct s2a as [|op2| | | | | | | | | |]; try discriminate Ebs;
              destruct op2; try discriminate Ebs; cbn [pckx_bulk_store_info] in Ebs; injection Ebs as <- <-;
              cbn [pckx_epi_trace]; unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map app];
              rewrite ?app_nil_r, Eidx1;
              [reflexivity|cbn [map app]; f_equal; f_equal; clear; induction ws as [|y ys IHy]; [reflexivity|cbn; f_equal; f_equal; exact IHy]]. }
            split.
            -- cbn [pckx_epi_trace nat_in_list existsb]; rewrite Nat.eqb_refl, (pckx_epi_trace_sc _ _ _ _ _ _ Hpre), Es2a;
               unfold pckx_str; cbn [stmt_trace lower_nvvm_op flat_map epi_item_acts app map fst snd cons_bar orb];
               rewrite Eidx2, <- ?app_assoc; reflexivity.
            -- split; [|split; [cbn; lia|intros vs gen [H|[]]; discriminate H]].
               constructor; [|constructor]; cbn [epi_item_ok pcr_bulk_slots pckx_rp map]; rewrite Elb.
               split; [discriminate|split; [constructor; [intros []|constructor]|split; [|reflexivity]]].
               constructor; [|constructor]; cbn [fst snd]; split; [|left; reflexivity].
               rewrite forallb_app, (pckx_sc_trace_ok _ _ _ _ _ _ _ Hpre); cbn [andb];
               apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
          * destruct (pckx_is_scratch_block c (AsyncSeq s1 s2)) eqn:Esb.
            -- intros _; unfold pckx_is_scratch_block in Esb.
               destruct (lookup_nat c bulk_bufs) as [fb|] eqn:Elb; [|discriminate Esb].
               destruct s2 as [| | | | | | | |s2a s2b| | |]; try discriminate Esb.
               destruct s2a as [|op2| | | | | | | | | |]; try discriminate Esb; destruct op2; try discriminate Esb.
               destruct s2b as [| | | | | | | |s3a s3b| | |]; try discriminate Esb.
               destruct s3a as [|op3| | | | | | | | | |]; try discriminate Esb; destruct op3; try discriminate Esb.
               destruct s3b as [| | | | | | | |rd_pre s4b| | |]; try discriminate Esb.
               destruct s4b as [| | | | | | | |s5a s5b| | |]; try discriminate Esb.
               destruct s5a as [| | | | |iv lo hi step iargs rd_body| | | | | |]; try discriminate Esb.
               destruct rd_body as [| | | | | | | |rd_sc1 rb2| | |]; try discriminate Esb.
               destruct rb2 as [| | | | | | | |rba rd_sc2| | |]; try discriminate Esb.
               destruct rba as [|opr| | | | | | | | | |]; try discriminate Esb; destruct opr; try discriminate Esb.
               destruct s5b as [| | | | | | | |s6a s6b| | |]; try discriminate Esb.
               destruct s6a as [|op6a| | | | | | | | | |]; try discriminate Esb; destruct op6a; try discriminate Esb.
               destruct s6b as [|op6b| | | | | | | | | |]; try discriminate Esb; destruct op6b; try discriminate Esb.
               repeat rewrite andb_true_iff in Esb;
               destruct Esb as ((((((((((((Hpre & Hrdp) & Hiargs) & Hsc1) & Hsc2) & Eth1) & Eth2) & Ed1) & Es1) & Ed2) & Es2) & Ebid1) & Ebid2);
               apply Nat.eqb_eq in Eth1, Eth2, Ed1, Es1, Ed2, Es2, Ebid1, Ebid2; subst count count0 bar_id bar_id0.
               destruct (Hdep_b c fb (lookup_nat_in _ _ _ _ Elb)) as [_ Hdb].
               assert (Eidx1 : acc_slot_index pckx_cfg dst_slot it = base fb)
                 by (rewrite (pckx_slot_index_depth1 dst_slot it ltac:(congruence) Es1), Ed1; reflexivity).
               assert (Eidx2 : forall k, acc_slot_index pckx_cfg src_slot k = base fb)
                 by (intro k; rewrite (pckx_slot_index_depth1 src_slot k ltac:(congruence) Es2), Ed2; reflexivity).
               set (p_rdpre := (((p ++ [1]) ++ [1]) ++ [1]) ++ [0]).
               set (p_for := ((((p ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [0]).
               set (iters := map (fun k =>
                 (pckx_str bo tc c false k ((p_for ++ [k]) ++ [0]) rd_sc1,
                  ActScalarRegWrite c dst :: pckx_str bo tc c false k (((p_for ++ [k]) ++ [1]) ++ [1]) rd_sc2))
                 (seq it (tc p_for - it))).
               pose proof (split_rd_iters_flat (ActGenericRead c (base fb)) (pckx_str bo tc c false it p_rdpre rd_pre) iters) as Hflat.
               pose proof (split_rd_iters_sc c (pckx_str bo tc c false it p_rdpre rd_pre) iters
                             (pckx_sc_trace_ok bo tc c false it _ _ Hrdp)) as Hsc_it.
               destruct (split_rd_iters (pckx_str bo tc c false it p_rdpre rd_pre) iters) as [rds mid_sc].
               assert (Hiters_ok : Forall (fun ab => forallb (is_sc_r c) (fst ab) = true /\ forallb (is_sc_r c) (snd ab) = true) iters).
               { apply Forall_forall; intros ab Hin; unfold iters in Hin; apply in_map_iff in Hin as [k [<- _]]; cbn [fst snd];
                 split; [apply pckx_sc_trace_ok; exact Hsc1|cbn [forallb is_sc_r]; rewrite Nat.eqb_refl; apply pckx_sc_trace_ok; exact Hsc2]. }
               destruct (Hsc_it Hiters_ok) as [Hrds_ok Hmid_ok].
               assert (Hfor_eq : concat (map (fun k =>
                   pckx_epi_trace bo tc c k ((p_for ++ [k]) ++ [0]) rd_sc1 ++
                   pckx_str bo tc c false k (((p_for ++ [k]) ++ [1]) ++ [0]) (AsyncNvvm (NvvmSmemLoadAt tag0 dst src_slot line)) ++
                   pckx_epi_trace bo tc c k (((p_for ++ [k]) ++ [1]) ++ [1]) rd_sc2) (seq it (tc p_for - it))) =
                                 flat_map (fun ab => fst ab ++ ActGenericRead c (base fb) :: snd ab) iters).
               { unfold iters; rewrite flat_map_concat_map, map_map; f_equal; apply map_ext; intro k;
                 cbn [fst snd]; rewrite (pckx_epi_trace_sc _ _ _ _ _ _ Hsc1), (pckx_epi_trace_sc _ _ _ _ _ _ Hsc2);
                 unfold pckx_str; cbn [stmt_trace lower_nvvm_op app]; rewrite (Eidx2 k); reflexivity. }
               split.
               ++ cbn [pckx_epi_trace flat_map epi_item_acts app cons_bar]; fold p_rdpre p_for;
                  rewrite (pckx_epi_trace_sc _ _ _ _ _ _ Hpre), (pckx_epi_trace_sc _ _ _ _ _ _ Hrdp), Hfor_eq;
                  unfold pckx_str at 2 3 5 6; cbn [stmt_trace lower_nvvm_op flat_map app];
                  rewrite Eidx1, ?app_nil_r;
                  rewrite (app_assoc (flat_map (fun sc => sc ++ [ActGenericRead c (base fb)]) rds) mid_sc), Hflat;
                  rewrite <- !app_assoc; reflexivity.
               ++ split; [|split; [cbn; lia|intros vs gen [H|[]]; discriminate H]].
                  constructor; [|constructor]; cbn [epi_item_ok pcr_bulk_slots pckx_rp]; rewrite Elb.
                  split; [left; reflexivity|split; [|split; [exact Hrds_ok|split; [exact Hmid_ok|reflexivity]]]].
                  rewrite forallb_app, (pckx_sc_trace_ok _ _ _ _ _ _ _ Hpre); cbn [forallb is_sc_r andb];
                  rewrite Nat.eqb_refl; cbn [andb]; apply forallb_map_sc; intro x; cbn [is_sc_r]; apply Nat.eqb_refl.
            -- destruct (pck_sc_okb (AsyncSeq s1 s2)) eqn:Hsc.
               ++ intros _; split; [cbn [flat_map epi_item_acts]; rewrite app_nil_r, (pckx_epi_trace_sc _ _ _ _ _ _ Hsc); reflexivity
                                  |split; [apply Forall_cons; [apply pckx_sc_trace_ok; exact Hsc|apply Forall_nil]
                                          |split; [cbn; lia|intros vs gen [H|[]]; discriminate H]]].
               ++ specialize (IH1 it (p ++ [0]) Hc); specialize (IH2 it (p ++ [1]) Hc).
                  destruct (pckx_epi_check c s1) as [ok1 v1]; destruct (pckx_epi_check c s2) as [ok2 v2].
                  intro Hok; apply andb_prop in Hok as [H12 Hle]; apply andb_prop in H12 as [Hok1 Hok2].
                  destruct (IH1 Hok1) as (Tr1 & Hf1 & Hv1 & Hg1); destruct (IH2 Hok2) as (Tr2 & Hf2 & Hv2 & Hg2).
                  split; [rewrite flat_map_app, Tr1, Tr2; cbn [pckx_epi_trace]; reflexivity|].
                  split; [apply Forall_app; split; assumption|].
                  split; [unfold epi_vote_count in *; rewrite filter_app, length_app; lia|].
                  intros vs gen Hin; apply in_app_or in Hin as [Hin|Hin]; [exact (Hg1 vs gen Hin)|exact (Hg2 vs gen Hin)].
      - (* AsyncSkip *)
        intros _; split; [reflexivity|split; [constructor|split; [cbn; lia|intros vs gen []]]].
    Qed.

    (** *** 4-chunk group partitioning helper *)

    Lemma flat_map_groups4 : forall A (f : nat -> list A) C,
      flat_map (fun gi =>
        flat_map (fun ci => f (4 * gi + ci)) (seq 0 (Nat.min 4 (C - 4 * gi))))
        (seq 0 ((C + 3) / 4)) =
      flat_map f (seq 0 C).
    Proof.
      intros A f C; set (Q := (C + 3) / 4).
      assert (Hgo : forall q, q <= Q ->
        flat_map (fun gi => flat_map (fun ci => f (4 * gi + ci)) (seq 0 (Nat.min 4 (C - 4 * gi)))) (seq 0 q) =
        flat_map f (seq 0 (Nat.min C (4 * q)))).
      { induction q as [|q IH]; intros Hq; [cbn; rewrite Nat.min_0_r; reflexivity|].
        rewrite seq_S, Nat.add_0_l, flat_map_app; cbn [flat_map]; rewrite app_nil_r, IH by lia.
        assert (H4q : 4 * q <= C) by (pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); unfold Q in Hq; lia).
        replace (Nat.min C (4 * q)) with (4 * q) by lia.
        replace (Nat.min C (4 * S q)) with (4 * q + Nat.min 4 (C - 4 * q)) by lia.
        rewrite seq_app, flat_map_app, Nat.add_0_l; f_equal.
        assert (Hsh : forall n a, flat_map (fun ci => f (a + ci)) (seq 0 n) = flat_map f (seq a n)).
        { induction n as [|n IHn]; intros a; [reflexivity|].
          rewrite !seq_S, !flat_map_app, IHn; cbn [flat_map]; rewrite Nat.add_0_l; reflexivity. }
        exact (Hsh (Nat.min 4 (C - 4 * q)) (4 * q)). }
      rewrite Hgo by lia; replace (Nat.min C (4 * Q)) with C; [reflexivity|].
      unfold Q; pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (C + 3) 4 ltac:(lia)); lia.
    Qed.

    (** *** Main soundness theorem *)

    Theorem pckx_okb_sound : forall k, pckx_okb k = true ->
      forall bo tc T C, 1 <= C ->
        bridge_safe (pc_st0 pckx_rp) (pckx_trace bo tc T C k) /\
        thread_phased (pc_st0 pckx_rp) (pckx_trace bo tc T C k).
    Proof.
      intros k Hok bo tc T C HC.
      unfold pckx_okb in Hok; repeat rewrite andb_true_iff in Hok.
      destruct Hok as ((((((((((((((((((Hlay' & Hini) & Hppre) & Hptpre) & Hpcpre) & Hpcmid) & Hptmas) & Hpconv) & Hpcpost) &
                        Hcpre) & Hctpre) & Hcg) & Hccpre) & Hccrd) & Hcciss) & Hccmid) & Hctepi) & Htpre) & Htpost).
      set (drain := fun g =>
        if group_mode then (g mod C mod 4 =? 3) || (g mod C =? C - 1)
        else (g mod C =? C - 1)).
      assert (Hhp_eq : forall g,
        has_prev_of drain g =
        if group_mode then negb (g mod C mod 4 =? 0) else negb (g mod C =? 0)).
      { intros g; unfold has_prev_of, drain.
        destruct (Nat.eqb_spec g 0) as [->|Hgnz];
          [rewrite !Nat.Div0.mod_0_l; destruct group_mode; reflexivity|].
        pose proof (Nat.div_mod g C ltac:(lia)) as Hdm; pose proof (Nat.mod_upper_bound g C ltac:(lia)) as Hmb.
        destruct (Nat.eqb_spec (g mod C) 0) as [Hm0|Hmnz].
        - assert (Hgq : 1 <= g / C) by nia.
          replace (g - 1) with ((C - 1) + (g / C - 1) * C) by nia.
          rewrite Nat.Div0.mod_add, (Nat.mod_small (C - 1) C), Nat.eqb_refl by lia.
          destruct group_mode; rewrite ?orb_true_r; [rewrite Hm0, Nat.Div0.mod_0_l|]; reflexivity.
        - replace (g - 1) with ((g mod C - 1) + (g / C) * C) by nia.
          rewrite Nat.Div0.mod_add, (Nat.mod_small (g mod C - 1) C) by lia.
          destruct group_mode.
          + pose proof (Nat.div_mod (g mod C) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (g mod C) 4 ltac:(lia)).
            destruct (Nat.eqb_spec (g mod C - 1) (C - 1)); [lia|rewrite orb_false_r].
            destruct (Nat.eqb_spec (g mod C mod 4) 0) as [Hm4|Hm4nz].
            * assert (Hq4 : 1 <= g mod C / 4) by lia.
              replace (g mod C - 1) with (3 + (g mod C / 4 - 1) * 4) by lia.
              rewrite Nat.Div0.mod_add; reflexivity.
            * replace (g mod C - 1) with ((g mod C mod 4 - 1) + (g mod C / 4) * 4) by lia.
              rewrite Nat.Div0.mod_add, (Nat.mod_small (g mod C mod 4 - 1) 4) by lia.
              destruct (Nat.eqb_spec (g mod C mod 4 - 1) 3); [lia|reflexivity].
          + destruct (Nat.eqb_spec (g mod C - 1) (C - 1)); [lia|reflexivity]. }
      set (mk_prod := fun g =>
        let t := g / C in let pk := g mod C in
        mk_pc_prod_chunk
          ((if g =? 0 then pckx_str bo tc n_cons false 0 [1] (pckx_prod_pre k) else []) ++
           (if pk =? 0 then pckx_str bo tc n_cons false (t * C) [1; 0; t] (pckx_prod_tile_pre k) else []) ++
           pckx_str bo tc n_cons false g [1; 1; t; pk] (pckx_prod_chunk_pre k))
          (pckx_str bo tc n_cons false g [1; 3; t; pk] (pckx_prod_chunk_mid k))
          (map (fun s => ([], s)) (if conv_mode then pcr_raw_slots pckx_rp (g mod R) else pcr_stage_slots pckx_rp (g mod R)))
          (if conv_mode then pckx_conv_extract bo tc g [1; 7; t; pk] (pckx_prod_conv k) else [])
          (pckx_str bo tc n_cons false g [1; 5; t; pk] (pckx_prod_chunk_post k))).
      set (mk_cons := fun c g =>
        let t := g / C in let ck := g mod C in
        mk_pc_cons_chunk
          ((if g =? 0 then pckx_str bo tc c false 0 [2] (pckx_cons_pre k) else []) ++
           (if ck =? 0 then pckx_str bo tc c false (t * C) [2; 0; t] (pckx_cons_tile_pre k) else []) ++
           (if group_mode && (ck mod 4 =? 0) then pckx_str bo tc c false g [2; 9; t; ck / 4] (pckx_cons_group_pre k) else []) ++
           pckx_str bo tc c false g [2; 1; t; ck] (pckx_cons_chunk_pre k))
          (pckx_str bo tc c false g [2; 3; t; ck] (pckx_cons_chunk_rd k))
          (pckx_str bo tc c false g [2; 4; t; ck] (pckx_cons_chunk_iss k))
          (pckx_str bo tc c false g [2; 5; t; ck] (pckx_cons_chunk_mid k))
          ((if group_mode && drain g then [EpiSc (pckx_str bo tc c false g [2; 10; t; ck / 4] (pckx_cons_group_post k))] else []) ++
           (if ck =? C - 1 then pckx_epi_extract bo tc c g [2; 8; t] (pckx_cons_tile_epi k) else []))).
      set (P := mk_pc_program
        (T * C) drain
        (fun r => pckx_str bo tc r false 0 [0; 0] (pckx_init k))
        mk_prod mk_cons
        (fun r =>
          (if T =? 0 then
             (if r <? n_cons then pckx_str bo tc r false 0 [2] (pckx_cons_pre k)
              else pckx_str bo tc n_cons false 0 [1] (pckx_prod_pre k))
           else []) ++
          pckx_str bo tc r false 0 [3; 0] (pckx_tail_pre k))
        (fun r => pckx_str bo tc r false 0 [3; 1] (pckx_tail_post k))).
      assert (HPok : pc_program_ok pckx_rp P).
      { unfold pc_program_ok, P; cbn [pcp_total pcp_drain pcp_init_pre pcp_prod pcp_cons pcp_tail_pre pcp_tail_post].
        split; [|split; [|split; [|split; [|split; [|split]]]]].
        - intros Hpos; unfold drain; destruct T as [|T']; [lia|].
          replace (S T' * C - 1) with ((C - 1) + T' * C) by nia.
          rewrite Nat.Div0.mod_add, (Nat.mod_small (C - 1) C), Nat.eqb_refl by lia; destruct group_mode; rewrite ?orb_true_r; reflexivity.
        - intros r _; apply pckx_sc_trace_ok; exact Hini.
        - intros g0 Hg; unfold prod_chunk_ok, mk_prod; cbn [ppc_pre ppc_mid ppc_tma ppc_conv ppc_post prod_role pcr_n_cons pcr_conv_mode pckx_rp].
          repeat split.
          + rewrite !forallb_app, !andb_true_iff; repeat split;
              [destruct (g0 =? 0); [apply pckx_sc_trace_ok; exact Hppre|reflexivity]
              |destruct (g0 mod C =? 0); [apply pckx_sc_trace_ok; exact Hptpre|reflexivity]
              |apply pckx_sc_trace_ok; exact Hpcpre].
          + apply pckx_sc_trace_ok; exact Hpcmid.
          + rewrite map_map; cbn [snd]; apply map_id.
          + apply Forall_forall; intros x Hx; apply in_map_iff in Hx as [s [<- _]]; reflexivity.
          + destruct conv_mode eqn:Ecm; [exact (proj2 (pckx_conv_okb_sound bo tc g0 _ _ Ecm Hpconv))|reflexivity].
          + apply pckx_sc_trace_ok; exact Hpcpost.
        - intros c g0 Hc Hg; unfold cons_chunk_ok, mk_cons;
          cbn [pcc_pre pcc_rd pcc_iss pcc_mid pcc_epi pcr_R pcr_AR pcr_read_mode pckx_rp]; rewrite Hhp_eq.
          repeat split.
          + assert (Hscx_to_sc : forall l, forallb (is_scx_r AR c) l = true -> forallb (is_sc_r c) l = true).
            { intros l Hl; apply forallb_forall; intros a Ha; rewrite forallb_forall in Hl; specialize (Hl a Ha);
              destruct a; cbn [is_scx_r is_sc_r] in Hl |- *; try discriminate; apply andb_prop in Hl; tauto. }
            destruct group_mode eqn:Egm.
            * apply andb_prop in Hcg as [Hgpre _].
              destruct (Nat.eqb_spec (g0 mod C mod 4) 0) as [Hm4|Hm4nz]; cbn [negb].
              -- rewrite !forallb_app, !andb_true_iff; repeat split;
                   [destruct (g0 =? 0); [apply pckx_sc_trace_ok; exact Hcpre|reflexivity]
                   |destruct (g0 mod C =? 0); [apply pckx_sc_trace_ok; exact Hctpre|reflexivity]
                   |apply pckx_sc_trace_ok; exact Hgpre
                   |apply Hscx_to_sc, pckx_scx_trace_ok; exact Hccpre].
              -- assert (Hg0nz : g0 mod C <> 0) by (intro E; rewrite E, Nat.Div0.mod_0_l in Hm4nz; lia).
                 assert (Hg0 : g0 <> 0) by (intro E; subst; rewrite Nat.Div0.mod_0_l in Hg0nz; lia).
                 rewrite (proj2 (Nat.eqb_neq _ _) Hg0), (proj2 (Nat.eqb_neq _ _) Hg0nz); cbn [app];
                 apply pckx_scx_trace_ok; exact Hccpre.
            * destruct (Nat.eqb_spec (g0 mod C) 0) as [Hm0|Hmnz]; cbn [negb].
              -- rewrite !forallb_app, !andb_true_iff; repeat split;
                   [destruct (g0 =? 0); [apply pckx_sc_trace_ok; exact Hcpre|reflexivity]
                   |apply pckx_sc_trace_ok; exact Hctpre
                   |apply Hscx_to_sc, pckx_scx_trace_ok; exact Hccpre].
              -- assert (Hg0 : g0 <> 0) by (intro E; subst; rewrite Nat.Div0.mod_0_l in Hmnz; lia).
                 rewrite (proj2 (Nat.eqb_neq _ _) Hg0); cbn [app]; apply pckx_scx_trace_ok; exact Hccpre.
          + apply pckx_rd_trace_ok; exact Hccrd.
          + apply pckx_iss_trace_ok; exact Hcciss.
          + apply pckx_scx_trace_ok; exact Hccmid.
          + destruct (drain g0) eqn:Edr.
            * unfold pckx_epi_okb in Hctepi; rewrite forallb_forall in Hctepi;
              cbn [pcr_n_cons pckx_rp] in Hc;
              specialize (Hctepi c (proj2 (in_seq n_cons 0 c) ltac:(lia))).
              pose proof (pckx_epi_extract_sound bo tc c g0 [2; 8; g0 / C] (pckx_cons_tile_epi k) Hc) as Hepi.
              destruct (pckx_epi_check c (pckx_cons_tile_epi k)) as [ok v] eqn:Echk;
              apply andb_prop in Hctepi as [Hok_e Hv_le]; apply Nat.leb_le in Hv_le;
              destruct (Hepi Hok_e) as (_ & Hf_e & Hvc_e & _).
              rewrite andb_true_r; split.
              -- apply Forall_app; split;
                   [destruct group_mode eqn:Egm; [apply andb_prop in Hcg as [_ Hgpost]; constructor; [apply pckx_sc_trace_ok; exact Hgpost|constructor]|constructor]
                   |destruct (g0 mod C =? C - 1); [exact Hf_e|constructor]].
              -- unfold epi_vote_count in *; rewrite filter_app, length_app;
                 destruct group_mode; cbn [filter length]; destruct (g0 mod C =? C - 1); cbn [filter length]; lia.
            * assert (Hne_last : (g0 mod C =? C - 1) = false)
                by (unfold drain in Edr; destruct group_mode; [destruct (g0 mod C =? C - 1); [rewrite orb_true_r in Edr; discriminate|reflexivity]|exact Edr]).
              rewrite Hne_last, andb_false_r; reflexivity.
        - intros c g1 g2 vs gen1 gen2 Hc Hg12 Hg2 H1 H2; unfold mk_cons in H1, H2; cbn [pcc_epi] in H1, H2.
          apply in_app_or in H1 as [H1|H1]; [destruct (group_mode && drain g1); [destruct H1 as [H1|[]]; discriminate|destruct H1]|].
          apply in_app_or in H2 as [H2|H2]; [destruct (group_mode && drain g2); [destruct H2 as [H2|[]]; discriminate|destruct H2]|].
          destruct (g1 mod C =? C - 1); [|destruct H1]; destruct (g2 mod C =? C - 1); [|destruct H2].
          unfold pckx_epi_okb in Hctepi; rewrite forallb_forall in Hctepi;
          cbn [pcr_n_cons pckx_rp] in Hc;
          specialize (Hctepi c (proj2 (in_seq n_cons 0 c) ltac:(lia))).
          pose proof (pckx_epi_extract_sound bo tc c g1 [2; 8; g1 / C] (pckx_cons_tile_epi k) Hc) as Hepi1.
          pose proof (pckx_epi_extract_sound bo tc c g2 [2; 8; g2 / C] (pckx_cons_tile_epi k) Hc) as Hepi2.
          destruct (pckx_epi_check c (pckx_cons_tile_epi k)) as [ok v];
          apply andb_prop in Hctepi as [Hok_e _];
          destruct (Hepi1 Hok_e) as (_ & _ & _ & Hg1); destruct (Hepi2 Hok_e) as (_ & _ & _ & Hg2');
          rewrite (Hg1 _ _ H1), (Hg2' _ _ H2); exact Hg12.
        - intros r Hr; rewrite forallb_app, andb_true_iff; split;
            [destruct (T =? 0); [destruct (Nat.ltb_spec r n_cons); [apply pckx_sc_trace_ok; exact Hcpre|unfold n_roles in Hr; cbn [pcr_n_cons pckx_rp] in Hr; replace r with n_cons by lia; apply pckx_sc_trace_ok; exact Hppre]|reflexivity]
            |apply pckx_sc_trace_ok; exact Htpre].
        - intros r _; apply pckx_sc_trace_ok; exact Htpost. }
      assert (Hext : forall r, pc_progs pckx_rp P r = pckx_trace bo tc T C k r).
      { intros r; unfold pc_progs, pckx_trace, role_main_acts, P, n_roles;
        cbn [pcr_n_cons pcr_init_role pcr_trailing_bar pckx_rp pcp_total pcp_drain pcp_init_pre pcp_prod pcp_cons pcp_tail_pre pcp_tail_post].
        destruct (Nat.ltb_spec r (S n_cons)) as [Hr|Hr]; [|reflexivity].
        f_equal; f_equal; f_equal.
        destruct (Nat.eqb_spec T 0) as [->|HTnz];
          [cbn [Nat.mul seq flat_map app]; destruct (r <? n_cons); rewrite !app_assoc, ?app_nil_r; reflexivity|].
        assert (HT : 1 <= T) by lia.
        destruct (Nat.ltb_spec r n_cons) as [Hrc|Hrp].
        - (* Consumer r *)
          cbn [app]; f_equal; rewrite <- flat_map_grid.
          rewrite (flat_map_absorb_head _ (pckx_str bo tc r false 0 [2] (pckx_cons_pre k)) _ T HT).
          apply flat_map_ext_in; intros t Ht.
          unfold pckx_cons_tile_trace; rewrite !app_assoc.
          assert (Hchunk_eq : forall ck, ck < C ->
            let g := t * C + ck in
            cons_chunk_acts pckx_rp r g (has_prev_of drain g) (drain g) (mk_cons r g) =
            (if (t =? 0) && (ck =? 0) then pckx_str bo tc r false 0 [2] (pckx_cons_pre k) else []) ++
            (if ck =? 0 then pckx_str bo tc r false (t * C) [2; 0; t] (pckx_cons_tile_pre k) else []) ++
            (if group_mode && (ck mod 4 =? 0) then pckx_str bo tc r false g [2; 9; t; ck / 4] (pckx_cons_group_pre k) else []) ++
            pckx_cons_chunk_trace bo tc C r t ck (if group_mode then negb (ck mod 4 =? 0) else negb (ck =? 0)) (drain g) k ++
            (if group_mode && drain g then pckx_str bo tc r false g [2; 10; t; ck / 4] (pckx_cons_group_post k) else []) ++
            (if ck =? C - 1 then pckx_epi_trace bo tc r (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k) else [])).
          { intros ck Hck g.
            assert (Hdiv : g / C = t /\ g mod C = ck)
              by (unfold g; replace (t * C + ck) with (ck + t * C) by lia; rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia; lia).
            destruct Hdiv as [Hgt Hgck].
            assert (Hg0eq : (g =? 0) = (t =? 0) && (ck =? 0))
              by (destruct (Nat.eqb_spec t 0), (Nat.eqb_spec ck 0); unfold g; try (replace (t * C + ck) with 0 by nia; reflexivity); apply Nat.eqb_neq; nia).
            unfold cons_chunk_acts, pckx_cons_chunk_trace, mk_cons; rewrite Hhp_eq, Hgt, Hgck, Hg0eq.
            cbn [pcc_pre pcc_rd pcc_iss pcc_mid pcc_epi pcr_R pcr_read_mode pckx_rp].
            assert (Htw : pckx_str bo tc r false g [2; 2; t; ck]
                            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (pckx_cons_par k) (pckx_ticks k))) =
                          [ActMbarTryWait r (m_full (g mod R)) (Nat.odd (g / R)) false])
              by (unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_full, pckx_parity_full; reflexivity).
            assert (Hprev : (if group_mode then negb (ck mod 4 =? 0) else negb (ck =? 0)) = true ->
                            pckx_str bo tc r false g [2; 6; t; ck]
                              (AsyncNvvm (NvvmMbarArriveStage (pckx_prev_tok k) (mk_mbar_ref R) (R - 1) None)) =
                            [ActMbarArrive r (m_empty pckx_rp ((g - 1) mod R)) 1 false]).
            { intro Hhp; assert (Hgnz : 1 <= g) by (destruct group_mode; [apply negb_true_iff, Nat.eqb_neq in Hhp; unfold g; destruct ck; [rewrite Nat.Div0.mod_0_l in Hhp; lia|lia]|apply negb_true_iff, Nat.eqb_neq in Hhp; unfold g; lia]).
              unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_empty, pckx_stage_prev_mod by exact Hgnz; reflexivity. }
            assert (Hlast : pckx_str bo tc r false g [2; 7; t; ck]
                              (AsyncNvvm (NvvmMbarArrive (pckx_last_tok k) (mk_mbar_ref R) None)) =
                            [ActMbarArrive r (m_empty pckx_rp (g mod R)) 1 false])
              by (unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_empty; reflexivity).
            assert (Hepi_tr : ck = C - 1 ->
              flat_map (epi_item_acts r) (pckx_epi_extract bo tc r g [2; 8; t] (pckx_cons_tile_epi k)) =
              pckx_epi_trace bo tc r (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k)).
            { intro Eck; assert (Eg : g = t * C + C - 1) by (unfold g; lia); rewrite <- Eg.
              unfold pckx_epi_okb in Hctepi; rewrite forallb_forall in Hctepi;
              specialize (Hctepi r (proj2 (in_seq n_cons 0 r) ltac:(lia))).
              pose proof (pckx_epi_extract_sound bo tc r g [2; 8; t] (pckx_cons_tile_epi k) Hrc) as Hs;
              destruct (pckx_epi_check r (pckx_cons_tile_epi k)) as [ok v]; apply andb_prop in Hctepi as [Hok_e _];
              exact (proj1 (Hs Hok_e)). }
            fold g; rewrite Htw.
            destruct (if group_mode then negb (ck mod 4 =? 0) else negb (ck =? 0)) eqn:Ehp; [rewrite (Hprev eq_refl)|].
            all: destruct (drain g) eqn:Edr;
              [rewrite Hlast; unfold pcc_epi_acts; cbn [pcc_epi]; rewrite flat_map_app;
               destruct (Nat.eqb_spec ck (C - 1)) as [Eck|Hne]; [rewrite (Hepi_tr Eck)|cbn [flat_map]];
               destruct group_mode; cbn [andb flat_map epi_item_acts]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity
              |assert (Hne : (ck =? C - 1) = false) by (unfold drain in Edr; rewrite Hgck in Edr; destruct group_mode; [destruct (ck =? C - 1); [rewrite orb_true_r in Edr; discriminate|reflexivity]|exact Edr]);
               rewrite Hne, andb_false_r; cbn [app]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity]. }
          destruct group_mode eqn:Egm.
          * (* Group mode: partition 0..C-1 into 4-chunk groups *)
            rewrite (flat_map_absorb_head _
              ((if t =? 0 then pckx_str bo tc r false 0 [2] (pckx_cons_pre k) else []) ++
               pckx_str bo tc r false (t * C) [2; 0; t] (pckx_cons_tile_pre k)) _ ((C + 3) / 4)
               ltac:(pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (C + 3) 4 ltac:(lia)); lia)).
            rewrite (flat_map_absorb_last _ (pckx_epi_trace bo tc r (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k)) _ ((C + 3) / 4)
               ltac:(pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (C + 3) 4 ltac:(lia)); lia)).
            rewrite <- flat_map_groups4; apply flat_map_ext_in; intros gi Hgi; apply in_seq in Hgi.
            set (gc0 := 4 * gi); set (gcnt := Nat.min 4 (C - gc0)).
            assert (Hgcnt_pos : 1 <= gcnt) by (unfold gcnt, gc0; pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (C + 3) 4 ltac:(lia)); lia).
            rewrite !app_assoc.
            rewrite (flat_map_absorb_head _
              ((if gi =? 0 then (if t =? 0 then pckx_str bo tc r false 0 [2] (pckx_cons_pre k) else []) ++
                                pckx_str bo tc r false (t * C) [2; 0; t] (pckx_cons_tile_pre k) else []) ++
               pckx_str bo tc r false (t * C + gc0) [2; 9; t; gi] (pckx_cons_group_pre k)) _ gcnt Hgcnt_pos).
            rewrite <- app_assoc.
            rewrite (flat_map_absorb_last _
              (pckx_str bo tc r false (t * C + gc0 + gcnt - 1) [2; 10; t; gi] (pckx_cons_group_post k) ++
               (if gi =? (C + 3) / 4 - 1 then pckx_epi_trace bo tc r (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k) else [])) _ gcnt Hgcnt_pos).
            apply flat_map_ext_in; intros ci Hci; apply in_seq in Hci.
            assert (Hck_lt : gc0 + ci < C) by (unfold gcnt in Hci; lia).
            rewrite (Hchunk_eq (gc0 + ci) Hck_lt).
            assert (Hdiv4 : (gc0 + ci) / 4 = gi /\ (gc0 + ci) mod 4 = ci)
              by (unfold gc0; replace (4 * gi + ci) with (ci + gi * 4) by lia; rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by (unfold gcnt in Hci; lia); lia).
            destruct Hdiv4 as [Hdq Hdm].
            assert (Hck0 : (gc0 + ci =? 0) = (gi =? 0) && (ci =? 0))
              by (destruct (Nat.eqb_spec gi 0) as [->|], (Nat.eqb_spec ci 0) as [->|]; unfold gc0; [reflexivity|apply Nat.eqb_neq; lia|apply Nat.eqb_neq; lia|apply Nat.eqb_neq; lia]).
            assert (Hck_last : (gc0 + ci =? C - 1) = (gi =? (C + 3) / 4 - 1) && (ci =? gcnt - 1)).
            { unfold gcnt, gc0 in *; pose proof (Nat.div_mod (C + 3) 4 ltac:(lia)); pose proof (Nat.mod_upper_bound (C + 3) 4 ltac:(lia));
              destruct (Nat.eqb_spec gi ((C + 3) / 4 - 1)), (Nat.eqb_spec ci (Nat.min 4 (C - 4 * gi) - 1));
                cbn [andb]; [apply Nat.eqb_eq; lia|apply Nat.eqb_neq; lia|apply Nat.eqb_neq; lia|apply Nat.eqb_neq; lia]. }
            assert (Hck_dr : drain (t * C + (gc0 + ci)) = (ci =? gcnt - 1)).
            { unfold drain;
              replace (t * C + (gc0 + ci)) with ((gc0 + ci) + t * C) by lia;
              rewrite Nat.Div0.mod_add, (Nat.mod_small (gc0 + ci) C), Hdm by lia;
              unfold gcnt, gc0 in *; destruct (Nat.eqb_spec ci (Nat.min 4 (C - 4 * gi) - 1));
                [destruct (Nat.eqb_spec ci 3); [reflexivity|cbn; apply Nat.eqb_eq; lia]
                |destruct (Nat.eqb_spec ci 3); [lia|cbn; apply Nat.eqb_neq; lia]]. }
            rewrite Hdq, Hdm, Hck0, Hck_last, Hck_dr; cbn [andb].
            destruct (Nat.eqb_spec ci 0) as [Eci0|Hcinz]; destruct (Nat.eqb_spec ci (gcnt - 1)) as [Ecil|Hcinl];
              try replace (t * C + (gc0 + ci)) with (t * C + gc0) by lia;
              try replace (t * C + gc0 + gcnt - 1) with (t * C + gc0) by lia;
              try replace (t * C + (gc0 + ci)) with (t * C + gc0 + gcnt - 1) by lia;
              destruct (gi =? 0); destruct (gi =? (C + 3) / 4 - 1);
              cbn [andb app]; rewrite ?andb_true_r, ?andb_false_r, ?app_nil_r, <- ?app_assoc; reflexivity.
          * (* Flat chunk mode *)
            rewrite (flat_map_absorb_head _
              ((if t =? 0 then pckx_str bo tc r false 0 [2] (pckx_cons_pre k) else []) ++
               pckx_str bo tc r false (t * C) [2; 0; t] (pckx_cons_tile_pre k)) _ C HC).
            rewrite (flat_map_absorb_last _ (pckx_epi_trace bo tc r (t * C + C - 1) [2; 8; t] (pckx_cons_tile_epi k)) _ C HC).
            apply flat_map_ext_in; intros ck Hck; apply in_seq in Hck.
            rewrite (Hchunk_eq ck ltac:(lia)); cbn [andb app].
            assert (Hck_dr : drain (t * C + ck) = (ck =? C - 1))
              by (unfold drain; replace (t * C + ck) with (ck + t * C) by lia; rewrite Nat.Div0.mod_add, (Nat.mod_small ck C) by lia; reflexivity).
            rewrite Hck_dr; destruct (ck =? 0); destruct (ck =? C - 1);
              rewrite ?andb_true_r, ?andb_false_r, ?app_nil_r, <- ?app_assoc; reflexivity.
        - (* Producer r = n_cons *)
          replace r with n_cons by lia.
          cbn [app]; f_equal; rewrite <- flat_map_grid.
          rewrite (flat_map_absorb_head _ (pckx_str bo tc n_cons false 0 [1] (pckx_prod_pre k)) _ T HT).
          apply flat_map_ext_in; intros t Ht.
          unfold pckx_prod_tile_trace; rewrite !app_assoc.
          rewrite (flat_map_absorb_head _
            ((if t =? 0 then pckx_str bo tc n_cons false 0 [1] (pckx_prod_pre k) else []) ++
             pckx_str bo tc n_cons false (t * C) [1; 0; t] (pckx_prod_tile_pre k)) _ C HC).
          apply flat_map_ext_in; intros pk Hpk; apply in_seq in Hpk.
          set (g := t * C + pk).
          assert (Hdiv : g / C = t /\ g mod C = pk)
            by (unfold g; replace (t * C + pk) with (pk + t * C) by lia; rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia; lia).
          destruct Hdiv as [Hgt Hgpk].
          assert (Hg0eq : (g =? 0) = (t =? 0) && (pk =? 0))
            by (destruct (Nat.eqb_spec t 0), (Nat.eqb_spec pk 0); unfold g; try (replace (t * C + pk) with 0 by nia; reflexivity); apply Nat.eqb_neq; nia).
          unfold prod_chunk_acts, mk_prod; rewrite Hgt, Hgpk, Hg0eq;
          cbn [ppc_pre ppc_mid ppc_tma ppc_conv ppc_post prod_role pcr_n_cons pcr_R pcr_conv_mode pckx_rp].
          assert (Htw : pckx_str bo tc n_cons true g [1; 2; t; pk]
                          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (pckx_prod_par k) (pckx_ticks k))) =
                        [ActMbarTryWait n_cons (m_empty pckx_rp (g mod R)) (negb (Nat.odd (g / R))) true])
            by (unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_empty, pckx_parity_empty; reflexivity).
          assert (Htx : pckx_str bo tc n_cons true g [1; 4; t; pk]
                          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref (if conv_mode then 2 * R else 0)) (pckx_tx_ssa k) (pckx_tx_bytes k)))
                                    (async_seq (map AsyncNvvm (pckx_prod_tmas k)))) =
                        [ActMbarExpectTx n_cons (if conv_mode then m_raw pckx_rp (g mod R) else m_full (g mod R))
                           (length (if conv_mode then pcr_raw_slots pckx_rp (g mod R) else pcr_stage_slots pckx_rp (g mod R))) true] ++
                        flat_map (fun s => [ActMbarTmaIssue n_cons (if conv_mode then m_raw pckx_rp (g mod R) else m_full (g mod R)) [s]])
                          (if conv_mode then pcr_raw_slots pckx_rp (g mod R) else pcr_stage_slots pckx_rp (g mod R))).
          { unfold pckx_str; cbn [stmt_trace lower_nvvm_op map];
            assert (Hm : acc_mbar_index pckx_cfg (mk_mbar_ref (if conv_mode then 2 * R else 0)) g =
                         if conv_mode then m_raw pckx_rp (g mod R) else m_full (g mod R))
              by (destruct conv_mode; [apply pckx_mbar_index_raw|apply pckx_mbar_index_full]);
            rewrite Hm, pckx_tokens_tma; f_equal;
            change (stmt_trace pckx_threads bo tc pckx_cfg [n_cons] true g ([1; 4; t; pk] ++ [1]) (async_seq (map AsyncNvvm (pckx_prod_tmas k))))
              with (pckx_str bo tc n_cons true g ([1; 4; t; pk] ++ [1]) (async_seq (map AsyncNvvm (pckx_prod_tmas k))));
            exact (pckx_tmas_trace_eq bo tc g _ _ Hptmas). }
          assert (Hfm : forall l m,
            flat_map (fun p => fst p ++ [ActMbarTmaIssue n_cons m [snd p]]) (map (fun s => ([], s)) l) =
            flat_map (fun s => [ActMbarTmaIssue n_cons m [s]]) l)
            by (intros l m; induction l as [|s ss IH]; [reflexivity|cbn; f_equal; exact IH]).
          fold g; rewrite Htw, Htx, Hfm.
          destruct conv_mode eqn:Ecm.
          * assert (Hraw_tw : pckx_str bo tc n_cons false g [1; 6; t; pk]
                                (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (pckx_raw_par k) (pckx_ticks k))) =
                              [ActMbarTryWait n_cons (m_raw pckx_rp (g mod R)) (Nat.odd (g / R)) false])
              by (unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_raw, (pckx_parity_raw Ecm); reflexivity).
            assert (Harr_f : pckx_str bo tc n_cons false g [1; 8; t; pk]
                               (AsyncNvvm (NvvmMbarArrive (pckx_prod_full_tok k) (mk_mbar_ref 0) None)) =
                             [ActMbarArrive n_cons (m_full (g mod R)) 1 false])
              by (unfold pckx_str; cbn [stmt_trace lower_nvvm_op map]; rewrite pckx_mbar_index_full; reflexivity).
            rewrite Hraw_tw, Harr_f, (proj1 (pckx_conv_okb_sound bo tc g [1; 7; t; pk] (pckx_prod_conv k) Ecm Hpconv));
            destruct (pk =? 0); rewrite ?andb_true_r, ?andb_false_r, <- ?app_assoc; reflexivity.
          * destruct (pk =? 0); rewrite ?andb_true_r, ?andb_false_r, ?app_nil_r, <- ?app_assoc; reflexivity. }
      destruct (pc_program_sound pckx_rp P pckx_rp_wf HPok) as [Hsafe Hph];
      split; [eapply bridge_safe_ext; [exact Hext|exact Hsafe]|eapply thread_phased_ext; [exact Hext|exact Hph]].
    Qed.
  End Sound.

  (** ** Full decidable gate, soundness theorem, and printed body *)
  Definition pckx_gate (uc : list string) (sig : list (string * string)) (plan : smem_plan) (k : pckx_kernel) : bool :=
    pckx_okb k &&
    vk_ext_okb rs pckx_threads uc sig plan (pckx_prog n_cons prod_threads R read_mode trailing_bar conv_mode group_mode k).

  Theorem pckx_gate_sound : forall uc sig plan k,
    pckx_gate uc sig plan k = true ->
    forall bo tc T C, 1 <= C ->
      bridge_safe (pc_st0 pckx_rp) (pckx_trace bo tc T C k) /\
      thread_phased (pc_st0 pckx_rp) (pckx_trace bo tc T C k).
  Proof.
    intros uc sig plan k H bo tc T C HC; apply andb_prop in H as [Hk _].
    assert (Hlay : pckx_lay_okb = true) by (unfold pckx_okb in Hk; repeat rewrite andb_true_iff in Hk; tauto).
    exact (pckx_okb_sound Hlay k Hk bo tc T C HC).
  Qed.

  Definition pckx_print_body_la (la : string -> string)
      (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (plan : smem_plan) (ind : string) (k : pckx_kernel) : string :=
    let prog := pckx_print_prog n_cons prod_threads R read_mode trailing_bar conv_mode group_mode k in
    let vp := ext_validator_prog (pckx_prog n_cons prod_threads R read_mode trailing_bar conv_mode group_mode k) in
    ext_preamble rs pckx_threads plan ind vp prog ++
    print_async_mlir_stmt_with_la la (pckx_kernel_hook rp rt rs) None ind prog.

  Definition pckx_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (plan : smem_plan) (ind : string) (k : pckx_kernel) : string :=
    pckx_print_body_la (fun _ => ""%string) rp rt plan ind k.
End PckxCheck.

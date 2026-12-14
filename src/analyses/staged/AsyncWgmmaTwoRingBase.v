(** * Compositional Async GPU Staging Pipelines (KCert #1649, Phase 2 v2.1)

    Builds real structured [AsyncFor] + [AsyncRoleIf] + [AsyncBranchIf]
    composites matching KCert's anchor GEMM printers and proves UNIVERSAL
    (non-existential, [o <> ExecErr]) soundness theorems:
    1. [CpAsyncRing] with 2 representative SPMD roles ([RoleT0], [RoleT1],
       64 threads each, matching [Tf32MmaGemmPrinter.v]):
       - Real [AsyncFor] + [AsyncBranchIf %wfull (issue; commit) (Some commit)]
         + [wait_group (STAGES - 3)] + full-CTA [AsyncBarrier 0].
       - Proves universal [cp_async_ring_no_err] ([forall n o, ... -> o <> ExecErr])
         for all [STAGES >= 3] and all trip counts [n >= 0].
       - Proves [cex_cp_async_ring_missing_barrier]: deleting [AsyncBarrier 0]
         causes [ExecErr] because [RoleT1] reads what [RoleT0] copied without
         a barrier.
    2. [WgmmaTwoRing] with role split OUTSIDE the loop (matching
       [WgmmaWideGemmPrinter.v]):
       - Producer ([RoleProd], one 128-thread warpgroup; its loop runs under an
         elected conditional, [elected = true]) runs its own
         [AsyncFor] loop over [pg = 0 .. total - 1] (up to [R] chunks ahead),
         using [try_wait.parity 1] on fresh phase [0] directly (no [%has_prev]).
       - Consumers ([RoleCons0], [RoleCons1], 128 threads each) run their own
         [AsyncFor] loop over [g = 0 .. total - 1], each reading its A half +
         all of B, arriving on empty mbarrier ([128 + 128 = 256]),
         [fence.proxy.async], named [bar.sync 1, 256], [wgmma.fence] +
         [wgmma.mma_async] + [commit] + [wait_group 1] + named [bar.sync 1, 256],
         and final [wait_group 0].
       - Proves universal [wgmma_two_ring_concurrent_no_err] under
         [exec_concurrent] ([forall o, ... -> o <> ExecErr]) across persistent
         tiles (including non-divisible [chunks mod R <> 0]). *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From Kcert.Analyses.staged Require Export AsyncCpAsyncRing.

(** * Part 2: [WgmmaTwoRing] with Role Split Outside Loop & True Concurrent Soundness *)

Section WgmmaTwoRing.
  Local Open Scope string_scope.

  Definition RoleProd  : role_id := 0%nat.
  Definition RoleCons0 : role_id := 1%nat.
  Definition RoleCons1 : role_id := 2%nat.

  (** Every role is a full, warpgroup-aligned 128-thread warpgroup (threads
      [0..127], [128..255], [256..383]), as [roles_layout_ok] and the
      [wgmma] alignment check ([role_wg_okb]) require.  The producer's ops
      run under elected conditionals, so they act once per warpgroup
      ([ActMbarExpectTx _ _ _ true]; TMA issue is per role). *)
  Definition wgmma_threads (r : role_id) : nat :=
    match r with
    | 0%nat => 128%nat
    | 1%nat => 128%nat
    | 2%nat => 128%nat
    | _ => 1%nat
    end.

  (** Slot layout for ring depth [R >= 2] (total [3 * R + 6] slots):
      - Raw TMA ring (size [R]):
          [raw_A0 s = s], [raw_A1 s = R + s], [raw_B s = 2 * R + s]
      - Operand ping-pong ring (size [2]):
          [op_A0 p = 3 * R + p], [op_A1 p = 3 * R + 2 + p], [op_B p = 3 * R + 4 + p]
      Mbarrier layout (total [2 * R] mbarriers):
      - [full_mbar s = s] (expected arrivals = 1, tx tokens = 3)
      - [empty_mbar s = R + s] (expected arrivals = 256, tx tokens = 0) *)
  Definition wgmma_init_state (R : nat) : epoch_state :=
    init_epoch_state 3 (3 * R + 6) wgmma_threads.

  (** Typed-program slot map: raw TMA buffers [0..2] use the depth-[R] ring
      [buf * R + (it + stage) mod R]; operand buffers [3..5] use the depth-2
      ping-pong ring [3 * R + 2 * (buf - 3) + (it + stage) mod 2], matching
      the slot layout above (and the proved traces), all inside [3 * R + 6].
      Mbarrier index, parity and tx tokens are those of [mk_ring_cfg R]. *)
  Definition wgmma_ring_cfg (R : nat) : async_check_cfg :=
    mk_async_check_cfg
      R
      [RoleProd; RoleCons0; RoleCons1]
      (fun mid => if (mid <? R)%nat then 3%nat else 0%nat)
      (fun r it =>
         if (r.(ssr_buf) <? 3)%nat
         then (r.(ssr_buf) * R + (it + r.(ssr_stage)) mod R)%nat
         else (3 * R + 2 * (r.(ssr_buf) - 3) + (it + r.(ssr_stage)) mod 2)%nat)
      (fun m it => (m.(mr_id) + (it mod R))%nat)
      (fun m it =>
         if (m.(mr_id) <? R)%nat
         then Nat.odd (it / R)
         else negb (Nat.odd (it / R))).

  (** Init: [RoleProd] (elected = true) initializes [full_mbar[0..R-1]] (count=1)
      and [empty_mbar[0..R-1]] (count=256), fences [mbarrier.init], then full-CTA
      [AsyncBarrier 0] (bound to [([RoleProd; RoleCons0; RoleCons1], 384)]). *)
  Definition wgmma_init_mbar_pair (R s : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmMbarInit (mk_mbar_ref s) "%c1_i32" 1);
        AsyncNvvm (NvvmMbarInit (mk_mbar_ref (R + s)) "%c256_i32" 256) ].

  Definition wgmma_init_stmt (R : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%is_prod" [RoleProd] true
          (async_seq (map (wgmma_init_mbar_pair R) (seq 0 R) ++
                      [ AsyncNvvm NvvmFenceMbarInit ])%list)
          None;
        AsyncBarrier 0%N ].

  (** Producer chunk body (inside Producer's own [AsyncFor], NO [%has_prev] branch!):
      uses [try_wait.parity 1] on fresh phase [0] directly, then [expect_tx] +
      3 TMA loads ([raw_A0], [raw_A1], [raw_B]). *)
  Definition wgmma_prod_chunk_stmt (R tma_a0 tma_a1 tma_b : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) "%empty_par" "%ticks");
        AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx_bytes" (tma_a0 + tma_a1 + tma_b));
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%tmap_a"
                     (mk_mbar_ref 0) ["%k"; "%m0"] None tma_a0);
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) "%tmap_a"
                     (mk_mbar_ref 0) ["%k"; "%m1"] None tma_a1);
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 2 0) "%tmap_b"
                     (mk_mbar_ref 0) ["%k"; "%n"] None tma_b) ].

  (** Consumer chunk body (inside Consumers' own [AsyncFor]):
      [try_wait full_mbar] -> each consumer reads its A half + all of B and writes
      its operand slots -> [fence.proxy.async] (orders the generic raw-slot reads before
      the TMA refill, #1702 Part 2) -> [mbarrier.arrive empty_mbar] ([128 + 128 = 256]) ->
      named [bar.sync 1, 256] ->
      [wgmma.fence] -> [wgmma.mma_async] -> [commit] -> [wait_group 1] ->
      named [bar.sync 1, 256]. *)
  Definition wgmma_cons_chunk_stmt (R : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) "%full_par" "%ticks");
        AsyncRoleIf "%is_c0" [RoleCons0] false
          (async_seq
             [ AsyncSmemLoad "%raw_a0" "%ptr_ra0" (mk_smem_slot_ref 0 0) 16;
               AsyncSmemLoad "%raw_b0" "%ptr_rb0" (mk_smem_slot_ref 2 0) 16;
               AsyncSmemStore "%op_a0" "%ptr_oa0" (mk_smem_slot_ref 3 0) 16;
               AsyncSmemStore "%op_b"  "%ptr_ob"  (mk_smem_slot_ref 5 0) 16 ])
          (Some (async_seq
                   [ AsyncSmemLoad "%raw_a1" "%ptr_ra1" (mk_smem_slot_ref 1 0) 16;
                     AsyncSmemLoad "%raw_b1" "%ptr_rb1" (mk_smem_slot_ref 2 0) 16;
                     AsyncSmemStore "%op_a1" "%ptr_oa1" (mk_smem_slot_ref 4 0) 16 ]));
        AsyncNvvm (NvvmFenceProxyAsync "cta");
        AsyncNvvm (NvvmMbarArrive "%tok" (mk_mbar_ref R) None);
        AsyncNvvm (NvvmNamedBarrier "%bar1" "%c256" 1 256);
        AsyncNvvm NvvmWgmmaFenceAligned;
        AsyncRoleIf "%is_c0" [RoleCons0] false
          (AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref 0 1 0)
                        (mk_wgmma_desc_ref 3 0) (mk_wgmma_desc_ref 5 0)
                        64 128 8 1%Z 1%Z 1%Z))
          (Some (AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref 1 1 0)
                              (mk_wgmma_desc_ref 4 0) (mk_wgmma_desc_ref 5 0)
                              64 128 8 1%Z 1%Z 1%Z)));
        AsyncNvvm NvvmWgmmaCommitGroup;
        AsyncNvvm (NvvmWgmmaWaitGroup 1);
        AsyncNvvm (NvvmNamedBarrier "%bar1" "%c256" 1 256) ].

  Definition wgmma_cons_drain_stmt : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmWgmmaWaitGroup 0);
        AsyncNvvm (NvvmNamedBarrier "%bar1" "%c256" 1 256) ].

  (** Complete structured [WgmmaTwoRing] program with role split OUTSIDE the loop
      (matching [WgmmaWideGemmPrinter.v]).  The warpgroup split
      [%is_prod_wg] (not elected) carries the [else] branch; the producer
      loop runs under the elected [%is_prod] inside it, so the non-elected
      producer threads skip both arms. *)
  Definition wgmma_two_ring_program (R tma_a0 tma_a1 tma_b : nat) : async_mlir_stmt :=
    async_seq
      [ wgmma_init_stmt R;
        AsyncRoleIf "%is_prod_wg" [RoleProd] false
          (AsyncRoleIf "%is_prod" [RoleProd] true
             (AsyncFor "%pg" "%c0" "%total" "%c1" [] (wgmma_prod_chunk_stmt R tma_a0 tma_a1 tma_b))
             None)
          (Some (AsyncSeq
                   (AsyncFor "%g" "%c0" "%total" "%c1" [] (wgmma_cons_chunk_stmt R))
                   wgmma_cons_drain_stmt)) ].

  (** Printer-level TX-byte sum matches [expect_tx] bytes. *)
  Theorem wgmma_two_ring_tx_bytes_match : forall R tma_a0 tma_a1 tma_b,
    sum_tma_box_bytes (async_mlir_nvvm_ops (wgmma_prod_chunk_stmt R tma_a0 tma_a1 tma_b)) =
    (tma_a0 + tma_a1 + tma_b)%nat.
  Proof.
    intros R a0 a1 b. unfold wgmma_prod_chunk_stmt. simpl. lia.
  Qed.

End WgmmaTwoRing.

(** Unfolds [epoch_step_outcome] / [epoch_step] / [epoch_step_core] on a
    concrete action and discharges the [act_wf] guard using [Hwf : act_wf st a
    = true] (obtained, e.g., from [wgmma_act_wf_conc_inv]). *)
Ltac wgmma_wf_cbn Hwf :=
  unfold epoch_step_outcome; try unfold epoch_step; rewrite ?Hwf;
  cbn [negb epoch_step_core].

(** ** Concurrent Action Traces & Universal Interleaving Soundness for [WgmmaTwoRing] *)

Section WgmmaTwoRingConcurrentProof.

  Definition prod_chunk_acts (R pg : nat) : list epoch_action :=
    let s := pg mod R in
    [ ActMbarTryWait RoleProd (R + s) (negb (Nat.odd (pg / R))) true;
      ActMbarExpectTx RoleProd s 3 true;
      ActMbarTmaIssue RoleProd s [s];
      ActMbarTmaIssue RoleProd s [R + s];
      ActMbarTmaIssue RoleProd s [2 * R + s] ].

  Definition cons0_chunk_acts (R g : nat) : list epoch_action :=
    let s := g mod R in
    let p := g mod 2 in
    [ ActMbarTryWait RoleCons0 s (Nat.odd (g / R)) false;
      ActGenericRead RoleCons0 s;
      ActGenericRead RoleCons0 (2 * R + s);
      ActGenericWrite RoleCons0 (3 * R + p);
      ActGenericWrite RoleCons0 (3 * R + 4 + p);
      ActFenceProxyAsync RoleCons0 false;
      ActMbarArrive RoleCons0 (R + s) 1 false;
      ActBarSync 1 [RoleCons0; RoleCons1] 256;
      ActWgmmaFence RoleCons0;
      ActWgmmaIssue RoleCons0 [3 * R + p; 3 * R + 4 + p] [0];
      ActWgmmaCommit RoleCons0;
      ActWgmmaWait RoleCons0 1;
      ActBarSync 1 [RoleCons0; RoleCons1] 256 ].

  Definition cons1_chunk_acts (R g : nat) : list epoch_action :=
    let s := g mod R in
    let p := g mod 2 in
    [ ActMbarTryWait RoleCons1 s (Nat.odd (g / R)) false;
      ActGenericRead RoleCons1 (R + s);
      ActGenericRead RoleCons1 (2 * R + s);
      ActGenericWrite RoleCons1 (3 * R + 2 + p);
      ActFenceProxyAsync RoleCons1 false;
      ActMbarArrive RoleCons1 (R + s) 1 false;
      ActBarSync 1 [RoleCons0; RoleCons1] 256;
      ActWgmmaFence RoleCons1;
      ActWgmmaIssue RoleCons1 [3 * R + 2 + p; 3 * R + 4 + p] [1];
      ActWgmmaCommit RoleCons1;
      ActWgmmaWait RoleCons1 1;
      ActBarSync 1 [RoleCons0; RoleCons1] 256 ].

  Definition cons0_drain_acts : list epoch_action :=
    [ ActWgmmaWait RoleCons0 0; ActBarSync 1 [RoleCons0; RoleCons1] 256 ].

  Definition cons1_drain_acts : list epoch_action :=
    [ ActWgmmaWait RoleCons1 0; ActBarSync 1 [RoleCons0; RoleCons1] 256 ].

  Definition wgmma_conc_pcs (R total : nat) : role_pcs :=
    [ (RoleProd,  flat_map (prod_chunk_acts R) (seq 0 total));
      (RoleCons0, flat_map (cons0_chunk_acts R) (seq 0 total) ++ cons0_drain_acts);
      (RoleCons1, flat_map (cons1_chunk_acts R) (seq 0 total) ++ cons1_drain_acts) ].

  Definition prod_tail (R total pg p_pc : nat) : list epoch_action :=
    if pg <? total then
      skipn p_pc (prod_chunk_acts R pg) ++
      flat_map (prod_chunk_acts R) (seq (S pg) (total - S pg))
    else [].

  Definition cons0_tail (R total g c0_pc : nat) : list epoch_action :=
    if g <? total then
      skipn c0_pc (cons0_chunk_acts R g) ++
      flat_map (cons0_chunk_acts R) (seq (S g) (total - S g)) ++
      cons0_drain_acts
    else skipn c0_pc cons0_drain_acts.

  Definition cons1_tail (R total g c1_pc : nat) : list epoch_action :=
    if g <? total then
      skipn c1_pc (cons1_chunk_acts R g) ++
      flat_map (cons1_chunk_acts R) (seq (S g) (total - S g)) ++
      cons1_drain_acts
    else skipn c1_pc cons1_drain_acts.

  (** ** Action well-formedness ([act_wf]) for every trace action *)

  Ltac wgmma_wf_solve Hnr Hns Hth :=
    apply (act_wf_of_layout _ _ 3 wgmma_threads Hnr Hth eq_refl);
    cbn [act_shape_ok];
    unfold role_ok, slot_ok, role_wg_okb, role_start, role_threads_sum,
      RoleProd, RoleCons0, RoleCons1;
    rewrite ?Hnr, ?Hns, ?Hth;
    cbn [forallb nodupb nat_in_list existsb fold_right negb andb seq wgmma_threads];
    repeat (apply andb_true_intro; split);
    try reflexivity; try (apply Nat.ltb_lt; lia).

  Lemma wgmma_act_wf_prod_chunk : forall R pg st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (prod_chunk_acts R pg) ->
    act_wf st a = true.
  Proof.
    intros R pg st a HR Hnr Hns Hth Hin.
    pose proof (Nat.mod_upper_bound pg R ltac:(lia)) as Hm.
    unfold prod_chunk_acts in Hin. cbn [In] in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction; wgmma_wf_solve Hnr Hns Hth.
  Qed.

  Lemma wgmma_act_wf_cons0_chunk : forall R g st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (cons0_chunk_acts R g) ->
    act_wf st a = true.
  Proof.
    intros R g st a HR Hnr Hns Hth Hin.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hm.
    pose proof (Nat.mod_upper_bound g 2 ltac:(lia)) as Hp.
    unfold cons0_chunk_acts in Hin. cbn [In] in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction; wgmma_wf_solve Hnr Hns Hth.
  Qed.

  Lemma wgmma_act_wf_cons1_chunk : forall R g st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (cons1_chunk_acts R g) ->
    act_wf st a = true.
  Proof.
    intros R g st a HR Hnr Hns Hth Hin.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hm.
    pose proof (Nat.mod_upper_bound g 2 ltac:(lia)) as Hp.
    unfold cons1_chunk_acts in Hin. cbn [In] in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction; wgmma_wf_solve Hnr Hns Hth.
  Qed.

  Lemma wgmma_act_wf_cons0_drain : forall st a,
    es_n_roles st = 3 ->
    es_role_threads st = wgmma_threads ->
    In a cons0_drain_acts ->
    act_wf st a = true.
  Proof.
    intros st a Hnr Hth Hin. unfold cons0_drain_acts in Hin. cbn [In] in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction; wgmma_wf_solve Hnr Hnr Hth.
  Qed.

  Lemma wgmma_act_wf_cons1_drain : forall st a,
    es_n_roles st = 3 ->
    es_role_threads st = wgmma_threads ->
    In a cons1_drain_acts ->
    act_wf st a = true.
  Proof.
    intros st a Hnr Hth Hin. unfold cons1_drain_acts in Hin. cbn [In] in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction; wgmma_wf_solve Hnr Hnr Hth.
  Qed.

  Lemma wgmma_in_skipn : forall A n (l : list A) x, In x (skipn n l) -> In x l.
  Proof.
    intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H.
  Qed.

  Lemma wgmma_act_wf_prod_tail : forall R total pg p_pc st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (prod_tail R total pg p_pc) ->
    act_wf st a = true.
  Proof.
    intros R total pg p_pc st a HR Hnr Hns Hth Hin. unfold prod_tail in Hin.
    destruct (pg <? total); [|contradiction].
    apply in_app_or in Hin as [Hin | Hin].
    - eapply wgmma_act_wf_prod_chunk; eauto using wgmma_in_skipn.
    - apply in_flat_map in Hin as [x [_ Hin]].
      eapply wgmma_act_wf_prod_chunk; eauto.
  Qed.

  Lemma wgmma_act_wf_cons0_tail : forall R total g c0_pc st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (cons0_tail R total g c0_pc) ->
    act_wf st a = true.
  Proof.
    intros R total g c0_pc st a HR Hnr Hns Hth Hin. unfold cons0_tail in Hin.
    destruct (g <? total).
    - apply in_app_or in Hin as [Hin | Hin];
        [| apply in_app_or in Hin as [Hin | Hin]].
      + eapply wgmma_act_wf_cons0_chunk; eauto using wgmma_in_skipn.
      + apply in_flat_map in Hin as [x [_ Hin]].
        eapply wgmma_act_wf_cons0_chunk; eauto.
      + eapply wgmma_act_wf_cons0_drain; eauto.
    - eapply wgmma_act_wf_cons0_drain; eauto using wgmma_in_skipn.
  Qed.

  Lemma wgmma_act_wf_cons1_tail : forall R total g c1_pc st a,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    In a (cons1_tail R total g c1_pc) ->
    act_wf st a = true.
  Proof.
    intros R total g c1_pc st a HR Hnr Hns Hth Hin. unfold cons1_tail in Hin.
    destruct (g <? total).
    - apply in_app_or in Hin as [Hin | Hin];
        [| apply in_app_or in Hin as [Hin | Hin]].
      + eapply wgmma_act_wf_cons1_chunk; eauto using wgmma_in_skipn.
      + apply in_flat_map in Hin as [x [_ Hin]].
        eapply wgmma_act_wf_cons1_chunk; eauto.
      + eapply wgmma_act_wf_cons1_drain; eauto.
    - eapply wgmma_act_wf_cons1_drain; eauto using wgmma_in_skipn.
  Qed.

  (** Head-of-tail forms, convenient in step lemmas ([tail = act :: rest]). *)
  Lemma wgmma_act_wf_prod_head : forall R total pg p_pc st act rest,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    prod_tail R total pg p_pc = act :: rest ->
    act_wf st act = true.
  Proof.
    intros R total pg p_pc st act rest HR Hnr Hns Hth Ht.
    eapply wgmma_act_wf_prod_tail; eauto. rewrite Ht. left. reflexivity.
  Qed.

  Lemma wgmma_act_wf_cons0_head : forall R total g c0_pc st act rest,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    cons0_tail R total g c0_pc = act :: rest ->
    act_wf st act = true.
  Proof.
    intros R total g c0_pc st act rest HR Hnr Hns Hth Ht.
    eapply wgmma_act_wf_cons0_tail; eauto. rewrite Ht. left. reflexivity.
  Qed.

  Lemma wgmma_act_wf_cons1_head : forall R total g c1_pc st act rest,
    R >= 1 ->
    es_n_roles st = 3 ->
    es_n_slots st = 3 * R + 6 ->
    es_role_threads st = wgmma_threads ->
    cons1_tail R total g c1_pc = act :: rest ->
    act_wf st act = true.
  Proof.
    intros R total g c1_pc st act rest HR Hnr Hns Hth Ht.
    eapply wgmma_act_wf_cons1_tail; eauto. rewrite Ht. left. reflexivity.
  Qed.

  (** The consumer barrier [ActBarSync 1 [RoleCons0; RoleCons1] 256] is
      well-formed in any state with the [WgmmaTwoRing] shape. *)
  Lemma wgmma_act_wf_bar1 : forall st,
    es_n_roles st = 3 ->
    es_role_threads st = wgmma_threads ->
    act_wf st (ActBarSync 1 [RoleCons0; RoleCons1] 256) = true.
  Proof.
    intros st Hnr Hth. wgmma_wf_solve Hnr Hnr Hth.
  Qed.

  Lemma flat_map_seq_split : forall A (f : nat -> list A) start n,
    n > 0 ->
    flat_map f (seq start n) = f start ++ flat_map f (seq (S start) (n - 1)).
  Proof.
    intros A f start [|n'] H; [lia|].
    simpl. rewrite Nat.sub_0_r. reflexivity.
  Qed.

  Lemma wgmma_conc_pcs_init : forall R total,
    wgmma_conc_pcs R total =
      [ (RoleProd,  prod_tail R total 0 0);
        (RoleCons0, cons0_tail R total 0 0);
        (RoleCons1, cons1_tail R total 0 0) ].
  Proof.
    intros R [|t].
    - reflexivity.
    - unfold wgmma_conc_pcs, prod_tail, cons0_tail, cons1_tail. simpl.
      rewrite Nat.sub_0_r. reflexivity.
  Qed.

  (** Helper: [ActFenceProxyAsync r false] preserves all metadata, roles, mbarriers,
      slots not written by [r], and promotes [VisGeneric] writes by [r]. *)
  Lemma fence_proxy_async_fold_spec : forall r vc slots st,
    let f := fun acc s =>
      let sl := es_slots acc s in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr r && vc_happens_after vc wr we then
            upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end in
    es_n_roles (fold_left f slots st) = es_n_roles st /\
    es_n_slots (fold_left f slots st) = es_n_slots st /\
    es_role_threads (fold_left f slots st) = es_role_threads st /\
    (forall r', es_roles (fold_left f slots st) r' = es_roles st r') /\
    (forall m, es_mbars (fold_left f slots st) m = es_mbars st m) /\
    (forall s,
       sl_writer (es_slots (fold_left f slots st) s) = sl_writer (es_slots st s) /\
       sl_readers (es_slots (fold_left f slots st) s) = sl_readers (es_slots st s) /\
       sl_owner (es_slots (fold_left f slots st) s) = sl_owner (es_slots st s) /\
       (In s slots ->
        sl_proxy (es_slots st s) = VisGeneric ->
        (exists we, sl_writer (es_slots st s) = Some (r, we) /\ vc_happens_after vc r we = true) ->
        sl_proxy (es_slots (fold_left f slots st) s) = VisBoth) /\
       (sl_proxy (es_slots st s) <> VisGeneric ->
        es_slots (fold_left f slots st) s = es_slots st s) /\
       ((forall we, sl_writer (es_slots st s) <> Some (r, we)) ->
        es_slots (fold_left f slots st) s = es_slots st s)).
  Proof.
    intros r vc slots. induction slots as [|x rest IH]; intros st; simpl.
    - repeat split; try reflexivity; intros; try contradiction; reflexivity.
    - set (st1 :=
        match sl_proxy (es_slots st x), sl_writer (es_slots st x) with
        | VisGeneric, Some (wr, we) =>
            if (wr =? r) && vc_happens_after vc wr we
            then upd_slot st x
                   (mk_slot_record (sl_writer (es_slots st x))
                      (sl_readers (es_slots st x)) VisBoth (sl_owner (es_slots st x)))
            else st
        | _, _ => st
        end).
      assert (Hst1 :
        es_n_roles st1 = es_n_roles st /\
        es_n_slots st1 = es_n_slots st /\
        es_role_threads st1 = es_role_threads st /\
        (forall r', es_roles st1 r' = es_roles st r') /\
        (forall m, es_mbars st1 m = es_mbars st m) /\
        (forall s,
           sl_writer (es_slots st1 s) = sl_writer (es_slots st s) /\
           sl_readers (es_slots st1 s) = sl_readers (es_slots st s) /\
           sl_owner (es_slots st1 s) = sl_owner (es_slots st s) /\
           (s = x ->
            sl_proxy (es_slots st s) = VisGeneric ->
            (exists we, sl_writer (es_slots st s) = Some (r, we) /\ vc_happens_after vc r we = true) ->
            sl_proxy (es_slots st1 s) = VisBoth) /\
           (sl_proxy (es_slots st s) <> VisGeneric -> es_slots st1 s = es_slots st s) /\
           ((forall we, sl_writer (es_slots st s) <> Some (r, we)) -> es_slots st1 s = es_slots st s))).
      { unfold st1.
        destruct (sl_proxy (es_slots st x)) eqn:Epx;
          try (split_and; try (intros; reflexivity); intros s0; split_and; intros;
               try (subst; congruence); reflexivity).
        destruct (sl_writer (es_slots st x)) as [[wr we]|] eqn:Ewr;
          [| split_and; try (intros; reflexivity); intros s0; split_and; intros;
             try (match goal with H : exists _, _ |- _ => destruct H as [? [? ?]]; subst; congruence end);
             reflexivity].
        destruct ((wr =? r) && vc_happens_after vc wr we) eqn:Ec.
        - apply andb_prop in Ec as [Hwr Hha]. apply Nat.eqb_eq in Hwr. subst wr.
          split_and; try (intros; reflexivity); intros s0; split_and.
          + destruct (Nat.eq_dec s0 x) as [->|Hne]; [rewrite upd_slot_same; simpl; congruence | rewrite upd_slot_other by exact Hne; reflexivity].
          + destruct (Nat.eq_dec s0 x) as [->|Hne]; [rewrite upd_slot_same; simpl; congruence | rewrite upd_slot_other by exact Hne; reflexivity].
          + destruct (Nat.eq_dec s0 x) as [->|Hne]; [rewrite upd_slot_same; simpl; congruence | rewrite upd_slot_other by exact Hne; reflexivity].
          + intros -> _ _. rewrite upd_slot_same. reflexivity.
          + intros Hne. destruct (Nat.eq_dec s0 x) as [->|Hnx]; [contradiction | rewrite upd_slot_other by exact Hnx; reflexivity].
          + intros Hnw. destruct (Nat.eq_dec s0 x) as [->|Hnx]; [exfalso; exact (Hnw we Ewr) | rewrite upd_slot_other by exact Hnx; reflexivity].
        - split_and; try (intros; reflexivity); intros s0; split_and; try (intros; reflexivity).
          intros -> _ [we0 [Hw0 Hha0]]. rewrite Ewr in Hw0. inversion Hw0; subst.
          rewrite Nat.eqb_refl, Hha0 in Ec. discriminate. }
      destruct Hst1 as [A1 [A2 [A3 [A4 [A5 Asl]]]]].
      destruct (IH st1) as [B1 [B2 [B3 [B4 [B5 Bsl]]]]].
      split_and;
        [ exact (eq_trans B1 A1)
        | exact (eq_trans B2 A2)
        | exact (eq_trans B3 A3)
        | intros r'; exact (eq_trans (B4 r') (A4 r'))
        | intros m; exact (eq_trans (B5 m) (A5 m))
        | ].
      intros s0. destruct (Asl s0) as [W1 [R1 [O1 [P1 [N1 U1]]]]].
      destruct (Bsl s0) as [W2 [R2 [O2 [P2 [N2 U2]]]]].
      split_and;
        [ exact (eq_trans W2 W1)
        | exact (eq_trans R2 R1)
        | exact (eq_trans O2 O1)
        | | | ].
      + intros [-> | Hin] Hpx Hw.
        * pose proof (P1 eq_refl Hpx Hw) as Hpx1.
          exact (eq_trans (f_equal sl_proxy (N2 ltac:(rewrite Hpx1; discriminate))) Hpx1).
        * destruct (Nat.eq_dec s0 x) as [-> | Hne].
          -- pose proof (P1 eq_refl Hpx Hw) as Hpx1.
             exact (eq_trans (f_equal sl_proxy (N2 ltac:(rewrite Hpx1; discriminate))) Hpx1).
          -- assert (Hpx1 : sl_proxy (es_slots st1 s0) = VisGeneric).
             { unfold st1. destruct (sl_proxy (es_slots st x)); try exact Hpx.
               destruct (sl_writer (es_slots st x)) as [[wr we]|]; try exact Hpx.
               destruct ((wr =? r) && vc_happens_after vc wr we); [rewrite upd_slot_other by exact Hne |]; exact Hpx. }
             apply P2; [exact Hin | exact Hpx1 | rewrite W1; exact Hw].
      + intros Hnp. exact (eq_trans (N2 ltac:(rewrite (N1 Hnp); exact Hnp)) (N1 Hnp)).
      + intros Hnw. exact (eq_trans (U2 ltac:(rewrite W1; exact Hnw)) (U1 Hnw)).
  Qed.

  (** Per-slot raw TMA ring state counts for slot [s < R]:
      - [p_started]: cycles where Producer passed [TryWaitEmpty]
      - [c0_arr], [c1_arr]: cycles where Consumer 0 / 1 arrived on [empty_mbar s] *)
  Definition prod_started_cycles (R total pg p_pc s : nat) : nat :=
    ring_slot_phase R pg s +
    (if (pg <? total) && (s =? pg mod R) && (1 <=? p_pc) then 1 else 0).

  Definition cons0_arrived_cycles (R total g c0_pc s : nat) : nat :=
    ring_slot_phase R g s +
    (if (g <? total) && (s =? g mod R) && (7 <=? c0_pc) then 1 else 0).

  Definition cons1_arrived_cycles (R total g c1_pc s : nat) : nat :=
    ring_slot_phase R g s +
    (if (g <? total) && (s =? g mod R) && (6 <=? c1_pc) then 1 else 0).

  Definition slot_tma_issued_count (R total pg p_pc s : nat) : nat :=
    if (pg <? total) && (s =? pg mod R) then
      match p_pc with
      | 1 | 2 => 0
      | 3 => 1
      | 4 => 2
      | _ => 3
      end
    else 3.

  Definition slot_is_raw_tma_active (R total pg p_pc s : nat) (k_slot : nat) : bool :=
    if (pg <? total) && (s =? pg mod R) then
      match p_pc with
      | 1 | 2 => false
      | 3 => k_slot =? 0
      | 4 => (k_slot =? 0) || (k_slot =? 1)
      | _ => true
      end
    else true.

  (** Per-slot raw ring invariant for [s < R]. *)
  Definition wgmma_raw_slot_inv (R total pg p_pc g c0_pc c1_pc : nat)
      (st : epoch_state) (s : nat) : Prop :=
    let ps := prod_started_cycles R total pg p_pc s in
    let c0 := cons0_arrived_cycles R total g c0_pc s in
    let c1 := cons1_arrived_cycles R total g c1_pc s in
    exists full_mb empty_mb,
      es_mbars st s = Some full_mb /\
      es_mbars st (R + s) = Some empty_mb /\
      (* Mbarrier init metadata & visibility *)
      mb_init_arrivals full_mb = 1 /\
      mb_init_role full_mb = RoleProd /\
      mb_fenced_init full_mb = true /\
      mbar_visible_to (rs_vc (es_roles st RoleCons0)) RoleCons0 full_mb = true /\
      mbar_visible_to (rs_vc (es_roles st RoleCons1)) RoleCons1 full_mb = true /\
      mb_init_arrivals empty_mb = 256 /\
      mb_init_role empty_mb = RoleProd /\
      mb_fenced_init empty_mb = true /\
      mbar_visible_to (rs_vc (es_roles st RoleCons0)) RoleCons0 empty_mb = true /\
      mbar_visible_to (rs_vc (es_roles st RoleCons1)) RoleCons1 empty_mb = true /\
      (* Core per-slot phase ordering: consumers never overtake full_mb,
         full_mb never overtakes producer, producer is at most 1 cycle ahead of empty_mb *)
      c0 <= mb_phase full_mb /\
      c1 <= mb_phase full_mb /\
      (g < total /\ s = g mod R /\ 1 <= c0_pc -> S (g / R) <= mb_phase full_mb) /\
      (g < total /\ s = g mod R /\ 1 <= c1_pc -> S (g / R) <= mb_phase full_mb) /\
      mb_phase full_mb <= ps /\
      ps <= Nat.min c0 c1 + 1 /\
      (* Empty mbarrier state *)
      mb_phase empty_mb = Nat.min c0 c1 /\
      mb_arrived empty_mb = (if c0 =? c1 then 0 else 128) /\
      mb_pending_tx empty_mb = 0 /\
      mb_issued_tmas empty_mb = 0 /\
      mb_completed_tmas empty_mb = 0 /\
      mb_phase_slots empty_mb = [] /\
      (* If one consumer arrived on empty_mb for cycle [min c0 c1], its reads are in phase_vc *)
      (c0 > c1 ->
         slot_writer_happens_before (mb_phase_vc empty_mb) (es_slots st s) = true /\
         slot_readers_happen_before (mb_phase_vc empty_mb) (es_slots st s) = true /\
         slot_writer_happens_before (mb_phase_vc empty_mb) (es_slots st (2 * R + s)) = true /\
         (forall re, In (RoleCons0, re) (sl_readers (es_slots st (2 * R + s))) ->
                     vc_happens_after (mb_phase_vc empty_mb) RoleCons0 re = true)) /\
      (c1 > c0 ->
         slot_writer_happens_before (mb_phase_vc empty_mb) (es_slots st (R + s)) = true /\
         slot_readers_happen_before (mb_phase_vc empty_mb) (es_slots st (R + s)) = true /\
         slot_writer_happens_before (mb_phase_vc empty_mb) (es_slots st (2 * R + s)) = true /\
         (forall re, In (RoleCons1, re) (sl_readers (es_slots st (2 * R + s))) ->
                     vc_happens_after (mb_phase_vc empty_mb) RoleCons1 re = true)) /\
      (* Every raw slot has writer either None or role_env *)
      (forall k, k < 3 ->
         match sl_writer (es_slots st (k * R + s)) with
         | None => True
         | Some (wr, we) => wr = role_env st /\ we <= rs_vc (es_roles st (role_env st)) (role_env st)
         end) /\
      (* If Producer has started cycle [ps] and not yet completed full_mb for [ps - 1] *)
      ((mb_phase full_mb = ps /\
        mb_arrived full_mb = 0 /\
        mb_pending_tx full_mb = 0 /\
        mb_issued_tmas full_mb = 0 /\
        mb_completed_tmas full_mb = 0 /\
        mb_phase_slots full_mb = [] /\
        ~ (pg < total /\ s = pg mod R /\ 1 <= p_pc) /\
        (* All 3 raw slots are OwnerNone *)
        (forall k, k < 3 -> sl_owner (es_slots st (k * R + s)) = OwnerNone) /\
        (ps = 0 ->
           forall k, k < 3 ->
             sl_writer (es_slots st (k * R + s)) = None /\
             sl_readers (es_slots st (k * R + s)) = []) /\
        (forall prev, ps = S prev ->
           exists fcvc,
             mb_completed_vcs full_mb prev = Some fcvc /\
             (forall k, k < 3 ->
                sl_proxy (es_slots st (k * R + s)) = VisBoth /\
                slot_has_visible_writer fcvc (es_slots st (k * R + s)) = true) /\
             (forall r re, In (r, re) (sl_readers (es_slots st s)) ->
                           r = RoleCons0 /\ re <= rs_vc (es_roles st RoleCons0) RoleCons0) /\
             (forall r re, In (r, re) (sl_readers (es_slots st (R + s))) ->
                           r = RoleCons1 /\ re <= rs_vc (es_roles st RoleCons1) RoleCons1) /\
             (forall r re, In (r, re) (sl_readers (es_slots st (2 * R + s))) ->
                           (r = RoleCons0 /\ re <= rs_vc (es_roles st RoleCons0) RoleCons0) \/
                           (r = RoleCons1 /\ re <= rs_vc (es_roles st RoleCons1) RoleCons1)) /\
             (Nat.min c0 c1 = ps ->
                exists ecvc,
                  mb_completed_vcs empty_mb prev = Some ecvc /\
                  forall k, k < 3 ->
                    slot_writer_happens_before ecvc (es_slots st (k * R + s)) = true /\
                    slot_readers_happen_before ecvc (es_slots st (k * R + s)) = true) /\
             (g < total /\ s = g mod R /\ 1 <= c0_pc /\ c0_pc <= 6 ->
                slot_has_visible_writer (rs_vc (es_roles st RoleCons0)) (es_slots st s) = true /\
                slot_has_visible_writer (rs_vc (es_roles st RoleCons0)) (es_slots st (2 * R + s)) = true /\
                (c0_pc >= 2 ->
                   slot_readers_happen_before (rs_vc (es_roles st RoleCons0)) (es_slots st s) = true) /\
                (c0_pc >= 3 ->
                   forall re, In (RoleCons0, re) (sl_readers (es_slots st (2 * R + s))) ->
                              vc_happens_after (rs_vc (es_roles st RoleCons0)) RoleCons0 re = true)) /\
             (g < total /\ s = g mod R /\ 1 <= c1_pc /\ c1_pc <= 5 ->
                slot_has_visible_writer (rs_vc (es_roles st RoleCons1)) (es_slots st (R + s)) = true /\
                slot_has_visible_writer (rs_vc (es_roles st RoleCons1)) (es_slots st (2 * R + s)) = true /\
                (c1_pc >= 2 ->
                   slot_readers_happen_before (rs_vc (es_roles st RoleCons1)) (es_slots st (R + s)) = true) /\
                (c1_pc >= 3 ->
                   forall re, In (RoleCons1, re) (sl_readers (es_slots st (2 * R + s))) ->
                              vc_happens_after (rs_vc (es_roles st RoleCons1)) RoleCons1 re = true))))
       \/
       (exists ph,
          ps = S ph /\
          mb_phase full_mb = ph /\
          (if (pg <? total) && (s =? pg mod R) && (p_pc =? 1) then
             mb_arrived full_mb = 0 /\ mb_pending_tx full_mb = 0 /\
             mb_issued_tmas full_mb = 0 /\ mb_completed_tmas full_mb = 0 /\
             mb_phase_slots full_mb = []
           else
             mb_arrived full_mb = 1 /\
             mb_issued_tmas full_mb = slot_tma_issued_count R total pg p_pc s /\
             mb_completed_tmas full_mb < 3 /\
             mb_completed_tmas full_mb <= mb_issued_tmas full_mb /\
             mb_pending_tx full_mb = 3 - mb_completed_tmas full_mb /\
             (forall k, k < 3 ->
                slot_is_raw_tma_active R total pg p_pc s k = true ->
                In (k * R + s) (mb_phase_slots full_mb)) /\
             (forall x, In x (mb_phase_slots full_mb) -> x < 3 * R)) /\
          (forall k, k < 3 ->
             if slot_is_raw_tma_active R total pg p_pc s k then
               sl_owner (es_slots st (k * R + s)) = OwnerTma s ph
             else
               slot_writable_by (rs_vc (es_roles st RoleProd)) (es_slots st (k * R + s)) = true))).

  (** Operand ping-pong ring & [wgmma] invariant for [RoleCons0] and [RoleCons1]. *)
  Definition wgmma_op_ring_inv (R total g c0_pc c1_pc : nat) (st : epoch_state) : Prop :=
    let p_cur := g mod 2 in
    let p_oth := (1 - g mod 2) in
    rs_wgmma_pending_smem (es_roles st RoleCons0) =
      (if (g <? total) && (c0_pc =? 10) then [3 * R + p_cur; 3 * R + 4 + p_cur] else []) /\
    rs_wgmma_pending_smem (es_roles st RoleCons1) =
      (if (g <? total) && (c1_pc =? 9) then [3 * R + 2 + p_cur; 3 * R + 4 + p_cur] else []) /\
    rs_wgmma_pending_regs (es_roles st RoleCons0) =
      (if (g <? total) && (c0_pc =? 10) then [0] else []) /\
    rs_wgmma_pending_regs (es_roles st RoleCons1) =
      (if (g <? total) && (c1_pc =? 9) then [1] else []) /\
    rs_wgmma_touched_regs (es_roles st RoleCons0) = [] /\
    rs_wgmma_touched_regs (es_roles st RoleCons1) = [] /\
    (* WGMMA queues *)
    rs_wgmma_queue (es_roles st RoleCons0) =
      (if g <? total then
         if c0_pc <=? 10 then
           if g =? 0 then [] else [mk_wgmma_group [3 * R + p_oth; 3 * R + 4 + p_oth] [0]]
         else if c0_pc =? 11 then
           (if g =? 0 then [] else [mk_wgmma_group [3 * R + p_oth; 3 * R + 4 + p_oth] [0]]) ++
           [mk_wgmma_group [3 * R + p_cur; 3 * R + 4 + p_cur] [0]]
         else [mk_wgmma_group [3 * R + p_cur; 3 * R + 4 + p_cur] [0]]
       else
         if c0_pc =? 0 then
           if g =? 0 then [] else [mk_wgmma_group [3 * R + p_oth; 3 * R + 4 + p_oth] [0]]
         else []) /\
    rs_wgmma_queue (es_roles st RoleCons1) =
      (if g <? total then
         if c1_pc <=? 9 then
           if g =? 0 then [] else [mk_wgmma_group [3 * R + 2 + p_oth; 3 * R + 4 + p_oth] [1]]
         else if c1_pc =? 10 then
           (if g =? 0 then [] else [mk_wgmma_group [3 * R + 2 + p_oth; 3 * R + 4 + p_oth] [1]]) ++
           [mk_wgmma_group [3 * R + 2 + p_cur; 3 * R + 4 + p_cur] [1]]
         else [mk_wgmma_group [3 * R + 2 + p_cur; 3 * R + 4 + p_cur] [1]]
       else
         if c1_pc =? 0 then
           if g =? 0 then [] else [mk_wgmma_group [3 * R + 2 + p_oth; 3 * R + 4 + p_oth] [1]]
         else []) /\
    (* Current operand slots [p_cur] (when g < total) *)
    (g < total ->
       (* Before 1st BarSync (Phase A: c0_pc <= 7, c1_pc <= 6) *)
       (c0_pc <= 7 ->
          (c0_pc <= 3 -> slot_writable_by (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + p_cur)) = true) /\
          (c0_pc <= 4 -> slot_writable_by (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + 4 + p_cur)) = true) /\
          (4 <= c0_pc ->
             sl_owner (es_slots st (3 * R + p_cur)) = OwnerNone /\
             sl_readers (es_slots st (3 * R + p_cur)) = [] /\
             (exists we, sl_writer (es_slots st (3 * R + p_cur)) = Some (RoleCons0, we) /\
                         vc_happens_after (rs_vc (es_roles st RoleCons0)) RoleCons0 we = true) /\
             sl_proxy (es_slots st (3 * R + p_cur)) = (if 6 <=? c0_pc then VisBoth else VisGeneric)) /\
          (5 <= c0_pc ->
             sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerNone /\
             sl_readers (es_slots st (3 * R + 4 + p_cur)) = [] /\
             (exists we, sl_writer (es_slots st (3 * R + 4 + p_cur)) = Some (RoleCons0, we) /\
                         vc_happens_after (rs_vc (es_roles st RoleCons0)) RoleCons0 we = true) /\
             sl_proxy (es_slots st (3 * R + 4 + p_cur)) = (if 6 <=? c0_pc then VisBoth else VisGeneric))) /\
       (c1_pc <= 6 ->
          (c1_pc <= 3 -> slot_writable_by (rs_vc (es_roles st RoleCons1)) (es_slots st (3 * R + 2 + p_cur)) = true) /\
          (4 <= c1_pc ->
             sl_owner (es_slots st (3 * R + 2 + p_cur)) = OwnerNone /\
             sl_readers (es_slots st (3 * R + 2 + p_cur)) = [] /\
             (exists we, sl_writer (es_slots st (3 * R + 2 + p_cur)) = Some (RoleCons1, we) /\
                         vc_happens_after (rs_vc (es_roles st RoleCons1)) RoleCons1 we = true) /\
             sl_proxy (es_slots st (3 * R + 2 + p_cur)) = (if 5 <=? c1_pc then VisBoth else VisGeneric))) /\
       (* After 1st BarSync (Phase B: 8 <= c0_pc <= 12, 7 <= c1_pc <= 11) *)
       (8 <= c0_pc ->
          sl_proxy (es_slots st (3 * R + p_cur)) = VisBoth /\
          sl_proxy (es_slots st (3 * R + 2 + p_cur)) = VisBoth /\
          sl_proxy (es_slots st (3 * R + 4 + p_cur)) = VisBoth /\
          sl_readers (es_slots st (3 * R + p_cur)) = [] /\
          sl_readers (es_slots st (3 * R + 2 + p_cur)) = [] /\
          sl_readers (es_slots st (3 * R + 4 + p_cur)) = [] /\
          slot_has_visible_writer (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + p_cur)) = true /\
          slot_has_visible_writer (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + 4 + p_cur)) = true /\
          slot_has_visible_writer (rs_vc (es_roles st RoleCons1)) (es_slots st (3 * R + 2 + p_cur)) = true /\
          slot_has_visible_writer (rs_vc (es_roles st RoleCons1)) (es_slots st (3 * R + 4 + p_cur)) = true /\
          sl_owner (es_slots st (3 * R + p_cur)) = (if c0_pc <=? 9 then OwnerNone else OwnerWgmma [(RoleCons0, 1)]) /\
          sl_owner (es_slots st (3 * R + 2 + p_cur)) = (if c1_pc <=? 8 then OwnerNone else OwnerWgmma [(RoleCons1, 1)]) /\
          (match c0_pc <=? 9, c1_pc <=? 8 with
           | true, true => sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerNone
           | false, true => sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerWgmma [(RoleCons0, 1)]
           | true, false => sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerWgmma [(RoleCons1, 1)]
           | false, false =>
               sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerWgmma [(RoleCons0, 1); (RoleCons1, 1)] \/
               sl_owner (es_slots st (3 * R + 4 + p_cur)) = OwnerWgmma [(RoleCons1, 1); (RoleCons0, 1)]
           end)) /\
       (* Other operand slots [p_oth] (when g > 0): retired at c0_pc = 12 / c1_pc = 11 *)
       (g = 0 ->
          slot_writable_by (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + p_oth)) = true /\
          slot_writable_by (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + 4 + p_oth)) = true /\
          slot_writable_by (rs_vc (es_roles st RoleCons1)) (es_slots st (3 * R + 2 + p_oth)) = true) /\
       (g > 0 ->
          slot_writer_happens_before (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + p_oth)) = true /\
          slot_writer_happens_before (rs_vc (es_roles st RoleCons0)) (es_slots st (3 * R + 4 + p_oth)) = true /\
          slot_writer_happens_before (rs_vc (es_roles st RoleCons1)) (es_slots st (3 * R + 2 + p_oth)) = true /\
          (forall r re, In (r, re) (sl_readers (es_slots st (3 * R + p_oth))) ->
                        vc_happens_after (rs_vc (es_roles st RoleCons0)) r re = true) /\
          (forall r re, In (r, re) (sl_readers (es_slots st (3 * R + 2 + p_oth))) ->
                        vc_happens_after (rs_vc (es_roles st RoleCons1)) r re = true) /\
          (forall r re, In (r, re) (sl_readers (es_slots st (3 * R + 4 + p_oth))) ->
                        vc_happens_after (vc_join (rs_vc (es_roles st RoleCons0)) (rs_vc (es_roles st RoleCons1))) r re = true) /\
          sl_owner (es_slots st (3 * R + p_oth)) = (if c0_pc =? 12 then OwnerNone else OwnerWgmma [(RoleCons0, 1)]) /\
          sl_owner (es_slots st (3 * R + 2 + p_oth)) = (if c1_pc =? 11 then OwnerNone else OwnerWgmma [(RoleCons1, 1)]) /\
          (match c0_pc =? 12, c1_pc =? 11 with
           | true, true => sl_owner (es_slots st (3 * R + 4 + p_oth)) = OwnerNone
           | false, true => sl_owner (es_slots st (3 * R + 4 + p_oth)) = OwnerWgmma [(RoleCons0, 1)]
           | true, false => sl_owner (es_slots st (3 * R + 4 + p_oth)) = OwnerWgmma [(RoleCons1, 1)]
           | false, false =>
               sl_owner (es_slots st (3 * R + 4 + p_oth)) = OwnerWgmma [(RoleCons0, 1); (RoleCons1, 1)] \/
               sl_owner (es_slots st (3 * R + 4 + p_oth)) = OwnerWgmma [(RoleCons1, 1); (RoleCons0, 1)]
           end) /\
          sl_proxy (es_slots st (3 * R + p_oth)) = VisBoth /\
          sl_proxy (es_slots st (3 * R + 2 + p_oth)) = VisBoth /\
          sl_proxy (es_slots st (3 * R + 4 + p_oth)) = VisBoth)).

  (** Generic reads not yet proxy-fenced ([es_unfenced], KCert #1702 Part 2): only the consumers' raw-slot reads of
      the current chunk, between the read and the role's [fence.proxy.async] (Consumer 0 at pc 2..5, Consumer 1 at
      pc 2..4).  The producer's TMA refill of a raw slot needs the consumers' arrivals, which follow the fence. *)
  Definition wgmma_unf_ok (R total g c0_pc c1_pc : nat) (r : role_id) (x : slot_id) : Prop :=
    g < total /\
    ((r = RoleCons0 /\ 2 <= c0_pc <= 5 /\ (x = g mod R \/ x = 2 * R + g mod R)) \/
     (r = RoleCons1 /\ 2 <= c1_pc <= 4 /\ (x = R + g mod R \/ x = 2 * R + g mod R))).

  Definition wgmma_unfenced_inv (R total g c0_pc c1_pc : nat) (st : epoch_state) : Prop :=
    forall r x, In (r, x) (es_unfenced st) -> wgmma_unf_ok R total g c0_pc c1_pc r x.

  (** Ring/operand part of the concurrent interleaving invariant for
      [WgmmaTwoRing] (established by the per-step lemmas). *)
  Definition wgmma_conc_core (R total : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    exists pg p_pc g c0_pc c1_pc,
      pg <= total /\ g <= total /\
      (pg < total -> p_pc < 5) /\ (pg = total -> p_pc = 0) /\
      (g < total -> (c0_pc <= 7 /\ c1_pc <= 6) \/ (8 <= c0_pc <= 12 /\ 7 <= c1_pc <= 11)) /\
      (g = total -> c0_pc <= 2 /\ c1_pc <= 2 /\ (c0_pc = 2 <-> c1_pc = 2)) /\
      pcs = [ (RoleProd,  prod_tail R total pg p_pc);
              (RoleCons0, cons0_tail R total g c0_pc);
              (RoleCons1, cons1_tail R total g c1_pc) ] /\
      es_n_roles st = 3 /\
      es_n_slots st = 3 * R + 6 /\
      es_role_threads st = wgmma_threads /\
      (forall m, m >= 2 * R -> es_mbars st m = None) /\
      (forall s, s < R -> wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s) /\
      wgmma_op_ring_inv R total g c0_pc c1_pc st /\
      wgmma_unfenced_inv R total g c0_pc c1_pc st.

  (** The unfenced reads are unchanged, and no consumer leaves its unfenced window by the step. *)
  Lemma wgmma_unfenced_inv_same : forall R total g c0_pc c1_pc st,
    wgmma_unfenced_inv R total g c0_pc c1_pc st ->
    forall g' c0_pc' c1_pc' st',
      es_unfenced st' = es_unfenced st ->
      (g < total -> 2 <= c0_pc <= 5 -> g' = g /\ 2 <= c0_pc' <= 5) ->
      (g < total -> 2 <= c1_pc <= 4 -> g' = g /\ 2 <= c1_pc' <= 4) ->
      wgmma_unfenced_inv R total g' c0_pc' c1_pc' st'.
  Proof.
    intros R total g c0 c1 st H g' c0' c1' st' E H0 H1 r x Hin. rewrite E in Hin.
    destruct (H r x Hin) as [Hg [[-> [Hp Hx]] | [-> [Hp Hx]]]].
    - destruct (H0 Hg Hp) as [-> Hp']. split; [exact Hg|]. left. auto.
    - destruct (H1 Hg Hp) as [-> Hp']. split; [exact Hg|]. right. auto.
  Qed.

  Lemma in_unfenced_add : forall r s l r' x,
    In (r', x) (unfenced_add r s l) -> (r' = r /\ x = s) \/ In (r', x) l.
  Proof.
    intros r s l r' x Hin. unfold unfenced_add in Hin.
    match type of Hin with In _ (if ?c then _ else _) => destruct c end; [right; exact Hin|].
    destruct Hin as [E|Hin]; [left; inversion E; split; reflexivity | right; exact Hin].
  Qed.

  Lemma in_unfenced_clear : forall r l r' x,
    In (r', x) (unfenced_clear r l) -> r' <> r /\ In (r', x) l.
  Proof.
    intros r l r' x Hin. unfold unfenced_clear in Hin. apply filter_In in Hin as [Hin Hn].
    apply negb_true_iff, Nat.eqb_neq in Hn. split; assumption.
  Qed.

  (** A TMA refill of raw slot [k * R + s0] while the producer is in cycle [ph] of [s0]: every consumer still to
      arrive for that cycle has fenced its reads. *)
  Lemma wgmma_tma_reads_fenced : forall R total g c0_pc c1_pc st s0 ph k,
    R > 0 -> s0 < R -> k < 3 ->
    wgmma_unfenced_inv R total g c0_pc c1_pc st ->
    (g < total /\ s0 = g mod R /\ 1 <= c0_pc -> S (g / R) <= ph) ->
    (g < total /\ s0 = g mod R /\ 1 <= c1_pc -> S (g / R) <= ph) ->
    S ph <= Nat.min (cons0_arrived_cycles R total g c0_pc s0) (cons1_arrived_cycles R total g c1_pc s0) + 1 ->
    slot_reads_fenced st (k * R + s0) = true.
  Proof.
    intros R total g c0 c1 st s0 ph k HR Hs0 Hk Hunf Oc0 Oc1 O4.
    unfold slot_reads_fenced. apply forallb_forall. intros [r x] Hin.
    apply negb_true_iff, Nat.eqb_neq. intros Ex. subst x.
    assert (Hgm : g mod R < R) by (apply Nat.mod_upper_bound; lia).
    destruct (Hunf r _ Hin) as [Hg [[-> [Hp Hx]] | [-> [Hp Hx]]]].
    - assert (Es : s0 = g mod R) by (destruct k as [|[|[|k]]]; cbn [Nat.mul] in Hx; lia).
      specialize (Oc0 (conj Hg (conj Es (ltac:(lia) : 1 <= c0)))).
      assert (Hc : cons0_arrived_cycles R total g c0 s0 = g / R).
      { unfold cons0_arrived_cycles. replace (7 <=? c0) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite andb_false_r, Es, ring_slot_phase_current by lia. lia. }
      rewrite Hc in O4. lia.
    - assert (Es : s0 = g mod R) by (destruct k as [|[|[|k]]]; cbn [Nat.mul] in Hx; lia).
      specialize (Oc1 (conj Hg (conj Es (ltac:(lia) : 1 <= c1)))).
      assert (Hc : cons1_arrived_cycles R total g c1 s0 = g / R).
      { unfold cons1_arrived_cycles. replace (6 <=? c1) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite andb_false_r, Es, ring_slot_phase_current by lia. lia. }
      rewrite Hc in O4. lia.
  Qed.

  (** A consumer's raw-slot read: Consumer 0 reads [g mod R] at pc 1 and [2R + g mod R] at pc 2; Consumer 1 reads
      [R + g mod R] at pc 1 and [2R + g mod R] at pc 2. *)
  Lemma wgmma_unfenced_inv_read : forall R total g c0_pc c1_pc st st' r x,
    wgmma_unfenced_inv R total g c0_pc c1_pc st ->
    es_unfenced st' = unfenced_add r x (es_unfenced st) ->
    g < total ->
    (r = RoleCons0 /\ ((c0_pc = 1 /\ x = g mod R) \/ (c0_pc = 2 /\ x = 2 * R + g mod R))) \/
    (r = RoleCons1 /\ ((c1_pc = 1 /\ x = R + g mod R) \/ (c1_pc = 2 /\ x = 2 * R + g mod R))) ->
    wgmma_unfenced_inv R total g (if Nat.eqb r RoleCons0 then S c0_pc else c0_pc)
                                 (if Nat.eqb r RoleCons1 then S c1_pc else c1_pc) st'.
  Proof.
    intros R total g c0 c1 st st' r x H E Hg Hr r' y Hin. rewrite E in Hin.
    apply in_unfenced_add in Hin as [[-> ->] | Hin].
    - split; [exact Hg|]. destruct Hr as [[-> Hc] | [-> Hc]]; cbn [Nat.eqb RoleCons0 RoleCons1].
      + left. split; [reflexivity|]. destruct Hc as [[-> ->] | [-> ->]]; split; [lia | left; reflexivity | lia | right; reflexivity].
      + right. split; [reflexivity|]. destruct Hc as [[-> ->] | [-> ->]]; split; [lia | left; reflexivity | lia | right; reflexivity].
    - destruct (H r' y Hin) as [Hg' [[-> [Hp Hy]] | [-> [Hp Hy]]]]; split; [exact Hg'| |exact Hg'|].
      + left. split; [reflexivity|]. split; [|exact Hy].
        destruct Hr as [[-> [[-> _] | [-> _]]] | [-> _]]; cbn [Nat.eqb RoleCons0 RoleCons1]; lia.
      + right. split; [reflexivity|]. split; [|exact Hy].
        destruct Hr as [[-> _] | [-> [[-> _] | [-> _]]]]; cbn [Nat.eqb RoleCons0 RoleCons1]; lia.
  Qed.

  (** A consumer's full [fence.proxy.async]: its own entries go; the other consumer's stay, and its pc is unchanged. *)
  Lemma wgmma_unfenced_inv_fence : forall R total g c0_pc c1_pc c0_pc' c1_pc' st st' r,
    wgmma_unfenced_inv R total g c0_pc c1_pc st ->
    es_unfenced st' = unfenced_clear r (es_unfenced st) ->
    (r = RoleCons0 /\ c1_pc' = c1_pc) \/ (r = RoleCons1 /\ c0_pc' = c0_pc) ->
    wgmma_unfenced_inv R total g c0_pc' c1_pc' st'.
  Proof.
    intros R total g c0 c1 c0' c1' st st' r H E Hr r' y Hin. rewrite E in Hin.
    apply in_unfenced_clear in Hin as [Hne Hin].
    destruct (H r' y Hin) as [Hg [[-> Hp] | [-> Hp]]]; split; try exact Hg;
      destruct Hr as [[-> ->] | [-> ->]]; first [contradiction | left; split; [reflexivity|exact Hp] | right; split; [reflexivity|exact Hp]].
  Qed.

  (** A raw slot (written by the TMA environment or never) holds no unfenced generic store. *)
  Lemma wgmma_raw_store_fenced : forall st x,
    match sl_writer (es_slots st x) with
    | None => True
    | Some (wr, we) => wr = role_env st /\ we <= rs_vc (es_roles st (role_env st)) (role_env st)
    end ->
    slot_store_fenced st x = true.
  Proof.
    intros st x W. unfold slot_store_fenced.
    destruct (sl_writer (es_slots st x)) as [[q e]|]; [|reflexivity].
    destruct W as [-> _]. destruct (sl_proxy (es_slots st x)); try reflexivity. apply Nat.eqb_refl.
  Qed.

  (** *** Barrier records and drained queues

      [wgmma_bars_ok]: the full-CTA [gpu.barrier] (id 0) of the init is bound
      to all three warpgroups (384 threads); the consumer barrier 1 is unbound
      or bound to [([RoleCons0; RoleCons1], 256)].
      [wgmma_drain_inv]: no role ever has a [cp.async] or bulk group, and the
      producer never has a [wgmma] group (completion needs [roles_drained]). *)
  Definition wgmma_bars_ok (st : epoch_state) : Prop :=
    es_bars st 0 = Some ([RoleProd; RoleCons0; RoleCons1], 384) /\
    (es_bars st 1 = None \/ es_bars st 1 = Some ([RoleCons0; RoleCons1], 256)).

  Definition wgmma_role_drain (r : role_id) (rs : role_state) : Prop :=
    rs_cp_queue rs = [] /\ rs_cp_pending rs = [] /\
    rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [] /\
    (r = RoleProd ->
       rs_wgmma_queue rs = [] /\ rs_wgmma_pending_smem rs = [] /\
       rs_wgmma_pending_regs rs = []).

  Definition wgmma_drain_inv (st : epoch_state) : Prop :=
    forall r, wgmma_role_drain r (es_roles st r).

  (** Top-level concurrent interleaving invariant for [WgmmaTwoRing]. *)
  Definition wgmma_conc_inv (R total : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    wgmma_conc_core R total st pcs /\ wgmma_bars_ok st /\ wgmma_drain_inv st.

  (** Actions that keep [wgmma_bars_ok] and [wgmma_drain_inv]: no [cp.async]
      / bulk action, no producer [wgmma] action, and only the consumer
      barrier [bar.sync 1, 256]. *)
  Definition wgmma_act_frame_ok (a : epoch_action) : bool :=
    match a with
    | ActCpAsyncIssue _ _ | ActCpAsyncCommit _ | ActCpAsyncWait _ _
    | ActBulkStoreIssue _ _ | ActBulkCommit _ | ActBulkWait _ _ => false
    | ActWgmmaFence r | ActWgmmaIssue r _ _ | ActWgmmaCommit r | ActWgmmaWait r _ =>
        negb (r =? RoleProd)
    | ActBarSync b ps n =>
        (b =? 1) && nat_list_eqb ps [RoleCons0; RoleCons1] && (n =? 256)
    | _ => true
    end.

  Lemma wgmma_drain_upd_slot : forall st s sl,
    wgmma_drain_inv st -> wgmma_drain_inv (upd_slot st s sl).
  Proof. intros st s sl H. exact H. Qed.

  Lemma wgmma_drain_upd_mbar : forall st m mb,
    wgmma_drain_inv st -> wgmma_drain_inv (upd_mbar st m mb).
  Proof. intros st m mb H. exact H. Qed.

  Lemma wgmma_drain_upd_bar : forall st b br,
    wgmma_drain_inv st -> wgmma_drain_inv (upd_bar st b br).
  Proof. intros st b br H. exact H. Qed.

  Lemma wgmma_drain_upd_role : forall st r0 rs,
    wgmma_drain_inv st -> wgmma_role_drain r0 rs -> wgmma_drain_inv (upd_role st r0 rs).
  Proof.
    intros st r0 rs H Hr r. cbn [upd_role es_roles set_unfenced].
    destruct (Nat.eqb_spec r r0) as [->|_]; [exact Hr | apply H].
  Qed.

  Lemma wgmma_drain_fold : forall A (f : epoch_state -> A -> epoch_state) xs st,
    (forall acc x, wgmma_drain_inv acc -> wgmma_drain_inv (f acc x)) ->
    wgmma_drain_inv st -> wgmma_drain_inv (fold_left f xs st).
  Proof.
    intros A f xs. induction xs as [|x xs IH]; intros st Hf H; cbn; [exact H|].
    apply IH; [exact Hf | apply Hf; exact H].
  Qed.

  Ltac wgmma_drain_side :=
    match goal with
    | H : wgmma_drain_inv ?X |- wgmma_role_drain ?r _ =>
        let Hr := fresh "Hr" in
        pose proof (H r) as Hr; unfold wgmma_role_drain, RoleProd in *; cbn in *;
        first [ exact Hr | intuition congruence ]
    end.

  Ltac wgmma_drain_tac :=
    repeat first
      [ assumption
      | apply wgmma_drain_upd_slot
      | apply wgmma_drain_upd_mbar
      | apply wgmma_drain_upd_bar
      | apply wgmma_drain_upd_role; [| wgmma_drain_side]
      | apply wgmma_drain_fold;
          [ let acc := fresh "acc" in let x := fresh "x" in let Ha := fresh "Ha" in
            intros acc x Ha; cbv beta zeta;
            repeat match goal with
                   | |- context [if ?c then _ else _] => destruct c
                   | |- context [match ?e with _ => _ end] => destruct e
                   end;
            wgmma_drain_tac
          | ] ].

  Lemma wgmma_drain_mbar_maybe_complete : forall st m mb,
    wgmma_drain_inv st -> wgmma_drain_inv (mbar_maybe_complete st m mb).
  Proof.
    intros st m mb H. unfold mbar_maybe_complete.
    destruct (_ && _ && _); wgmma_drain_tac.
  Qed.

  Lemma wgmma_drain_bar_sync_apply : forall st ps,
    wgmma_drain_inv st -> wgmma_drain_inv (bar_sync_apply st ps).
  Proof. intros st ps H. unfold bar_sync_apply. cbv zeta. wgmma_drain_tac. Qed.

  Lemma wgmma_drain_bar_bind : forall st b ps n,
    wgmma_drain_inv st -> wgmma_drain_inv (bar_bind st b ps n).
  Proof. intros st b ps n H. unfold bar_bind. destruct (es_bars st b); wgmma_drain_tac. Qed.

  (** Every frame-respecting step keeps [wgmma_drain_inv] and
      [wgmma_bars_ok]. *)
  Lemma wgmma_drain_step : forall st a st',
    epoch_step st a = Some st' -> wgmma_act_frame_ok a = true ->
    wgmma_drain_inv st -> wgmma_drain_inv st'.
  Proof.
    intros st a st' Hs Hok H. unfold epoch_step in Hs.
    destruct (act_wf st a); [|discriminate].
    destruct a; cbn [wgmma_act_frame_ok] in Hok; try discriminate;
      try (apply negb_true_iff, Nat.eqb_neq in Hok);
      cbn [epoch_step_core] in Hs;
      repeat match type of Hs with
      | (if ?c then _ else _) = Some _ => destruct c; try discriminate
      | match ?x with Some _ => _ | None => _ end = Some _ => destruct x; try discriminate
      | match ?x with [] => _ | _ :: _ => _ end = Some _ => destruct x; try discriminate
      | match ?x with 0 => _ | S _ => _ end = Some _ => destruct x; try discriminate
      | match sl_owner ?x with _ => _ end = Some _ => destruct (sl_owner x); try discriminate
      end;
      inversion Hs; subst; clear Hs;
      repeat first [ apply wgmma_drain_mbar_maybe_complete
                   | apply wgmma_drain_bar_sync_apply
                   | apply wgmma_drain_bar_bind ];
      wgmma_drain_tac.
  Qed.

  Lemma wgmma_bars_step : forall st a st',
    epoch_step st a = Some st' -> wgmma_act_frame_ok a = true ->
    wgmma_bars_ok st -> wgmma_bars_ok st'.
  Proof.
    intros st a st' Hs Hok [H0 H1].
    pose proof (epoch_step_bars _ _ _ Hs) as Hb.
    destruct a; cbn [wgmma_act_frame_ok] in Hok; try discriminate;
      try (unfold wgmma_bars_ok; rewrite Hb; split; assumption).
    apply andb_prop in Hok as [Hok Hn]. apply andb_prop in Hok as [Hb1 Hps].
    apply Nat.eqb_eq in Hb1, Hn. apply nat_list_eqb_eq in Hps. subst.
    unfold wgmma_bars_ok. rewrite Hb, !bar_bind_bars. cbn [Nat.eqb].
    split; [exact H0|]. destruct H1 as [H1|H1]; rewrite H1; right; reflexivity.
  Qed.

  (** A frame-respecting step whose result satisfies the core invariant
      satisfies the full invariant. *)
  Lemma wgmma_conc_inv_of_core : forall R total st a st' pcs',
    wgmma_bars_ok st -> wgmma_drain_inv st ->
    wgmma_act_frame_ok a = true ->
    epoch_step_outcome st a = StepOk st' ->
    wgmma_conc_core R total st' pcs' -> wgmma_conc_inv R total st' pcs'.
  Proof.
    intros R total st a st' pcs' Hb Hd Hok Ho Hc.
    assert (Hs : epoch_step st a = Some st') by (rewrite epoch_step_outcome_compat, Ho; reflexivity).
    split; [exact Hc|]. split.
    - exact (wgmma_bars_step _ _ _ Hs Hok Hb).
    - exact (wgmma_drain_step _ _ _ Hs Hok Hd).
  Qed.

  Lemma wgmma_forallb_skipn : forall A (p : A -> bool) n l,
    forallb p l = true -> forallb p (skipn n l) = true.
  Proof.
    intros A p n. induction n as [|n IH]; intros [|x l] H; cbn in *; try exact H.
    apply andb_prop in H as [_ H]. apply IH, H.
  Qed.

  Lemma wgmma_forallb_flat_map : forall A B (p : B -> bool) (f : A -> list B) l,
    (forall x, forallb p (f x) = true) -> forallb p (flat_map f l) = true.
  Proof.
    intros A B p f l H. induction l as [|x l IH]; cbn; [reflexivity|].
    rewrite forallb_app, H, IH. reflexivity.
  Qed.

  Lemma wgmma_frame_ok_tails : forall R total pg p_pc g c0_pc c1_pc,
    forallb wgmma_act_frame_ok (prod_tail R total pg p_pc) = true /\
    forallb wgmma_act_frame_ok (cons0_tail R total g c0_pc) = true /\
    forallb wgmma_act_frame_ok (cons1_tail R total g c1_pc) = true.
  Proof.
    intros R total pg p_pc g c0_pc c1_pc.
    unfold prod_tail, cons0_tail, cons1_tail.
    split; [|split]; [destruct (pg <? total) | destruct (g <? total) | destruct (g <? total)];
      rewrite ?forallb_app; try reflexivity;
      repeat (apply andb_true_intro; split);
      try apply wgmma_forallb_skipn; try apply wgmma_forallb_flat_map; try intros; reflexivity.
  Qed.

  (** Every action of every role's remaining trace is well-formed under the
      invariant. *)
  Lemma wgmma_act_wf_conc_inv : forall R total st pcs r acts a,
    R >= 1 ->
    wgmma_conc_inv R total st pcs ->
    In (r, acts) pcs ->
    In a acts ->
    act_wf st a = true.
  Proof.
    intros R total st pcs r acts a HR Hinv Hpc Ha.
    destruct Hinv as [[pg [p_pc [g [c0_pc [c1_pc
      [_ [_ [_ [_ [_ [_ [Hpcs [Hnr [Hns [Hth _]]]]]]]]]]]]]]] _].
    subst pcs. cbn [In] in Hpc.
    destruct Hpc as [Hpc | [Hpc | [Hpc | []]]]; inversion Hpc; subst acts.
    - eapply wgmma_act_wf_prod_tail; eauto.
    - eapply wgmma_act_wf_cons0_tail; eauto.
    - eapply wgmma_act_wf_cons1_tail; eauto.
  Qed.

  Lemma slot_visible_to_hb : forall vc sl,
    slot_has_visible_writer vc sl = true ->
    slot_writer_happens_before vc sl = true.
  Proof.
    intros vc sl H. unfold slot_has_visible_writer, slot_writer_happens_before in *.
    destruct (sl_writer sl); [exact H | discriminate].
  Qed.

  Lemma slot_writable_mono : forall vc1 vc2 sl,
    (forall r', vc1 r' <= vc2 r') ->
    slot_writable_by vc1 sl = true ->
    slot_writable_by vc2 sl = true.
  Proof.
    intros vc1 vc2 sl Hle Hw. unfold slot_writable_by in *.
    apply andb_prop in Hw as [Hw Hr]. apply andb_prop in Hw as [Ho Hwr].
    rewrite Ho, (slot_writer_hb_mono _ _ _ Hle Hwr), (slot_readers_hb_mono _ _ _ Hle Hr).
    reflexivity.
  Qed.

  Lemma epoch_pair_add_in_bound : forall r e r0 e0 ps,
    In (r0, e0) (epoch_pair_add r e ps) ->
    (r0 = r /\ (e0 <= e \/ exists e1, In (r, e1) ps /\ e0 <= e1)) \/
    (r0 <> r /\ In (r0, e0) ps).
  Proof.
    intros r e r0 e0 ps. induction ps as [|[r1 e1] rest IH]; simpl; intros Hin.
    - destruct Hin as [Heq | []]. inversion Heq; subst. left; split; [reflexivity | left; lia].
    - destruct (Nat.eqb_spec r1 r) as [-> | Hne].
      + destruct Hin as [Heq | Hin].
        * inversion Heq; subst. left; split; [reflexivity|].
          destruct (Nat.le_ge_cases e1 e); [left; lia | right; exists e1; split; [left; reflexivity | lia]].
        * destruct (Nat.eq_dec r0 r) as [-> | Hne0].
          -- left; split; [reflexivity | right; exists e0; split; [right; exact Hin | lia]].
          -- right; split; [exact Hne0 | right; exact Hin].
      + destruct Hin as [Heq | Hin].
        * inversion Heq; subst. right; split; [exact Hne | left; reflexivity].
        * destruct (IH Hin) as [[-> [Hle | [e2 [H2 Hle]]]] | [Hne0 H2]].
          -- left; split; [reflexivity | left; exact Hle].
          -- left; split; [reflexivity | right; exists e2; split; [right; exact H2 | exact Hle]].
          -- right; split; [exact Hne0 | right; exact H2].
  Qed.

  Lemma epoch_pair_add_roles : forall r e r0 e0 ps,
    In (r0, e0) (epoch_pair_add r e ps) ->
    r0 = r \/ In (r0, e0) ps.
  Proof.
    intros r e r0 e0 ps Hin.
    destruct (epoch_pair_add_in_bound r e r0 e0 ps Hin) as [[-> _] | [_ H2]]; auto.
  Qed.

  (** A TMA landing only rewrites slots: it leaves the unfenced generic reads alone. *)
  Lemma es_unfenced_fold_tma : forall m p env_r env_e slots st,
    es_unfenced (fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_owner sl with
      | OwnerTma m' p' =>
          if (m' =? m) && (p' =? p)
          then upd_slot acc s (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
          else acc
      | _ => acc
      end) slots st) = es_unfenced st.
  Proof.
    intros m p env_r env_e slots. induction slots as [|x l IH]; intros st; [reflexivity|].
    cbn [fold_left]. rewrite IH. cbv zeta.
    destruct (sl_owner (es_slots st x)); try reflexivity. destruct (_ && _); reflexivity.
  Qed.

  Lemma fold_left_tma_complete_slots : forall m p env_r env_e slots st,
    let f := fun acc s =>
      let sl := es_slots acc s in
      match sl_owner sl with
      | OwnerTma m' p' =>
          if (m' =? m) && (p' =? p)
          then upd_slot acc s (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
          else acc
      | _ => acc
      end in
    es_n_roles (fold_left f slots st) = es_n_roles st /\
    es_n_slots (fold_left f slots st) = es_n_slots st /\
    es_role_threads (fold_left f slots st) = es_role_threads st /\
    (forall r, es_roles (fold_left f slots st) r = es_roles st r) /\
    (forall mb_id, es_mbars (fold_left f slots st) mb_id = es_mbars st mb_id) /\
    (forall s,
       (In s slots ->
        sl_owner (es_slots st s) = OwnerTma m p ->
        es_slots (fold_left f slots st) s =
          mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) /\
       (sl_owner (es_slots st s) <> OwnerTma m p ->
        es_slots (fold_left f slots st) s = es_slots st s) /\
       (~ In s slots ->
        es_slots (fold_left f slots st) s = es_slots st s)).
  Proof.
    intros m p env_r env_e slots. induction slots as [|x rest IH]; intros st; simpl.
    - split_and; try (intros; reflexivity); intros s; split_and; [intros [] | intros _; reflexivity | intros _; reflexivity].
    - set (st1 :=
        match sl_owner (es_slots st x) with
        | OwnerTma m' p' =>
            if (m' =? m) && (p' =? p)
            then upd_slot st x (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
            else st
        | _ => st
        end).
      assert (Hst1 :
        es_n_roles st1 = es_n_roles st /\
        es_n_slots st1 = es_n_slots st /\
        es_role_threads st1 = es_role_threads st /\
        (forall r, es_roles st1 r = es_roles st r) /\
        (forall mb_id, es_mbars st1 mb_id = es_mbars st mb_id) /\
        (forall s,
           (s = x -> sl_owner (es_slots st s) = OwnerTma m p ->
            es_slots st1 s = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) /\
           (s <> x -> es_slots st1 s = es_slots st s) /\
           (sl_owner (es_slots st s) <> OwnerTma m p -> es_slots st1 s = es_slots st s))).
      { unfold st1. destruct (sl_owner (es_slots st x)) as [| |m' p'| | |] eqn:Eo;
          try (split_and; try (intros; reflexivity); intros s; split_and; intros; try (subst; congruence); reflexivity).
        destruct ((m' =? m) && (p' =? p)) eqn:Ec.
        - apply andb_prop in Ec as [Hm Hp]. apply Nat.eqb_eq in Hm. apply Nat.eqb_eq in Hp. subst m' p'.
          split_and; try (intros; reflexivity); intros s; split_and.
          + intros -> _. rewrite upd_slot_same. reflexivity.
          + intros Hne. rewrite upd_slot_other by exact Hne. reflexivity.
          + intros Hne. destruct (Nat.eq_dec s x) as [-> | Hnx]; [contradiction | rewrite upd_slot_other by exact Hnx; reflexivity].
        - split_and; try (intros; reflexivity); intros s; split_and; try (intros; reflexivity).
          intros -> Heq. rewrite Eo in Heq. inversion Heq; subst.
          rewrite !Nat.eqb_refl in Ec. discriminate. }
      destruct Hst1 as [A1 [A2 [A3 [A4 [A5 Asl]]]]].
      destruct (IH st1) as [B1 [B2 [B3 [B4 [B5 Bsl]]]]].
      split_and;
        [ exact (eq_trans B1 A1) | exact (eq_trans B2 A2) | exact (eq_trans B3 A3)
        | intros r; exact (eq_trans (B4 r) (A4 r))
        | intros mid; exact (eq_trans (B5 mid) (A5 mid)) | ].
      intros s. destruct (Asl s) as [P1 [O1 N1]]. destruct (Bsl s) as [P2 [N2 Ni2]].
      split_and.
      + intros [-> | Hin] Ho.
        * pose proof (P1 eq_refl Ho) as Hs1.
          exact (eq_trans (N2 ltac:(rewrite Hs1; discriminate)) Hs1).
        * destruct (Nat.eq_dec s x) as [-> | Hne].
          -- pose proof (P1 eq_refl Ho) as Hs1.
             exact (eq_trans (N2 ltac:(rewrite Hs1; discriminate)) Hs1).
          -- apply P2; [exact Hin | rewrite (O1 Hne); exact Ho].
      + intros Hno. exact (eq_trans (N2 ltac:(rewrite (N1 Hno); exact Hno)) (N1 Hno)).
      + intros Hni.
        assert (Hne : s <> x) by (intro; apply Hni; left; congruence).
        assert (Hnr : ~ In s rest) by (intro; apply Hni; right; assumption).
        exact (eq_trans (Ni2 Hnr) (O1 Hne)).
  Qed.

  (** Frame lemma for [wgmma_raw_slot_inv] when slot [s]'s mbarriers and 3 raw
      slots are untouched and all VCs are non-decreasing. *)
  Lemma wgmma_raw_slot_inv_frame :
    forall R total pg p_pc pg' p_pc' g c0_pc c1_pc g' c0_pc' c1_pc' st st' s,
      R > 0 ->
      es_n_roles st' = es_n_roles st ->
      es_n_roles st = 3 ->
      es_mbars st' s = es_mbars st s ->
      es_mbars st' (R + s) = es_mbars st (R + s) ->
      (forall k, k < 3 -> es_slots st' (k * R + s) = es_slots st (k * R + s)) ->
      (forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r') ->
      prod_started_cycles R total pg' p_pc' s = prod_started_cycles R total pg p_pc s ->
      cons0_arrived_cycles R total g' c0_pc' s = cons0_arrived_cycles R total g c0_pc s ->
      cons1_arrived_cycles R total g' c1_pc' s = cons1_arrived_cycles R total g c1_pc s ->
      slot_tma_issued_count R total pg' p_pc' s = slot_tma_issued_count R total pg p_pc s ->
      (forall k, k < 3 -> slot_is_raw_tma_active R total pg' p_pc' s k =
                          slot_is_raw_tma_active R total pg p_pc s k) ->
      ((pg' < total /\ s = pg' mod R /\ 1 <= p_pc') <-> (pg < total /\ s = pg mod R /\ 1 <= p_pc)) ->
      (((pg' <? total) && (s =? pg' mod R) && (p_pc' =? 1)) =
       ((pg <? total) && (s =? pg mod R) && (p_pc =? 1))) ->
      ((g' < total /\ s = g' mod R /\ 1 <= c0_pc' /\ c0_pc' <= 6) ->
       (g < total /\ s = g mod R /\ 1 <= c0_pc /\ c0_pc <= 6 /\
        (c0_pc' >= 2 -> c0_pc >= 2) /\ (c0_pc' >= 3 -> c0_pc >= 3))) ->
      ((g' < total /\ s = g' mod R /\ 1 <= c1_pc' /\ c1_pc' <= 5) ->
       (g < total /\ s = g mod R /\ 1 <= c1_pc /\ c1_pc <= 5 /\
        (c1_pc' >= 2 -> c1_pc >= 2) /\ (c1_pc' >= 3 -> c1_pc >= 3))) ->
      wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s ->
      wgmma_raw_slot_inv R total pg' p_pc' g' c0_pc' c1_pc' st' s.
  Proof.
    intros R total pg p_pc pg' p_pc' g c0_pc c1_pc g' c0_pc' c1_pc' st st' s HR
           Hnr Hnr3 Hmb1 Hmb2 Hsl Hvc Hps Hc0 Hc1 Hiss Hact Hpg_act Hp1 Hc0g Hc1g Hinv.
    destruct Hinv as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                      [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    assert (Hs0 : es_slots st' s = es_slots st s) by (specialize (Hsl 0 ltac:(slia)); exact Hsl).
    assert (Hs1 : es_slots st' (R + s) = es_slots st (R + s))
      by (specialize (Hsl 1 ltac:(slia)); rewrite Nat.mul_1_l in Hsl; exact Hsl).
    assert (Hs2 : es_slots st' (2 * R + s) = es_slots st (2 * R + s)) by (apply Hsl; slia).
    exists fm, em.
    rewrite Hmb1, Hmb2, Hps, Hc0, Hc1, Hs0, Hs1, Hs2.
    split_and; try assumption.
    - eapply mbar_visible_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | exact Fv0].
    - eapply mbar_visible_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | exact Fv1].
    - eapply mbar_visible_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | exact Ev0].
    - eapply mbar_visible_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | exact Ev1].
    - intros [Hg' [Hs' Hpc']].
      destruct (Nat.le_gt_cases c0_pc' 6) as [Hle5 | Hgt5].
      + destruct (Hc0g (conj Hg' (conj Hs' (conj Hpc' Hle5)))) as [A [B [C [D _]]]].
        assert (Hdiv : g' / R = g / R).
        { assert (Hc0' : cons0_arrived_cycles R total g' c0_pc' s = g' / R).
          { unfold cons0_arrived_cycles.
            assert (Hf : (7 <=? c0_pc') = false) by (apply Nat.leb_gt; slia).
            rewrite Hf, andb_false_r, Hs', ring_slot_phase_current by slia. slia. }
          assert (Hc0_o : cons0_arrived_cycles R total g c0_pc s = g / R).
          { unfold cons0_arrived_cycles.
            assert (Hf : (7 <=? c0_pc) = false) by (apply Nat.leb_gt; slia).
            rewrite Hf, andb_false_r, B, ring_slot_phase_current by slia. slia. }
          rewrite Hc0', Hc0_o in Hc0. exact Hc0. }
        rewrite Hdiv. apply Oc0; auto.
      + assert (Hc0' : cons0_arrived_cycles R total g' c0_pc' s = S (g' / R)).
        { unfold cons0_arrived_cycles.
          rewrite (proj2 (Nat.ltb_lt _ _) Hg'), (proj2 (Nat.eqb_eq _ _) Hs'),
                  (proj2 (Nat.leb_le 7 c0_pc') ltac:(slia)), Hs', ring_slot_phase_current by slia.
          simpl; slia. }
        rewrite Hc0' in Hc0. rewrite <- Hc0 in O1. exact O1.
    - intros [Hg' [Hs' Hpc']].
      destruct (Nat.le_gt_cases c1_pc' 5) as [Hle4 | Hgt4].
      + destruct (Hc1g (conj Hg' (conj Hs' (conj Hpc' Hle4)))) as [A [B [C [D _]]]].
        assert (Hdiv : g' / R = g / R).
        { assert (Hc1' : cons1_arrived_cycles R total g' c1_pc' s = g' / R).
          { unfold cons1_arrived_cycles.
            assert (Hf : (6 <=? c1_pc') = false) by (apply Nat.leb_gt; slia).
            rewrite Hf, andb_false_r, Hs', ring_slot_phase_current by slia. slia. }
          assert (Hc1_o : cons1_arrived_cycles R total g c1_pc s = g / R).
          { unfold cons1_arrived_cycles.
            assert (Hf : (6 <=? c1_pc) = false) by (apply Nat.leb_gt; slia).
            rewrite Hf, andb_false_r, B, ring_slot_phase_current by slia. slia. }
          rewrite Hc1', Hc1_o in Hc1. exact Hc1. }
        rewrite Hdiv. apply Oc1; auto.
      + assert (Hc1' : cons1_arrived_cycles R total g' c1_pc' s = S (g' / R)).
        { unfold cons1_arrived_cycles.
          rewrite (proj2 (Nat.ltb_lt _ _) Hg'), (proj2 (Nat.eqb_eq _ _) Hs'),
                  (proj2 (Nat.leb_le 6 c1_pc') ltac:(slia)), Hs', ring_slot_phase_current by slia.
          simpl; slia. }
        rewrite Hc1' in Hc1. rewrite <- Hc1 in O2. exact O2.
    - intros k Hk. rewrite (Hsl k Hk). unfold role_env. rewrite Hnr.
      specialize (Hwr k Hk). unfold role_env in Hwr.
      destruct (sl_writer (es_slots st (k * R + s))) as [[wr we]|]; [| exact I].
      destruct Hwr as [-> Hwe]. split; [reflexivity|].
      pose proof (Hvc (es_n_roles st) ltac:(slia) (es_n_roles st)). slia.
    - destruct Hcases as [Hdone | Hact_c].
      + left. destruct Hdone as [D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]].
        split_and; try assumption.
        * intro Hc. apply D7. apply Hpg_act. exact Hc.
        * intros k Hk. rewrite (Hsl k Hk). apply D8. exact Hk.
        * intros Hz k Hk. rewrite (Hsl k Hk). apply D9; assumption.
        * intros prev Hprev. destruct (D10 prev Hprev) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
          exists fcvc. split_and; try assumption.
          -- intros k Hk. rewrite (Hsl k Hk). apply Hf2. exact Hk.
          -- intros r re Hin. destruct (Hr0 r re Hin) as [-> Hle].
             split; [reflexivity | pose proof (Hvc RoleCons0 ltac:(unfold RoleCons0; slia) RoleCons0); slia].
          -- intros r re Hin. destruct (Hr1 r re Hin) as [-> Hle].
             split; [reflexivity | pose proof (Hvc RoleCons1 ltac:(unfold RoleCons1; slia) RoleCons1); slia].
          -- intros r re Hin. destruct (Hr2 r re Hin) as [[-> Hle] | [-> Hle]].
             ++ left; split; [reflexivity | pose proof (Hvc RoleCons0 ltac:(unfold RoleCons0; slia) RoleCons0); slia].
             ++ right; split; [reflexivity | pose proof (Hvc RoleCons1 ltac:(unfold RoleCons1; slia) RoleCons1); slia].
          -- intros Hm. destruct (Hmin Hm) as [ecvc [He1 He2]].
             exists ecvc. split; [exact He1 | intros k Hk; rewrite (Hsl k Hk); apply He2; exact Hk].
          -- intros Hg'. destruct (Hc0g Hg') as [A [B [C [D [G2 G3]]]]].
             destruct (Hcg0 (conj A (conj B (conj C D)))) as [W0 [W2 [R0 R2]]].
             split_and.
             ++ eapply slot_has_visible_writer_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | exact W0].
             ++ eapply slot_has_visible_writer_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | exact W2].
             ++ intros H2. eapply slot_readers_hb_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | apply R0; auto].
             ++ intros H3 re Hre. eapply vc_happens_after_mono; [apply (Hvc RoleCons0); unfold RoleCons0; slia | apply R2; auto].
          -- intros Hg'. destruct (Hc1g Hg') as [A [B [C [D [G2 G3]]]]].
             destruct (Hcg1 (conj A (conj B (conj C D)))) as [W1 [W2 [R1 R2]]].
             split_and.
             ++ eapply slot_has_visible_writer_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | exact W1].
             ++ eapply slot_has_visible_writer_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | exact W2].
             ++ intros H2. eapply slot_readers_hb_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | apply R1; auto].
             ++ intros H3 re Hre. eapply vc_happens_after_mono; [apply (Hvc RoleCons1); unfold RoleCons1; slia | apply R2; auto].
      + right. destruct Hact_c as [ph [A1 [A2 [A3 A4]]]].
        exists ph. split_and; try assumption.
        * rewrite Hp1. destruct ((pg <? total) && (s =? pg mod R) && (p_pc =? 1)).
          -- exact A3.
          -- destruct A3 as [B1 [B2 [B3 [B4 [B5 [B6 B7]]]]]].
             rewrite Hiss. split_and; try assumption.
             intros k Hk Ha. apply B6; [exact Hk | rewrite <- (Hact k Hk); exact Ha].
        * intros k Hk. rewrite (Hact k Hk), (Hsl k Hk).
          specialize (A4 k Hk).
          destruct (slot_is_raw_tma_active R total pg p_pc s k); [exact A4|].
          eapply slot_writable_mono; [apply (Hvc RoleProd); unfold RoleProd; slia | exact A4].
  Qed.

  (** Frame lemma for [wgmma_op_ring_inv] when consumer roles and operand slots
      [3*R .. 3*R+5] are untouched. *)
  Lemma wgmma_op_ring_inv_frame :
    forall R total g c0_pc c1_pc st st',
      es_roles st' RoleCons0 = es_roles st RoleCons0 ->
      es_roles st' RoleCons1 = es_roles st RoleCons1 ->
      (forall s, 3 * R <= s < 3 * R + 6 -> es_slots st' s = es_slots st s) ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st'.
  Proof.
    intros R total g c0_pc c1_pc st st' Hr0 Hr1 Hsl Hinv.
    unfold wgmma_op_ring_inv in *.
    rewrite Hr0, Hr1.
    assert (Hp_lt : g mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
    repeat rewrite Hsl by lia. exact Hinv.
  Qed.

  Lemma nat_list_union_in_inv : forall x xs ys,
    In x (nat_list_union xs ys) -> In x xs \/ In x ys.
  Proof.
    intros x xs ys. induction xs as [|a rest IH]; simpl; intros Hin.
    - right; exact Hin.
    - unfold nat_list_add in Hin. destruct (nat_in_list a (nat_list_union rest ys)).
      + destruct (IH Hin); auto.
      + destruct Hin as [-> | Hin]; [left; left; reflexivity | destruct (IH Hin); auto].
  Qed.

  Lemma odd_succ : forall n, Nat.odd (S n) = negb (Nat.odd n).
  Proof.
    intros n. rewrite Nat.odd_succ, Nat.negb_odd. reflexivity.
  Qed.

  (** The [wgmma_unfenced_inv] obligation of a step that leaves [es_unfenced] alone. *)
Ltac unf_tac Hunf :=
  apply (wgmma_unfenced_inv_same _ _ _ _ _ _ Hunf);
  [ first [ reflexivity | assumption | etransitivity; [apply es_unfenced_fold_tma | reflexivity] ]
  | intros ? ?; first [ split; [reflexivity | lia] | exfalso; lia ]
  | intros ? ?; first [ split; [reflexivity | lia] | exfalso; lia ] ].

(** In the [fence.proxy.async] step: [F1] is [fence_proxy_async_fold_spec]'s fact on the fold [st0]; the stepped state
    is [st' := set_unfenced st0 l]. Restate the fold facts on [st'] (same projections). *)
Ltac fence_state_set F1 :=
  match type of F1 with es_n_roles ?F0 = _ =>
  match goal with |- context [set_unfenced ?F ?l] =>
    set (st' := set_unfenced F l);
    change (es_n_roles F0) with (es_n_roles st') in *;
    change (es_n_slots F0) with (es_n_slots st') in *;
    change (es_role_threads F0) with (es_role_threads st') in *;
    change (es_roles F0) with (es_roles st') in *;
    change (es_slots F0) with (es_slots st') in *;
    change (es_mbars F0) with (es_mbars st') in *;
    change (es_bars F0) with (es_bars st') in *;
    change (es_mbar_ids F0) with (es_mbar_ids st') in *
  end end.

  (** Step Lemma 1: Producer local step ([p_pc = 0..4]). *)
  Lemma wgmma_prod_step_ok :
    forall R total pg p_pc g c0_pc c1_pc st act rest,
      R >= 2 ->
      pg <= total -> g <= total ->
      (pg < total -> p_pc < 5) -> (pg = total -> p_pc = 0) ->
      (g < total -> (c0_pc <= 7 /\ c1_pc <= 6) \/ (8 <= c0_pc <= 12 /\ 7 <= c1_pc <= 11)) ->
      (g = total -> c0_pc <= 2 /\ c1_pc <= 2 /\ (c0_pc = 2 <-> c1_pc = 2)) ->
      es_n_roles st = 3 ->
      es_n_slots st = 3 * R + 6 ->
      es_role_threads st = wgmma_threads ->
      (forall m, m >= 2 * R -> es_mbars st m = None) ->
      (forall s, s < R -> wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s) ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st ->
      wgmma_unfenced_inv R total g c0_pc c1_pc st ->
      prod_tail R total pg p_pc = act :: rest ->
      epoch_step_outcome st act <> StepErr /\
      (forall st',
         epoch_step_outcome st act = StepOk st' ->
         wgmma_conc_core R total st'
           [ (RoleProd, rest);
             (RoleCons0, cons0_tail R total g c0_pc);
             (RoleCons1, cons1_tail R total g c1_pc) ]).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc st act rest
           HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Htail.
    assert (Hwf : act_wf st act = true)
      by (eapply wgmma_act_wf_prod_head; [| exact Hnr | exact Hns | exact Hth | exact Htail]; lia).
    unfold prod_tail in Htail.
    destruct (Nat.ltb_spec pg total) as [Hpg_lt | Hpg_ge]; [| discriminate].
    assert (Hp_lt5 : p_pc < 5) by (apply Hppc_lt; exact Hpg_lt).
    set (s0 := pg mod R).
    assert (Hs0_lt : s0 < R) by (apply Nat.mod_upper_bound; slia).
    assert (Hraw0 := Hraw s0 Hs0_lt).
    destruct Hraw0 as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                       [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    assert (Hps_cur : prod_started_cycles R total pg p_pc s0 =
                      pg / R + (if 1 <=? p_pc then 1 else 0)).
    { unfold prod_started_cycles.
      rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
      unfold s0. rewrite ring_slot_phase_current by slia. simpl. reflexivity. }
    assert (Htail_next :
      forall p_pc',
        p_pc' < 5 ->
        skipn p_pc' (prod_chunk_acts R pg) ++ flat_map (prod_chunk_acts R) (seq (S pg) (total - S pg)) =
        prod_tail R total pg p_pc').
    { intros p_pc' _. unfold prod_tail. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt). reflexivity. }
    assert (Htail_wrap :
      flat_map (prod_chunk_acts R) (seq (S pg) (total - S pg)) =
      prod_tail R total (S pg) 0).
    { unfold prod_tail.
      destruct (Nat.ltb_spec (S pg) total) as [Hslt | Hsge].
      - rewrite flat_map_seq_split by slia. simpl.
        replace (total - S pg - 1) with (total - S (S pg)) by slia. reflexivity.
      - replace (total - S pg) with 0 by slia. reflexivity. }
    destruct p_pc as [|[|[|[|[|p_pc']]]]]; try slia;
      unfold prod_chunk_acts in Htail; fold s0 in Htail; simpl in Htail;
      inversion Htail; subst act rest; clear Htail.

    - (* p_pc = 0: ActMbarTryWait RoleProd (R + s0) (negb (Nat.odd (pg / R))) true *)
      wgmma_wf_cbn Hwf. rewrite Eem.
      unfold mbar_visible_to. rewrite E2, Nat.eqb_refl.
      rewrite Hps_cur in O3, O4, Hcases. simpl in O3, O4, Hcases. rewrite Nat.add_0_r in O3, O4, Hcases.
      destruct (Nat.eq_dec (mb_phase em) (pg / R)) as [Hph_eq | Hph_ne].
      + (* Phase matches pg / R -> parity differs -> StepOk! *)
        rewrite Hph_eq.
        assert (Hpar_ne : Bool.eqb (Nat.odd (pg / R)) (negb (Nat.odd (pg / R))) = false)
          by (destruct (Nat.odd (pg / R)); reflexivity).
        rewrite Hpar_ne.
        (* Full mbarrier must be done (left branch of Hcases) *)
        assert (Hfm_done : mb_phase fm = pg / R) by slia.
        destruct Hcases as [Hdone | [ph [Hph1 [Hph2 _]]]]; [| slia].
        destruct Hdone as [_ [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]].
        destruct (pg / R) as [|prev] eqn:Ediv.
        * (* Fresh phase 0: StepOk st directly! *)
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
          exists pg, 1, g, c0_pc, c1_pc.
          split_conc.
          -- unfold prod_tail, prod_chunk_acts; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt); reflexivity.
          -- intros s Hs.
             destruct (Nat.eq_dec s s0) as [-> | Hne].
             ++ exists fm, em.
                assert (Hps1 : prod_started_cycles R total pg 1 s0 = 1).
                { unfold prod_started_cycles. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
                  unfold s0. rewrite ring_slot_phase_current, Ediv by slia. reflexivity. }
                rewrite Hps1. split_conc.
                right. exists 0. split_and; try slia.
                ** rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                   split_and; assumption.
                ** intros k Hk.
                   unfold slot_is_raw_tma_active. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                   destruct (D9 eq_refl k Hk) as [Dw Dr].
                   unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before.
                   rewrite (D8 k Hk), Dw, Dr. reflexivity.
             ++ eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 0) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
                  try slia; try reflexivity; try (apply Hraw; exact Hs);
                  try (intros [A [B [C D]]]; repeat split; auto).
                ** unfold prod_started_cycles; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** unfold slot_tma_issued_count; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** intros k _. unfold slot_is_raw_tma_active; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). destruct (pg <? total); reflexivity.
        * (* Cycle S prev: empty_mb completed prev, merge ecvc into RoleProd! *)
          destruct (D10 prev eq_refl) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
          destruct (Hmin ltac:(slia)) as [ecvc [Hecvc Hecvc_hb]].
          rewrite Hecvc.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
          set (st' := upd_role st RoleProd
                        (set_role_vc (es_roles st RoleProd)
                           (vc_join (rs_vc (es_roles st RoleProd)) ecvc))).
          exists pg, 1, g, c0_pc, c1_pc.
          split_conc.
          -- unfold prod_tail, prod_chunk_acts; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt); reflexivity.
          -- intros s Hs.
             destruct (Nat.eq_dec s s0) as [-> | Hne].
             ++ exists fm, em.
                assert (Hps1 : prod_started_cycles R total pg 1 s0 = S (S prev)).
                { unfold prod_started_cycles. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
                  unfold s0. rewrite ring_slot_phase_current, Ediv by slia. simpl; slia. }
                rewrite Hps1.
                assert (Hrc0 : es_roles st' RoleCons0 = es_roles st RoleCons0)
                  by (unfold st'; rewrite upd_role_other by discriminate; reflexivity).
                assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1)
                  by (unfold st'; rewrite upd_role_other by discriminate; reflexivity).
                assert (Hrenv : es_roles st' (role_env st') = es_roles st (role_env st))
                  by (change (role_env st') with (role_env st); unfold st'; rewrite upd_role_other by (unfold role_env, RoleProd; slia); reflexivity).
                rewrite Hrc0, Hrc1, Hrenv.
                split_conc.
                right. exists (S prev). split_and; try slia.
                ** rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                   split_and; assumption.
                ** intros k Hk.
                   unfold slot_is_raw_tma_active. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                   destruct (Hecvc_hb k Hk) as [Hw_e Hr_e].
                   eapply slot_writable_mono with (vc1 := ecvc).
                   { intros r'. unfold st', upd_role, set_role_vc. simpl. apply vc_join_le_r. }
                   unfold slot_writable_by. change (es_slots st') with (es_slots st).
                   rewrite (D8 k Hk), Hw_e, Hr_e. reflexivity.
             ++ eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 0) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
                  try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
                  try (intros [A [B [C D]]]; repeat split; auto);
                  try (intros r Hr r'; unfold st', upd_role, set_role_vc; simpl;
                       destruct (Nat.eqb_spec r RoleProd) as [-> | _]; [apply vc_join_le_l | slia]).
                ** unfold prod_started_cycles; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** unfold slot_tma_issued_count; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** intros k _. unfold slot_is_raw_tma_active; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
                ** fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). destruct (pg <? total); reflexivity.
      + (* Phase is behind by 1 -> parity matches -> StepBlocked (NOT StepErr!) *)
        assert (Hph_prev : pg / R = S (mb_phase em)) by slia.
        rewrite Hph_prev, odd_succ, negb_involutive, Bool.eqb_reflx.
        split; [discriminate | intros st' Hc; discriminate].

    - (* p_pc = 1: ActMbarExpectTx RoleProd s0 3 true *)
      destruct Hcases as [[_ [_ [_ [_ [_ [_ [Hnot _]]]]]]] | [ph [Hph1 [Hph2 [Hmb_st Hsl_st]]]]].
      { exfalso. apply Hnot. split_and; [exact Hpg_lt | reflexivity | slia]. }
      rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hmb_st. simpl in Hmb_st.
      destruct Hmb_st as [Ma [Mtx [Mi [Mc Msl]]]].
      wgmma_wf_cbn Hwf. rewrite Efm, Ma, F1, F2, Mtx, Mi, Mc, Msl.
      unfold mbar_visible_to. rewrite F2, Nat.eqb_refl. simpl.
      unfold mbar_maybe_complete. simpl.
      split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
      set (fm' := mk_mbar_record 1 RoleProd (mb_init_vc fm) (mb_fenced_init fm)
                    (mb_phase fm) 1 3 0 0 (vc_join (mb_phase_vc fm) (rs_vc (es_roles st RoleProd)))
                    [] (mb_completed_vcs fm)).
      set (st' := upd_mbar st s0 fm').
      exists pg, 2, g, c0_pc, c1_pc.
      split_conc.
      + unfold prod_tail, prod_chunk_acts; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt); reflexivity.
      + intros m Hm. unfold st'. rewrite upd_mbar_other by slia. apply Hmb_hi. exact Hm.
      + intros s Hs.
        destruct (Nat.eq_dec s s0) as [-> | Hne].
        * exists fm', em.
          assert (Hps_eq : prod_started_cycles R total pg 2 s0 = prod_started_cycles R total pg 1 s0)
            by (unfold prod_started_cycles; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl; reflexivity).
          rewrite Hps_eq. unfold st'. rewrite upd_mbar_same, upd_mbar_other by slia.
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- right. exists ph. split_conc.
             rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
             unfold slot_tma_issued_count. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
             split_and; try reflexivity; try slia.
             intros k Hk Ha. unfold slot_is_raw_tma_active in Ha.
             rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Ha. discriminate.
        * eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 1) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- unfold st'. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- unfold st'. rewrite upd_mbar_other by slia. reflexivity.
          -- fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). destruct (pg <? total); reflexivity.

    - (* p_pc = 2: ActMbarTmaIssue RoleProd s0 [s0] *)
      destruct Hcases as [[_ [_ [_ [_ [_ [_ [Hnot _]]]]]]] | [ph [Hph1 [Hph2 [Hmb_st Hsl_st]]]]].
      { exfalso. apply Hnot. split_and; [exact Hpg_lt | reflexivity | slia]. }
      rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hmb_st. simpl in Hmb_st.
      destruct Hmb_st as [Ma [Mi [Mc3 [Mci [Mtx [Mpsl Mpsl_hi]]]]]].
      unfold slot_tma_issued_count in Mi. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Mi. simpl in Mi.
      assert (Hrf0 : slot_reads_fenced st (0 * R + s0) = true).
      { apply (wgmma_tma_reads_fenced R total g c0_pc c1_pc st s0 ph 0); [slia | slia | slia | exact Hunf | | | ].
        - rewrite <- Hph2; exact Oc0.
        - rewrite <- Hph2; exact Oc1.
        - rewrite <- Hph1; exact O4. }
      assert (Hsf0 : slot_store_fenced st (0 * R + s0) = true) by (apply wgmma_raw_store_fenced; apply (Hwr 0); slia).
      rewrite Nat.mul_0_l, Nat.add_0_l in Hrf0, Hsf0.
      assert (Hwr0 : slot_writable_by (rs_vc (es_roles st RoleProd)) (es_slots st s0) = true).
      { specialize (Hsl_st 0 ltac:(slia)).
        unfold slot_is_raw_tma_active in Hsl_st. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st.
        exact Hsl_st. }
      wgmma_wf_cbn Hwf. rewrite Efm.
      unfold mbar_visible_to. rewrite F2, Nat.eqb_refl. simpl. rewrite Hwr0, Hrf0, Hsf0. simpl.
      split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
      set (fm' := mk_mbar_record (mb_init_arrivals fm) RoleProd (mb_init_vc fm) (mb_fenced_init fm)
                    (mb_phase fm) (mb_arrived fm) (mb_pending_tx fm) (S (mb_issued_tmas fm)) (mb_completed_tmas fm)
                    (mb_phase_vc fm) (nat_list_union (mb_phase_slots fm) [s0]) (mb_completed_vcs fm)).
      set (st' := upd_slot (upd_mbar st s0 fm') s0
                    (mk_slot_record (sl_writer (es_slots st s0)) (sl_readers (es_slots st s0)) VisNone (OwnerTma s0 (mb_phase fm)))).
      exists pg, 3, g, c0_pc, c1_pc.
      split_conc.
      + unfold prod_tail, prod_chunk_acts; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt); reflexivity.
      + intros m Hm. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. apply Hmb_hi. exact Hm.
      + intros s Hs.
        destruct (Nat.eq_dec s s0) as [-> | Hne].
        * exists fm', em.
          assert (Hps_eq : prod_started_cycles R total pg 3 s0 = prod_started_cycles R total pg 2 s0)
            by (unfold prod_started_cycles; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl; reflexivity).
          rewrite Hps_eq. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_same, upd_mbar_other by slia.
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- intros Hc. exfalso. slia.
          -- intros Hc. exfalso. slia.
          -- intros k Hk. destruct k as [|k'].
             ++ rewrite Nat.mul_0_l, Nat.add_0_l, upd_slot_same. simpl. apply (Hwr 0 ltac:(slia)).
             ++ rewrite upd_slot_other by slia. apply (Hwr (S k') Hk).
          -- right. exists ph. split_conc.
             ++ rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                unfold slot_tma_issued_count. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                split_conc; try slia.
                ** intros k Hk Ha. unfold slot_is_raw_tma_active in Ha.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Ha.
                   destruct k; [|discriminate]. simpl. apply nat_list_union_in_r. left; reflexivity.
                ** intros x Hx. destruct (nat_list_union_in_inv _ _ _ Hx) as [H1 | [<- | []]];
                     [apply Mpsl_hi; exact H1 | slia].
             ++ intros k Hk. unfold slot_is_raw_tma_active.
                rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
                destruct k as [|k'].
                ** rewrite Nat.mul_0_l, Nat.add_0_l, upd_slot_same. simpl. rewrite Hph2. reflexivity.
                ** rewrite upd_slot_other by slia.
                   specialize (Hsl_st (S k') Hk). unfold slot_is_raw_tma_active in Hsl_st.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st. exact Hsl_st.
        * eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 2) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. reflexivity.
          -- intros k Hk. unfold st'. rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- unfold slot_tma_issued_count; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
          -- intros k _. unfold slot_is_raw_tma_active; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
      + eapply wgmma_op_ring_inv_frame; [| | | exact Hop]; try reflexivity.
        intros s [Hs _]. unfold st'. rewrite upd_slot_other by slia. reflexivity.

    - (* p_pc = 3: ActMbarTmaIssue RoleProd s0 [R + s0] *)
      destruct Hcases as [[_ [_ [_ [_ [_ [_ [Hnot _]]]]]]] | [ph [Hph1 [Hph2 [Hmb_st Hsl_st]]]]].
      { exfalso. apply Hnot. split_and; [exact Hpg_lt | reflexivity | slia]. }
      rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hmb_st. simpl in Hmb_st.
      destruct Hmb_st as [Ma [Mi [Mc3 [Mci [Mtx [Mpsl Mpsl_hi]]]]]].
      unfold slot_tma_issued_count in Mi. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Mi. simpl in Mi.
      assert (Hrf1 : slot_reads_fenced st (1 * R + s0) = true).
      { apply (wgmma_tma_reads_fenced R total g c0_pc c1_pc st s0 ph 1); [slia | slia | slia | exact Hunf | | | ].
        - rewrite <- Hph2; exact Oc0.
        - rewrite <- Hph2; exact Oc1.
        - rewrite <- Hph1; exact O4. }
      assert (Hsf1 : slot_store_fenced st (1 * R + s0) = true) by (apply wgmma_raw_store_fenced; apply (Hwr 1); slia).
      rewrite Nat.mul_1_l in Hrf1, Hsf1.
      assert (Hwr1 : slot_writable_by (rs_vc (es_roles st RoleProd)) (es_slots st (R + s0)) = true).
      { specialize (Hsl_st 1 ltac:(slia)). rewrite Nat.mul_1_l in Hsl_st.
        unfold slot_is_raw_tma_active in Hsl_st. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st.
        exact Hsl_st. }
      wgmma_wf_cbn Hwf. rewrite Efm.
      unfold mbar_visible_to. rewrite F2, Nat.eqb_refl. simpl. rewrite Hwr1, Hrf1, Hsf1. simpl.
      split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
      set (fm' := mk_mbar_record (mb_init_arrivals fm) RoleProd (mb_init_vc fm) (mb_fenced_init fm)
                    (mb_phase fm) (mb_arrived fm) (mb_pending_tx fm) (S (mb_issued_tmas fm)) (mb_completed_tmas fm)
                    (mb_phase_vc fm) (nat_list_union (mb_phase_slots fm) [R + s0]) (mb_completed_vcs fm)).
      set (st' := upd_slot (upd_mbar st s0 fm') (R + s0)
                    (mk_slot_record (sl_writer (es_slots st (R + s0))) (sl_readers (es_slots st (R + s0))) VisNone (OwnerTma s0 (mb_phase fm)))).
      exists pg, 4, g, c0_pc, c1_pc.
      split_conc.
      + unfold prod_tail, prod_chunk_acts; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt); reflexivity.
      + intros m Hm. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. apply Hmb_hi. exact Hm.
      + intros s Hs.
        destruct (Nat.eq_dec s s0) as [-> | Hne].
        * exists fm', em.
          assert (Hps_eq : prod_started_cycles R total pg 4 s0 = prod_started_cycles R total pg 3 s0)
            by (unfold prod_started_cycles; rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl; reflexivity).
          rewrite Hps_eq. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_same, upd_mbar_other by slia.
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- intros Hc. exfalso. slia.
          -- intros Hc. exfalso. slia.
          -- intros k Hk. destruct k as [|[|k']].
             ++ rewrite upd_slot_other by slia. apply (Hwr 0 ltac:(slia)).
             ++ rewrite Nat.mul_1_l, upd_slot_same. simpl. specialize (Hwr 1 ltac:(slia)). rewrite Nat.mul_1_l in Hwr. exact Hwr.
             ++ rewrite upd_slot_other by slia. apply (Hwr (S (S k')) Hk).
          -- right. exists ph. split_conc.
             ++ rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                unfold slot_tma_issued_count. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. simpl.
                split_conc; try slia.
                ** intros k Hk Ha. unfold slot_is_raw_tma_active in Ha.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Ha.
                   destruct k as [|[|k']]; try discriminate.
                   --- apply nat_list_union_in_l. apply Mpsl; [slia|].
                       unfold slot_is_raw_tma_active. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. reflexivity.
                   --- rewrite Nat.mul_1_l. apply nat_list_union_in_r. left; reflexivity.
                ** intros x Hx. destruct (nat_list_union_in_inv _ _ _ Hx) as [H1 | [<- | []]];
                     [apply Mpsl_hi; exact H1 | slia].
             ++ intros k Hk. unfold slot_is_raw_tma_active.
                rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
                destruct k as [|[|k']].
                ** rewrite upd_slot_other by slia.
                   specialize (Hsl_st 0 ltac:(slia)). unfold slot_is_raw_tma_active in Hsl_st.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st. exact Hsl_st.
                ** rewrite Nat.mul_1_l, upd_slot_same. simpl. rewrite Hph2. reflexivity.
                ** rewrite upd_slot_other by slia.
                   specialize (Hsl_st (S (S k')) Hk). unfold slot_is_raw_tma_active in Hsl_st.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st. exact Hsl_st.
        * eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 3) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. reflexivity.
          -- intros k Hk. unfold st'. rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- unfold slot_tma_issued_count; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
          -- intros k _. unfold slot_is_raw_tma_active; fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). rewrite andb_false_r. reflexivity.
      + eapply wgmma_op_ring_inv_frame; [| | | exact Hop]; try reflexivity.
        intros s [Hs _]. unfold st'. rewrite upd_slot_other by slia. reflexivity.

    - (* p_pc = 4: ActMbarTmaIssue RoleProd s0 [2 * R + s0] -> advances to (S pg, 0) *)
      destruct Hcases as [[_ [_ [_ [_ [_ [_ [Hnot _]]]]]]] | [ph [Hph1 [Hph2 [Hmb_st Hsl_st]]]]].
      { exfalso. apply Hnot. split_and; [exact Hpg_lt | reflexivity | slia]. }
      rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hmb_st. simpl in Hmb_st.
      destruct Hmb_st as [Ma [Mi [Mc3 [Mci [Mtx [Mpsl Mpsl_hi]]]]]].
      unfold slot_tma_issued_count in Mi. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Mi. simpl in Mi.
      assert (Hrf2 : slot_reads_fenced st (2 * R + s0) = true).
      { apply (wgmma_tma_reads_fenced R total g c0_pc c1_pc st s0 ph 2); [slia | slia | slia | exact Hunf | | | ].
        - rewrite <- Hph2; exact Oc0.
        - rewrite <- Hph2; exact Oc1.
        - rewrite <- Hph1; exact O4. }
      assert (Hsf2 : slot_store_fenced st (2 * R + s0) = true) by (apply wgmma_raw_store_fenced; apply (Hwr 2); slia).
      
      assert (Hwr2 : slot_writable_by (rs_vc (es_roles st RoleProd)) (es_slots st (2 * R + s0)) = true).
      { specialize (Hsl_st 2 ltac:(slia)).
        unfold slot_is_raw_tma_active in Hsl_st. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st.
        exact Hsl_st. }
      wgmma_wf_cbn Hwf. rewrite Efm.
      unfold mbar_visible_to. rewrite F2, Nat.eqb_refl. cbn [andb forallb]. fold s0. change (R + (R + 0)) with (2 * R). rewrite Hwr2, Hrf2, Hsf2. cbn [andb].
      split; [discriminate|]. intros st' Hok; inversion Hok; subst st'.
      set (fm' := mk_mbar_record (mb_init_arrivals fm) RoleProd (mb_init_vc fm) (mb_fenced_init fm)
                    (mb_phase fm) (mb_arrived fm) (mb_pending_tx fm) (S (mb_issued_tmas fm)) (mb_completed_tmas fm)
                    (mb_phase_vc fm) (nat_list_union (mb_phase_slots fm) [2 * R + s0]) (mb_completed_vcs fm)).
      set (st' := upd_slot (upd_mbar st s0 fm') (2 * R + s0)
                    (mk_slot_record (sl_writer (es_slots st (2 * R + s0))) (sl_readers (es_slots st (2 * R + s0))) VisNone (OwnerTma s0 (mb_phase fm)))).
      exists (S pg), 0, g, c0_pc, c1_pc.
      split_conc.
      + f_equal. f_equal. exact Htail_wrap.
      + intros m Hm. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. apply Hmb_hi. exact Hm.
      + intros s Hs.
        destruct (Nat.eq_dec s s0) as [-> | Hne].
        * exists fm', em.
          assert (Hps_eq : prod_started_cycles R total (S pg) 0 s0 = prod_started_cycles R total pg 4 s0).
          { unfold prod_started_cycles. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl.
            unfold s0. rewrite ring_slot_phase_step_same, ring_slot_phase_current by slia.
            rewrite andb_false_r. simpl; slia. }
          rewrite Hps_eq. unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_same, upd_mbar_other by slia.
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- intros Hc. exfalso. slia.
          -- intros Hc. exfalso. slia.
          -- intros k Hk. destruct k as [|[|[|k']]]; try slia.
             ++ rewrite upd_slot_other by slia. apply (Hwr 0 ltac:(slia)).
             ++ rewrite upd_slot_other by slia. apply (Hwr 1 ltac:(slia)).
             ++ rewrite upd_slot_same. simpl. apply (Hwr 2 ltac:(slia)).
          -- right. exists ph. split_conc.
             ++ rewrite andb_false_r. simpl.
                assert (Hiss3 : slot_tma_issued_count R total (S pg) 0 s0 = 3).
                { unfold slot_tma_issued_count. destruct ((S pg <? total) && (s0 =? S pg mod R)); reflexivity. }
                rewrite Hiss3. split_conc; try slia.
                ** intros k Hk _. destruct k as [|[|[|k']]]; try slia.
                   --- apply nat_list_union_in_l. apply Mpsl; [slia|].
                       unfold slot_is_raw_tma_active. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. reflexivity.
                   --- apply nat_list_union_in_l. apply Mpsl; [slia|].
                       unfold slot_is_raw_tma_active. rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl. reflexivity.
                   --- apply nat_list_union_in_r. left; reflexivity.
                ** intros x Hx. destruct (nat_list_union_in_inv _ _ _ Hx) as [H1 | [<- | []]];
                     [apply Mpsl_hi; exact H1 | slia].
             ++ intros k Hk.
                assert (Hact_t : slot_is_raw_tma_active R total (S pg) 0 s0 k = true).
                { unfold slot_is_raw_tma_active. destruct ((S pg <? total) && (s0 =? S pg mod R)); reflexivity. }
                rewrite Hact_t.
                destruct k as [|[|[|k']]]; try slia.
                ** rewrite upd_slot_other by slia.
                   specialize (Hsl_st 0 ltac:(slia)). unfold slot_is_raw_tma_active in Hsl_st.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st. exact Hsl_st.
                ** rewrite upd_slot_other by slia.
                   specialize (Hsl_st 1 ltac:(slia)). unfold slot_is_raw_tma_active in Hsl_st.
                   rewrite (proj2 (Nat.ltb_lt _ _) Hpg_lt), Nat.eqb_refl in Hsl_st. exact Hsl_st.
                ** rewrite upd_slot_same. simpl. rewrite Hph2. reflexivity.
        * (* s <> s0 *)
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := 4) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- unfold st'. cbn [es_mbars upd_slot]. rewrite upd_mbar_other by slia. reflexivity.
          -- intros k Hk. unfold st'. rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- unfold prod_started_cycles; fold s0.
             rewrite (proj2 (Nat.eqb_neq _ _) Hne). simpl. rewrite ?andb_false_r, ?andb_false_l.
             rewrite ring_slot_phase_step_other by (unfold s0 in Hne; slia). reflexivity.
          -- unfold slot_tma_issued_count; fold s0.
             rewrite (proj2 (Nat.eqb_neq _ _) Hne), andb_false_r.
             destruct ((S pg <? total) && (s =? S pg mod R)); reflexivity.
          -- intros k _. unfold slot_is_raw_tma_active; fold s0.
             rewrite (proj2 (Nat.eqb_neq _ _) Hne), andb_false_r.
             destruct ((S pg <? total) && (s =? S pg mod R)); reflexivity.
          -- fold s0. rewrite (proj2 (Nat.eqb_neq _ _) Hne). destruct (S pg <? total), (pg <? total), (s =? S pg mod R); reflexivity.
      + eapply wgmma_op_ring_inv_frame; [| | | exact Hop]; try reflexivity.
        intros s [Hs _]. unfold st'. rewrite upd_slot_other by slia. reflexivity.
  Qed.

  (** Step Lemma 2: Environment [ActMbarTmaComplete m] step. *)
  Lemma wgmma_env_tma_step_ok :
    forall R total pg p_pc g c0_pc c1_pc st m mb,
      R >= 2 ->
      pg <= total -> g <= total ->
      (pg < total -> p_pc < 5) -> (pg = total -> p_pc = 0) ->
      (g < total -> (c0_pc <= 7 /\ c1_pc <= 6) \/ (8 <= c0_pc <= 12 /\ 7 <= c1_pc <= 11)) ->
      (g = total -> c0_pc <= 2 /\ c1_pc <= 2 /\ (c0_pc = 2 <-> c1_pc = 2)) ->
      es_n_roles st = 3 ->
      es_n_slots st = 3 * R + 6 ->
      es_role_threads st = wgmma_threads ->
      (forall mid, mid >= 2 * R -> es_mbars st mid = None) ->
      (forall s, s < R -> wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s) ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st ->
      wgmma_unfenced_inv R total g c0_pc c1_pc st ->
      es_mbars st m = Some mb ->
      mb_completed_tmas mb < mb_issued_tmas mb ->
      epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
      (forall st',
         epoch_step_outcome st (ActMbarTmaComplete m) = StepOk st' ->
         wgmma_conc_core R total st'
           [ (RoleProd,  prod_tail R total pg p_pc);
             (RoleCons0, cons0_tail R total g c0_pc);
             (RoleCons1, cons1_tail R total g c1_pc) ]).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc st m mb
           HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hmb Hlt_tma.
    assert (Hm_lt : m < R).
    { destruct (Nat.lt_ge_cases m R) as [Hlt | Hge]; [exact Hlt |].
      destruct (Nat.lt_ge_cases m (2 * R)) as [Hlt2 | Hge2].
      - destruct (Hraw (m - R) ltac:(slia)) as [fm [em [_ [Eem [_ [_ [_ [_ [_ [_ [_ [_ [_ [_
                 [_ [_ [_ [_ [_ [_ [_ [_ [_ [Em4 _]]]]]]]]]]]]]]]]]]]]]]]].
        replace (R + (m - R)) with m in Eem by slia.
        rewrite Hmb in Eem. inversion Eem; subst em. slia.
      - rewrite Hmb_hi in Hmb by exact Hge2. discriminate. }
    destruct (Hraw m Hm_lt) as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
               [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    rewrite Hmb in Efm. inversion Efm; subst fm.
    destruct Hcases as [[_ [_ [_ [D4 _]]]] | [ph [Hph1 [Hph2 [Hmb_st Hsl_st]]]]]; [slia|].
    destruct ((pg <? total) && (m =? pg mod R) && (p_pc =? 1)) eqn:Ep1.
    { destruct Hmb_st as [_ [_ [Mi _]]]. slia. }
    destruct Hmb_st as [Ma [Mi [Mc3 [Mci [Mtx [Mpsl Mpsl_hi]]]]]].
    assert (Htx_pos : exists tx', mb_pending_tx mb = S tx' /\ tx' = 3 - S (mb_completed_tmas mb)).
    { exists (3 - S (mb_completed_tmas mb)). slia. }
    destruct Htx_pos as [tx' [Htx_eq Htx_val]].
    assert (Hwf : act_wf st (ActMbarTmaComplete m) = true)
      by (apply (act_wf_of_layout _ _ 3 wgmma_threads Hnr Hth eq_refl); reflexivity).
    wgmma_wf_cbn Hwf. rewrite Hmb, Htx_eq.
    rewrite (proj2 (Nat.ltb_lt _ _) Hlt_tma).
    split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
    unfold mbar_maybe_complete. cbn [mb_arrived mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
    rewrite Ma, F1, F2, Nat.eqb_refl. cbn [andb].
    destruct (Nat.eq_dec tx' 0) as [Htx0 | Htx_nz].
    - (* 3rd TMA completion! Full mbarrier completes and releases all 3 raw slots! *)
      assert (Hmc2 : mb_completed_tmas mb = 2) by slia.
      assert (Hmi3 : mb_issued_tmas mb = 3).
      { unfold slot_tma_issued_count in Mi.
        destruct ((pg <? total) && (m =? pg mod R)); [| slia].
        destruct p_pc as [|[|[|[|[|?]]]]]; simpl in Mi; slia. }
      assert (Hnot_active : ~ (pg < total /\ m = pg mod R /\ 1 <= p_pc)).
      { intros [H1 [H2 H3]].
        unfold slot_tma_issued_count in Mi.
        rewrite (proj2 (Nat.ltb_lt _ _) H1), (proj2 (Nat.eqb_eq _ _) H2) in Mi.
        assert (Hp5 : p_pc < 5) by (apply Hppc_lt; exact H1).
        destruct p_pc as [|[|[|[|[|?]]]]]; simpl in Mi; slia. }
      rewrite Htx0, Hmc2, Hmi3. cbn [Nat.eqb andb].
      set (env_r := role_env st).
      set (env_e := S (rs_vc (es_roles st env_r) env_r)).
      set (cvc := vc_set env_r env_e (mb_phase_vc mb)).
      set (fm' := mk_mbar_record 1 RoleProd (mb_init_vc mb) (mb_fenced_init mb)
                    (S (mb_phase mb)) 0 0 0 0 vc_empty []
                    (fun p' => if p' =? mb_phase mb then Some cvc else mb_completed_vcs mb p')).
      set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) m fm').
      destruct (fold_left_tma_complete_slots m (mb_phase mb) env_r env_e (mb_phase_slots mb) st1)
        as [B1 [B2 [B3 [B4 [B5 Bsl]]]]].
      match type of B1 with es_n_roles ?F = _ => set (st' := F) in * end.
      match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
      exists pg, p_pc, g, c0_pc, c1_pc.
      split_conc; try reflexivity.
      + rewrite B1. exact Hnr.
      + rewrite B2. exact Hns.
      + rewrite B3. exact Hth.
      + intros mid Hmid. rewrite B5. unfold st1. rewrite upd_mbar_other by slia.
        apply Hmb_hi. exact Hmid.
      + intros s Hs.
        destruct (Nat.eq_dec s m) as [-> | Hne].
        * exists fm', em.
          assert (Hsl_m : forall k, k < 3 ->
                    es_slots st' (k * R + m) = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone).
          { intros k Hk.
            assert (Hact_t : slot_is_raw_tma_active R total pg p_pc m k = true).
            { unfold slot_is_raw_tma_active.
              destruct (Nat.ltb_spec pg total); destruct (Nat.eqb_spec m (pg mod R)); try reflexivity.
              destruct p_pc as [|[|[|[|[|?]]]]]; try reflexivity; exfalso; apply Hnot_active; auto; slia. }
            destruct (Bsl (k * R + m)) as [Bp _]. apply Bp.
            - apply Mpsl; [exact Hk | exact Hact_t].
            - unfold st1. cbn [es_slots upd_mbar upd_role set_unfenced].
              specialize (Hsl_st k Hk). rewrite Hact_t in Hsl_st. rewrite Hph2. exact Hsl_st. }
          assert (Hrc0 : es_roles st' RoleCons0 = es_roles st RoleCons0).
          { rewrite B4. unfold st1. cbn [es_roles upd_mbar].
            rewrite upd_role_other by (unfold env_r, role_env, RoleCons0; slia). reflexivity. }
          assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1).
          { rewrite B4. unfold st1. cbn [es_roles upd_mbar].
            rewrite upd_role_other by (unfold env_r, role_env, RoleCons1; slia). reflexivity. }
          rewrite !B5. unfold st1. rewrite upd_mbar_same, upd_mbar_other by slia.
          rewrite Hrc0, Hrc1.
          change (mb_phase fm') with (S (mb_phase mb)).
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- intros [H1 [H2 H3]]. pose proof (Oc0 (conj H1 (conj H2 H3))). slia.
          -- intros [H1 [H2 H3]]. pose proof (Oc1 (conj H1 (conj H2 H3))). slia.
          -- intros Hgt. exfalso. slia.
          -- intros Hgt. exfalso. slia.
          -- intros k Hk. rewrite (Hsl_m k Hk). simpl. unfold env_r, env_e, role_env.
             rewrite B1, B4. unfold st1. cbn [es_roles upd_mbar].
             rewrite upd_role_same. simpl. rewrite vc_set_same. split; [reflexivity | slia].
          -- left. split_conc; try reflexivity; try slia.
             ++ intros k Hk. rewrite (Hsl_m k Hk). reflexivity.
             ++ intros prev Hprev. assert (Heq_p : prev = ph) by slia. subst prev.
                exists cvc. split_and.
                ** simpl. rewrite Hph2, Nat.eqb_refl. reflexivity.
                ** intros k Hk. rewrite (Hsl_m k Hk). split; [reflexivity|].
                   cbn [slot_has_visible_writer sl_writer]. unfold vc_happens_after, cvc. rewrite vc_set_same. apply Nat.leb_refl.
                ** intros r re Hin. pose proof (Hsl_m 0 ltac:(slia)) as H0. rewrite Nat.mul_0_l, Nat.add_0_l in H0. rewrite H0 in Hin. inversion Hin.
                ** intros r re Hin. pose proof (Hsl_m 1 ltac:(slia)) as H1. rewrite Nat.mul_1_l in H1. rewrite H1 in Hin. inversion Hin.
                ** intros r re Hin. rewrite (Hsl_m 2 ltac:(slia)) in Hin. inversion Hin.
                ** intros Hmin. exfalso. slia.
                ** intros [H1 [H2 [H3 H4]]]. exfalso.
                   pose proof (Oc0 (conj H1 (conj H2 H3))).
                   assert (Hc0_v : cons0_arrived_cycles R total g c0_pc m = g / R).
                   { unfold cons0_arrived_cycles.
                     replace (7 <=? c0_pc) with false by (symmetry; apply Nat.leb_gt; slia).
                     rewrite andb_false_r, H2, ring_slot_phase_current by slia. slia. }
                   slia.
                ** intros [H1 [H2 [H3 H4]]]. exfalso.
                   pose proof (Oc1 (conj H1 (conj H2 H3))).
                   assert (Hc1_v : cons1_arrived_cycles R total g c1_pc m = g / R).
                   { unfold cons1_arrived_cycles.
                     replace (6 <=? c1_pc) with false by (symmetry; apply Nat.leb_gt; slia).
                     rewrite andb_false_r, H2, ring_slot_phase_current by slia. slia. }
                   slia.
        * (* s <> m *)
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- rewrite B1. reflexivity.
          -- rewrite B5. unfold st1. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- rewrite B5. unfold st1. rewrite upd_mbar_other by slia. reflexivity.
          -- intros k Hk. destruct (Bsl (k * R + s)) as [_ [Bn _]]. apply Bn.
             unfold st1. cbn [es_slots upd_mbar upd_role set_unfenced].
             destruct (Hraw s Hs) as [fms [ems [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_
                        [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hcs]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
             destruct Hcs as [[_ [_ [_ [_ [_ [_ [_ [Hown _]]]]]]]] | [phs [_ [_ [_ Hsl_s]]]]].
             ++ rewrite (Hown k Hk). discriminate.
             ++ specialize (Hsl_s k Hk).
                destruct (slot_is_raw_tma_active R total pg p_pc s k).
                ** rewrite Hsl_s. intro Heq; inversion Heq; contradiction.
                ** unfold slot_writable_by in Hsl_s. apply andb_prop in Hsl_s as [Hsl_s _].
                   apply andb_prop in Hsl_s as [Ho _].
                   destruct (sl_owner (es_slots st (k * R + s))); try discriminate.
          -- intros r Hr r'. rewrite B4. unfold st1. cbn [es_roles upd_mbar].
             destruct (Nat.eq_dec r env_r) as [-> | Hner].
             ++ rewrite upd_role_same. simpl. unfold vc_set, env_e.
                destruct (Nat.eqb_spec r' env_r) as [-> | _]; slia.
             ++ rewrite upd_role_other by exact Hner. slia.
      + eapply wgmma_op_ring_inv_frame; [| | | exact Hop].
        * rewrite B4. unfold st1. cbn [es_roles upd_mbar].
          rewrite upd_role_other by (unfold env_r, role_env, RoleCons0; slia). reflexivity.
        * rewrite B4. unfold st1. cbn [es_roles upd_mbar].
          rewrite upd_role_other by (unfold env_r, role_env, RoleCons1; slia). reflexivity.
        * intros s [Hs _]. destruct (Bsl s) as [_ [_ Bni]]. apply Bni.
          intro Hin. pose proof (Mpsl_hi s Hin). slia.
      + unf_tac Hunf.
    - (* Intermediate TMA completion (tx' > 0): mbarrier does NOT complete yet *)
      rewrite (proj2 (Nat.eqb_neq _ _) Htx_nz). simpl.
      set (fm' := mk_mbar_record 1 RoleProd (mb_init_vc mb) (mb_fenced_init mb)
                    (mb_phase mb) 1 tx' (mb_issued_tmas mb) (S (mb_completed_tmas mb))
                    (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb)).
      set (st' := upd_mbar st m fm').
      exists pg, p_pc, g, c0_pc, c1_pc.
      split_conc; try reflexivity.
      + intros mid Hmid. unfold st'. rewrite upd_mbar_other by slia. apply Hmb_hi. exact Hmid.
      + intros s Hs.
        destruct (Nat.eq_dec s m) as [-> | Hne].
        * exists fm', em.
          unfold st'. rewrite upd_mbar_same, upd_mbar_other by slia.
          split_conc; try reflexivity.
          -- unfold mbar_visible_to in Fv0 |- *. rewrite F2 in Fv0. simpl in Fv0 |- *. exact Fv0.
          -- unfold mbar_visible_to in Fv1 |- *. rewrite F2 in Fv1. simpl in Fv1 |- *. exact Fv1.
          -- right. exists ph. split_conc.
             rewrite Ep1. simpl. split_conc; try reflexivity; try slia.
        * eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := c0_pc) (c1_pc := c1_pc);
            try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
            try (intros [A [B [C D]]]; repeat split; auto).
          -- unfold st'. rewrite upd_mbar_other by exact Hne. reflexivity.
          -- unfold st'. rewrite upd_mbar_other by slia. reflexivity.
  Qed.

  (** Monotonicity helper for [wgmma_op_ring_inv] when only Consumer VCs increase
      and all operand slots [3 * R .. 3 * R + 5] and WGMMA role fields are untouched. *)
  Lemma wgmma_op_ring_inv_vc_mono :
    forall R total g c0_pc c1_pc c0_pc' c1_pc' st st',
      g < total ->
      ((c0_pc' <= 3 /\ c0_pc <= 3 /\ c1_pc' = c1_pc) \/
       (c0_pc' = c0_pc /\ c1_pc' <= 3 /\ c1_pc <= 3) \/
       (c0_pc' = 7 /\ c0_pc = 6 /\ c1_pc' = c1_pc) \/
       (c0_pc' = c0_pc /\ c1_pc' = 6 /\ c1_pc = 5)) ->
      rs_wgmma_pending_smem (es_roles st' RoleCons0) = rs_wgmma_pending_smem (es_roles st RoleCons0) ->
      rs_wgmma_pending_smem (es_roles st' RoleCons1) = rs_wgmma_pending_smem (es_roles st RoleCons1) ->
      rs_wgmma_pending_regs (es_roles st' RoleCons0) = rs_wgmma_pending_regs (es_roles st RoleCons0) ->
      rs_wgmma_pending_regs (es_roles st' RoleCons1) = rs_wgmma_pending_regs (es_roles st RoleCons1) ->
      rs_wgmma_touched_regs (es_roles st' RoleCons0) = rs_wgmma_touched_regs (es_roles st RoleCons0) ->
      rs_wgmma_touched_regs (es_roles st' RoleCons1) = rs_wgmma_touched_regs (es_roles st RoleCons1) ->
      rs_wgmma_queue (es_roles st' RoleCons0) = rs_wgmma_queue (es_roles st RoleCons0) ->
      rs_wgmma_queue (es_roles st' RoleCons1) = rs_wgmma_queue (es_roles st RoleCons1) ->
      (forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r') ->
      (forall r', rs_vc (es_roles st RoleCons1) r' <= rs_vc (es_roles st' RoleCons1) r') ->
      (forall s, 3 * R <= s < 3 * R + 6 -> es_slots st' s = es_slots st s) ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st ->
      wgmma_op_ring_inv R total g c0_pc' c1_pc' st'.
  Proof.
    intros R total g c0_pc c1_pc c0_pc' c1_pc' st st' Hg Hpc
           Hps0 Hps1 Hpr0 Hpr1 Htr0 Htr1 Hq0 Hq1 Hvc0 Hvc1 Hsl Hop.
    unfold wgmma_op_ring_inv in *. cbv zeta in Hop |- *.
    set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
    assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; lia).
    assert (Hpoth : p_oth < 2) by (unfold p_oth; lia).
    assert (Hs0 : es_slots st' (3 * R + p_cur) = es_slots st (3 * R + p_cur)) by (apply Hsl; lia).
    assert (Hs1 : es_slots st' (3 * R + 2 + p_cur) = es_slots st (3 * R + 2 + p_cur)) by (apply Hsl; lia).
    assert (Hs2 : es_slots st' (3 * R + 4 + p_cur) = es_slots st (3 * R + 4 + p_cur)) by (apply Hsl; lia).
    assert (Ho0 : es_slots st' (3 * R + p_oth) = es_slots st (3 * R + p_oth)) by (apply Hsl; lia).
    assert (Ho1 : es_slots st' (3 * R + 2 + p_oth) = es_slots st (3 * R + 2 + p_oth)) by (apply Hsl; lia).
    assert (Ho2 : es_slots st' (3 * R + 4 + p_oth) = es_slots st (3 * R + 4 + p_oth)) by (apply Hsl; lia).
    destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
    rewrite (proj2 (Nat.ltb_lt _ _) Hg) in P1, P2, P3, P4, P7, P8 |- *.
    rewrite Hps0, Hps1, Hpr0, Hpr1, Htr0, Htr1, Hq0, Hq1, Hs0, Hs1, Hs2, Ho0, Ho1, Ho2.
    assert (Hvcj : forall r', vc_join (rs_vc (es_roles st RoleCons0)) (rs_vc (es_roles st RoleCons1)) r' <=
                              vc_join (rs_vc (es_roles st' RoleCons0)) (rs_vc (es_roles st' RoleCons1)) r').
    { intros r'. unfold vc_join. specialize (Hvc0 r'). specialize (Hvc1 r'). lia. }
    assert (Hpc_eq :
      (c0_pc' =? 10) = (c0_pc =? 10) /\ (c1_pc' =? 9) = (c1_pc =? 9) /\
      (c0_pc' <=? 10) = (c0_pc <=? 10) /\ (c1_pc' <=? 9) = (c1_pc <=? 9) /\
      (c0_pc' =? 11) = (c0_pc =? 11) /\ (c1_pc' =? 10) = (c1_pc =? 10) /\
      (6 <=? c0_pc') = (6 <=? c0_pc) /\ (5 <=? c1_pc') = (5 <=? c1_pc) /\
      (c0_pc' <=? 9) = (c0_pc <=? 9) /\ (c1_pc' <=? 8) = (c1_pc <=? 8) /\
      (c0_pc' =? 12) = (c0_pc =? 12) /\ (c1_pc' =? 11) = (c1_pc =? 11)).
    { destruct Hpc as [[? [? ->]] | [[-> [? ?]] | [[-> [-> ->]] | [-> [-> ->]]]]];
        split_and; try reflexivity;
        repeat match goal with
               | |- context [?a =? ?b] => rewrite (proj2 (Nat.eqb_neq a b)) by lia
               | |- context [?a <=? ?b] =>
                   first [ rewrite (proj2 (Nat.leb_le a b)) by lia | rewrite (proj2 (Nat.leb_gt a b)) by lia ]
               end;
        reflexivity. }
    destruct Hpc_eq as [E1 [E2 [E3 [E4 [E5 [E6 [E7 [E8 [E9 [E10 [E11 E12]]]]]]]]]]].
    rewrite E1, E2, E3, E4, E5, E6.
    split_and; try assumption.
    intros _. destruct (Hgt Hg) as [A0 [A1 [B0 [G0 Gpos]]]].
    split_and.
    - intros Hle7.
      assert (Hle7_o : c0_pc <= 7) by lia.
      destruct (A0 Hle7_o) as [W0 [W1 [R0 R1]]].
      split_and.
      + intros H3. eapply slot_writable_mono; [exact Hvc0 | apply W0; lia].
      + intros H4. eapply slot_writable_mono; [exact Hvc0 | apply W1; lia].
      + intros H4. destruct (R0 ltac:(lia)) as [X1 [X2 [[we [Xw Hha]] X3]]].
        rewrite E7. split_and; try assumption. exists we. split; [exact Xw | eapply vc_happens_after_mono; [exact Hvc0 | exact Hha]].
      + intros H5. destruct (R1 ltac:(lia)) as [X1 [X2 [[we [Xw Hha]] X3]]].
        rewrite E7. split_and; try assumption. exists we. split; [exact Xw | eapply vc_happens_after_mono; [exact Hvc0 | exact Hha]].
    - intros Hle6.
      assert (Hle6_o : c1_pc <= 6) by lia.
      destruct (A1 Hle6_o) as [W0 R0].
      split_and.
      + intros H3. eapply slot_writable_mono; [exact Hvc1 | apply W0; lia].
      + intros H4. destruct (R0 ltac:(lia)) as [X1 [X2 [[we [Xw Hha]] X3]]].
        rewrite E8. split_and; try assumption. exists we. split; [exact Xw | eapply vc_happens_after_mono; [exact Hvc1 | exact Hha]].
    - intros Hge8.
      assert (Hge8_o : 8 <= c0_pc) by lia.
      destruct (B0 Hge8_o) as [Px0 [Px1 [Px2 [Rr0 [Rr1 [Rr2 [V0 [V1 [V2 [V3 [O0 [O1 O2]]]]]]]]]]]].
      rewrite E9, E10. split_and; try assumption.
      + eapply slot_has_visible_writer_mono; [exact Hvc0 | exact V0].
      + eapply slot_has_visible_writer_mono; [exact Hvc0 | exact V1].
      + eapply slot_has_visible_writer_mono; [exact Hvc1 | exact V2].
      + eapply slot_has_visible_writer_mono; [exact Hvc1 | exact V3].
    - intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
      split_and; eapply slot_writable_mono; [exact Hvc0 | exact X1 | exact Hvc0 | exact X2 | exact Hvc1 | exact X3].
    - intros Hgp. destruct (Gpos Hgp) as [W0 [W1 [W2 [Rd0 [Rd1 [Rd2 [O0 [O1 [O2 [Px0 [Px1 Px2]]]]]]]]]]].
      rewrite E11, E12. split_and; try assumption.
      + eapply slot_writer_hb_mono; [exact Hvc0 | exact W0].
      + eapply slot_writer_hb_mono; [exact Hvc0 | exact W1].
      + eapply slot_writer_hb_mono; [exact Hvc1 | exact W2].
      + intros r re Hin. eapply vc_happens_after_mono; [exact Hvc0 | apply Rd0; exact Hin].
      + intros r re Hin. eapply vc_happens_after_mono; [exact Hvc1 | apply Rd1; exact Hin].
      + intros r re Hin. eapply vc_happens_after_mono; [exact Hvcj | apply Rd2; exact Hin].
  Qed.

  (** Helper: [ActBarSync 1 [RoleCons0; RoleCons1] 256] specification. *)
  Lemma wgmma_bar_sync_2_spec : forall st,
    es_n_roles st = 3 ->
    es_role_threads st = wgmma_threads ->
    (es_bars st 1 = None \/ es_bars st 1 = Some ([RoleCons0; RoleCons1], 256)) ->
    exists st' merged,
      epoch_step_outcome st (ActBarSync 1 [RoleCons0; RoleCons1] 256) = StepOk st' /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\
      es_roles st' RoleProd = es_roles st RoleProd /\
      es_roles st' 3 = es_roles st 3 /\
      es_roles st' RoleCons0 = set_role_vc (es_roles st RoleCons0) merged /\
      es_roles st' RoleCons1 = set_role_vc (es_roles st RoleCons1) merged /\
      (forall r', rs_vc (es_roles st RoleCons0) r' <= merged r') /\
      (forall r', rs_vc (es_roles st RoleCons1) r' <= merged r') /\
      (forall r', vc_join (rs_vc (es_roles st RoleCons0)) (rs_vc (es_roles st RoleCons1)) r' <= merged r').
  Proof.
    intros st Hnr Hth Hb1.
    pose proof (wgmma_act_wf_bar1 st Hnr Hth) as Hwf.
    wgmma_wf_cbn Hwf. unfold bar_ok, bar_bind.
    destruct Hb1 as [Hb1 | Hb1]; rewrite Hb1; [|rewrite bar_rec_matches_refl]; cbn [fold_left].
    all: eexists _, _; split_and; try reflexivity;
      try (unfold upd_role, set_role_vc; simpl; reflexivity);
      intros r'; unfold vc_join, vc_empty, upd_role, upd_bar, set_role_vc, vc_inc, vc_set, RoleCons0, RoleCons1; simpl;
      repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); subst end; lia.
  Qed.

  (** Step Lemma 5: Synchronous [ActBarSync 1 [RoleCons0; RoleCons1] 256] step. *)
  Lemma wgmma_bar_step_ok :
    forall R total pg p_pc g c0_pc c1_pc st,
      R >= 2 ->
      pg <= total -> g <= total ->
      (pg < total -> p_pc < 5) -> (pg = total -> p_pc = 0) ->
      (g < total -> (c0_pc <= 7 /\ c1_pc <= 6) \/ (8 <= c0_pc <= 12 /\ 7 <= c1_pc <= 11)) ->
      (g = total -> c0_pc <= 2 /\ c1_pc <= 2 /\ (c0_pc = 2 <-> c1_pc = 2)) ->
      es_n_roles st = 3 ->
      es_n_slots st = 3 * R + 6 ->
      es_role_threads st = wgmma_threads ->
      (forall mid, mid >= 2 * R -> es_mbars st mid = None) ->
      (forall s, s < R -> wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s) ->
      wgmma_op_ring_inv R total g c0_pc c1_pc st ->
      wgmma_unfenced_inv R total g c0_pc c1_pc st ->
      (es_bars st 1 = None \/ es_bars st 1 = Some ([RoleCons0; RoleCons1], 256)) ->
      (exists t0, cons0_tail R total g c0_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t0) ->
      (exists t1, cons1_tail R total g c1_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t1) ->
      epoch_step_outcome st (ActBarSync 1 [RoleCons0; RoleCons1] 256) <> StepErr /\
      (forall st' t0 t1,
         cons0_tail R total g c0_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t0 ->
         cons1_tail R total g c1_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t1 ->
         epoch_step_outcome st (ActBarSync 1 [RoleCons0; RoleCons1] 256) = StepOk st' ->
         wgmma_conc_core R total st'
           [ (RoleProd,  prod_tail R total pg p_pc);
             (RoleCons0, t0);
             (RoleCons1, t1) ]).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc st
           HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hb1 [t0_ex Ht0_ex] [t1_ex Ht1_ex].
    destruct (wgmma_bar_sync_2_spec st Hnr Hth Hb1) as [st1 [merged [Hstep [Bnr [Bns [Bth [Bsl [Bmb [Bun [Brp [Br3 [Brc0 [Brc1 [Hle0 [Hle1 Hlej]]]]]]]]]]]]]]].
    rewrite Hstep. split; [discriminate|].
    intros st' t0 t1 Ht0 Ht1 Hok; inversion Hok; subst st'; clear Hok.
    assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st1 r) r').
    { intros [|[|[|[|?]]]] Hr r'; try slia.
      - change 0 with RoleProd. rewrite Brp. slia.
      - change 1 with RoleCons0. rewrite Brc0. simpl. apply Hle0.
      - change 2 with RoleCons1. rewrite Brc1. simpl. apply Hle1.
      - rewrite Br3. slia. }
    destruct (Nat.eq_dec g total) as [Heqg | Hneqg].
    - (* Drain barrier: g = total, c0_pc = 1, c1_pc = 1 -> (2, 2) *)
      subst g. destruct (Hg_eq eq_refl) as [Hc0le [Hc1le Hiff]].
      unfold cons0_tail in Ht0; rewrite Nat.ltb_irrefl in Ht0.
      unfold cons1_tail in Ht1; rewrite Nat.ltb_irrefl in Ht1.
      destruct c0_pc as [|[|[|?]]]; try discriminate; try slia.
      destruct c1_pc as [|[|[|?]]]; try discriminate; try slia.
      simpl in Ht0, Ht1. inversion Ht0; subst t0. inversion Ht1; subst t1.
      exists pg, p_pc, total, 2, 2.
      split_conc; try (intros Hc; exfalso; slia);
        try (intros _; split_and; try slia; split; intros; slia).
      + unfold cons0_tail, cons1_tail. rewrite Nat.ltb_irrefl. reflexivity.
      + rewrite Bnr; exact Hnr.
      + rewrite Bns; exact Hns.
      + rewrite Bth; exact Hth.
      + intros mid Hmid. rewrite Bmb. apply Hmb_hi. exact Hmid.
      + intros s Hs.
        eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := total) (c0_pc := 1) (c1_pc := 1);
          try slia; try reflexivity; try (rewrite Bnr; reflexivity); try (rewrite Bmb; reflexivity);
          try (intros; rewrite Bsl; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
          try (intros [Hlt _]; exfalso; slia).
      + unfold wgmma_op_ring_inv in Hop |- *.
        destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 _]]]]]]]].
        rewrite Nat.ltb_irrefl in P1, P2, P3, P4, P7, P8 |- *. rewrite Brc0, Brc1.
        simpl in *. split_and; try assumption; try (intros Hc; exfalso; slia).
      + unf_tac Hunf.
    - (* In-loop barrier: g < total *)
      assert (Hg_lt' : g < total) by slia.
      unfold cons0_tail in Ht0; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in Ht0.
      unfold cons1_tail in Ht1; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in Ht1.
      destruct (Hg_lt Hg_lt') as [[Hc0le Hc1le] | [[Hc0_lo Hc0_hi] [Hc1_lo Hc1_hi]]].
      + (* 1st BarSync: c0_pc = 7, c1_pc = 6 -> (8, 7) *)
        destruct c0_pc as [|[|[|[|[|[|[|[|?]]]]]]]]; try discriminate; try slia.
        destruct c1_pc as [|[|[|[|[|[|[|?]]]]]]]; try discriminate; try slia.
        simpl in Ht0, Ht1. inversion Ht0; subst t0. inversion Ht1; subst t1.
        exists pg, p_pc, g, 8, 7.
        split_conc; try (intros Hc; exfalso; slia); try (intros _; right; slia).
        * f_equal; f_equal; f_equal;
            [unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity
            | f_equal; f_equal; unfold cons1_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity].
        * rewrite Bnr; exact Hnr.
        * rewrite Bns; exact Hns.
        * rewrite Bth; exact Hth.
        * intros mid Hmid. rewrite Bmb. apply Hmb_hi. exact Hmid.
        * intros s Hs.
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 7) (c1_pc := 6);
            try slia; try reflexivity; try (rewrite Bnr; reflexivity); try (rewrite Bmb; reflexivity);
            try (intros; rewrite Bsl; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
            try (intros [_ [_ [_ Hc]]]; exfalso; slia).
        * (* wgmma_op_ring_inv transitions Phase A (7, 6) -> Phase B (8, 7)! *)
          unfold wgmma_op_ring_inv in Hop |- *. cbv zeta in Hop |- *.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8 |- *.
          rewrite Brc0, Brc1, Bsl. simpl in *.
          split_and; try assumption.
          intros _. destruct (Hgt Hg_lt') as [A0 [A1 [_ [G0 Gpos]]]].
          destruct (A0 ltac:(slia)) as [_ [_ [R0 R1]]].
          destruct (R0 ltac:(slia)) as [Ao0 [Ar0 [[we0 [Hw0 Hha0]] Apx0]]].
          destruct (R1 ltac:(slia)) as [Bo0 [Br0 [[weB [HwB HhaB]] Bpx0]]].
          destruct (A1 ltac:(slia)) as [_ R1a].
          destruct (R1a ltac:(slia)) as [Ao1 [Ar1 [[we1 [Hw1 Hha1]] Apx1]]].
          simpl in Apx0, Bpx0, Apx1.
          split_and; try (intros Hc; exfalso; slia).
          -- intros _. split_and; try assumption; try reflexivity.
             ++ unfold slot_has_visible_writer. rewrite Hw0. eapply vc_happens_after_mono; [exact Hle0 | exact Hha0].
             ++ unfold slot_has_visible_writer. rewrite HwB. eapply vc_happens_after_mono; [exact Hle0 | exact HhaB].
             ++ unfold slot_has_visible_writer. rewrite Hw1. eapply vc_happens_after_mono; [exact Hle1 | exact Hha1].
             ++ unfold slot_has_visible_writer. rewrite HwB. eapply vc_happens_after_mono; [exact Hle0 | exact HhaB].
          -- intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
             split_and; eapply slot_writable_mono; [exact Hle0 | exact X1 | exact Hle0 | exact X2 | exact Hle1 | exact X3].
          -- intros Hgp. destruct (Gpos Hgp) as [W0 [W1 [W2 [Rd0 [Rd1 [Rd2 [O0 [O1 [O2 [Px0 [Px1 Px2]]]]]]]]]]].
             split_and; try assumption.
             ++ eapply slot_writer_hb_mono; [exact Hle0 | exact W0].
             ++ eapply slot_writer_hb_mono; [exact Hle0 | exact W1].
             ++ eapply slot_writer_hb_mono; [exact Hle1 | exact W2].
             ++ intros r re Hin. eapply vc_happens_after_mono; [exact Hle0 | apply Rd0; exact Hin].
             ++ intros r re Hin. eapply vc_happens_after_mono; [exact Hle1 | apply Rd1; exact Hin].
             ++ intros r re Hin. eapply vc_happens_after_mono; [| apply Rd2; exact Hin].
                intros r'. unfold vc_join. specialize (Hlej r'). unfold vc_join in Hlej. slia.
        * unf_tac Hunf.
      + (* 2nd BarSync: c0_pc = 12, c1_pc = 11 -> (S g, 0, 0)! *)
        destruct c0_pc as [|[|[|[|[|[|[|[|[|[|[|[|[|?]]]]]]]]]]]]]; try discriminate; try slia.
        destruct c1_pc as [|[|[|[|[|[|[|[|[|[|[|[|?]]]]]]]]]]]]; try discriminate; try slia.
        simpl in Ht0, Ht1. inversion Ht0; subst t0. inversion Ht1; subst t1.
        assert (Ht0_wrap : flat_map (cons0_chunk_acts R) (seq (S g) (total - S g)) ++ cons0_drain_acts =
                           cons0_tail R total (S g) 0).
        { unfold cons0_tail. destruct (Nat.ltb_spec (S g) total) as [Hlt | Hge].
          - rewrite flat_map_seq_split by slia.
            replace (total - S g - 1) with (total - S (S g)) by slia.
            rewrite app_assoc. reflexivity.
          - replace (total - S g) with 0 by slia. reflexivity. }
        assert (Ht1_wrap : flat_map (cons1_chunk_acts R) (seq (S g) (total - S g)) ++ cons1_drain_acts =
                           cons1_tail R total (S g) 0).
        { unfold cons1_tail. destruct (Nat.ltb_spec (S g) total) as [Hlt | Hge].
          - rewrite flat_map_seq_split by slia.
            replace (total - S g - 1) with (total - S (S g)) by slia.
            rewrite app_assoc. reflexivity.
          - replace (total - S g) with 0 by slia. reflexivity. }
        exists pg, p_pc, (S g), 0, 0.
        split_conc.
        * intros _. left. slia.
        * intros _. split_and; slia.
        * rewrite Ht0_wrap, Ht1_wrap. reflexivity.
        * rewrite Bnr; exact Hnr.
        * rewrite Bns; exact Hns.
        * rewrite Bth; exact Hth.
        * intros mid Hmid. rewrite Bmb. apply Hmb_hi. exact Hmid.
        * intros s Hs.
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 12) (c1_pc := 11);
            try slia; try reflexivity; try (rewrite Bnr; reflexivity); try (rewrite Bmb; reflexivity);
            try (intros; rewrite Bsl; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
            try (intros [_ [_ [Hc _]]]; exfalso; slia).
          -- unfold cons0_arrived_cycles. rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'). simpl. rewrite !andb_false_r. simpl.
             destruct (Nat.eq_dec s (g mod R)) as [-> | Hne].
             ++ rewrite Nat.eqb_refl, ring_slot_phase_step_same, ring_slot_phase_current by slia. simpl. slia.
             ++ rewrite (proj2 (Nat.eqb_neq _ _) Hne), ring_slot_phase_step_other by slia. simpl. slia.
          -- unfold cons1_arrived_cycles. rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'). simpl. rewrite !andb_false_r. simpl.
             destruct (Nat.eq_dec s (g mod R)) as [-> | Hne].
             ++ rewrite Nat.eqb_refl, ring_slot_phase_step_same, ring_slot_phase_current by slia. simpl. slia.
             ++ rewrite (proj2 (Nat.eqb_neq _ _) Hne), ring_slot_phase_step_other by slia. simpl. slia.
        * (* wgmma_op_ring_inv flips ping-pong buffers p_cur <-> p_oth at (S g, 0, 0)! *)
          unfold wgmma_op_ring_inv in Hop |- *. cbv zeta in Hop |- *.
          assert (Hmod_flip : S g mod 2 = 1 - g mod 2).
          { rewrite <- Nat.add_1_r, Nat.Div0.add_mod by slia.
            pose proof (Nat.mod_upper_bound g 2 ltac:(slia)).
            destruct (g mod 2) as [|[|?]]; try slia; reflexivity. }
          assert (Hoth_flip : 1 - (1 - g mod 2) = g mod 2) by (pose proof (Nat.mod_upper_bound g 2 ltac:(slia)); slia).
          rewrite Hmod_flip, Hoth_flip.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8.
          rewrite Brc0, Brc1, Bsl. simpl in *.
          destruct (Hgt Hg_lt') as [_ [_ [B0 [G0 Gpos]]]].
          rewrite P1, P2, P3, P4, P5, P6.
          split_and; try assumption;
            try (destruct (S g <? total); reflexivity).
          -- destruct (S g <? total); exact P7.
          -- destruct (S g <? total); exact P8.
          -- intros Hsg_lt.
             destruct (B0 ltac:(slia)) as [Px0 [Px1 [Px2 [Rr0 [Rr1 [Rr2 [V0 [V1 [V2 [V3 [O0 [O1 O2]]]]]]]]]]]].
             simpl in O0, O1, O2.
             split_and; try (intros Hc; exfalso; slia).
             ++ intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz].
                   --- destruct (G0 Hg0) as [W0 _]. eapply slot_writable_mono; [exact Hle0 | exact W0].
                   --- destruct (Gpos ltac:(slia)) as [W0 [_ [_ [Rd0 [_ [_ [Oo0 _]]]]]]].
                       simpl in Oo0. unfold slot_writable_by. rewrite Oo0. simpl.
                       rewrite (slot_writer_hb_mono _ _ _ Hle0 W0). cbn [andb].
                       unfold slot_readers_happen_before. apply forallb_forall.
                       intros [r re] Hin. eapply vc_happens_after_mono; [exact Hle0 | apply Rd0; exact Hin].
                ** intros _. destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz].
                   --- destruct (G0 Hg0) as [_ [W1 _]]. eapply slot_writable_mono; [exact Hle0 | exact W1].
                   --- destruct (Gpos ltac:(slia)) as [_ [W1 [_ [_ [_ [Rd2 [_ [_ [Oo2 _]]]]]]]]].
                       simpl in Oo2. unfold slot_writable_by. rewrite Oo2. simpl.
                       rewrite (slot_writer_hb_mono _ _ _ Hle0 W1). cbn [andb].
                       unfold slot_readers_happen_before. apply forallb_forall.
                       intros [r re] Hin. eapply vc_happens_after_mono; [exact Hlej | apply Rd2; exact Hin].
             ++ intros _. split_and; try (intros Hc; exfalso; slia).
                intros _. destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz].
                ** destruct (G0 Hg0) as [_ [_ W2]]. eapply slot_writable_mono; [exact Hle1 | exact W2].
                ** destruct (Gpos ltac:(slia)) as [_ [_ [W2 [_ [Rd1 [_ [_ [Oo1 _]]]]]]]].
                   simpl in Oo1. unfold slot_writable_by. rewrite Oo1. simpl.
                   rewrite (slot_writer_hb_mono _ _ _ Hle1 W2). cbn [andb].
                   unfold slot_readers_happen_before. apply forallb_forall.
                   intros [r re] Hin. eapply vc_happens_after_mono; [exact Hle1 | apply Rd1; exact Hin].
             ++ intros _. split_and; try assumption.
                ** eapply slot_writer_hb_mono; [exact Hle0 | apply slot_visible_to_hb; exact V0].
                ** eapply slot_writer_hb_mono; [exact Hle0 | apply slot_visible_to_hb; exact V1].
                ** eapply slot_writer_hb_mono; [exact Hle1 | apply slot_visible_to_hb; exact V2].
                ** intros r re Hin. rewrite Rr0 in Hin. inversion Hin.
                ** intros r re Hin. rewrite Rr1 in Hin. inversion Hin.
                ** intros r re Hin. rewrite Rr2 in Hin. inversion Hin.
        * unf_tac Hunf.
  Qed.

End WgmmaTwoRingConcurrentProof.

(** The [wgmma_unfenced_inv] obligation of a step that leaves [es_unfenced] alone. *)
Ltac unf_tac Hunf :=
  apply (wgmma_unfenced_inv_same _ _ _ _ _ _ Hunf);
  [ first [ reflexivity | assumption | etransitivity; [apply es_unfenced_fold_tma | reflexivity] ]
  | intros ? ?; first [ split; [reflexivity | lia] | exfalso; lia ]
  | intros ? ?; first [ split; [reflexivity | lia] | exfalso; lia ] ].

(** In the [fence.proxy.async] step: [F1] is [fence_proxy_async_fold_spec]'s fact on the fold [st0]; the stepped state
    is [st' := set_unfenced st0 l]. Restate the fold facts on [st'] (same projections). *)
Ltac fence_state_set F1 :=
  match type of F1 with es_n_roles ?F0 = _ =>
  match goal with |- context [set_unfenced ?F ?l] =>
    set (st' := set_unfenced F l);
    change (es_n_roles F0) with (es_n_roles st') in *;
    change (es_n_slots F0) with (es_n_slots st') in *;
    change (es_role_threads F0) with (es_role_threads st') in *;
    change (es_roles F0) with (es_roles st') in *;
    change (es_slots F0) with (es_slots st') in *;
    change (es_mbars F0) with (es_mbars st') in *;
    change (es_bars F0) with (es_bars st') in *;
    change (es_mbar_ids F0) with (es_mbar_ids st') in *
  end end.

(** Section-local tactics re-exported for client files. *)
Ltac wgmma_drain_side :=
  match goal with
  | H : wgmma_drain_inv ?X |- wgmma_role_drain ?r _ =>
      let Hr := fresh "Hr" in
      pose proof (H r) as Hr; unfold wgmma_role_drain, RoleProd in *; cbn in *;
      first [ exact Hr | intuition congruence ]
  end.

Ltac wgmma_drain_tac :=
  repeat first
    [ assumption
    | apply wgmma_drain_upd_slot
    | apply wgmma_drain_upd_mbar
    | apply wgmma_drain_upd_bar
    | apply wgmma_drain_upd_role; [| wgmma_drain_side]
    | apply wgmma_drain_fold;
        [ let acc := fresh "acc" in let x := fresh "x" in let Ha := fresh "Ha" in
          intros acc x Ha; cbv beta zeta;
          repeat match goal with
                 | |- context [if ?c then _ else _] => destruct c
                 | |- context [match ?e with _ => _ end] => destruct e
                 end;
          wgmma_drain_tac
        | ] ].


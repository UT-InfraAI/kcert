(** * End-to-End Composite Soundness Theorems (v2.1)

    Re-exports both validated composite async protocol patterns and proves the
    top-level concurrent interleaving soundness theorem for [WgmmaTwoRing]:

    1. [CpAsyncRing] ([AsyncCpAsyncRing.v]):
       2 representative SPMD roles ([RoleT0], [RoleT1], 64 threads each), real
       [AsyncFor] + [AsyncBranchIf] + [wait_group (STAGES - 3)] + full-CTA
       [AsyncBarrier 0], universal [cp_async_ring_no_err], and missing-barrier
       counterexample [cex_cp_async_ring_missing_barrier].

    2. [WgmmaTwoRing] ([AsyncWgmmaTwoRingBase.v], [AsyncWgmmaTwoRingCons0.v],
       [AsyncWgmmaTwoRingCons1.v]):
       Role split OUTSIDE the loop (Producer [RoleProd], a 128-thread
       warpgroup whose elected thread runs its own [AsyncFor] using [try_wait.parity 1] on fresh phase [0]
       directly; Consumers [RoleCons0] and [RoleCons1] with 128 threads each
       running their own [AsyncFor] reading own A half + all of B, arriving
       [128 + 128 = 256] on [empty_mbar], [fence.proxy.async], named
       [bar.sync 1, 256], [wgmma.fence] + [wgmma.mma_async] + [commit] +
       [wait_group 1] + named [bar.sync 1, 256], and final [wait_group 0]).
       Proves universal [wgmma_two_ring_concurrent_no_err] under
       [exec_concurrent] (via the inductive-invariant lemma
       [wgmma_conc_inv_step]), its chunk-count restatement
       [wgmma_persistent_tiles_concurrent_no_err] (no tile boundary is
       modelled), and [wgmma_init_conc_inv]: for every [R >= 2],
       [async_check] accepts [wgmma_init_stmt R] with a single final state
       satisfying the initial invariant (symbolic in [R]; the [R = 3] facts
       are corollaries).  Program-level projection, progress and termination
       are in [AsyncWgmmaProgram.v]. *)

From Stdlib Require Import Arith Bool List Lia String ZArith.
From Kcert.Spec.machine Require Export EpochState EpochStep.
From Kcert.Analyses.staged Require Export
  NvvmOps AsyncProtocolChecker
  AsyncCpAsyncRing AsyncWgmmaTwoRingBase
  AsyncWgmmaTwoRingCons0 AsyncWgmmaTwoRingCons1.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section WgmmaTwoRingTopLevel.

  (** Helper: in [wgmma_conc_inv], any non-empty [all_at_barrier b participants pcs]
      must be [b = 1] and [participants = [RoleCons0; RoleCons1]]. *)
  Lemma wgmma_all_at_barrier_shape :
    forall R total pg p_pc g c0_pc c1_pc b participants threads,
      participants <> [] ->
      all_at_barrier b participants threads
        [ (RoleProd,  prod_tail R total pg p_pc);
          (RoleCons0, cons0_tail R total g c0_pc);
          (RoleCons1, cons1_tail R total g c1_pc) ] ->
      b = 1 /\ participants = [RoleCons0; RoleCons1] /\ threads = 256 /\
      (exists t0, cons0_tail R total g c0_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t0) /\
      (exists t1, cons1_tail R total g c1_pc = ActBarSync 1 [RoleCons0; RoleCons1] 256 :: t1).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc b participants threads Hne Hall.
    destruct participants as [|r0 rest]; [contradiction|].
    pose proof (Hall r0 (or_introl eq_refl)) as [tail0 Hlk0].
    cbn [lookup_pc] in Hlk0.
    destruct (Nat.eqb_spec RoleProd r0) as [<- | Hn0].
    - (* RoleProd never executes ActBarSync! *)
      inversion Hlk0 as [Hp].
      unfold prod_tail in Hp.
      destruct (pg <? total); [| discriminate].
      destruct p_pc as [|[|[|[|[|n]]]]]; simpl in Hp; try discriminate.
      rewrite skipn_nil in Hp; simpl in Hp.
      assert (Hin : In (ActBarSync b (RoleProd :: rest) threads) (flat_map (prod_chunk_acts R) (seq (S pg) (total - S pg))))
        by (rewrite Hp; left; reflexivity).
      apply in_flat_map in Hin as [k [_ Hk]].
      unfold prod_chunk_acts in Hk; simpl in Hk.
      destruct Hk as [Hc|[Hc|[Hc|[Hc|[Hc|[]]]]]]; discriminate.
    - destruct (Nat.eqb_spec RoleCons0 r0) as [<- | Hn1].
      + inversion Hlk0 as [Hc0].
        assert (Hshape : b = 1 /\ RoleCons0 :: rest = [RoleCons0; RoleCons1] /\ threads = 256).
        { unfold cons0_tail in Hc0.
          destruct (g <? total).
          - destruct c0_pc as [|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]; simpl in Hc0;
              try (inversion Hc0; split_and; reflexivity); try discriminate.
            rewrite skipn_nil in Hc0; simpl in Hc0.
            assert (Hin : In (ActBarSync b (RoleCons0 :: rest) threads)
                            (flat_map (cons0_chunk_acts R) (seq (S g) (total - S g)) ++ cons0_drain_acts))
              by (rewrite Hc0; left; reflexivity).
            apply in_app_or in Hin as [Hin | Hin].
            + apply in_flat_map in Hin as [k [_ Hk]].
              unfold cons0_chunk_acts in Hk; simpl in Hk.
              destruct Hk as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]]];
                try discriminate; inversion H; split_and; reflexivity.
            + unfold cons0_drain_acts in Hin; simpl in Hin.
              destruct Hin as [H|[H|[]]]; try discriminate; inversion H; split_and; reflexivity.
          - destruct c0_pc as [|[|[|n]]]; simpl in Hc0; try rewrite skipn_nil in Hc0; try discriminate.
            inversion Hc0; split_and; reflexivity. }
        destruct Hshape as [-> [Heqp ->]].
        rewrite Heqp in Hall, Hc0.
        pose proof (Hall RoleCons1 (or_intror (or_introl eq_refl))) as [tail1 Hlk1].
        cbn [lookup_pc] in Hlk1. inversion Hlk1 as [Hc1].
        split_and; [reflexivity | exact Heqp | reflexivity | exists tail0; exact Hc0 | exists tail1; exact Hc1].
      + destruct (Nat.eqb_spec RoleCons1 r0) as [<- | Hn2]; [| discriminate].
        inversion Hlk0 as [Hc1].
        assert (Hshape : b = 1 /\ RoleCons1 :: rest = [RoleCons0; RoleCons1] /\ threads = 256).
        { unfold cons1_tail in Hc1.
          destruct (g <? total).
          - destruct c1_pc as [|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]; simpl in Hc1;
              try (inversion Hc1; split_and; reflexivity); try discriminate.
            rewrite skipn_nil in Hc1; simpl in Hc1.
            assert (Hin : In (ActBarSync b (RoleCons1 :: rest) threads)
                            (flat_map (cons1_chunk_acts R) (seq (S g) (total - S g)) ++ cons1_drain_acts))
              by (rewrite Hc1; left; reflexivity).
            apply in_app_or in Hin as [Hin | Hin].
            + apply in_flat_map in Hin as [k [_ Hk]].
              unfold cons1_chunk_acts in Hk; simpl in Hk.
              destruct Hk as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]];
                try discriminate; inversion H; split_and; reflexivity.
            + unfold cons1_drain_acts in Hin; simpl in Hin.
              destruct Hin as [H|[H|[]]]; try discriminate; inversion H; split_and; reflexivity.
          - destruct c1_pc as [|[|[|n]]]; simpl in Hc1; try rewrite skipn_nil in Hc1; try discriminate. }
        destruct Hshape as [_ [Hc _]]. inversion Hc.
  Qed.

  (** The invariant is inductive under [conc_step] and excludes [ConcErr]. *)
  Lemma wgmma_conc_inv_step :
    forall R total,
      R >= 2 ->
      forall st pcs,
        wgmma_conc_inv R total st pcs ->
        (forall st' pcs', conc_step st pcs (ConcOk st' pcs') -> wgmma_conc_inv R total st' pcs') /\
        ~ conc_step st pcs ConcErr.
  Proof.
    intros R total HR.
    apply concurrent_inv_step_cases.
    - (* Local role action: RoleProd, RoleCons0, or RoleCons1 *)
      intros st pcs r act rest
             [[pg [p_pc [g [c0_pc [c1_pc [Hpg [Hg [Hppc_lt [Hppc_eq [Hg_lt [Hg_eq [Hpcs [Hnr [Hns [Hth [Hmb_hi [Hraw [Hop Hunf]]]]]]]]]]]]]]]]]] [Hbars Hdr]]
             Hlk Hloc.
      subst pcs. cbn [lookup_pc] in Hlk.
      destruct (wgmma_frame_ok_tails R total pg p_pc g c0_pc c1_pc) as [Fp [F0 F1]].
      assert (Hwrap : forall tl pcs',
        forallb wgmma_act_frame_ok tl = true -> tl = act :: rest ->
        epoch_step_outcome st act <> StepErr /\
        (forall st', epoch_step_outcome st act = StepOk st' -> wgmma_conc_core R total st' pcs') ->
        epoch_step_outcome st act <> StepErr /\
        (forall st', epoch_step_outcome st act = StepOk st' -> wgmma_conc_inv R total st' pcs')).
      { intros tl pcs' Hf Htl [Hne Hk]. subst tl. cbn [forallb] in Hf.
        apply andb_prop in Hf as [Hfa _].
        split; [exact Hne|]. intros st' Ho.
        exact (wgmma_conc_inv_of_core R total st act st' pcs' Hbars Hdr Hfa Ho (Hk st' Ho)). }
      destruct (Nat.eqb_spec RoleProd r) as [<- | Hn0].
      + inversion Hlk as [Hp].
        cbn [update_pc].
        exact (Hwrap _ _ Fp Hp (wgmma_prod_step_ok R total pg p_pc g c0_pc c1_pc st act rest
                 HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hp)).
      + destruct (Nat.eqb_spec RoleCons0 r) as [<- | Hn1].
        * inversion Hlk as [Hc0].
          cbn [update_pc].
          exact (Hwrap _ _ F0 Hc0 (wgmma_cons0_step_ok R total pg p_pc g c0_pc c1_pc st act rest
                   HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hc0 Hloc)).
        * destruct (Nat.eqb_spec RoleCons1 r) as [<- | Hn2]; [| discriminate].
          inversion Hlk as [Hc1].
          cbn [update_pc].
          exact (Hwrap _ _ F1 Hc1 (wgmma_cons1_step_ok R total pg p_pc g c0_pc c1_pc st act rest
                   HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hc1 Hloc)).
    - (* Synchronous barrier: must be ActBarSync 1 [RoleCons0; RoleCons1] *)
      intros st pcs b participants threads
             [[pg [p_pc [g [c0_pc [c1_pc [Hpg [Hg [Hppc_lt [Hppc_eq [Hg_lt [Hg_eq [Hpcs [Hnr [Hns [Hth [Hmb_hi [Hraw [Hop Hunf]]]]]]]]]]]]]]]]]] [Hbars Hdr]]
             Hne Hall.
      subst pcs.
      destruct (wgmma_all_at_barrier_shape _ _ _ _ _ _ _ _ _ _ Hne Hall)
        as [-> [-> [-> [[t0 Ht0] [t1 Ht1]]]]].
      destruct (wgmma_bar_step_ok R total pg p_pc g c0_pc c1_pc st
                  HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf (proj2 Hbars)
                  (ex_intro _ t0 Ht0) (ex_intro _ t1 Ht1))
        as [Hnoerr Hpres].
      split; [exact Hnoerr|].
      intros st' Hok.
      cbn [advance_barrier_pcs map].
      rewrite Ht0, Ht1.
      eapply (wgmma_conc_inv_of_core R total st (ActBarSync 1 [RoleCons0; RoleCons1] 256) st' _ Hbars Hdr eq_refl Hok).
      eapply Hpres; eauto.
    - (* Environment TMA completion: ActMbarTmaComplete m *)
      intros st pcs m mb
             [[pg [p_pc [g [c0_pc [c1_pc [Hpg [Hg [Hppc_lt [Hppc_eq [Hg_lt [Hg_eq [Hpcs [Hnr [Hns [Hth [Hmb_hi [Hraw [Hop Hunf]]]]]]]]]]]]]]]]]] [Hbars Hdr]]
             Hmb Hlt.
      subst pcs.
      destruct (wgmma_env_tma_step_ok R total pg p_pc g c0_pc c1_pc st m mb
               HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Hmb Hlt)
        as [Hne Hk].
      split; [exact Hne|]. intros st' Ho.
      exact (wgmma_conc_inv_of_core R total st (ActMbarTmaComplete m) st' _ Hbars Hdr eq_refl Ho (Hk st' Ho)).
  Qed.

  (** ** Universal Concurrent Interleaving Soundness for [WgmmaTwoRing]

      For ANY ring depth [R >= 2], ANY total number of chunks [total >= 0],
      ANY initial state [st0] satisfying [wgmma_conc_inv R total st0 (wgmma_conc_pcs R total)],
      and EVERY concurrent interleaving outcome [o] of [exec_concurrent],
      [o <> ExecErr]! *)
  Theorem wgmma_two_ring_concurrent_no_err :
    forall R total st0,
      R >= 2 ->
      wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
      forall o,
        exec_concurrent st0 (wgmma_conc_pcs R total) o ->
        o <> ExecErr.
  Proof.
    intros R total st0 HR Hinit o Hexec.
    exact (proj1 (concurrent_no_err (wgmma_conc_inv R total) st0 (wgmma_conc_pcs R total) Hinit
                    (wgmma_conc_inv_step R total HR) o Hexec)).
  Qed.

  (** ** Persistent-Tile Chunk Aggregation

      Restatement of [wgmma_two_ring_concurrent_no_err] at
      [total := fold_right Nat.add 0 tile_chunks]: the mbarrier ring keeps its
      phases across tiles because chunks are numbered globally, so
      non-divisible [chunks mod R <> 0] tiles are covered.  This trace has NO
      tile boundary: no per-tile drain, epilogue or store is modelled here
      (see [AsyncWgmmaProgram.v], [wgmma_tile_pcs_eq], for the tile-indexed
      form of the same trace and the boundary that is still missing). *)
  Theorem wgmma_persistent_tiles_concurrent_no_err :
    forall R (tile_chunks : list nat) st0,
      R >= 2 ->
      let total := fold_right Nat.add 0 tile_chunks in
      wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
      forall o,
        exec_concurrent st0 (wgmma_conc_pcs R total) o ->
        o <> ExecErr.
  Proof.
    intros R tile_chunks st0 HR total Hinit o Hexec.
    eapply wgmma_two_ring_concurrent_no_err; eauto.
  Qed.

  (** ** Initialization Verification for Every Ring Depth [R >= 2]

      [wgmma_init_conc_inv] symbolically executes [wgmma_init_stmt R] from
      [wgmma_init_state R] with the path-sensitive checker, for a symbolic
      [R]: the producer's [R] [mbarrier.init] pairs ([wgmma_init_pre]),
      [fence.mbarrier_init] ([wgmma_init_fenced]) and the full-CTA
      [AsyncBarrier 0] ([wgmma_init_final]); [async_check] returns exactly one
      state [st0], which satisfies [wgmma_conc_inv R total st0
      (wgmma_conc_pcs R total)] for every [total].  No [vm_compute]. *)

  Lemma async_check_seq_single :
    forall cfg roles el it s1 s2 st st1,
      async_check cfg roles el it s1 st = Some [st1] ->
      async_check cfg roles el it (AsyncSeq s1 s2) st = async_check cfg roles el it s2 st1.
  Proof.
    intros cfg roles el it s1 s2 st st1 H. cbn [async_check]. rewrite H. cbn [check_all].
    destruct (async_check cfg roles el it s2 st1); [rewrite app_nil_r|]; reflexivity.
  Qed.

  Definition wgmma_init_mbar (R m : nat) (ivc : vclock) (fenced : bool) : mbar_record :=
    mk_mbar_record (if m <? R then 1 else 256) RoleProd ivc fenced 0 0 0 0 0 vc_empty []
      (fun _ => None).

  (** State after the producer has initialized mbarrier pairs [0 .. k-1]. *)
  Definition wgmma_init_pre (R k : nat) (st : epoch_state) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\ es_role_threads st = wgmma_threads /\
    (forall x, es_slots st x = empty_slot_record) /\
    (forall r, r <> RoleProd -> es_roles st r = empty_role_state) /\
    (forall m, (m < k \/ (R <= m /\ m < R + k)) ->
       exists ivc, es_mbars st m = Some (wgmma_init_mbar R m ivc false)) /\
    (forall m, ~ (m < k \/ (R <= m /\ m < R + k)) -> es_mbars st m = None) /\
    (forall b, es_bars st b = None) /\ wgmma_drain_inv st /\ es_unfenced st = [].

  Lemma wgmma_init_pre_0 : forall R, wgmma_init_pre R 0 (wgmma_init_state R).
  Proof.
    intros R. unfold wgmma_init_pre, wgmma_init_state, init_epoch_state.
    split_and; try (intros; reflexivity); try (intros; exfalso; lia).
    intros r. unfold wgmma_role_drain. cbn. split_and; try reflexivity; intros _; split_and; reflexivity.
  Qed.

  Lemma epoch_step_mbar_init_prod : forall st m arr,
    es_n_roles st = 3 -> es_role_threads st = wgmma_threads ->
    arr <> 0 -> es_mbars st m = None ->
    epoch_step st (ActMbarInit RoleProd m arr) =
      Some (upd_mbar
              (upd_role st RoleProd
                 (set_role_vc (es_roles st RoleProd) (vc_inc RoleProd (rs_vc (es_roles st RoleProd)))))
              m (mk_mbar_record arr RoleProd (vc_inc RoleProd (rs_vc (es_roles st RoleProd)))
                   false 0 0 0 0 0 vc_empty [] (fun _ => None))).
  Proof.
    intros st m arr Hnr Hth Harr Hm.
    unfold epoch_step, act_wf, roles_layout_ok, act_shape_ok, role_ok. rewrite Hnr, Hth.
    cbn [Nat.ltb Nat.leb RoleProd].
    unfold epoch_step_core.
    destruct arr as [|arr]; [congruence|]. cbn [Nat.eqb]. rewrite Hm. reflexivity.
  Qed.

  Lemma wgmma_init_pair_step : forall R k st,
    R >= 1 -> k < R -> wgmma_init_pre R k st ->
    exists st',
      async_check (wgmma_ring_cfg R) [RoleProd] true 0 (wgmma_init_mbar_pair R k) st = Some [st'] /\
      wgmma_init_pre R (S k) st'.
  Proof.
    intros R k st HR Hk (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun).
    assert (Hm1 : es_mbars st k = None) by (apply Hmn; lia).
    set (st1 := upd_mbar
              (upd_role st RoleProd
                 (set_role_vc (es_roles st RoleProd) (vc_inc RoleProd (rs_vc (es_roles st RoleProd)))))
              k (mk_mbar_record 1 RoleProd (vc_inc RoleProd (rs_vc (es_roles st RoleProd)))
                   false 0 0 0 0 0 vc_empty [] (fun _ => None))).
    assert (Hm2 : es_mbars st1 (R + k) = None).
    { unfold st1; cbn [es_mbars upd_mbar upd_role set_unfenced].
      destruct (Nat.eqb_spec (R + k) k); [lia|]. apply Hmn; lia. }
    assert (Hnr1 : es_n_roles st1 = 3) by exact Hnr.
    assert (Hth1 : es_role_threads st1 = wgmma_threads) by exact Hth.
    exists (upd_mbar
              (upd_role st1 RoleProd
                 (set_role_vc (es_roles st1 RoleProd) (vc_inc RoleProd (rs_vc (es_roles st1 RoleProd)))))
              (R + k) (mk_mbar_record 256 RoleProd (vc_inc RoleProd (rs_vc (es_roles st1 RoleProd)))
                   false 0 0 0 0 0 vc_empty [] (fun _ => None))).
    split.
    - unfold wgmma_init_mbar_pair, async_seq. cbn [fold_right].
      assert (Hmod : 0 mod R = 0) by apply Nat.Div0.mod_0_l.
      erewrite async_check_seq_single.
      2:{ cbn [async_check lower_nvvm_op map]. unfold wgmma_ring_cfg.
          cbn [acc_mbar_index mr_id mk_mbar_ref]. rewrite Hmod, Nat.add_0_r.
          cbn [run_actions]. rewrite (epoch_step_mbar_init_prod st k 1 Hnr Hth ltac:(lia) Hm1).
          reflexivity. }
      erewrite async_check_seq_single.
      2:{ cbn [async_check lower_nvvm_op map]. unfold wgmma_ring_cfg.
          cbn [acc_mbar_index mr_id mk_mbar_ref]. rewrite Hmod, Nat.add_0_r.
          cbn [run_actions]. fold st1. rewrite (epoch_step_mbar_init_prod st1 (R + k) 256 Hnr1 Hth1 ltac:(lia) Hm2).
          reflexivity. }
      reflexivity.
    - unfold wgmma_init_pre, st1. split_and; try assumption.
      + intros r Hr. cbn [es_roles upd_mbar upd_role set_unfenced].
        destruct (Nat.eqb_spec r RoleProd); [contradiction|]. apply Hro; exact Hr.
      + intros m Hm. cbn [es_mbars upd_mbar upd_role set_unfenced].
        destruct (Nat.eqb_spec m (R + k)) as [->|Hne1].
        * eexists. unfold wgmma_init_mbar.
          replace (R + k <? R) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
        * destruct (Nat.eqb_spec m k) as [->|Hne2].
          -- eexists. unfold wgmma_init_mbar.
             replace (k <? R) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
          -- apply Hmb. lia.
      + intros m Hm. cbn [es_mbars upd_mbar upd_role set_unfenced].
        destruct (Nat.eqb_spec m (R + k)); [exfalso; lia|].
        destruct (Nat.eqb_spec m k); [exfalso; lia|].
        apply Hmn. lia.
      + wgmma_drain_tac.
  Qed.

  Lemma wgmma_init_pairs_fold : forall R n a st tail,
    R >= 1 -> a + n <= R -> wgmma_init_pre R a st ->
    exists st',
      wgmma_init_pre R (a + n) st' /\
      async_check (wgmma_ring_cfg R) [RoleProd] true 0
        (fold_right AsyncSeq tail (map (wgmma_init_mbar_pair R) (seq a n))) st =
      async_check (wgmma_ring_cfg R) [RoleProd] true 0 tail st'.
  Proof.
    intros R n. induction n as [|n IH]; intros a st tail HR Hle Hpre.
    - exists st. rewrite Nat.add_0_r. split; [exact Hpre | reflexivity].
    - cbn [seq map fold_right].
      destruct (wgmma_init_pair_step R a st HR ltac:(lia) Hpre) as [st1 [Hc1 Hp1]].
      rewrite (async_check_seq_single _ _ _ _ _ _ _ _ Hc1).
      destruct (IH (S a) st1 tail HR ltac:(lia) Hp1) as [st' [Hp' Hc']].
      exists st'. split; [replace (a + S n) with (S a + n) by lia; exact Hp' | exact Hc'].
  Qed.


  Definition wgmma_init_fenced (R : nat) (st : epoch_state) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\ es_role_threads st = wgmma_threads /\
    (forall x, es_slots st x = empty_slot_record) /\
    (forall r, r <> RoleProd -> es_roles st r = empty_role_state) /\
    (forall m, m < 2 * R ->
       es_mbars st m = Some (wgmma_init_mbar R m (rs_vc (es_roles st RoleProd)) true)) /\
    (forall m, 2 * R <= m -> es_mbars st m = None) /\
    (forall b, es_bars st b = None) /\ wgmma_drain_inv st /\ es_unfenced st = [].

  Lemma wgmma_init_fence_step : forall R st,
    R >= 1 -> wgmma_init_pre R R st ->
    exists stf,
      async_check (wgmma_ring_cfg R) [RoleProd] true 0
        (AsyncSeq (AsyncNvvm NvvmFenceMbarInit) AsyncSkip) st = Some [stf] /\
      wgmma_init_fenced R stf.
  Proof.
    intros R st HR (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun).
    eexists. split.
    - erewrite async_check_seq_single; [reflexivity|].
      cbn [async_check lower_nvvm_op map run_actions].
      unfold epoch_step, act_wf, roles_layout_ok, act_shape_ok, role_ok. rewrite Hnr, Hth.
      cbn [Nat.ltb Nat.leb RoleProd].
      unfold epoch_step_core. reflexivity.
    - unfold wgmma_init_fenced. cbn [es_n_roles es_n_slots es_role_threads es_slots es_roles es_mbars].
      split_and; try assumption.
      + intros m Hm. destruct (Hmb m ltac:(lia)) as [ivc Hivc]. rewrite Hivc.
        reflexivity.
      + intros m Hm. rewrite (Hmn m ltac:(lia)). reflexivity.
  Qed.

  (** State after the full-CTA [AsyncBarrier 0] that ends [wgmma_init_stmt]. *)
  Definition wgmma_init_final (R : nat) (st : epoch_state) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\ es_role_threads st = wgmma_threads /\
    (forall x, es_slots st x = empty_slot_record) /\
    (forall r, r = RoleCons0 \/ r = RoleCons1 ->
       es_roles st r = set_role_vc empty_role_state (rs_vc (es_roles st r))) /\
    (forall m, m < 2 * R ->
       exists ivc, es_mbars st m = Some (wgmma_init_mbar R m ivc true) /\
         ivc RoleProd <= rs_vc (es_roles st RoleCons0) RoleProd /\
         ivc RoleProd <= rs_vc (es_roles st RoleCons1) RoleProd) /\
    (forall m, 2 * R <= m -> es_mbars st m = None) /\
    wgmma_bars_ok st /\ wgmma_drain_inv st /\ es_unfenced st = [].

  Lemma wgmma_init_barrier_step : forall R st,
    wgmma_init_fenced R st ->
    exists stb,
      async_check (wgmma_ring_cfg R) [RoleProd; RoleCons0; RoleCons1] false 0
        (AsyncSeq (AsyncBarrier 0%N) AsyncSkip) st = Some [stb] /\
      wgmma_init_final R stb.
  Proof.
    intros R st (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun).
    assert (Hts : role_threads_sum st [RoleProd; RoleCons0; RoleCons1] = 384)
      by (unfold role_threads_sum; cbn [fold_right]; rewrite Hth; reflexivity).
    assert (Hwf : act_wf st (ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384) = true).
    { unfold act_wf, roles_layout_ok. rewrite Hnr, Hth. cbn [act_shape_ok].
      unfold role_ok. rewrite Hnr, Hts. reflexivity. }
    eexists. split.
    - erewrite async_check_seq_single; [reflexivity|].
      cbn [async_check]. unfold exec_barrier_opt. rewrite Hnr.
      cbn [seq nat_list_eqb Nat.eqb andb RoleProd RoleCons0 RoleCons1].
      rewrite Hts, (epoch_step_bar_fresh _ _ _ _ Hwf (Hbr 0)). reflexivity.
    - unfold wgmma_init_final, bar_sync_apply.
      cbn [es_n_roles es_n_slots es_role_threads es_slots es_roles es_mbars es_bars
           upd_role upd_bar log_sync fold_left Nat.eqb RoleProd RoleCons0 RoleCons1 set_unfenced].
      rewrite (Hro RoleCons0 ltac:(discriminate)), (Hro RoleCons1 ltac:(discriminate)).
      split_and; try assumption.
      + intros r [-> | ->]; reflexivity.
      + intros m Hm. exists (rs_vc (es_roles st RoleProd)). split; [exact (Hmb m Hm)|].
        unfold vc_join, vc_inc, set_role_vc, RoleProd, RoleCons0, RoleCons1. cbn. lia.
      + split; [reflexivity | left; exact (Hbr 1)].
      + wgmma_drain_tac.
  Qed.

  Lemma wgmma_init_final_conc_inv : forall R total st,
    R >= 2 -> wgmma_init_final R st ->
    wgmma_conc_inv R total st (wgmma_conc_pcs R total).
  Proof.
    intros R total st HR (Hnr & Hns & Hth & Hsl & Hrs & Hmb & Hmn & Hbo & Hdr & Hun).
    split; [| split; assumption].
    assert (Hq : forall r, r = RoleCons0 \/ r = RoleCons1 ->
              rs_wgmma_pending_smem (es_roles st r) = [] /\
              rs_wgmma_pending_regs (es_roles st r) = [] /\
              rs_wgmma_touched_regs (es_roles st r) = [] /\
              rs_wgmma_queue (es_roles st r) = []).
    { intros r Hr. rewrite (Hrs r Hr). split_and; reflexivity. }
    destruct (Hq RoleCons0 (or_introl eq_refl)) as (Eps0 & Epr0 & Etr0 & Eq0).
    destruct (Hq RoleCons1 (or_intror eq_refl)) as (Eps1 & Epr1 & Etr1 & Eq1).
    exists 0, 0, 0, 0, 0.
    split_conc; try (intros _; left; slia); try (intros _; split_and; slia).
    - apply wgmma_conc_pcs_init.
    - intros s Hs.
      destruct (Hmb s ltac:(lia)) as [fvc [Efm [Hf0 Hf1]]].
      destruct (Hmb (R + s) ltac:(lia)) as [evc [Eem [He0 He1]]].
      unfold wgmma_init_mbar in Efm, Eem.
      replace (s <? R) with true in Efm by (symmetry; apply Nat.ltb_lt; lia).
      replace (R + s <? R) with false in Eem by (symmetry; apply Nat.ltb_ge; lia).
      unfold wgmma_raw_slot_inv.
      assert (Hps0 : prod_started_cycles R total 0 0 s = 0)
        by (unfold prod_started_cycles; rewrite ring_slot_phase_zero by lia; rewrite !andb_false_r; reflexivity).
      assert (Hc00 : cons0_arrived_cycles R total 0 0 s = 0)
        by (unfold cons0_arrived_cycles; rewrite ring_slot_phase_zero by lia; rewrite !andb_false_r; reflexivity).
      assert (Hc10 : cons1_arrived_cycles R total 0 0 s = 0)
        by (unfold cons1_arrived_cycles; rewrite ring_slot_phase_zero by lia; rewrite !andb_false_r; reflexivity).
      cbv zeta. rewrite Hps0, Hc00, Hc10.
      eexists _, _. split; [exact Efm|]. split; [exact Eem|].
      unfold mbar_visible_to, vc_happens_after. cbn -[Nat.min].
      rewrite !Hsl.
      split_conc; try reflexivity; try slia; try (intros [_ [_ Hc]]; exfalso; slia);
        try (apply Nat.leb_le; assumption).
      + intros k Hk. rewrite Hsl. exact I.
      + left. split_conc; try reflexivity; try (intros [_ [_ Hc]]; exfalso; slia).
        * intros k Hk. rewrite Hsl. reflexivity.
        * intros _ k Hk. rewrite Hsl. split; reflexivity.
        * intros prev Hc; discriminate.
    - unfold wgmma_op_ring_inv; cbv zeta.
      rewrite Eps0, Eps1, Epr0, Epr1, Etr0, Etr1, Eq0, Eq1, !Hsl.
      cbn [Nat.modulo Nat.divmod Nat.sub Nat.eqb Nat.leb andb fst snd].
      rewrite !andb_false_r.
      repeat first [ reflexivity | (destruct (0 <? total); reflexivity)
                   | (intros ?; exfalso; slia) | intros ? | split ].
    - intros r x Hin. rewrite Hun in Hin. destruct Hin.
  Qed.

  Lemma wgmma_init_final_exists : forall R,
    R >= 2 ->
    exists st0,
      async_check (wgmma_ring_cfg R) [RoleProd; RoleCons0; RoleCons1] false 0
        (wgmma_init_stmt R) (wgmma_init_state R) = Some [st0] /\
      wgmma_init_final R st0.
  Proof.
    intros R HR.
    destruct (wgmma_init_pairs_fold R R 0 (wgmma_init_state R)
                (fold_right AsyncSeq AsyncSkip [AsyncNvvm NvvmFenceMbarInit])
                ltac:(lia) ltac:(lia) (wgmma_init_pre_0 R)) as [st1 [Hp1 Hc1]].
    cbn [Nat.add] in Hp1.
    destruct (wgmma_init_fence_step R st1 ltac:(lia) Hp1) as [stf [Hcf Hf]].
    destruct (wgmma_init_barrier_step R stf Hf) as [stb [Hcb Hb]].
    exists stb. split; [| exact Hb].
    unfold wgmma_init_stmt, async_seq. cbn [fold_right].
    erewrite async_check_seq_single; [exact Hcb|].
    cbn [async_check].
    rewrite fold_right_app, Hc1. cbn [fold_right]. rewrite Hcf. reflexivity.
  Qed.

  Theorem wgmma_init_conc_inv : forall R,
    R >= 2 ->
    exists st0,
      async_check (wgmma_ring_cfg R) [RoleProd; RoleCons0; RoleCons1] false 0
        (wgmma_init_stmt R) (wgmma_init_state R) = Some [st0] /\
      forall total, wgmma_conc_inv R total st0 (wgmma_conc_pcs R total).
  Proof.
    intros R HR.
    destruct (wgmma_init_final_exists R HR) as [st0 [Hchk Hfin]].
    exists st0. split; [exact Hchk|].
    intros total. apply wgmma_init_final_conc_inv; assumption.
  Qed.


  (** [R = 3] instance of [wgmma_init_conc_inv]. *)
  Theorem wgmma_init_3_conc_inv :
    forall total,
      exists st0,
        async_check (wgmma_ring_cfg 3) [RoleProd; RoleCons0; RoleCons1] false 0
          (wgmma_init_stmt 3) (wgmma_init_state 3) = Some [st0] /\
        wgmma_conc_inv 3 total st0 (wgmma_conc_pcs 3 total).
  Proof.
    intros total.
    destruct (wgmma_init_conc_inv 3 ltac:(lia)) as [st0 [Hchk Hinv]].
    exists st0. split; [exact Hchk | apply Hinv].
  Qed.

  (** Concrete end-to-end corollary: [R = 3] with persistent tiles [[5; 4; 0; 2]]
      (non-divisible [5 mod 3 = 2], [4 mod 3 = 1], [0], [2 mod 3 = 2], total 11)
      starting from [wgmma_init_stmt 3] has ZERO errors under EVERY concurrent
      interleaving! *)
  Theorem wgmma_two_ring_3_nondiv_persistent_no_err :
    let tile_chunks := [5; 4; 0; 2] in
    let total := fold_right Nat.add 0 tile_chunks in
    exists st0,
      async_check (wgmma_ring_cfg 3) [RoleProd; RoleCons0; RoleCons1] false 0
        (wgmma_init_stmt 3) (wgmma_init_state 3) = Some [st0] /\
      forall o, exec_concurrent st0 (wgmma_conc_pcs 3 total) o -> o <> ExecErr.
  Proof.
    intros tile_chunks total.
    destruct (wgmma_init_3_conc_inv total) as [st0 [Hchk Hinv]].
    exists st0. split; [exact Hchk|].
    intros o Hexec.
    eapply wgmma_persistent_tiles_concurrent_no_err with (R := 3) (tile_chunks := tile_chunks);
      [slia | exact Hinv | exact Hexec].
  Qed.

  (** ** Typed-Program Slot Layout Matches the Proved Traces

      [stmt_role_trace cfg r roles el it s] is the per-role projection of the
      actions a loop-free statement lowers to (via [lower_nvvm_op] and the
      [AsyncSmemLoad]/[AsyncSmemStore] lowering of [async_check], following
      [AsyncRoleIf] exactly as [async_check] does): the actions of role [r],
      plus every [ActBarSync] whose participants include [r].
      [wgmma_ring_cfg_slots_match_traces] shows that, for every [R >= 2] and
      every iteration [it], the typed producer/consumer chunk statements under
      [wgmma_ring_cfg R] lower to exactly the proved traces
      [prod_chunk_acts R it], [cons0_chunk_acts R it], [cons1_chunk_acts R it],
      and that all slot ids they touch are [< 3 * R + 6]. *)
  Definition act_involves (r : role_id) (a : epoch_action) : bool :=
    match a with
    | ActBarSync _ ps _ | ActClusterSync ps _ => nat_in_list r ps
    | ActMbarTmaComplete _ => false
    | ActMbarArriveWarps r' _
    | ActGenericWrite r' _ | ActGenericRead r' _
    | ActScalarRegRead r' _ | ActScalarRegWrite r' _
    | ActCpAsyncIssue r' _ | ActCpAsyncCommit r' | ActCpAsyncWait r' _
    | ActFenceProxyAsync r' _ | ActWgmmaFence r' | ActWgmmaIssue r' _ _
    | ActWgmmaCommit r' | ActWgmmaWait r' _
    | ActBulkStoreIssue r' _ | ActBulkCommit r' | ActBulkWait r' _
    | ActMbarInit r' _ _ | ActFenceMbarInit r'
    | ActMbarExpectTx r' _ _ _ | ActMbarTmaIssue r' _ _
    | ActMbarArrive r' _ _ _ | ActMbarTryWait r' _ _ _
    | ActVoteStore r' _ _ _ _ | ActVoteRead r' _ _ _ => Nat.eqb r' r
    end.

  Fixpoint stmt_role_trace (cfg : async_check_cfg) (r : role_id) (roles : list role_id)
      (el : bool) (it : nat) (s : async_mlir_stmt) : list epoch_action :=
    match s with
    | AsyncNvvm op => filter (act_involves r) (lower_nvvm_op cfg roles el it op)
    | AsyncSmemLoad _ _ slot _ =>
        filter (act_involves r)
          (map (fun r' => ActGenericRead r' (acc_slot_index cfg slot it)) roles)
    | AsyncSmemStore _ _ slot _ =>
        filter (act_involves r)
          (map (fun r' => ActGenericWrite r' (acc_slot_index cfg slot it)) roles)
    | AsyncSeq s1 s2 =>
        stmt_role_trace cfg r roles el it s1 ++ stmt_role_trace cfg r roles el it s2
    | AsyncRoleIf _ active el' tb eo =>
        stmt_role_trace cfg r active el' it tb ++
        match eo with
        | None => []
        | Some eb => stmt_role_trace cfg r (complement_roles roles active) false it eb
        end
    | _ => []
    end.

  Lemma wgmma_ring_cfg_slots_match_traces :
    forall R it tma_a0 tma_a1 tma_b,
      R >= 2 ->
      let cfg := wgmma_ring_cfg R in
      (forall k, k < 3 ->
         acc_slot_index cfg (mk_smem_slot_ref k 0) it = k * R + it mod R /\
         acc_slot_index cfg (mk_smem_slot_ref k 0) it < 3 * R + 6) /\
      acc_slot_index cfg (mk_smem_slot_ref 3 0) it = 3 * R + it mod 2 /\
      acc_slot_index cfg (mk_smem_slot_ref 4 0) it = 3 * R + 2 + it mod 2 /\
      acc_slot_index cfg (mk_smem_slot_ref 5 0) it = 3 * R + 4 + it mod 2 /\
      acc_slot_index cfg (mk_wgmma_desc_ref 3 0) it = 3 * R + it mod 2 /\
      acc_slot_index cfg (mk_wgmma_desc_ref 4 0) it = 3 * R + 2 + it mod 2 /\
      acc_slot_index cfg (mk_wgmma_desc_ref 5 0) it = 3 * R + 4 + it mod 2 /\
      (forall b, 3 <= b < 6 ->
         acc_slot_index cfg (mk_smem_slot_ref b 0) it < 3 * R + 6 /\
         acc_slot_index cfg (mk_wgmma_desc_ref b 0) it < 3 * R + 6) /\
      complement_roles [RoleProd; RoleCons0; RoleCons1] [RoleProd] = [RoleCons0; RoleCons1] /\
      stmt_role_trace cfg RoleProd [RoleProd] true it
        (wgmma_prod_chunk_stmt R tma_a0 tma_a1 tma_b) = prod_chunk_acts R it /\
      stmt_role_trace cfg RoleCons0 [RoleCons0; RoleCons1] false it
        (wgmma_cons_chunk_stmt R) = cons0_chunk_acts R it /\
      stmt_role_trace cfg RoleCons1 [RoleCons0; RoleCons1] false it
        (wgmma_cons_chunk_stmt R) = cons1_chunk_acts R it.
  Proof.
    intros R it a0 a1 b HR cfg.
    pose proof (Nat.mod_upper_bound it R ltac:(lia)) as HmR.
    pose proof (Nat.mod_upper_bound it 2 ltac:(lia)) as Hm2.
    assert (Hlt0R : (0 <? R) = true) by (apply Nat.ltb_lt; lia).
    assert (HRR : (R <? R) = false) by (apply Nat.ltb_ge; lia).
    assert (Htok : (it mod R <? R) = true) by (apply Nat.ltb_lt; lia).
    subst cfg; unfold wgmma_ring_cfg.
    split_and.
    - intros k Hk.
      destruct k as [|[|[|k]]]; try lia; cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]; rewrite !Nat.add_0_r; lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]. rewrite !Nat.add_0_r. lia.
    - intros b0 Hb.
      destruct b0 as [|[|[|[|[|[|b0]]]]]]; try lia; cbn [acc_slot_index ssr_buf ssr_stage mk_smem_slot_ref mk_wgmma_desc_ref Nat.ltb Nat.leb]; rewrite !Nat.add_0_r; lia.
    - reflexivity.
    - unfold wgmma_prod_chunk_stmt, prod_chunk_acts.
      cbn -[Nat.ltb Nat.modulo Nat.div Nat.mul Nat.add Nat.odd].
      rewrite ?Nat.add_0_l, ?Nat.add_0_r, ?Htok, ?Hlt0R, ?HRR; cbn [Nat.ltb Nat.leb].
      repeat f_equal; lia.
    - unfold wgmma_cons_chunk_stmt, cons0_chunk_acts.
      cbn -[Nat.ltb Nat.modulo Nat.div Nat.mul Nat.add Nat.odd].
      rewrite ?Nat.add_0_l, ?Nat.add_0_r, ?Htok, ?Hlt0R, ?HRR; cbn [Nat.ltb Nat.leb].
      repeat f_equal; lia.
    - unfold wgmma_cons_chunk_stmt, cons1_chunk_acts.
      cbn -[Nat.ltb Nat.modulo Nat.div Nat.mul Nat.add Nat.odd].
      rewrite ?Nat.add_0_l, ?Nat.add_0_r, ?Htok, ?Hlt0R, ?HRR; cbn [Nat.ltb Nat.leb].
      repeat f_equal; lia.
  Qed.

End WgmmaTwoRingTopLevel.

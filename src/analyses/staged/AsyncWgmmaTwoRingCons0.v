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
       - Producer ([RoleProd], 1 thread, [elected = true]) runs its own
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

From Kcert.Analyses.staged Require Import AsyncWgmmaTwoRingBase.

Section WgmmaTwoRingCons0.

  (** Step Lemma 3: Consumer 0 ([RoleCons0]) local step. *)
  Lemma wgmma_cons0_step_ok :
    forall R total pg p_pc g c0_pc c1_pc st act rest,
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
      cons0_tail R total g c0_pc = act :: rest ->
      is_local_action act = true ->
      epoch_step_outcome st act <> StepErr /\
      (forall st',
         epoch_step_outcome st act = StepOk st' ->
         wgmma_conc_core R total st'
           [ (RoleProd,  prod_tail R total pg p_pc);
             (RoleCons0, rest);
             (RoleCons1, cons1_tail R total g c1_pc) ]).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc st act rest
           HR Hpg Hg Hppc_lt Hppc_eq Hg_lt Hg_eq Hnr Hns Hth Hmb_hi Hraw Hop Hunf Htail Hloc.
    assert (Hwf : act_wf st act = true)
      by (eapply wgmma_act_wf_cons0_head; [| exact Hnr | exact Hns | exact Hth | exact Htail]; lia).
    destruct (Nat.eq_dec g total) as [Heqg | Hneqg].
    - (* Drain: g = total, only c0_pc = 0 (ActWgmmaWait RoleCons0 0) is local *)
      subst g. destruct (Hg_eq eq_refl) as [Hc0le [Hc1le Hiff]].
      unfold cons0_tail in Htail; rewrite Nat.ltb_irrefl in Htail.
      destruct c0_pc as [|[|[|?]]]; try discriminate; try slia;
        simpl in Htail; inversion Htail; subst act rest; clear Htail; try discriminate.
      unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
      set (p_cur := total mod 2) in *. set (p_oth := 1 - p_cur) in *.
      assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
      assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
      destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 _]]]]]]]].
      rewrite Nat.ltb_irrefl in P1, P2, P3, P4, P7, P8. simpl in P1, P2, P3, P4, P7, P8.
      wgmma_wf_cbn Hwf. rewrite P7.
      destruct (Nat.eq_dec total 0) as [-> | Htnz].
      + simpl. split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
        set (st' := upd_role st RoleCons0 (mk_role_state (vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0)))
                      (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                      [] (rs_wgmma_pending_smem (es_roles st RoleCons0))
                      (rs_wgmma_pending_regs (es_roles st RoleCons0)) (rs_wgmma_touched_regs (es_roles st RoleCons0))
                      (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
        exists pg, p_pc, 0, 1, c1_pc.
        split_conc; try (intros Hc; exfalso; slia); try (intros _; split_and; try slia; split; intros; slia).
        * unfold cons0_tail; simpl; reflexivity.
        * intros s Hs.
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := 0) (c0_pc := 0) (c1_pc := c1_pc);
            try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
            try (intros [Hc _]; exfalso; slia).
          intros r Hr r'. unfold st', upd_role; simpl.
          destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia].
        * unfold wgmma_op_ring_inv; simpl. unfold st', upd_role; simpl.
          split_and; try assumption; try reflexivity; try (intros Hc; exfalso; slia).
        * unf_tac Hunf.
      + rewrite (proj2 (Nat.eqb_neq _ _) Htnz). simpl.
        split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
        set (st1 := upd_role st RoleCons0 (mk_role_state (vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0)))
                      (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                      [] (rs_wgmma_pending_smem (es_roles st RoleCons0))
                      (rs_wgmma_pending_regs (es_roles st RoleCons0)) (rs_wgmma_touched_regs (es_roles st RoleCons0))
                      (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
        match goal with |- wgmma_conc_core _ _ ?ST _ => set (st' := ST) end.
        exists pg, p_pc, total, 1, c1_pc.
        split_conc; try (intros Hc; exfalso; slia); try (intros _; split_and; try slia; split; intros; slia).
        * unfold cons0_tail; rewrite Nat.ltb_irrefl; reflexivity.
        * intros s Hs.
          eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := total) (c0_pc := 0) (c1_pc := c1_pc);
            try slia; try reflexivity; try (apply Hraw; exact Hs);
            try (intros [Hc _]; exfalso; slia).
          -- intros k Hk. unfold st'; cbn [es_slots].
             rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia).
             rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- intros r Hr r'. unfold st', upd_role; simpl.
             destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia].
        * unfold wgmma_op_ring_inv; rewrite Nat.ltb_irrefl; simpl.
          unfold st', upd_slot, upd_role; simpl.
          split_and; try assumption; try reflexivity; try (intros Hc; exfalso; slia).
        * unf_tac Hunf.
    - (* In-loop: g < total *)
      assert (Hg_lt' : g < total) by slia.
      unfold cons0_tail in Htail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in Htail.
      set (s0 := g mod R).
      assert (Hs0_lt : s0 < R) by (unfold s0; apply Nat.mod_upper_bound; slia).
      assert (Htail_next : forall c0_pc', c0_pc' <= 12 ->
                skipn c0_pc' (cons0_chunk_acts R g) ++
                flat_map (cons0_chunk_acts R) (seq (S g) (total - S g)) ++ cons0_drain_acts =
                cons0_tail R total g c0_pc').
      { intros c0_pc' _. unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity. }
      destruct (Hg_lt Hg_lt') as [[Hc0le Hc1le] | [[Hc0_lo Hc0_hi] [Hc1_lo Hc1_hi]]].
      + (* Phase A: c0_pc <= 7, c1_pc <= 6 *)
        destruct c0_pc as [|[|[|[|[|[|[|[|?]]]]]]]]; try slia;
          simpl in Htail; inversion Htail; subst act rest; clear Htail; try discriminate.
        * (* c0_pc = 0: ActMbarTryWait RoleCons0 s0 (Nat.odd (g / R)) false *)
          destruct (Hraw s0 Hs0_lt) as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                     [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
          assert (Hc0_v : cons0_arrived_cycles R total g 0 s0 = g / R).
          { unfold cons0_arrived_cycles; rewrite andb_false_r; unfold s0; rewrite ring_slot_phase_current by slia; slia. }
          wgmma_wf_cbn Hwf. fold s0. rewrite Efm, Fv0.
          destruct (Nat.eq_dec (mb_phase fm) (g / R)) as [Hph_eq | Hph_ne].
          -- (* Not yet completed -> parity matches -> StepBlocked *)
             rewrite Hph_eq, Bool.eqb_reflx. split; [discriminate | intros st' Hc; discriminate].
          -- (* Completed: mb_phase fm = S (g / R) *)
             assert (Hph_S : mb_phase fm = S (g / R)) by slia.
             rewrite Hph_S, odd_succ.
             assert (Hpar_ne : Bool.eqb (negb (Nat.odd (g / R))) (Nat.odd (g / R)) = false)
               by (destruct (Nat.odd (g / R)); reflexivity).
             rewrite Hpar_ne.
             destruct Hcases as [[D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]] | [ph [Hph1 [Hph2 _]]]];
               [| slia].
             destruct (D10 (g / R) ltac:(slia)) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
             rewrite Hf1. split; [discriminate|].
             intros st' Hok; inversion Hok; subst st'; clear Hok.
             set (st' := upd_role st RoleCons0 (set_role_vc (es_roles st RoleCons0)
                           (vc_join (rs_vc (es_roles st RoleCons0)) fcvc))).
             assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
             { intros r Hr r'. unfold st', upd_role, set_role_vc; simpl.
               destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_join_le_l | slia]. }
             exists pg, p_pc, g, 1, c1_pc.
             split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
             ++ unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
             ++ intros s Hs.
                destruct (Nat.eq_dec s s0) as [-> | Hne].
                ** exists fm, em.
                   assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1) by reflexivity.
                   assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
                     by (apply Hvc_all; unfold RoleCons0; slia).
                   assert (Hle_f : forall r', fcvc r' <= rs_vc (es_roles st' RoleCons0) r').
                   { intros r'. unfold st', upd_role, set_role_vc; simpl. apply vc_join_le_r. }
                   assert (Hc0_1 : cons0_arrived_cycles R total g 1 s0 = cons0_arrived_cycles R total g 0 s0)
                     by (unfold cons0_arrived_cycles; rewrite !andb_false_r; reflexivity).
                   assert (Hrenv : es_roles st' (role_env st') = es_roles st (role_env st))
                     by (change (role_env st') with (role_env st); unfold st'; rewrite upd_role_other by (unfold role_env, RoleCons0; slia); reflexivity).
                   rewrite Hrc1, Hrenv, Hc0_1.
                   split_conc; try reflexivity.
                   --- eapply mbar_visible_mono; [exact Hle_c0 | exact Fv0].
                   --- eapply mbar_visible_mono; [exact Hle_c0 | exact Ev0].
                   --- intros _. slia.
                   --- left. split_conc; try assumption.
                       intros prev Hprev. assert (Heqp : prev = g / R) by slia. subst prev.
                       exists fcvc. split_and; try assumption.
                       +++ intros r re Hin. destruct (Hr0 r re Hin) as [-> Hle].
                           split; [reflexivity | pose proof (Hle_c0 RoleCons0); slia].
                       +++ intros r re Hin. destruct (Hr2 r re Hin) as [[-> Hle] | [-> Hle]];
                             [left; split; [reflexivity | pose proof (Hle_c0 RoleCons0); slia] | right; auto].
                       +++ intros _. split_and; try (intros Hc; exfalso; slia).
                           *** destruct (Hf2 0 ltac:(slia)) as [_ Hv]. rewrite Nat.mul_0_l, Nat.add_0_l in Hv.
                               eapply slot_has_visible_writer_mono; [exact Hle_f | exact Hv].
                           *** destruct (Hf2 2 ltac:(slia)) as [_ Hv].
                               eapply slot_has_visible_writer_mono; [exact Hle_f | exact Hv].
                ** eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 0) (c1_pc := c1_pc);
                     try slia; try reflexivity; try (intros; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
                     try (intros [_ [Hse _]]; contradiction);
                     try (intros [A [B [C D]]]; repeat split; auto).
             ++ eapply wgmma_op_ring_inv_vc_mono with (c0_pc := 0) (c1_pc := c1_pc) (st := st);
                  try exact Hg_lt'; try (left; slia); try reflexivity; try (intros; reflexivity); try exact Hop.
                intros r'. apply Hvc_all; unfold RoleCons0; slia.
             ++ unf_tac Hunf.
        * (* c0_pc = 1: ActGenericRead RoleCons0 s0 *)
          destruct (Hraw s0 Hs0_lt) as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                     [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
          assert (Hc0_v : cons0_arrived_cycles R total g 1 s0 = g / R).
          { unfold cons0_arrived_cycles; rewrite andb_false_r; unfold s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hc1_ge : cons1_arrived_cycles R total g c1_pc s0 >= g / R).
          { unfold cons1_arrived_cycles, s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hph_S : mb_phase fm = S (g / R)).
          { assert (H1 : S (g / R) <= mb_phase fm) by (apply Oc0; split_and; try reflexivity; slia). slia. }
          destruct Hcases as [[D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]] | [ph [Hph1 [Hph2 _]]]];
            [| slia].
          destruct (D10 (g / R) ltac:(slia)) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
          assert (Hcg0' : g < total /\ s0 = g mod R /\ 1 <= 1 /\ 1 <= 6) by (split_and; try reflexivity; slia).
          destruct (Hcg0 Hcg0') as [Hv0 [Hv2 _]]. clear Hcg0'.
          wgmma_wf_cbn Hwf. fold s0.
          assert (Hpx0 : sl_proxy (es_slots st s0) = VisBoth).
          { destruct (Hf2 0 ltac:(slia)) as [H0 _]. rewrite Nat.mul_0_l, Nat.add_0_l in H0. exact H0. }
          assert (Hown0 : sl_owner (es_slots st s0) = OwnerNone).
          { pose proof (D8 0 ltac:(slia)) as H0. rewrite Nat.mul_0_l, Nat.add_0_l in H0. exact H0. }
          rewrite Hpx0, Hown0, Hv0. simpl.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (vc' := vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0))).
          set (sl' := mk_slot_record (sl_writer (es_slots st s0))
                        (epoch_pair_add RoleCons0 (vc' RoleCons0) (sl_readers (es_slots st s0)))
                        VisBoth OwnerNone).
          set (st' := upd_slot (upd_role (set_unfenced st (unfenced_add RoleCons0 s0 (es_unfenced st))) RoleCons0 (set_role_vc (es_roles st RoleCons0) vc')) s0 sl').
          match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
          assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
          { intros r Hr r'. unfold st', upd_slot, upd_role, set_role_vc; simpl.
            destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
          exists pg, p_pc, g, 2, c1_pc.
          split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             destruct (Nat.eq_dec s s0) as [-> | Hne].
             ++ exists fm, em.
                assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1) by reflexivity.
                assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
                  by (apply Hvc_all; unfold RoleCons0; slia).
                assert (Hc0_2 : cons0_arrived_cycles R total g 2 s0 = cons0_arrived_cycles R total g 1 s0)
                  by (unfold cons0_arrived_cycles; rewrite !andb_false_r; reflexivity).
                assert (Hrenv : es_roles st' (role_env st') = es_roles st (role_env st))
                  by (change (role_env st') with (role_env st); unfold st'; cbn [es_roles upd_slot]; rewrite upd_role_other by (unfold role_env, RoleCons0; slia); reflexivity).
                rewrite Hrc1, Hrenv, Hc0_2.
                split_conc; try reflexivity.
                ** eapply mbar_visible_mono; [exact Hle_c0 | exact Fv0].
                ** eapply mbar_visible_mono; [exact Hle_c0 | exact Ev0].
                ** intros _. slia.
                ** intros Hgt. exfalso. slia.
                ** intros Hgt. destruct (Ec1 Hgt) as [X1 [X2 [X3 X4]]].
                   unfold st'; rewrite !upd_slot_other by slia.
                   split_and; assumption.
                ** intros k Hk. destruct k as [|k'];
                     [rewrite Nat.mul_0_l, Nat.add_0_l; unfold st'; rewrite upd_slot_same; simpl;
                      pose proof (Hwr 0 ltac:(slia)) as H0; rewrite Nat.mul_0_l, Nat.add_0_l in H0; exact H0
                     | unfold st'; rewrite upd_slot_other by slia; apply Hwr; exact Hk].
                ** left. split_conc; try assumption; try (intros Hz; exfalso; slia).
                   --- intros k Hk. destruct k as [|k'];
                         [rewrite Nat.mul_0_l, Nat.add_0_l; unfold st'; rewrite upd_slot_same; reflexivity
                         | unfold st'; rewrite upd_slot_other by slia; apply D8; exact Hk].
                   --- intros prev Hprev. assert (Heqp : prev = g / R) by slia. subst prev.
                       exists fcvc. split_and; try assumption.
                       +++ intros k Hk. destruct k as [|k'];
                             [rewrite Nat.mul_0_l, Nat.add_0_l; unfold st'; rewrite upd_slot_same;
                              pose proof (Hf2 0 ltac:(slia)) as [_ Hv]; rewrite Nat.mul_0_l, Nat.add_0_l in Hv;
                              split; [reflexivity | exact Hv]
                             | unfold st'; rewrite upd_slot_other by slia; apply Hf2; exact Hk].
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_same in Hin; simpl in Hin.
                           destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[-> [Hle | [e1 [He1 Hle]]]] | [Hne0 Hin0]].
                           *** split; [reflexivity | unfold st', upd_slot, upd_role, set_role_vc; simpl; slia].
                           *** destruct (Hr0 _ _ He1) as [_ He1le].
                               split; [reflexivity | unfold st', upd_slot, upd_role, set_role_vc; simpl;
                                       pose proof (vc_inc_le RoleCons0 (rs_vc (es_roles st RoleCons0)) RoleCons0) as Hinc; fold vc' in Hinc; slia].
                           *** destruct (Hr0 _ _ Hin0) as [-> _]; contradiction.
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_other in Hin by slia.
                           apply Hr1; exact Hin.
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_other in Hin by slia.
                           destruct (Hr2 r re Hin) as [[-> Hle] | [-> Hle]];
                             [left; split; [reflexivity | pose proof (Hle_c0 RoleCons0); slia] | right; auto].
                       +++ intros Hm. exfalso. slia.
                       +++ intros _. split_and; try (intros Hc; exfalso; slia).
                           *** unfold st'; rewrite upd_slot_same. unfold slot_has_visible_writer; simpl.
                               eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact Hv0].
                           *** unfold st'; rewrite upd_slot_other by slia.
                               eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact Hv2].
                           *** intros _. unfold st'; rewrite upd_slot_same.
                               unfold slot_readers_happen_before; simpl. apply forallb_forall.
                               intros [r re] Hin.
                               destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[-> [Hle | [e1 [He1 Hle]]]] | [Hne0 Hin0]].
                               ---- unfold vc_happens_after, upd_slot, upd_role, set_role_vc; simpl.
                                    apply Nat.leb_le; slia.
                               ---- destruct (Hr0 _ _ He1) as [_ He1le].
                                    unfold vc_happens_after, st', upd_slot, upd_role, set_role_vc; simpl.
                                    pose proof (vc_inc_le RoleCons0 (rs_vc (es_roles st RoleCons0)) RoleCons0) as Hinc; fold vc' in Hinc.
                                    apply Nat.leb_le; slia.
                               ---- destruct (Hr0 _ _ Hin0) as [-> _]; contradiction.
                       +++ intros Hc1. unfold st'; rewrite !upd_slot_other by slia. apply Hcg1; exact Hc1.
             ++ eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 1) (c1_pc := c1_pc);
                  try slia; try reflexivity; try exact Hvc_all; try (apply Hraw; exact Hs);
                  try (intros [_ [Hse _]]; contradiction);
                  try (intros [A [B [C D]]]; repeat split; auto).
                intros k Hk. unfold st'; rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- eapply wgmma_op_ring_inv_vc_mono with (c0_pc := 1) (c1_pc := c1_pc) (st := st);
               try exact Hg_lt'; try (left; slia); try reflexivity; try exact Hop.
             ++ intros r'. apply Hvc_all; unfold RoleCons0; slia.
             ++ intros s [Hlo _]. unfold st'; rewrite upd_slot_other by slia. reflexivity.
          -- exact (wgmma_unfenced_inv_read R total g 1 c1_pc st st' RoleCons0 s0 Hunf eq_refl Hg_lt' (or_introl (conj eq_refl (or_introl (conj eq_refl eq_refl))))).
        * (* c0_pc = 2: ActGenericRead RoleCons0 (2 * R + s0) *)
          destruct (Hraw s0 Hs0_lt) as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                     [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
          assert (Hc0_v : cons0_arrived_cycles R total g 2 s0 = g / R).
          { unfold cons0_arrived_cycles; rewrite andb_false_r; unfold s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hc1_ge : cons1_arrived_cycles R total g c1_pc s0 >= g / R).
          { unfold cons1_arrived_cycles, s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hph_S : mb_phase fm = S (g / R)).
          { assert (H1 : S (g / R) <= mb_phase fm) by (apply Oc0; split_and; try reflexivity; slia). slia. }
          destruct Hcases as [[D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]] | [ph [Hph1 [Hph2 _]]]];
            [| slia].
          destruct (D10 (g / R) ltac:(slia)) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
          assert (Hcg0' : g < total /\ s0 = g mod R /\ 1 <= 2 /\ 2 <= 6) by (split_and; try reflexivity; slia).
          destruct (Hcg0 Hcg0') as [Hv0 [Hv2 [Hrb0 _]]]. clear Hcg0'.
          wgmma_wf_cbn Hwf. fold s0. change (R + (R + 0)) with (2 * R).
          assert (Hpx2 : sl_proxy (es_slots st (2 * R + s0)) = VisBoth) by (apply Hf2; slia).
          assert (Hown2 : sl_owner (es_slots st (2 * R + s0)) = OwnerNone) by (apply D8; slia).
          rewrite Hpx2, Hown2, Hv2. simpl.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (vc' := vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0))).
          set (sl' := mk_slot_record (sl_writer (es_slots st (2 * R + s0)))
                        (epoch_pair_add RoleCons0 (vc' RoleCons0) (sl_readers (es_slots st (2 * R + s0))))
                        VisBoth OwnerNone).
          set (st' := upd_slot (upd_role (set_unfenced st (unfenced_add RoleCons0 (2 * R + s0) (es_unfenced st))) RoleCons0 (set_role_vc (es_roles st RoleCons0) vc')) (2 * R + s0) sl').
          match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
          assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
          { intros r Hr r'. unfold st', upd_slot, upd_role, set_role_vc; simpl.
            destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
          exists pg, p_pc, g, 3, c1_pc.
          split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             destruct (Nat.eq_dec s s0) as [-> | Hne].
             ++ exists fm, em.
                assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1) by reflexivity.
                assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
                  by (apply Hvc_all; unfold RoleCons0; slia).
                assert (Hc0_3 : cons0_arrived_cycles R total g 3 s0 = cons0_arrived_cycles R total g 2 s0)
                  by (unfold cons0_arrived_cycles; rewrite !andb_false_r; reflexivity).
                assert (Hrenv : es_roles st' (role_env st') = es_roles st (role_env st))
                  by (change (role_env st') with (role_env st); unfold st'; cbn [es_roles upd_slot]; rewrite upd_role_other by (unfold role_env, RoleCons0; slia); reflexivity).
                rewrite Hrc1, Hrenv, Hc0_3.
                split_conc; try reflexivity.
                ** eapply mbar_visible_mono; [exact Hle_c0 | exact Fv0].
                ** eapply mbar_visible_mono; [exact Hle_c0 | exact Ev0].
                ** intros _. slia.
                ** intros Hgt. exfalso. slia.
                ** intros Hgt. destruct (Ec1 Hgt) as [X1 [X2 [X3 X4]]].
                   unfold st'; rewrite upd_slot_other by slia; rewrite upd_slot_same; simpl.
                   split_and; try assumption.
                   intros re Hin.
                   destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[Hc _] | [_ Hin0]];
                     [unfold RoleCons0, RoleCons1 in Hc; slia | apply X4; exact Hin0].
                ** intros k Hk. destruct k as [|[|[|k']]]; try slia;
                     [unfold st'; rewrite upd_slot_other by slia; apply (Hwr 0 ltac:(slia))
                     | unfold st'; rewrite upd_slot_other by slia; apply (Hwr 1 ltac:(slia))
                     | unfold st'; rewrite upd_slot_same; simpl; apply (Hwr 2 ltac:(slia))].
                ** left. split_conc; try assumption; try (intros Hz; exfalso; slia).
                   --- intros k Hk. destruct k as [|[|[|k']]]; try slia;
                         [unfold st'; rewrite upd_slot_other by slia; apply (D8 0 ltac:(slia))
                         | unfold st'; rewrite upd_slot_other by slia; apply (D8 1 ltac:(slia))
                         | unfold st'; rewrite upd_slot_same; reflexivity].
                   --- intros prev Hprev. assert (Heqp : prev = g / R) by slia. subst prev.
                       exists fcvc. split_and; try assumption.
                       +++ intros k Hk. destruct k as [|[|[|k']]]; try slia;
                             [unfold st'; rewrite upd_slot_other by slia; apply (Hf2 0 ltac:(slia))
                             | unfold st'; rewrite upd_slot_other by slia; apply (Hf2 1 ltac:(slia))
                             | unfold st'; rewrite upd_slot_same; pose proof (Hf2 2 ltac:(slia)) as [_ Hv]; split; [reflexivity | exact Hv]].
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_other in Hin by slia.
                           destruct (Hr0 r re Hin) as [-> Hle].
                           split; [reflexivity | pose proof (Hle_c0 RoleCons0); slia].
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_other in Hin by slia.
                           apply Hr1; exact Hin.
                       +++ intros r re Hin. unfold st' in Hin; rewrite upd_slot_same in Hin; simpl in Hin.
                           destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[-> [Hle | [e1 [He1 Hle]]]] | [Hne0 Hin0]].
                           *** left; split; [reflexivity | unfold st', upd_slot, upd_role, set_role_vc; simpl; slia].
                           *** destruct (Hr2 _ _ He1) as [[_ He1le] | [Hc _]];
                                 [left; split; [reflexivity | unfold st', upd_slot, upd_role, set_role_vc; simpl;
                                         pose proof (vc_inc_le RoleCons0 (rs_vc (es_roles st RoleCons0)) RoleCons0) as Hinc; fold vc' in Hinc; slia]
                                 | unfold RoleCons0, RoleCons1 in Hc; slia].
                           *** destruct (Hr2 _ _ Hin0) as [[-> _] | [-> Hle]]; [contradiction | right; auto].
                       +++ intros Hm. exfalso. slia.
                       +++ intros _. split_and.
                           *** unfold st'; rewrite upd_slot_other by slia.
                               eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact Hv0].
                           *** unfold st'; rewrite upd_slot_same. unfold slot_has_visible_writer; simpl.
                               eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact Hv2].
                           *** intros _. unfold st'; rewrite upd_slot_other by slia.
                               eapply slot_readers_hb_mono; [exact Hle_c0 | apply Hrb0; slia].
                           *** intros _ re Hin. unfold st' in Hin; rewrite upd_slot_same in Hin; simpl in Hin.
                               destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[_ [Hle | [e1 [He1 Hle]]]] | [Hne0 _]].
                               ---- unfold vc_happens_after, st', upd_slot, upd_role, set_role_vc; simpl.
                                    apply Nat.leb_le; slia.
                               ---- destruct (Hr2 _ _ He1) as [[_ He1le] | [Hc _]];
                                      [unfold vc_happens_after, st', upd_slot, upd_role, set_role_vc; simpl;
                                       pose proof (vc_inc_le RoleCons0 (rs_vc (es_roles st RoleCons0)) RoleCons0) as Hinc; fold vc' in Hinc;
                                       apply Nat.leb_le; slia
                                      | unfold RoleCons0, RoleCons1 in Hc; slia].
                               ---- contradiction.
                       +++ intros Hc1. destruct (Hcg1 Hc1) as [A1 [A2 [A3 A4]]].
                           unfold st'; rewrite upd_slot_other by slia; rewrite upd_slot_same.
                           split_and; try assumption.
                           intros H3 re Hin; simpl in Hin.
                           destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[Hc _] | [_ Hin0]];
                             [unfold RoleCons0, RoleCons1 in Hc; slia | apply A4; assumption].
             ++ eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 2) (c1_pc := c1_pc);
                  try slia; try reflexivity; try exact Hvc_all; try (apply Hraw; exact Hs);
                  try (intros [_ [Hse _]]; contradiction);
                  try (intros [A [B [C D]]]; repeat split; auto).
                intros k Hk. unfold st'; rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- eapply wgmma_op_ring_inv_vc_mono with (c0_pc := 2) (c1_pc := c1_pc) (st := st);
               try exact Hg_lt'; try (left; slia); try reflexivity; try exact Hop.
             ++ intros r'. apply Hvc_all; unfold RoleCons0; slia.
             ++ intros s [Hlo _]. unfold st'; rewrite upd_slot_other by slia. reflexivity.
          -- exact (wgmma_unfenced_inv_read R total g 2 c1_pc st st' RoleCons0 (2 * R + s0) Hunf eq_refl Hg_lt' (or_introl (conj eq_refl (or_intror (conj eq_refl eq_refl))))).
        * (* c0_pc = 3: ActGenericWrite RoleCons0 (3 * R + g mod 2) *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
          assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          destruct (Hgt Hg_lt') as [A0 [A1 [_ [G0 Gpos]]]].
          destruct (A0 ltac:(slia)) as [W0 [W1 _]].
          pose proof (W0 ltac:(slia)) as Hwr_a0.
          wgmma_wf_cbn Hwf.
          change (R + (R + (R + 0))) with (3 * R).
          change (match snd (Nat.divmod g 1 0 1) with 0 => 1 | S _ => 0 end) with p_cur.
          rewrite Hwr_a0.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (vc' := vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0))).
          set (sl' := mk_slot_record (Some (RoleCons0, vc' RoleCons0)) [] VisGeneric OwnerNone).
          set (st' := upd_slot (upd_role st RoleCons0 (set_role_vc (es_roles st RoleCons0) vc')) (3 * R + p_cur) sl').
          match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
          assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
          { intros r Hr r'. unfold st', upd_slot, upd_role, set_role_vc; simpl.
            destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
          assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
            by (apply Hvc_all; unfold RoleCons0; slia).
          exists pg, p_pc, g, 4, c1_pc.
          split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 3) (c1_pc := c1_pc);
               try slia; try reflexivity; try exact Hvc_all; try (apply Hraw; exact Hs);
               try (intros [A [B [C D]]]; repeat split; auto; intros; slia).
             intros k Hk. unfold st'; rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8 |- *.
             simpl in P1, P2, P3, P4, P7, P8. cbn [andb Nat.eqb Nat.leb].
             split_and; try assumption; try (intros Hc; exfalso; slia).
             intros _. split_and; try (intros Hc; exfalso; slia).
             ++ intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. unfold st'; rewrite upd_slot_other by slia.
                   eapply slot_writable_mono; [exact Hle_c0 | apply W1; slia].
                ** intros _. unfold st'; rewrite upd_slot_same. simpl.
                   split_and; try reflexivity.
                   exists (vc' RoleCons0). split; [reflexivity | unfold vc_happens_after, upd_slot, upd_role, set_role_vc; simpl; apply Nat.leb_refl].
             ++ intros _. destruct (A1 ltac:(slia)) as [W1a R1a].
                unfold st'; rewrite upd_slot_other by slia. split; assumption.
             ++ intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
                unfold st'; rewrite !upd_slot_other by slia.
                split_and; [eapply slot_writable_mono; [exact Hle_c0 | exact X1]
                           | eapply slot_writable_mono; [exact Hle_c0 | exact X2]
                           | exact X3].
             ++ intros Hgp. destruct (Gpos Hgp) as [X1 [X2 [X3 [Rd0 [Rd1 [Rd2 [O0 [O1 [O2 [Px0 [Px1 Px2]]]]]]]]]]].
                unfold st'; rewrite !upd_slot_other by slia.
                split_and; try assumption.
                ** eapply slot_writer_hb_mono; [exact Hle_c0 | exact X1].
                ** eapply slot_writer_hb_mono; [exact Hle_c0 | exact X2].
                ** intros r re Hin. eapply vc_happens_after_mono; [exact Hle_c0 | apply Rd0; exact Hin].
                ** intros r re Hin. eapply vc_happens_after_mono; [| apply Rd2; exact Hin].
                   intros r'. unfold vc_join. apply Nat.max_le_compat_r. apply Hle_c0.
          -- unf_tac Hunf.
        * (* c0_pc = 4: ActGenericWrite RoleCons0 (3 * R + 4 + g mod 2) *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
          assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          destruct (Hgt Hg_lt') as [A0 [A1 [_ [G0 Gpos]]]].
          destruct (A0 ltac:(slia)) as [_ [W1 [R0 _]]].
          pose proof (W1 ltac:(slia)) as Hwr_b.
          wgmma_wf_cbn Hwf.
          change (R + (R + (R + 0))) with (3 * R).
          change (match snd (Nat.divmod g 1 0 1) with 0 => 1 | S _ => 0 end) with p_cur.
          rewrite Hwr_b.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (vc' := vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0))).
          set (sl' := mk_slot_record (Some (RoleCons0, vc' RoleCons0)) [] VisGeneric OwnerNone).
          set (st' := upd_slot (upd_role st RoleCons0 (set_role_vc (es_roles st RoleCons0) vc')) (3 * R + 4 + p_cur) sl').
          match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
          assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
          { intros r Hr r'. unfold st', upd_slot, upd_role, set_role_vc; simpl.
            destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
          assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
            by (apply Hvc_all; unfold RoleCons0; slia).
          exists pg, p_pc, g, 5, c1_pc.
          split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 4) (c1_pc := c1_pc);
               try slia; try reflexivity; try exact Hvc_all; try (apply Hraw; exact Hs);
               try (intros [A [B [C D]]]; repeat split; auto; intros; slia).
             intros k Hk. unfold st'; rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
          -- unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8 |- *.
             simpl in P1, P2, P3, P4, P7, P8. cbn [andb Nat.eqb Nat.leb].
             split_and; try assumption; try (intros Hc; exfalso; slia).
             intros _. split_and; try (intros Hc; exfalso; slia).
             ++ intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. destruct (R0 ltac:(slia)) as [X1 [X2 [[we [Xw Hha]] X3]]].
                   unfold st'; rewrite upd_slot_other by slia.
                   split_and; try assumption.
                   exists we; split; [exact Xw | eapply vc_happens_after_mono; [exact Hle_c0 | exact Hha]].
                ** intros _. unfold st'; rewrite upd_slot_same. simpl.
                   split_and; try reflexivity.
                   exists (vc' RoleCons0). split; [reflexivity | unfold vc_happens_after, upd_slot, upd_role, set_role_vc; simpl; apply Nat.leb_refl].
             ++ intros _. destruct (A1 ltac:(slia)) as [W1a R1a].
                unfold st'; rewrite upd_slot_other by slia. split; assumption.
             ++ intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
                unfold st'; rewrite !upd_slot_other by slia.
                split_and; [eapply slot_writable_mono; [exact Hle_c0 | exact X1]
                           | eapply slot_writable_mono; [exact Hle_c0 | exact X2]
                           | exact X3].
             ++ intros Hgp. destruct (Gpos Hgp) as [X1 [X2 [X3 [Rd0 [Rd1 [Rd2 [O0 [O1 [O2 [Px0 [Px1 Px2]]]]]]]]]]].
                unfold st'; rewrite !upd_slot_other by slia.
                split_and; try assumption.
                ** eapply slot_writer_hb_mono; [exact Hle_c0 | exact X1].
                ** eapply slot_writer_hb_mono; [exact Hle_c0 | exact X2].
                ** intros r re Hin. eapply vc_happens_after_mono; [exact Hle_c0 | apply Rd0; exact Hin].
                ** intros r re Hin. eapply vc_happens_after_mono; [| apply Rd2; exact Hin].
                   intros r'. unfold vc_join. apply Nat.max_le_compat_r. apply Hle_c0.
          -- unf_tac Hunf.
        * (* c0_pc = 5: ActFenceProxyAsync RoleCons0 false *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
          assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          destruct (Hgt Hg_lt') as [A0 [A1 [_ [G0 Gpos]]]].
          destruct (A0 ltac:(slia)) as [_ [_ [R0 R1]]].
          destruct (R0 ltac:(slia)) as [Ao0 [Ar0 [[we0 [Hw0 Hha0]] Apx0]]].
          destruct (R1 ltac:(slia)) as [Bo0 [Br0 [[weB [HwB HhaB]] Bpx0]]].
          simpl in Apx0, Bpx0.
          wgmma_wf_cbn Hwf.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          destruct (fence_proxy_async_fold_spec RoleCons0 (rs_vc (es_roles st RoleCons0)) (seq 0 (es_n_slots st)) st)
            as [F1 [F2 [F3 [F4 [F5 Fsl]]]]].
          fence_state_set F1.
          assert (Hraw_unch : forall s, s < R -> forall k, k < 3 -> es_slots st' (k * R + s) = es_slots st (k * R + s)).
          { intros s Hs k Hk. destruct (Fsl (k * R + s)) as [_ [_ [_ [_ [_ Fu]]]]]. apply Fu.
            intros we Hw.
            destruct (Hraw s Hs) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hwr _]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
            specialize (Hwr k Hk). rewrite Hw in Hwr. destruct Hwr as [Hwr _]. unfold role_env, RoleCons0 in Hwr. slia. }
          exists pg, p_pc, g, 6, c1_pc.
          split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- rewrite F1; exact Hnr.
          -- rewrite F2; exact Hns.
          -- rewrite F3; exact Hth.
          -- intros mid Hmid. rewrite F5. apply Hmb_hi; exact Hmid.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 5) (c1_pc := c1_pc);
               try slia; try reflexivity; try (rewrite F1; reflexivity); try (rewrite F5; reflexivity);
               try (apply Hraw; exact Hs);
               try (intros [_ [_ [_ Hc]]]; exfalso; slia);
               try (intros [A [B [C D]]]; repeat split; auto).
             ++ apply Hraw_unch; exact Hs.
             ++ intros r Hr r'. rewrite F4. slia.
          -- unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8 |- *.
             rewrite !F4. simpl in P1, P2, P3, P4, P7, P8. cbn [andb Nat.eqb Nat.leb].
             split_and; try assumption; try (intros Hc; exfalso; slia).
             intros _. split_and; try (intros Hc; exfalso; slia).
             ++ intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. destruct (Fsl (3 * R + p_cur)) as [Fw [Fr [Fo [Fp _]]]].
                   split_and; [rewrite Fo; exact Ao0 | rewrite Fr; exact Ar0 | exists we0; rewrite Fw; split; assumption |].
                   apply Fp; [apply in_seq; slia | exact Apx0 | exists we0; split; assumption].
                ** intros _. destruct (Fsl (3 * R + 4 + p_cur)) as [Fw [Fr [Fo [Fp _]]]].
                   split_and; [rewrite Fo; exact Bo0 | rewrite Fr; exact Br0 | exists weB; rewrite Fw; split; assumption |].
                   apply Fp; [apply in_seq; slia | exact Bpx0 | exists weB; split; assumption].
             ++ intros _. destruct (A1 ltac:(slia)) as [W1a R1a]. split.
                ** intros Hc13. destruct (Fsl (3 * R + 2 + p_cur)) as [Fw [Fr [Fo _]]].
                   pose proof (W1a Hc13) as Hw.
                   unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before in Hw |- *.
                   rewrite Fo, Fw, Fr. exact Hw.
                ** intros Hc14. destruct (R1a Hc14) as [X1 [X2 [[we1 [Xw1 Hha1]] X3]]].
                   destruct (Fsl (3 * R + 2 + p_cur)) as [_ [_ [_ [_ [_ Fu]]]]].
                   rewrite Fu; [split_and; try assumption; exists we1; split; assumption |].
                   intros we Hwe. rewrite Xw1 in Hwe. inversion Hwe.
             ++ intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
                split_and;
                  [ destruct (Fsl (3 * R + p_oth)) as [Fw [Fr [Fo _]]];
                    unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before in X1 |- *;
                    rewrite Fo, Fw, Fr; exact X1
                  | destruct (Fsl (3 * R + 4 + p_oth)) as [Fw [Fr [Fo _]]];
                    unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before in X2 |- *;
                    rewrite Fo, Fw, Fr; exact X2
                  | destruct (Fsl (3 * R + 2 + p_oth)) as [Fw [Fr [Fo _]]];
                    unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before in X3 |- *;
                    rewrite Fo, Fw, Fr; exact X3 ].
             ++ intros Hgp. destruct (Gpos Hgp) as [X1 [X2 [X3 [Rd0 [Rd1 [Rd2 [O0 [O1 [O2 [Px0 [Px1 Px2]]]]]]]]]]].
                destruct (Fsl (3 * R + p_oth)) as [_ [_ [_ [_ [Fn0 _]]]]].
                destruct (Fsl (3 * R + 2 + p_oth)) as [_ [_ [_ [_ [Fn1 _]]]]].
                destruct (Fsl (3 * R + 4 + p_oth)) as [_ [_ [_ [_ [Fn2 _]]]]].
                rewrite Fn0, Fn1, Fn2 by (rewrite ?Px0, ?Px1, ?Px2; discriminate).
                split_and; assumption.
          -- eapply wgmma_unfenced_inv_fence; [exact Hunf | reflexivity | left; split; reflexivity].
        * (* c0_pc = 6: ActMbarArrive RoleCons0 (R + s0) 1 false *)
          destruct (Hraw s0 Hs0_lt) as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
                     [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
          assert (Hc0_v : cons0_arrived_cycles R total g 6 s0 = g / R).
          { unfold cons0_arrived_cycles; rewrite andb_false_r; unfold s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hc0_6 : cons0_arrived_cycles R total g 7 s0 = S (g / R)).
          { unfold cons0_arrived_cycles; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'), Nat.eqb_refl; simpl;
            unfold s0; rewrite ring_slot_phase_current by slia; slia. }
          assert (Hph_S : mb_phase fm = S (g / R)).
          { assert (H1 : S (g / R) <= mb_phase fm) by (apply Oc0; split_and; try reflexivity; slia). slia. }
          destruct Hcases as [[D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 D10]]]]]]]]] | [ph [Hph1 [Hph2 _]]]];
            [| slia].
          destruct (D10 (g / R) ltac:(slia)) as [fcvc [Hf1 [Hf2 [Hr0 [Hr1 [Hr2 [Hmin [Hcg0 Hcg1]]]]]]]].
          assert (Hcg0' : g < total /\ s0 = g mod R /\ 1 <= 6 /\ 6 <= 6) by (split_and; try reflexivity; slia).
          destruct (Hcg0 Hcg0') as [Hv0 [Hv2 [Hrb0 Hrb2]]]. clear Hcg0'.
          assert (Hc1_rng : cons1_arrived_cycles R total g c1_pc s0 = g / R \/
                            cons1_arrived_cycles R total g c1_pc s0 = S (g / R)).
          { unfold cons1_arrived_cycles; unfold s0; rewrite ring_slot_phase_current by slia.
            destruct ((g <? total) && (g mod R =? g mod R) && (6 <=? c1_pc)); slia. }
          wgmma_wf_cbn Hwf. fold s0.
          rewrite Eem, Ev0, Hth, E1. unfold wgmma_threads, RoleCons0; simpl.
          destruct Hc1_rng as [Hc1_eq | Hc1_S].
          -- (* RoleCons1 has NOT arrived yet: mb_arrived em = 0 -> 128 < 256 (does not complete) *)
             assert (Ha0 : mb_arrived em = 0) by (rewrite Em2, Hc0_v, Hc1_eq, Nat.eqb_refl; reflexivity).
             rewrite Ha0. simpl.
             unfold mbar_maybe_complete. simpl. rewrite E2, Em3, Em4, Em5. simpl.
             split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
             set (em' := mk_mbar_record 256 RoleProd (mb_init_vc em) (mb_fenced_init em)
                           (mb_phase em) 128 0 0 0 (vc_join (mb_phase_vc em) (rs_vc (es_roles st RoleCons0)))
                           (mb_phase_slots em) (mb_completed_vcs em)).
             set (st' := upd_mbar st (R + s0) em').
             exists pg, p_pc, g, 7, c1_pc.
             split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
             ++ unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
             ++ intros mid Hmid. unfold st'; rewrite upd_mbar_other by slia. apply Hmb_hi; exact Hmid.
             ++ intros s Hs.
                destruct (Nat.eq_dec s s0) as [-> | Hne].
                ** exists fm, em'.
                   unfold st'; rewrite upd_mbar_same, upd_mbar_other by slia.
                   rewrite Hc0_6, Hc1_eq.
                   change (mb_phase em') with (mb_phase em).
                   split_conc; try reflexivity; try slia.
                   --- unfold mbar_visible_to in Ev0 |- *; rewrite E2 in Ev0; simpl in Ev0 |- *; exact Ev0.
                   --- unfold mbar_visible_to in Ev1 |- *; rewrite E2 in Ev1; simpl in Ev1 |- *; exact Ev1.
                   --- replace (S (g / R) =? g / R) with false by (symmetry; apply Nat.eqb_neq; slia). reflexivity.
                   --- intros _.
                       assert (Hle_j : forall r', rs_vc (es_roles st RoleCons0) r' <=
                                                  vc_join (mb_phase_vc em) (rs_vc (es_roles st RoleCons0)) r')
                         by (intros r'; apply vc_join_le_r).
                       split_and.
                       +++ eapply slot_writer_hb_mono; [exact Hle_j | apply slot_visible_to_hb; exact Hv0].
                       +++ eapply slot_readers_hb_mono; [exact Hle_j | apply Hrb0; slia].
                       +++ eapply slot_writer_hb_mono; [exact Hle_j | apply slot_visible_to_hb; exact Hv2].
                       +++ intros re Hin. eapply vc_happens_after_mono; [exact Hle_j | apply Hrb2; [slia | exact Hin]].
                   --- left. split_conc; try assumption.
                       intros prev Hprev. assert (Heqp : prev = g / R) by slia. subst prev.
                       exists fcvc. split_and; try assumption; try (intros Hc; exfalso; slia).
                       intros [_ [_ [_ Hc]]]; exfalso; slia.
                ** eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 6) (c1_pc := c1_pc);
                     try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
                     try (intros [_ [Hse _]]; contradiction);
                     try (intros [A [B [C D]]]; repeat split; auto).
                   --- unfold st'; rewrite upd_mbar_other by slia; reflexivity.
                   --- unfold st'; rewrite upd_mbar_other by slia; reflexivity.
                   --- unfold cons0_arrived_cycles; fold s0; rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (g <? total); reflexivity.
             ++ eapply wgmma_op_ring_inv_vc_mono with (c0_pc := 6) (c1_pc := c1_pc) (st := st);
                  try exact Hg_lt'; try (right; right; left; slia); try reflexivity; try (intros; reflexivity); try exact Hop;
                  intros r'; slia.
             ++ unf_tac Hunf.
          -- (* RoleCons1 ALREADY arrived: mb_arrived em = 128 -> 256 = 256 (COMPLETES empty_mbar!) *)
             assert (Ha128 : mb_arrived em = 128) by (rewrite Em2, Hc0_v, Hc1_S; replace (g / R =? S (g / R)) with false by (symmetry; apply Nat.eqb_neq; slia); reflexivity).
             rewrite Ha128. simpl.
             unfold mbar_maybe_complete. simpl. rewrite E2, Em3, Em4, Em5, Em6. simpl.
             split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
             set (env_r := role_env st).
             set (env_e := S (rs_vc (es_roles st env_r) env_r)).
             set (ecvc := vc_set env_r env_e (vc_join (mb_phase_vc em) (rs_vc (es_roles st RoleCons0)))).
             set (em' := mk_mbar_record 256 RoleProd (mb_init_vc em) (mb_fenced_init em)
                           (S (mb_phase em)) 0 0 0 0 vc_empty []
                           (fun p' => if p' =? mb_phase em then Some ecvc else mb_completed_vcs em p')).
             set (st' := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (R + s0) em').
             match goal with |- wgmma_conc_core _ _ ?ST _ => change ST with st' end.
             assert (Hrc0 : es_roles st' RoleCons0 = es_roles st RoleCons0)
               by (unfold st'; cbn [es_roles upd_mbar]; rewrite upd_role_other by (unfold env_r, role_env, RoleCons0; slia); reflexivity).
             assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1)
               by (unfold st'; cbn [es_roles upd_mbar]; rewrite upd_role_other by (unfold env_r, role_env, RoleCons1; slia); reflexivity).
             assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
             { intros r Hr r'. unfold st'; cbn [es_roles upd_mbar].
               destruct (Nat.eq_dec r env_r) as [-> | Hner].
               - rewrite upd_role_same; simpl; unfold vc_set, env_e; destruct (Nat.eqb_spec r' env_r) as [-> | _]; slia.
               - rewrite upd_role_other by exact Hner; slia. }
             exists pg, p_pc, g, 7, c1_pc.
             split_conc; try (intros _; left; slia); try (intros Hc; exfalso; slia).
             ++ unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
             ++ intros mid Hmid. unfold st'; rewrite upd_mbar_other by slia. apply Hmb_hi; exact Hmid.
             ++ intros s Hs.
                destruct (Nat.eq_dec s s0) as [-> | Hne].
                ** exists fm, em'.
                   rewrite Hrc0, Hrc1, Hc0_6, Hc1_S.
                   unfold st'; cbn [es_mbars es_slots es_n_roles].
                   rewrite upd_mbar_same, upd_mbar_other by slia.
                   change (mb_phase em') with (S (mb_phase em)).
                   split_conc; try reflexivity; try slia.
                   --- unfold mbar_visible_to in Ev0 |- *; rewrite E2 in Ev0; simpl in Ev0 |- *; exact Ev0.
                   --- unfold mbar_visible_to in Ev1 |- *; rewrite E2 in Ev1; simpl in Ev1 |- *; exact Ev1.
                   --- rewrite Nat.eqb_refl; reflexivity.
                   --- intros k Hk. pose proof (Hwr k Hk) as Hwrk.
                       change (es_slots (upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (R + s0) em')) with (es_slots st).
                       change (role_env (upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (R + s0) em')) with (role_env st).
                       destruct (sl_writer (es_slots st (k * R + s0))) as [[wr we]|]; [| exact I].
                       destruct Hwrk as [-> Hwe]. split; [reflexivity|].
                       cbn [es_roles upd_mbar]. fold env_r. rewrite upd_role_same. cbn [rs_vc set_role_vc].
                       rewrite vc_set_same. unfold env_e. fold env_r in Hwe. slia.
                   --- left. split_conc; try assumption.
                       intros prev Hprev. assert (Heqp : prev = g / R) by slia. subst prev.
                       exists fcvc. split_and; try assumption; try (intros [_ [_ [_ Hc]]]; exfalso; slia).
                       intros _. exists ecvc. split.
                       +++ simpl. replace (g / R =? mb_phase em) with true by (symmetry; apply Nat.eqb_eq; slia). reflexivity.
                       +++ destruct (Ec1 ltac:(slia)) as [C1w [C1r [C1bw C1br]]].
                           assert (Hle_c0 : forall r', r' < 3 -> rs_vc (es_roles st RoleCons0) r' <= ecvc r').
                           { intros r' Hr'. unfold ecvc, vc_set.
                             replace (r' =? env_r) with false by (symmetry; apply Nat.eqb_neq; unfold env_r, role_env; slia).
                             apply vc_join_le_r. }
                           assert (Hle_em : forall r', r' < 3 -> mb_phase_vc em r' <= ecvc r').
                           { intros r' Hr'. unfold ecvc, vc_set.
                             replace (r' =? env_r) with false by (symmetry; apply Nat.eqb_neq; unfold env_r, role_env; slia).
                             apply vc_join_le_l. }
                           intros k Hk.
                           change (es_slots (upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (R + s0) em')) with (es_slots st).
                           split.
                           *** unfold slot_writer_happens_before. pose proof (Hwr k Hk) as Hwrk.
                               destruct (sl_writer (es_slots st (k * R + s0))) as [[wr we]|]; [| reflexivity].
                               destruct Hwrk as [-> Hwe]. unfold vc_happens_after, ecvc, env_e.
                               fold env_r. fold env_r in Hwe. rewrite vc_set_same. apply Nat.leb_le; slia.
                           *** unfold slot_readers_happen_before. apply forallb_forall. intros [r re] Hin.
                               destruct k as [|[|[|k']]]; try slia.
                               ---- rewrite Nat.mul_0_l, Nat.add_0_l in Hin.
                                    pose proof (Hrb0 ltac:(slia)) as Hrb0'.
                                    unfold slot_readers_happen_before in Hrb0'. rewrite forallb_forall in Hrb0'.
                                    pose proof (Hrb0' _ Hin) as Hha.
                                    destruct (Hr0 _ _ Hin) as [-> _].
                                    unfold vc_happens_after in Hha |- *. apply Nat.leb_le in Hha. apply Nat.leb_le.
                                    pose proof (Hle_c0 RoleCons0 ltac:(unfold RoleCons0; slia)). slia.
                               ---- rewrite Nat.mul_1_l in Hin.
                                    unfold slot_readers_happen_before in C1r. rewrite forallb_forall in C1r.
                                    pose proof (C1r _ Hin) as Hha.
                                    destruct (Hr1 _ _ Hin) as [-> _].
                                    unfold vc_happens_after in Hha |- *. apply Nat.leb_le in Hha. apply Nat.leb_le.
                                    pose proof (Hle_em RoleCons1 ltac:(unfold RoleCons1; slia)). slia.
                               ---- destruct (Hr2 _ _ Hin) as [[-> _] | [-> _]].
                                    ++++ pose proof (Hrb2 ltac:(slia) re Hin) as Hha.
                                         unfold vc_happens_after in Hha |- *. apply Nat.leb_le in Hha. apply Nat.leb_le.
                                         pose proof (Hle_c0 RoleCons0 ltac:(unfold RoleCons0; slia)). slia.
                                    ++++ pose proof (C1br re Hin) as Hha.
                                         unfold vc_happens_after in Hha |- *. apply Nat.leb_le in Hha. apply Nat.leb_le.
                                         pose proof (Hle_em RoleCons1 ltac:(unfold RoleCons1; slia)). slia.
                ** eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 6) (c1_pc := c1_pc);
                     try slia; try reflexivity; try (intros; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
                     try (intros [_ [Hse _]]; contradiction);
                     try (intros [A [B [C D]]]; repeat split; auto).
                   --- unfold st'; rewrite upd_mbar_other by slia; reflexivity.
                   --- unfold st'; rewrite upd_mbar_other by slia; reflexivity.
                   --- unfold cons0_arrived_cycles; fold s0; rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (g <? total); reflexivity.
             ++ eapply wgmma_op_ring_inv_vc_mono with (c0_pc := 6) (c1_pc := c1_pc) (st := st);
                  try exact Hg_lt'; try (right; right; left; slia); try reflexivity; try (intros; reflexivity); try exact Hop;
                  try (rewrite Hrc0; reflexivity); try (rewrite Hrc1; reflexivity);
                  try (intros r'; rewrite ?Hrc0, ?Hrc1; slia).
             ++ unf_tac Hunf.
      + (* Phase B: 8 <= c0_pc <= 12, 7 <= c1_pc <= 11 *)
        destruct c0_pc as [|[|[|[|[|[|[|[|[|[|[|[|[|?]]]]]]]]]]]]]; try slia;
          simpl in Htail; inversion Htail; subst act rest; clear Htail; try discriminate.
        * (* c0_pc = 8: ActWgmmaFence RoleCons0 *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          wgmma_wf_cbn Hwf.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (st' := upd_role st RoleCons0 (mk_role_state (rs_vc (es_roles st RoleCons0))
                        (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                        (rs_wgmma_queue (es_roles st RoleCons0)) (rs_wgmma_pending_smem (es_roles st RoleCons0))
                        (rs_wgmma_pending_regs (es_roles st RoleCons0)) []
                        (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
          exists pg, p_pc, g, 9, c1_pc.
          split_conc; try (intros _; right; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 8) (c1_pc := c1_pc);
               try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
               try (intros [_ [_ [_ Hc]]]; exfalso; slia).
             intros r Hr r'. unfold st'. destruct (Nat.eq_dec r RoleCons0) as [-> | Hne]; [rewrite upd_role_same; simpl; slia | rewrite upd_role_other by exact Hne; slia].
          -- unfold wgmma_op_ring_inv; cbv zeta.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8 |- *.
             unfold st', upd_role; simpl in *.
             split_and; try assumption; try reflexivity.
             intros _. destruct (Hgt Hg_lt') as [_ [_ [B0 [G0 Gpos]]]].
             split_and; try (intros Hc; exfalso; slia); try exact G0; try exact Gpos.
             intros _; exact (B0 ltac:(slia)).
          -- unf_tac Hunf.
        * (* c0_pc = 9: ActWgmmaIssue RoleCons0 [3*R+p_cur; 3*R+4+p_cur] [0] *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
          assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8. simpl in P1, P3, P5.
          destruct (Hgt Hg_lt') as [_ [_ [B0 [G0 Gpos]]]].
          destruct (B0 ltac:(slia)) as [Px0 [Px1 [Px2 [Rr0 [Rr1 [Rr2 [V0 [V1 [V2 [V3 [O0 [O1 O2]]]]]]]]]]]].
          cbn [Nat.leb] in O0.
          wgmma_wf_cbn Hwf. cbn [forallb].
          change (R + (R + (R + 0))) with (3 * R).
          change (match snd (Nat.divmod g 1 0 1) with 0 => 1 | S _ => 0 end) with p_cur.
          rewrite P5, Px0, Px2, O0, V0, V1.
          assert (Ho2_ok : slot_owner_allows_wgmma (sl_owner (es_slots st (3 * R + 4 + p_cur))) = true).
          { destruct (c1_pc <=? 8); rewrite O2; reflexivity. }
          rewrite Ho2_ok. simpl.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (st1 := upd_role st RoleCons0 (mk_role_state (rs_vc (es_roles st RoleCons0))
                        (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                        (rs_wgmma_queue (es_roles st RoleCons0)) ([3 * R + p_cur; 3 * R + 4 + p_cur] ++ rs_wgmma_pending_smem (es_roles st RoleCons0))
                        ([0] ++ rs_wgmma_pending_regs (es_roles st RoleCons0)) []
                        (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
          match goal with |- wgmma_conc_core _ _ ?ST _ => set (st' := ST) end.
          exists pg, p_pc, g, 10, c1_pc.
          split_conc; try (intros _; right; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 9) (c1_pc := c1_pc);
               try slia; try reflexivity; try (apply Hraw; exact Hs);
               try (intros [_ [_ [_ Hc]]]; exfalso; slia).
             ++ intros k Hk. unfold st'; cbn [es_slots].
                rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia).
                rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
             ++ intros r Hr r'. unfold st', st1. cbn [es_roles upd_slot].
                destruct (Nat.eq_dec r RoleCons0) as [-> | Hne]; [rewrite upd_role_same; simpl; slia | rewrite upd_role_other by exact Hne; slia].
          -- unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt').
             assert (Hrc1 : es_roles st' RoleCons1 = es_roles st RoleCons1) by reflexivity.
             rewrite Hrc1.
             change (rs_wgmma_pending_smem (es_roles st' RoleCons0)) with ([3 * R + p_cur; 3 * R + 4 + p_cur] ++ rs_wgmma_pending_smem (es_roles st RoleCons0)).
             change (rs_wgmma_pending_regs (es_roles st' RoleCons0)) with ([0] ++ rs_wgmma_pending_regs (es_roles st RoleCons0)).
             change (rs_wgmma_touched_regs (es_roles st' RoleCons0)) with ([] : list nat).
             change (rs_wgmma_queue (es_roles st' RoleCons0)) with (rs_wgmma_queue (es_roles st RoleCons0)).
             change (rs_vc (es_roles st' RoleCons0)) with (rs_vc (es_roles st RoleCons0)).
             rewrite P1, P3. cbn [andb Nat.eqb Nat.leb app].
             split_and; try assumption; try reflexivity.
             intros _. split_and; try (intros Hc; exfalso; slia).
             ++ intros _. unfold st', st1. cbn [fold_left].
                replace (R + (R + (R + 0)) + 4 + p_cur =? R + (R + (R + 0)) + p_cur) with false by (symmetry; apply Nat.eqb_neq; slia).
                change (R + (R + (R + 0))) with (3 * R).
                repeat first [rewrite upd_slot_same; cbn [sl_proxy sl_readers sl_writer sl_owner]
                             | rewrite upd_slot_other by slia].
                cbn [es_slots upd_role set_unfenced].
                split_and; try assumption; try reflexivity.
                ** rewrite O0; reflexivity.
                ** cbn [Nat.leb] in O2; destruct (c1_pc <=? 8); rewrite O2; simpl; [reflexivity | right; reflexivity].
             ++ intros Hg0. destruct (G0 Hg0) as [X1 [X2 X3]].
                unfold st', st1; cbn [fold_left]; rewrite !upd_slot_other by slia. cbn [es_slots upd_role set_unfenced]. split_and; assumption.
             ++ intros Hgp. destruct (Gpos Hgp) as [X1 [X2 [X3 [Rd0 [Rd1 [Rd2 [Oo0 [Oo1 [Oo2 [Pxo0 [Pxo1 Pxo2]]]]]]]]]]].
                unfold st', st1; cbn [fold_left]; rewrite !upd_slot_other by slia. cbn [es_slots upd_role set_unfenced]. split_and; assumption.
          -- unf_tac Hunf.
        * (* c0_pc = 10: ActWgmmaCommit RoleCons0 *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8. simpl in P1, P3, P7.
          wgmma_wf_cbn Hwf.
          split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
          set (st' := upd_role st RoleCons0 (mk_role_state (rs_vc (es_roles st RoleCons0))
                        (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                        (rs_wgmma_queue (es_roles st RoleCons0) ++ [mk_wgmma_group (rs_wgmma_pending_smem (es_roles st RoleCons0)) (rs_wgmma_pending_regs (es_roles st RoleCons0))])
                        [] [] (rs_wgmma_touched_regs (es_roles st RoleCons0))
                        (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
          exists pg, p_pc, g, 11, c1_pc.
          split_conc; try (intros _; right; slia); try (intros Hc; exfalso; slia).
          -- unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
          -- intros s Hs.
             eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 10) (c1_pc := c1_pc);
               try slia; try reflexivity; try (intros; reflexivity); try (apply Hraw; exact Hs);
               try (intros [_ [_ [_ Hc]]]; exfalso; slia).
             intros r Hr r'. unfold st'. destruct (Nat.eq_dec r RoleCons0) as [-> | Hne]; [rewrite upd_role_same; simpl; slia | rewrite upd_role_other by exact Hne; slia].
          -- unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
             rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt').
             unfold st', upd_role; simpl in *.
             rewrite P1, P3, P7.
             split_and; try assumption; try reflexivity.
             intros _. destruct (Hgt Hg_lt') as [_ [_ [B0 [G0 Gpos]]]].
             split_and; try (intros Hc; exfalso; slia); try exact G0; try exact Gpos.
             intros _; exact (B0 ltac:(slia)).
          -- unf_tac Hunf.
        * (* c0_pc = 11: ActWgmmaWait RoleCons0 1 *)
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop.
          set (p_cur := g mod 2) in *. set (p_oth := 1 - p_cur) in *.
          assert (Hpcur : p_cur < 2) by (unfold p_cur; apply Nat.mod_upper_bound; slia).
          assert (Hpoth : p_oth < 2) by (unfold p_oth; slia).
          destruct Hop as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 Hgt]]]]]]]].
          rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt') in P1, P2, P3, P4, P7, P8. simpl in P1, P3, P7.
          destruct (Hgt Hg_lt') as [_ [_ [B0 [G0 Gpos]]]].
          wgmma_wf_cbn Hwf. rewrite P7.
          destruct (Nat.eq_dec g 0) as [-> | Hgnz].
          -- (* g = 0: queue length 1, retire_n = 0, no slots retired! *)
             simpl. split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
             set (st' := upd_role st RoleCons0 (mk_role_state (vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0)))
                           (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                           [mk_wgmma_group [3 * R + p_cur; 3 * R + 4 + p_cur] [0]]
                           (rs_wgmma_pending_smem (es_roles st RoleCons0)) (rs_wgmma_pending_regs (es_roles st RoleCons0))
                           (rs_wgmma_touched_regs (es_roles st RoleCons0))
                           (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
             assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
             { intros r Hr r'. unfold st', upd_role; simpl. destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
             assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
               by (apply Hvc_all; unfold RoleCons0; slia).
             exists pg, p_pc, 0, 12, c1_pc.
             split_conc; try (intros _; right; slia); try (intros Hc; exfalso; slia).
             ++ unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
             ++ intros s Hs.
                eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := 0) (c0_pc := 11) (c1_pc := c1_pc);
                  try slia; try reflexivity; try (intros; reflexivity); try exact Hvc_all; try (apply Hraw; exact Hs);
                  try (intros [_ [_ [_ Hc]]]; exfalso; slia).
             ++ unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
                rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt').
                split_and; try assumption; try reflexivity.
                intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. destruct (B0 ltac:(slia)) as [Px0 [Px1 [Px2 [Rr0 [Rr1 [Rr2 [V0 [V1 [V2 [V3 [O0 [O1 O2]]]]]]]]]]]].
                   split_and; try assumption.
                   --- eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact V0].
                   --- eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact V1].
                ** intros _. destruct (G0 eq_refl) as [X1 [X2 X3]].
                   split_and; [eapply slot_writable_mono; [exact Hle_c0 | exact X1]
                              | eapply slot_writable_mono; [exact Hle_c0 | exact X2]
                              | exact X3].
             ++ unf_tac Hunf.
          -- (* g > 0: queue length 2, retire_n = 1, retires [3*R+p_oth; 3*R+4+p_oth]! *)
             rewrite (proj2 (Nat.eqb_neq _ _) Hgnz). simpl.
             split; [discriminate|]. intros st' Hok; inversion Hok; subst st'; clear Hok.
             set (vc' := vc_inc RoleCons0 (rs_vc (es_roles st RoleCons0))).
             set (st1 := upd_role st RoleCons0 (mk_role_state vc'
                           (rs_cp_queue (es_roles st RoleCons0)) (rs_cp_pending (es_roles st RoleCons0))
                           [mk_wgmma_group [3 * R + p_cur; 3 * R + 4 + p_cur] [0]]
                           (rs_wgmma_pending_smem (es_roles st RoleCons0)) (rs_wgmma_pending_regs (es_roles st RoleCons0))
                           (rs_wgmma_touched_regs (es_roles st RoleCons0))
                           (rs_bulk_queue (es_roles st RoleCons0)) (rs_bulk_pending (es_roles st RoleCons0)))).
             match goal with |- wgmma_conc_core _ _ ?ST _ => set (st' := ST) end.
             assert (Hvc_all : forall r, r <= 3 -> forall r', rs_vc (es_roles st r) r' <= rs_vc (es_roles st' r) r').
             { intros r Hr r'. unfold st', st1, upd_slot, upd_role; simpl.
               destruct (Nat.eqb_spec r RoleCons0) as [-> | _]; [apply vc_inc_le | slia]. }
             assert (Hle_c0 : forall r', rs_vc (es_roles st RoleCons0) r' <= rs_vc (es_roles st' RoleCons0) r')
               by (apply Hvc_all; unfold RoleCons0; slia).
             exists pg, p_pc, g, 12, c1_pc.
             split_conc; try (intros _; right; slia); try (intros Hc; exfalso; slia).
             ++ unfold cons0_tail; rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt'); reflexivity.
             ++ intros s Hs.
                eapply wgmma_raw_slot_inv_frame with (st := st) (pg := pg) (p_pc := p_pc) (g := g) (c0_pc := 11) (c1_pc := c1_pc);
                  try slia; try reflexivity; try exact Hvc_all; try (apply Hraw; exact Hs);
                  try (intros [_ [_ [_ Hc]]]; exfalso; slia).
                intros k Hk. unfold st'; cbn [es_slots].
                rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia).
                rewrite upd_slot_other by (destruct k as [|[|[|k']]]; slia). reflexivity.
             ++ unfold wgmma_op_ring_inv; cbv zeta; fold p_cur; fold p_oth.
                rewrite (proj2 (Nat.ltb_lt _ _) Hg_lt').
                split_and; try assumption; try reflexivity.
                intros _. split_and; try (intros Hc; exfalso; slia).
                ** intros _. destruct (B0 ltac:(slia)) as [Px0 [Px1 [Px2 [Rr0 [Rr1 [Rr2 [V0 [V1 [V2 [V3 [O0 [O1 O2]]]]]]]]]]]].
                   unfold st'; cbn [es_slots]. rewrite !upd_slot_other by slia.
                   split_and; try assumption.
                   --- eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact V0].
                   --- eapply slot_has_visible_writer_mono; [exact Hle_c0 | exact V1].
                ** intros _. destruct (Gpos ltac:(slia)) as [W0 [W1 [W2 [Rd0 [Rd1 [Rd2 [Oo0 [Oo1 [Oo2 [Pxo0 [Pxo1 Pxo2]]]]]]]]]]].
                   cbn [Nat.eqb] in Oo0, Oo2.
                   unfold st', st1; cbn [fold_left].
                   replace (R + (R + (R + 0)) + 4 + p_oth =? R + (R + (R + 0)) + p_oth) with false by (symmetry; apply Nat.eqb_neq; slia).
                   change (R + (R + (R + 0))) with (3 * R).
                   repeat first [rewrite upd_slot_same; cbn [sl_proxy sl_readers sl_writer sl_owner]
                                | rewrite upd_slot_other by slia].
                   cbn [es_slots upd_role set_unfenced].
                   split_and; try assumption; try reflexivity.
                   --- eapply slot_writer_hb_mono; [exact Hle_c0 | exact W0].
                   --- eapply slot_writer_hb_mono; [exact Hle_c0 | exact W1].
                   --- intros r re Hin.
                       destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[-> [Hle | [e1 [He1 Hle]]]] | [_ Hin0]].
                       +++ unfold vc_happens_after; cbn [rs_vc es_roles upd_slot upd_role set_unfenced]; simpl; apply Nat.leb_le; slia.
                       +++ pose proof (Rd0 _ _ He1) as Hha1.
                           unfold vc_happens_after in Hha1 |- *; cbn [rs_vc es_roles upd_slot upd_role set_unfenced]; simpl.
                           apply Nat.leb_le in Hha1. apply Nat.leb_le.
                           pose proof (vc_inc_le RoleCons0 (rs_vc (es_roles st RoleCons0)) RoleCons0) as Hinc.
                           unfold vc', RoleCons0 in Hinc, Hha1 |- *; simpl in Hinc |- *; slia.
                       +++ eapply vc_happens_after_mono; [| apply Rd0; exact Hin0].
                           intros r'; cbn [rs_vc es_roles upd_slot upd_role set_unfenced]; simpl; apply vc_inc_le.
                   --- intros r re Hin.
                       destruct (epoch_pair_add_in_bound _ _ _ _ _ Hin) as [[-> [Hle | [e1 [He1 Hle]]]] | [_ Hin0]].
                       +++ unfold vc_happens_after, vc_join; cbn [rs_vc es_roles upd_slot upd_role set_unfenced];
                           rewrite Nat.eqb_refl; cbn [rs_vc];
                           apply Nat.leb_le; eapply Nat.le_trans; [exact Hle | apply Nat.le_max_l].
                       +++ pose proof (Rd2 _ _ He1) as Hha1.
                           unfold vc_happens_after, vc_join in Hha1 |- *; cbn [rs_vc es_roles upd_slot upd_role set_unfenced].
                           rewrite Nat.eqb_refl; replace (RoleCons1 =? RoleCons0) with false by reflexivity; cbn [rs_vc].
                           apply Nat.leb_le in Hha1. apply Nat.leb_le.
                           eapply Nat.le_trans; [exact Hle | eapply Nat.le_trans; [exact Hha1 | apply Nat.max_le_compat_r; apply vc_inc_le]].
                       +++ eapply vc_happens_after_mono; [| apply Rd2; exact Hin0].
                           intros r'; unfold vc_join; cbn [rs_vc es_roles upd_slot upd_role set_unfenced].
                           rewrite Nat.eqb_refl; replace (RoleCons1 =? RoleCons0) with false by reflexivity; cbn [rs_vc].
                           apply Nat.max_le_compat_r; apply vc_inc_le.
                   --- rewrite Oo0. reflexivity.
                   --- destruct (c1_pc =? 11); [rewrite Oo2; reflexivity | destruct Oo2 as [Oo2|Oo2]; rewrite Oo2; reflexivity].
             ++ unf_tac Hunf.
  Qed.

End WgmmaTwoRingCons0.

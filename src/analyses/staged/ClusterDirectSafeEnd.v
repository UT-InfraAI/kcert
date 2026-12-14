(** * Safety of the 2-CTA Direct-RNE Cluster Ring — Epilogue, Barriers & Top-Level Theorem

    Completes [cld_program_safe] by proving:
    - Consumer epilogue steps ([EIBulkW], [EIBulkTail] stages 0/2/3/4, [EICarry] kinds 0/2/3/4)
    - Unified phase-1 consumer step dispatcher ([cld_step_phase1_cons])
    - Phase-1 barrier step ([cld_step_phase1_bar]: consumer self-barriers at bulk stages 1 and 5)
    - Phase-1 closing cluster barrier ([cld_step_phase1_cluster]: [gphase = 1 -> 2], proving [tma_quiet])
    - Phase-2 empty step ([cld_step_phase2])
    - Top-level theorem [cld_program_safe : cluster_safe (cld_st0 cp) (cld_progs cp P)]
      and quietness at phase 2 ([cld_inv_phase2_quiet]).

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxClusterSched PtxClusterWf.
From Kcert.Analyses.staged Require Import
  PhasedRingDef ClusterShift ClusterDirectDef ClusterDirectSafe
  ClusterDirectSafeInit ClusterDirectSafeProd ClusterDirectSafeCons.
Import ListNotations.

Section CldSafeEnd.
  Variable cp : cld_params.
  Variable P : cld_program.
  Hypothesis Hwf : cld_wf cp.
  Hypothesis Hpok : cld_program_ok cp P.

  Let n := cld_n_roles_cta cp.
  Let S_ := cld_S cp.
  Let M_ := cld_n_mbars_cta cp.
  Let B_ := cld_n_bars_cta cp.
  Let R := cld_R cp.
  Let T := cldp_T P.
  Let C := cldp_C P.
  Let L := cld_layout cp.
  Let env_r := 2 * n.

  (** ** 1. Slot Disjointness and Fold Helpers *)

  Local Ltac split_and := repeat (cbv zeta; match goal with |- _ /\ _ => split end).

  Local Lemma cld_role_lt : forall k lr, k < 2 -> lr < n -> cld_role cp k lr < 2 * n.
  Proof. intros k lr Hk Hlr; unfold cld_role, n in *; destruct k as [|[|k]]; lia. Qed.
  Local Lemma cld_prod_lt : forall k, k < 2 -> cld_prod cp k < 2 * n.
  Proof. intros k Hk; unfold cld_prod, cld_role, n, cld_n_roles_cta; destruct k as [|[|k]]; lia. Qed.
  Local Lemma cld_slot_lt : forall k x, k < 2 -> x < S_ -> cld_slot cp k x < 2 * S_.
  Proof. intros k x Hk Hx; unfold cld_slot, S_ in *; destruct k as [|[|k]]; lia. Qed.
  Local Lemma mbar_visible_to_mono : forall vc1 vc2 r mb,
    (forall q, vc1 q <= vc2 q) ->
    mbar_visible_to vc1 r mb = true ->
    mbar_visible_to vc2 r mb = true.
  Proof.
    intros vc1 vc2 r mb Hle Hv; unfold mbar_visible_to in *.
    destruct (r =? mb_init_role mb); [reflexivity|].
    apply andb_prop in Hv as [Hf Hha]; rewrite Hf; cbn [andb].
    unfold vc_happens_after in *; apply Nat.leb_le in Hha; apply Nat.leb_le.
    specialize (Hle (mb_init_role mb)); clear - Hle Hha; lia.
  Qed.
  Local Lemma sum_cons_ext : forall f g,
    (forall c, c < cld_n_cons cp -> f c = g c) ->
    sum_cons cp f = sum_cons cp g.
  Proof. intros f g H; exact (ClusterDirectSafeCons.sum_cons_ext cp P Hwf Hpok f g H). Qed.
  Local Lemma slot_vc_dominated_mono : forall vc1 vc2 sl r env0,
    (forall q, vc1 q <= vc2 q) ->
    slot_vc_dominated vc1 sl r env0 ->
    slot_vc_dominated vc2 sl r env0.
  Proof.
    intros vc1 vc2 sl r env0 Hle [Hw Hr]; split.
    - intros e He; specialize (Hw e He); specialize (Hle env0); clear - Hw Hle; lia.
    - intros e He; specialize (Hr e He); specialize (Hle r); clear - Hr Hle; lia.
  Qed.
  Local Lemma epoch_step_outcome_some : forall st act st',
    epoch_step st act = Some st' -> epoch_step_outcome st act = StepOk st'.
  Proof.
    intros st act st' H; rewrite epoch_step_outcome_compat in H;
      destruct (epoch_step_outcome st act); try discriminate; congruence.
  Qed.
  Local Lemma rev_of_step_eq : forall g s, 0 < R -> g mod R = s -> rev_of R (S g) s = S (rev_of R g s).
  Proof. intros g s HR H; exact (ClusterDirectSafeProd.rev_of_S_same cp P g s HR H). Qed.
  Local Lemma rev_of_step_ne : forall g s, 0 < R -> s < R -> s <> g mod R -> rev_of R (S g) s = rev_of R g s.
  Proof. intros g s HR Hs Hne; exact (ClusterDirectSafeProd.rev_of_S_other cp P g s HR Hs (not_eq_sym Hne)). Qed.

  Lemma cld_bulk_slot_lt : forall c x,
    c < cld_n_cons cp -> In x (cld_bulk_slots cp c) -> x < S_.
  Proof.
    intros c x Hc Hx; destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & Hb & _);
      rewrite Forall_forall in Hb; exact (Hb x Hx).
  Qed.

  Lemma cld_carry_slot_lt : forall c x,
    c < cld_n_cons cp -> In x (cld_carry_slots cp c) -> x < S_.
  Proof.
    intros c x Hc Hx; destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hb & _);
      rewrite Forall_forall in Hb; exact (Hb x Hx).
  Qed.

  Lemma cld_bulk_ne_stage : forall k c x k0 s0 y,
    k < 2 -> c < cld_n_cons cp -> In x (cld_bulk_slots cp c) ->
    k0 < 2 -> s0 < R -> In y (cld_stage_slots cp k0 s0) ->
    cld_slot cp k x <> cld_slot cp k0 y.
  Proof.
    intros k c x k0 s0 y Hk Hc Hx Hk0 Hs0 Hy Heq.
    destruct (cld_slot_inj cp P Hwf Hpok k x k0 y (cld_bulk_slot_lt c x Hc Hx) (cld_stage_slot_lt_c cp Hwf k0 s0 y Hk0 Hs0 Hy) Heq) as [-> ->].
    destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & _ & Hd).
    destruct (Hd y Hx) as (Hns & _); exact (Hns k0 s0 Hk0 Hs0 Hy).
  Qed.

  Lemma cld_bulk_ne_bulk : forall k c x k0 c0 y,
    k < 2 -> c < cld_n_cons cp -> In x (cld_bulk_slots cp c) ->
    k0 < 2 -> c0 < cld_n_cons cp -> In y (cld_bulk_slots cp c0) ->
    (k <> k0 \/ c <> c0 \/ x <> y) ->
    cld_slot cp k x <> cld_slot cp k0 y.
  Proof.
    intros k c x k0 c0 y Hk Hc Hx Hk0 Hc0 Hy Hne Heq.
    destruct (cld_slot_inj cp P Hwf Hpok k x k0 y (cld_bulk_slot_lt c x Hc Hx) (cld_bulk_slot_lt c0 y Hc0 Hy) Heq) as [-> ->].
    destruct Hne as [H1 | [H2 | H3]]; try contradiction.
    destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & _ & Hd).
    destruct (Hd y Hx) as (_ & Hnb & _); exact (Hnb c0 Hc0 (fun E => H2 (eq_sym E)) Hy).
  Qed.

  Lemma cld_bulk_ne_carry : forall k c x k0 c0 y,
    k < 2 -> c < cld_n_cons cp -> In x (cld_bulk_slots cp c) ->
    k0 < 2 -> c0 < cld_n_cons cp -> In y (cld_carry_slots cp c0) ->
    cld_slot cp k x <> cld_slot cp k0 y.
  Proof.
    intros k c x k0 c0 y Hk Hc Hx Hk0 Hc0 Hy Heq.
    destruct (cld_slot_inj cp P Hwf Hpok k x k0 y (cld_bulk_slot_lt c x Hc Hx) (cld_carry_slot_lt c0 y Hc0 Hy) Heq) as [-> ->].
    destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & _ & Hd).
    destruct (Hd y Hx) as (_ & _ & Hnc); exact (Hnc c0 Hc0 Hy).
  Qed.

  Lemma cld_carry_ne_stage : forall k c x k0 s0 y,
    k < 2 -> c < cld_n_cons cp -> In x (cld_carry_slots cp c) ->
    k0 < 2 -> s0 < R -> In y (cld_stage_slots cp k0 s0) ->
    cld_slot cp k x <> cld_slot cp k0 y.
  Proof.
    intros k c x k0 s0 y Hk Hc Hx Hk0 Hs0 Hy Heq.
    destruct (cld_slot_inj cp P Hwf Hpok k x k0 y (cld_carry_slot_lt c x Hc Hx) (cld_stage_slot_lt_c cp Hwf k0 s0 y Hk0 Hs0 Hy) Heq) as [-> ->].
    destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd).
    destruct (Hd y Hx) as (Hns & _); exact (Hns k0 s0 Hk0 Hs0 Hy).
  Qed.

  Lemma cld_carry_ne_carry : forall k c x k0 c0 y,
    k < 2 -> c < cld_n_cons cp -> In x (cld_carry_slots cp c) ->
    k0 < 2 -> c0 < cld_n_cons cp -> In y (cld_carry_slots cp c0) ->
    (k <> k0 \/ c <> c0 \/ x <> y) ->
    cld_slot cp k x <> cld_slot cp k0 y.
  Proof.
    intros k c x k0 c0 y Hk Hc Hx Hk0 Hc0 Hy Hne Heq.
    destruct (cld_slot_inj cp P Hwf Hpok k x k0 y (cld_carry_slot_lt c x Hc Hx) (cld_carry_slot_lt c0 y Hc0 Hy) Heq) as [-> ->].
    destruct Hne as [H1 | [H2 | H3]]; try contradiction.
    destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd).
    destruct (Hd y Hx) as (_ & Hnc); exact (Hnc c0 Hc0 (fun E => H2 (eq_sym E)) Hy).
  Qed.

  Lemma cld_cons_bar_ne_bar0 : forall k c k0,
    c < cld_n_cons cp -> cld_cons_bar cp k c <> cld_bar cp k0 0.
  Proof.
    intros k c k0 Hc Heq.
    unfold cld_cons_bar in Heq.
    pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & _ & _ & Hclo & Hchi).
    destruct (cld_bar_inj cp P Hwf Hpok k (2 + c) k0 0 ltac:(unfold B_, cld_n_bars_cta; clear - Hc; lia) ltac:(unfold B_, cld_n_bars_cta; clear; lia) Heq); lia.
  Qed.

  Lemma cld_cons_bar_inj : forall k1 c1 k2 c2,
    c1 < cld_n_cons cp -> c2 < cld_n_cons cp ->
    cld_cons_bar cp k1 c1 = cld_cons_bar cp k2 c2 -> k1 = k2 /\ c1 = c2.
  Proof.
    intros k1 c1 k2 c2 Hc1 Hc2 Heq.
    unfold cld_cons_bar in Heq.
    destruct (cld_bar_inj cp P Hwf Hpok k1 (2 + c1) k2 (2 + c2) ltac:(unfold B_, cld_n_bars_cta; clear - Hc1; lia) ltac:(unfold B_, cld_n_bars_cta; clear - Hc2; lia) Heq); lia.
  Qed.

  (** Fold characterization for [ActFenceProxyAsync r false]. *)
  Lemma fold_fence_proxy_async : forall sls st r vc s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         match sl_proxy sl, sl_writer sl with
         | VisGeneric, Some (wr, we) =>
             if Nat.eqb wr r && vc_happens_after vc wr we then
               upd_slot acc s
                 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
             else acc
         | _, _ => acc
         end) sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 sls then
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if Nat.eqb wr r && vc_happens_after vc wr we
            then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
            else sl
        | _, _ => sl
        end
      else sl.
  Proof.
    induction sls as [|s1 rest IH]; intros st r vc s0; cbn [fold_left nat_in_list existsb].
    - split_and; reflexivity.
    - match goal with
      | |- context [fold_left _ rest ?e] => set (st1 := e)
      end.
      destruct (IH st1 r vc s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & Asl).
      assert (Hmeta : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                      es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st).
      { unfold st1; cbn zeta; destruct (sl_proxy (es_slots st s1)), (sl_writer (es_slots st s1)) as [[wr we]|]; try (split_and; reflexivity);
          destruct ((wr =? r) && vc_happens_after vc wr we); split_and; reflexivity. }
      destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
      split; [exact (eq_trans A1 M1) |].
      split; [exact (eq_trans A2 M2) |].
      split; [exact (eq_trans A3 M3) |].
      split; [exact (eq_trans A4 M4) |].
      split; [exact (eq_trans A5 M5) |].
      split; [exact (eq_trans A6 M6) |].
      split; [exact (eq_trans A7 M7) |].
      etransitivity; [exact Asl |].
      destruct (Nat.eqb_spec s1 s0) as [<- | Hne].
      + rewrite ?Nat.eqb_refl; cbn [orb]; unfold st1; cbn zeta.
        destruct (sl_proxy (es_slots st s1)) eqn:Ep, (sl_writer (es_slots st s1)) as [[wr we]|] eqn:Ew;
          try (destruct (nat_in_list s1 rest); rewrite ?Ep, ?Ew; reflexivity).
        destruct ((wr =? r) && vc_happens_after vc wr we) eqn:Ec.
        * rewrite upd_slot_same; cbn [sl_proxy sl_writer]; destruct (nat_in_list s1 rest); reflexivity.
        * destruct (nat_in_list s1 rest); rewrite ?Ep, ?Ew, ?Ec; reflexivity.
      + try rewrite (proj2 (Nat.eqb_neq s1 s0) Hne); try rewrite (proj2 (Nat.eqb_neq s0 s1) (not_eq_sym Hne)); cbn [orb].
        assert (Hso : es_slots st1 s0 = es_slots st s0).
        { unfold st1; cbn zeta; destruct (sl_proxy (es_slots st s1)), (sl_writer (es_slots st s1)) as [[wr we]|]; try reflexivity;
            destruct ((wr =? r) && vc_happens_after vc wr we); [apply upd_slot_other; exact (not_eq_sym Hne) | reflexivity]. }
        rewrite Hso; reflexivity.
  Qed.

  (** Fold characterization for [ActBulkStoreIssue r sls]. *)
  Lemma fold_bulk_store_issue : forall sls st r s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r)))
      sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 sls
      then mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r)
      else sl.
  Proof.
    induction sls as [|s1 rest IH]; intros st r s0; cbn [fold_left nat_in_list existsb].
    - split_and; reflexivity.
    - match goal with
      | |- context [fold_left _ rest ?e] => set (st1 := e)
      end.
      destruct (IH st1 r s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & Asl).
      split; [exact A1 |]. split; [exact A2 |]. split; [exact A3 |]. split; [exact A4 |].
      split; [exact A5 |]. split; [exact A6 |]. split; [exact A7 |].
      etransitivity; [exact Asl |]; unfold st1; cbn zeta.
      destruct (Nat.eqb_spec s1 s0) as [<- | Hne].
      + rewrite ?Nat.eqb_refl; cbn [orb]; rewrite upd_slot_same; destruct (nat_in_list s1 rest); reflexivity.
      + try rewrite (proj2 (Nat.eqb_neq s1 s0) Hne); try rewrite (proj2 (Nat.eqb_neq s0 s1) (not_eq_sym Hne)); cbn [orb]; rewrite upd_slot_other by exact (not_eq_sym Hne); reflexivity.
  Qed.

  (** Fold characterization for [ActBulkWait r 0] when [still = []]. *)
  Lemma fold_bulk_wait_clear : forall sls st r e s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         match sl_owner sl with
         | OwnerBulkStore r' =>
             if Nat.eqb r' r
             then upd_slot acc s
                    (mk_slot_record (sl_writer sl) (epoch_pair_add r e (sl_readers sl)) (sl_proxy sl) OwnerNone)
             else acc
         | _ => acc
         end)
      sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 sls then
        match sl_owner sl with
        | OwnerBulkStore r' =>
            if Nat.eqb r' r
            then mk_slot_record (sl_writer sl) (epoch_pair_add r e (sl_readers sl)) (sl_proxy sl) OwnerNone
            else sl
        | _ => sl
        end
      else sl.
  Proof.
    induction sls as [|s1 rest IH]; intros st r e s0; cbn [fold_left nat_in_list existsb].
    - split_and; reflexivity.
    - match goal with
      | |- context [fold_left _ rest ?e] => set (st1 := e)
      end.
      destruct (IH st1 r e s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & Asl).
      assert (Hmeta : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                      es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st).
      { unfold st1; cbn zeta; destruct (sl_owner (es_slots st s1)); try (split_and; reflexivity);
          destruct (r0 =? r); split_and; reflexivity. }
      destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
      split; [exact (eq_trans A1 M1) |].
      split; [exact (eq_trans A2 M2) |].
      split; [exact (eq_trans A3 M3) |].
      split; [exact (eq_trans A4 M4) |].
      split; [exact (eq_trans A5 M5) |].
      split; [exact (eq_trans A6 M6) |].
      split; [exact (eq_trans A7 M7) |].
      etransitivity; [exact Asl |].
      destruct (Nat.eqb_spec s1 s0) as [<- | Hne].
      + rewrite ?Nat.eqb_refl; cbn [orb]; unfold st1; cbn zeta.
        destruct (sl_owner (es_slots st s1)) eqn:Eo; try (destruct (nat_in_list s1 rest); rewrite ?Eo; reflexivity).
        destruct (r0 =? r) eqn:Er.
        * rewrite upd_slot_same; cbn [sl_owner]; destruct (nat_in_list s1 rest); reflexivity.
        * destruct (nat_in_list s1 rest); rewrite ?Eo, ?Er; reflexivity.
      + try rewrite (proj2 (Nat.eqb_neq s1 s0) Hne); try rewrite (proj2 (Nat.eqb_neq s0 s1) (not_eq_sym Hne)); cbn [orb].
        assert (Hso : es_slots st1 s0 = es_slots st s0).
        { unfold st1; cbn zeta; destruct (sl_owner (es_slots st s1)); try reflexivity;
            destruct (r0 =? r); [apply upd_slot_other; exact (not_eq_sym Hne) | reflexivity]. }
        rewrite Hso; reflexivity.
  Qed.

  Lemma unfenced_clear_preserves_fenced : forall st r s0,
    slot_reads_fenced st s0 = true ->
    forallb (fun '(_, s') => negb (s' =? s0)) (unfenced_clear r (es_unfenced st)) = true.
  Proof.
    intros st r s0 H. unfold slot_reads_fenced in H. unfold unfenced_clear.
    rewrite forallb_forall in H |- *. intros [r' s'] Hin.
    apply filter_In in Hin as [Hin _]. exact (H (r', s') Hin).
  Qed.

  Lemma unfenced_add_preserves_fenced : forall st r s s0,
    s <> s0 ->
    slot_reads_fenced st s0 = true ->
    forallb (fun '(_, s') => negb (s' =? s0)) (unfenced_add r s (es_unfenced st)) = true.
  Proof.
    intros st r s s0 Hne H. unfold slot_reads_fenced in H. unfold unfenced_add.
    destruct (existsb _ _); [exact H |].
    cbn [forallb]; rewrite (proj2 (Nat.eqb_neq s s0) Hne); exact H.
  Qed.

  Lemma cld_slot_in_map_iff : forall k xs x,
    k < 2 -> x < S_ -> Forall (fun y => y < S_) xs ->
    In (cld_slot cp k x) (map (cld_slot cp k) xs) <-> In x xs.
  Proof.
    intros k xs x Hk Hx Hxs; split; [|intro H; apply in_map; exact H].
    intro Hin; apply in_map_iff in Hin as (y & Heq & Hy).
    rewrite Forall_forall in Hxs; specialize (Hxs y Hy).
    apply cld_slot_inj with (P := P) in Heq; try exact Hwf; try exact Hpok; try assumption.
    destruct Heq as [_ ->]; exact Hy.
  Qed.

  Lemma map_cld_slot_snd : forall k (ws : list (list epoch_action * slot_id)),
    map (fun p => cld_slot cp k (snd p)) ws = map (cld_slot cp k) (map snd ws).
  Proof. intros k ws; rewrite map_map; reflexivity. Qed.

  Lemma vc_inc_ge_all : forall vc r q, vc q <= vc_inc r vc q.
  Proof. intros vc r q; unfold vc_inc; destruct (Nat.eqb_spec q r); [subst|]; lia. Qed.

  Lemma vc_inc_same : forall vc r, vc_inc r vc r = S (vc r).
  Proof. intros vc r; unfold vc_inc; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma vc_inc_other : forall vc r q, q <> r -> vc_inc r vc q = vc q.
  Proof. intros vc r q Hne; unfold vc_inc; rewrite (proj2 (Nat.eqb_neq q r) Hne); reflexivity. Qed.

  (** ** 2. Consumer Epilogue Steps *)

  (** Epilogue bulk write: [EIBulkW done [] cur_s todo post_sc]. *)
  Lemma cld_step_phase1_epi_bulkw : forall st p ppc cpc wmap k c t done cur_s todo post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    cpc k c = CPEpi t (Some (EIBulkW done [] cur_s todo post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActGenericWrite r (cld_slot cp k cur_s) in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t done cur_s todo post_sc rem_its HI Hk Hc Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hnd & Hws_ok & _ & Hpost_sc & Hrem_ok & Htiles_ok).
    assert (Hcur_in : In cur_s (cld_bulk_slots cp c)).
    { rewrite Forall_forall in Hws_ok; destruct (Hws_ok ([], cur_s) ltac:(apply in_or_app; right; left; reflexivity)) as [_ Hb]; exact Hb. }
    assert (Hcur_lt : cur_s < S_) by (apply cld_bulk_slot_lt with (c := c); assumption).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    assert (Hs_lt : cld_slot cp k cur_s < 2 * S_) by (apply cld_slot_lt; assumption).
    assert (Hpr : p r = a :: (flat_map (fun q => fst q ++ [ActGenericWrite r (cld_slot cp k (snd q))]) todo ++
                              epi_bulk_tail_acts cp k c (done ++ ([], cur_s) :: todo) 0 post_sc ++
                              flat_map (cld_epi_item_acts cp k c) rem_its ++ ctile_tail cp P k c t)).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; cbn [cons_pc_acts epi_sub_acts app];
        repeat rewrite <- app_assoc; reflexivity. }
    set (rest := flat_map (fun q => fst q ++ [ActGenericWrite r (cld_slot cp k (snd q))]) todo ++
                 epi_bulk_tail_acts cp k c (done ++ ([], cur_s) :: todo) 0 post_sc ++
                 flat_map (cld_epi_item_acts cp k c) rem_its ++ ctile_tail cp P k c t).
    set (rs := es_roles st r).
    set (sl := es_slots st (cld_slot cp k cur_s)).
    destruct (Hcq k c Hk Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    rewrite Hpc in C7; cbn [cons_bulk_phase] in C7.
    destruct C7 as (Bq0 & _ & _ & _ & Bsl).
    destruct (Bsl cur_s Hcur_in) as (Bwr & Brd & _ & Bnin).
    assert (Hcur_nin : ~ In cur_s (map snd done)).
    { rewrite map_app in Hnd; cbn [map] in Hnd.
      intro Hin; revert Hnd Hin; clear; generalize (map snd done) as l1; generalize (map snd todo) as l2;
        intros l2 l1; induction l1 as [|x l1 IH]; intros Hnd Hin; [contradiction|].
      cbn [app] in Hnd; inversion Hnd as [|? ? Hn1 Hn2]; subst.
      destruct Hin as [-> | Hin]; [apply Hn1; apply in_or_app; right; left; reflexivity | exact (IH Hn2 Hin)]. }
    assert (Hown0 : sl_owner sl = OwnerNone) by (exact (Bnin Hcur_nin)).
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; split; assumption. }
    assert (Hwr_ok : slot_writable_by (rs_vc rs) sl = true).
    { unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
      rewrite Hown0; cbn [andb].
      rewrite andb_true_iff; split.
      - destruct (sl_writer sl) as [[wr we]|] eqn:Ew; [|reflexivity].
        destruct (Bwr wr we Ew) as [-> Hle]; unfold vc_happens_after; apply Nat.leb_le; exact Hle.
      - rewrite forallb_forall; intros [rr re] Hin.
        destruct (Brd rr re Hin) as [-> Hle]; unfold vc_happens_after; apply Nat.leb_le; exact Hle. }
    set (vc' := vc_inc r (rs_vc rs)).
    set (sl' := mk_slot_record (Some (r, vc' r)) [] VisGeneric OwnerNone).
    set (st' := upd_slot (upd_role st r (set_role_vc rs vc')) (cld_slot cp k cur_s) sl').
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; fold rs sl; rewrite Hwr_ok; reflexivity. }
    set (pc' := match todo with
                | [] => CPEpi t (Some (EIBulkTail (done ++ [([], cur_s)]) 0 post_sc)) rem_its
                | (sc1, s1) :: todo' => CPEpi t (Some (EIBulkW (done ++ [([], cur_s)]) sc1 s1 todo' post_sc)) rem_its
                end).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hpc'_acts : cons_pc_acts cp P k c pc' = rest).
    { unfold pc', rest; destruct todo as [|[sc1 s1] todo']; cbn [cons_pc_acts epi_sub_acts flat_map app fst snd];
        repeat rewrite <- app_assoc; [reflexivity|].
      replace ((done ++ [([], cur_s)]) ++ (sc1, s1) :: todo') with (done ++ ([], cur_s) :: (sc1, s1) :: todo')
        by (rewrite <- app_assoc; reflexivity); cbn [app]; repeat rewrite <- app_assoc; reflexivity. }
    assert (Hpc'_wf : cpc_wf cp P k c pc' (wmap k c)).
    { unfold pc'; destruct todo as [|[sc1 s1] todo']; cbn [cpc_wf]; split_and; try assumption.
      - intro Hnil; apply app_eq_nil in Hnil as [_ Hnil]; discriminate.
      - clear; lia.
      - replace ((done ++ [([], cur_s)]) ++ (sc1, s1) :: todo') with (done ++ ([], cur_s) :: (sc1, s1) :: todo')
          by (rewrite <- app_assoc; reflexivity); exact Hnd.
      - replace ((done ++ [([], cur_s)]) ++ (sc1, s1) :: todo') with (done ++ ([], cur_s) :: (sc1, s1) :: todo')
          by (rewrite <- app_assoc; reflexivity); exact Hws_ok.
      - rewrite Forall_forall in Hws_ok; destruct (Hws_ok (sc1, s1) ltac:(apply in_or_app; right; right; left; reflexivity)) as [Hsc _]; exact Hsc. }
    assert (Hbp' : cons_bulk_phase pc' = Some (map snd done ++ [cur_s], 0)).
    { unfold pc'; destruct todo as [|[sc1 s1] todo']; cbn [cons_bulk_phase]; rewrite map_app; reflexivity. }
    assert (Hcnt_eq : forall s0,
      c_entered cp P pc' s0 = c_entered cp P (cpc k c) s0 /\
      c_drained cp P pc' s0 = c_drained cp P (cpc k c) s0 /\
      c_arrL cp P pc' s0 = c_arrL cp P (cpc k c) s0 /\
      c_arrR cp P pc' s0 = c_arrR cp P (cpc k c) s0).
    { intros s0; rewrite Hpc; unfold pc'; destruct todo as [|[? ?] ?]; cbn; split_and; reflexivity. }
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; unfold st'; rewrite upd_slot_other;
        [reflexivity | intro Heq; symmetry in Heq; exact (cld_bulk_ne_stage k c cur_s k0 s0 x Hk Hc Hcur_in Hk0 Hs0 Hx Heq)]. }
    assert (Hvc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st' r0) q0).
    { intros r0 q0; unfold st'; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; cbn [rs_vc set_role_vc]; apply vc_inc_ge_all
        |rewrite upd_role_other by exact Hne; clear; lia]. }
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; symmetry; exact Hpc'_acts);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [exact Hpc'_wf | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; unfold st' in *; unfold upd_slot; cbn [es_roles];
        rewrite upd_role_other by (unfold env_r, n in *; clear - Hr_lt; lia).
      destruct (Nat.eqb_spec s0 (cld_slot cp k cur_s)) as [-> | Hne];
        [rewrite upd_slot_same in Hw; unfold sl' in Hw; cbn [sl_writer] in Hw; injection Hw as Heq1 Heq2; unfold r, n, cld_n_roles_cta in *; clear - Hr_lt Heq1; lia
        |rewrite upd_slot_other in Hw by exact Hne; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw)].
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [unfold pc'; destruct todo as [|[? ?] ?]; (split; [reflexivity | discriminate])
          |apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H7 r0 Hr0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [Ek0 |]; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1 |]; [clear - Ek0 Ek1; lia | | |];
            destruct (Nat.eqb_spec c0 c) as [Ec0 |]; cbn [andb]; destruct (Hcnt_eq s0) as (_ & _ & HL & HR0); rewrite ?HL, ?HR0; rewrite <- ?Ek0, <- ?Ek1, <- ?Ec0; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [Ek0 |]; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1 |]; [clear - Ek0 Ek1; lia | | |];
            destruct (Nat.eqb_spec c0 c) as [Ec0 |]; cbn [andb]; destruct (Hcnt_eq s0) as (_ & _ & HL & HR0); rewrite ?HL, ?HR0; rewrite <- ?Ek0, <- ?Ek1, <- ?Ec0; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            destruct (Hcnt_eq s0) as (_ & _ & HL & _); rewrite ?HL in Heq; exact (H13 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            destruct (Hcnt_eq s0) as (_ & _ & _ & HR0); rewrite ?HR0 in Heq; exact (H14 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; unfold st'; cbn [es_roles upd_slot];
             rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); exact (G1 Hst0 Hpe0 q0)
            |split; [intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)
                    |intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H4 r0 Hr0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            destruct (Hcnt_eq s0) as (HE & _); rewrite ?HE; apply H16; exact Hc0.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1.
        * unfold slot_store_fenced, role_env; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; split; [exact Hc0 | split; [reflexivity|]];
               pose proof (Hvc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); clear - Hle H; lia.
          -- intros c0 Hc0; unfold role_wgmma_smem, st'; cbn [es_roles upd_slot];
               destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; cbn [rs_wgmma_pending_smem rs_wgmma_queue set_role_vc]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
               |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; unfold st'; cbn [es_roles upd_slot];
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * (* Consumer (k, c) itself *)
          cbv zeta; unfold st'; cbn [es_roles upd_slot]; fold r; rewrite upd_role_same; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending set_role_vc].
          rewrite Hpc in K1, K2, K3, K4, K6, K7; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in K1, K2, K3, K7.
          assert (Hqs0 : cons_queued_stages cp P pc' = []) by (unfold pc'; destruct todo as [|[? ?] ?]; reflexivity).
          assert (Hps0 : cons_pending_stage cp P pc' = None) by (unfold pc'; destruct todo as [|[? ?] ?]; reflexivity).
          rewrite Hqs0, Hps0, Hbp'; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; destruct (Hcnt_eq s0) as (HE & _); rewrite HE in Hp0;
               rewrite Hpc in Hp0; pose proof (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0) as Hle;
               pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r q0) as Hle2; unfold vc', rs, r in *; clear - Hle Hle2; lia.
          -- intros t0 ck0 rem0 Hsub; unfold pc' in Hsub; destruct todo as [|[? ?] ?]; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
               destruct (Hcnt_eq s0) as (_ & HD & _); rewrite HD, Hpc in Hd;
               eapply slot_vc_dominated_mono; [intros q0; unfold vc'; apply vc_inc_ge_all | exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)].
          -- intros _; exact (proj1 K7 ltac:(clear; lia)).
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intros x Hx; destruct K7 as (_ & _ & _ & _ & Ksl); destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin).
             destruct (Nat.eqb_spec x cur_s) as [-> | Hxne].
             ++ rewrite upd_slot_same; unfold sl'; cbn [sl_writer sl_readers sl_proxy sl_owner]; split_and.
                ** intros wr we Heq; injection Heq as <- <-; split; [reflexivity | clear; lia].
                ** intros rr re Hin; contradiction.
                ** intros _; split_and; try reflexivity; [exists (vc' r); split; [reflexivity | clear; lia] | intro H0; clear - H0; lia | intro H0; clear - H0; lia].
                ** intro Hni; exfalso; apply Hni; apply in_or_app; right; left; reflexivity.
             ++ rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c) (c0 := c); try assumption; right; right; exact Hxne).
                split_and.
                ** intros wr we Hw; destruct (W1 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (W2 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intro Hin; apply in_app_iff in Hin as [Hin | [Heq | []]]; [|exfalso; exact (Hxne (eq_sym Heq))].
                   destruct (Win Hin) as (G1 & (we & G2 & G3) & G4 & G5 & G6); split_and; try assumption.
                   exists we; split; [exact G2 | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - G3 H; lia].
                ** intro Hni; apply Wnin; intro Hin; apply Hni; apply in_or_app; left; exact Hin.
          -- intros x Hx; rewrite upd_slot_other by (intro Heq; symmetry in Heq; exact (cld_bulk_ne_carry k c cur_s k c x Hk Hc Hcur_in Hk Hc Hx Heq)).
             destruct (K8 x Hx) as (G1 & G2 & G3 & G4); split_and; try exact G1.
             ++ intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [exact Hp0|];
                  exists we; split; [exact Hwr | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros wr we Hw; destruct (G3 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros rr re Hrd; destruct (G4 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
        * (* Other consumer: (k, c0) with c0 <> c *)
          cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c0) (c0 := c); try assumption; right; left; exact Hcne); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c0) (c0 := c); try assumption; right; left; exact Hcne); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (intro Heq; symmetry in Heq; exact (cld_bulk_ne_carry k c cur_s k c0 y Hk Hc Hcur_in Hk Hc0 Hy Heq)); exact (K8 y Hy).
        * (* Other consumer: (k0, c) with k0 <> k *)
          cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c) (c0 := c); try assumption; left; exact Hkne); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c) (c0 := c); try assumption; left; exact Hkne); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (intro Heq; symmetry in Heq; exact (cld_bulk_ne_carry k c cur_s k0 c y Hk Hc Hcur_in Hk0 Hc Hy Heq)); exact (K8 y Hy).
        * (* Other consumer: (k0, c0) with k0 <> k and c0 <> c *)
          cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c0) (c0 := c); try assumption; left; exact Hkne); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (apply cld_bulk_ne_bulk with (c := c0) (c0 := c); try assumption; left; exact Hkne); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (intro Heq; symmetry in Heq; exact (cld_bulk_ne_carry k c cur_s k0 c0 y Hk Hc Hcur_in Hk0 Hc0 Hy Heq)); exact (K8 y Hy).
  Qed.

  (** Clean helper: on any slot where [slot_store_fenced st s0 = true] and [r < 2 * n],
      [ActFenceProxyAsync r false] leaves [es_slots st s0] unchanged! *)
  Lemma fence_proxy_keeps_store_fenced : forall st r s0,
    es_n_roles st = 2 * n -> r < 2 * n ->
    slot_store_fenced st s0 = true ->
    let sl := es_slots st s0 in
    match sl_proxy sl, sl_writer sl with
    | VisGeneric, Some (wr, we) =>
        if Nat.eqb wr r && vc_happens_after (rs_vc (es_roles st r)) wr we
        then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
        else sl
    | _, _ => sl
    end = sl.
  Proof.
    intros st r s0 Hnr Hr Hsf sl; unfold slot_store_fenced, role_env in Hsf; rewrite Hnr in Hsf; fold sl in Hsf.
    destruct (sl_proxy sl), (sl_writer sl) as [[wr we]|]; try reflexivity.
    apply Nat.eqb_eq in Hsf; rewrite Hsf; rewrite (proj2 (Nat.eqb_neq (2 * n) r) ltac:(clear - Hr; lia)); reflexivity.
  Qed.

  Lemma cld_step_phase1_epi_fence : forall st p ppc cpc wmap k c t ws post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    cpc k c = CPEpi t (Some (EIBulkTail ws 0 post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActFenceProxyAsync r false in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t ws post_sc rem_its HI Hk Hc Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hne_ws & Hnd & _ & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    set (pc' := CPEpi t (Some (EIBulkTail ws 1 post_sc)) rem_its).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc';
        cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; reflexivity. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; exact Hr_lt. }
    set (st_fold := fold_left
      (fun (acc : epoch_state) (s : slot_id) =>
         let sl := es_slots acc s in
         match sl_proxy sl, sl_writer sl with
         | VisGeneric, Some (wr, we) =>
             if Nat.eqb wr r && vc_happens_after (rs_vc (es_roles st r)) wr we then
               upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
             else acc
         | _, _ => acc
         end) (seq 0 (es_n_slots st)) st).
    set (st' := set_unfenced st_fold (unfenced_clear r (es_unfenced st))).
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; reflexivity. }
    pose proof (fold_fence_proxy_async (seq 0 (es_n_slots st)) st r (rs_vc (es_roles st r))) as Hfold.
    assert (Hmeta : es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
                    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
                    es_mbars st' = es_mbars st /\ es_bars st' = es_bars st).
    { destruct (Hfold 0) as (A1 & A2 & A3 & A4 & A5 & A6 & _); unfold st'; cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars set_unfenced]; auto 6. }
    destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6).
    assert (Hsl_eq : forall s0, es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 (seq 0 (es_n_slots st)) then
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if Nat.eqb wr r && vc_happens_after (rs_vc (es_roles st r)) wr we
            then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
            else sl
        | _, _ => sl
        end
      else sl).
    { intros s0; destruct (Hfold s0) as (_ & _ & _ & _ & _ & _ & _ & Asl); exact Asl. }
    assert (Hsl_wr_rd_own : forall s0,
      sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
      sl_readers (es_slots st' s0) = sl_readers (es_slots st s0) /\
      sl_owner (es_slots st' s0) = sl_owner (es_slots st s0)).
    { intros s0; rewrite Hsl_eq; cbn zeta.
      destruct (nat_in_list s0 _); [|split_and; reflexivity].
      destruct (sl_proxy (es_slots st s0)) eqn:Ep; try (split_and; reflexivity);
      destruct (sl_writer (es_slots st s0)) as [[wr we]|] eqn:Ew; try (split_and; rewrite ?Ew; reflexivity);
      destruct ((wr =? r) && vc_happens_after (rs_vc (es_roles st r)) wr we); split_and; cbn [sl_writer sl_readers sl_owner]; rewrite ?Ew; reflexivity. }
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; rewrite Hsl_eq; cbn zeta.
      destruct (nat_in_list _ _); [|reflexivity].
      destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (_ & S2 & _).
      apply fence_proxy_keeps_store_fenced; [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | exact Hr_lt | exact S2]. }
    assert (Hsl_unch_if_wr_ne : forall s0,
      (forall we, sl_writer (es_slots st s0) <> Some (r, we)) ->
      es_slots st' s0 = es_slots st s0).
    { intros s0 Hnw; rewrite Hsl_eq; cbn zeta.
      destruct (nat_in_list s0 _); [|reflexivity].
      destruct (sl_proxy (es_slots st s0)), (sl_writer (es_slots st s0)) as [[wr we]|] eqn:Ew; try reflexivity.
      destruct (Nat.eqb_spec wr r) as [-> | Hne]; [exfalso; exact (Hnw we eq_refl) | reflexivity]. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try (rewrite ?M1, ?M2, ?M3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; cbn [cpc_wf]; split_and; try assumption; clear; lia
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; destruct (Hsl_wr_rd_own s0) as [Ewr _]; rewrite Ewr in Hw; rewrite M4; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try (rewrite M5; exact Hmb_oth); try (rewrite M6; exact Hbars).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; rewrite M5, M4; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [exact G1 | split];
            intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)].
      + intros k0 s0 Hk0 Hs0; rewrite M5, M4; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
          pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced, st'; cbn [es_unfenced set_unfenced]; apply unfenced_clear_preserves_fenced; exact S1.
        * unfold slot_store_fenced, role_env; rewrite M1; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; rewrite M5 in Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); rewrite M4; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
          destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
          rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
          exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; rewrite M4; apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; rewrite M4; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * (* Consumer (k, c): stage 0 -> 1, VisGeneric -> VisBoth on ws *)
          rewrite Hpc in K1, K2, K3, K4, K6, K7; unfold pc'; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in *.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0).
          -- intros t0 ck0 rem0 Hsub; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- intros _; exact (proj1 K7 ltac:(clear; lia)).
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intros x Hx; destruct K7 as (_ & _ & _ & _ & Ksl); destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin).
             destruct (Hsl_wr_rd_own (cld_slot cp k x)) as (Ewr & Erd & Eown); rewrite Ewr, Erd, Eown.
             split_and; try exact W1; try exact W2; try exact Wnin.
             intro Hin; destruct (Win Hin) as (G1 & (we & G2 & G3) & _ & G5 & G6).
             assert (Hboth : sl_proxy (es_slots st' (cld_slot cp k x)) = VisBoth).
             { rewrite Hsl_eq; cbn zeta.
               assert (Hin_seq : nat_in_list (cld_slot cp k x) (seq 0 (es_n_slots st)) = true).
               { apply nat_in_list_true_iff; apply in_seq; rewrite (ci_n_slots _ _ _ _ _ _ _ _ HI); split; [clear; lia | apply cld_slot_lt; [exact Hk | apply cld_bulk_slot_lt with (c := c); assumption]]. }
               rewrite Hin_seq, G2.
               destruct (sl_proxy (es_slots st (cld_slot cp k x))) eqn:Ep; cbn [proxy_generic_ok] in G1; try discriminate G1; [|exact Ep].
               unfold r; rewrite Nat.eqb_refl; unfold vc_happens_after; rewrite (proj2 (Nat.leb_le _ _) G3); reflexivity. }
             split_and; [rewrite Hboth; reflexivity | exists we; auto | intros _; exact Hboth | intros _; exact (G5 ltac:(clear; lia)) | intro H0; clear - H0; lia].
          -- intros x Hx; destruct (K8 x Hx) as (G1 & G2 & G3 & G4);
               destruct (Hsl_wr_rd_own (cld_slot cp k x)) as (Ewr & Erd & Eown); rewrite Ewr, Erd, Eown; split_and; try assumption.
             intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [|exists we; auto].
             rewrite Hsl_eq; cbn zeta.
             destruct (nat_in_list _ _); [|exact Hp0].
             destruct (sl_proxy (es_slots st (cld_slot cp k x))) eqn:Ep; try (rewrite Ep; exact Hp0);
               destruct (sl_writer (es_slots st (cld_slot cp k x))) as [[wr0 we0]|]; try (rewrite Ep; exact Hp0);
               destruct ((wr0 =? r) && vc_happens_after (rs_vc (es_roles st r)) wr0 we0); [reflexivity | rewrite Ep; exact Hp0].
        * (* Other consumer: (k, c0), c0 <> c *)
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B5 y Hy) | intros we Hw; destruct (B5 y Hy) as (Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k c0 k c Hc0 Hc (or_intror Hcne) (eq_sym Heq))]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B3 y Hy) | intros we Hw; destruct (B3 y Hy) as (_ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k c0 k c Hc0 Hc (or_intror Hcne) (eq_sym Heq))]].
          -- intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (K8 y Hy) | intros we Hw; destruct (K8 y Hy) as (_ & _ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k c0 k c Hc0 Hc (or_intror Hcne) (eq_sym Heq))].
        * (* Other consumer: (k0, c), k0 <> k *)
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B5 y Hy) | intros we Hw; destruct (B5 y Hy) as (Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c k c Hc Hc (or_introl Hkne) (eq_sym Heq))]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B3 y Hy) | intros we Hw; destruct (B3 y Hy) as (_ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c k c Hc Hc (or_introl Hkne) (eq_sym Heq))]].
          -- intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (K8 y Hy) | intros we Hw; destruct (K8 y Hy) as (_ & _ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c k c Hc Hc (or_introl Hkne) (eq_sym Heq))].
        * (* Other consumer: (k0, c0), k0 <> k /\ c0 <> c *)
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B5 y Hy) | intros we Hw; destruct (B5 y Hy) as (Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c0 k c Hc0 Hc (or_introl Hkne) (eq_sym Heq))]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (B3 y Hy) | intros we Hw; destruct (B3 y Hy) as (_ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c0 k c Hc0 Hc (or_introl Hkne) (eq_sym Heq))]].
          -- intros y Hy; rewrite Hsl_unch_if_wr_ne; [exact (K8 y Hy) | intros we Hw; destruct (K8 y Hy) as (_ & _ & Bw & _); destruct (Bw r we Hw) as [Heq _]; exact (cld_role_ne_role cp P Hwf Hpok k0 c0 k c Hc0 Hc (or_introl Hkne) (eq_sym Heq))].
  Qed.

  (** Epilogue bulk tail stage 2: [ActBulkStoreIssue] (stage [2 -> 3]). *)
  Lemma cld_step_phase1_epi_bulk_issue : forall st p ppc cpc wmap k c t ws post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    cpc k c = CPEpi t (Some (EIBulkTail ws 2 post_sc)) rem_its ->
    let r := cld_role cp k c in
    let sls := map (fun q => cld_slot cp k (snd q)) ws in
    let a := ActBulkStoreIssue r sls in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t ws post_sc rem_its HI Hk Hc Hpc r sls a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hne_ws & Hnd & _ & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    assert (Hws_in_bulk : forall x, In x (map snd ws) -> In x (cld_bulk_slots cp c)).
    { intros x Hx; apply in_map_iff in Hx as ([sc y] & <- & Hy); rewrite Forall_forall in Hws_ok; exact (proj2 (Hws_ok _ Hy)). }
    assert (Hws_lt : Forall (fun x => x < S_) (map snd ws)).
    { rewrite Forall_forall; intros x Hx; apply cld_bulk_slot_lt with (c := c); [exact Hc | apply Hws_in_bulk; exact Hx]. }
    set (pc' := CPEpi t (Some (EIBulkTail ws 3 post_sc)) rem_its).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc', a, sls;
        cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; reflexivity. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; split; [exact Hr_lt |].
      rewrite Forall_forall; intros s0 Hs0; unfold sls in Hs0; apply in_map_iff in Hs0 as ([sc x] & <- & Hx).
      apply cld_slot_lt; [exact Hk | apply cld_bulk_slot_lt with (c := c); [exact Hc | rewrite Forall_forall in Hws_ok; exact (proj2 (Hws_ok _ Hx))]]. }
    destruct (Hcq k c Hk Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    rewrite Hpc in C7; cbn [cons_bulk_phase] in C7.
    destruct C7 as (Bq0 & _ & _ & _ & Bsl).
    destruct (Bq0 ltac:(clear; lia)) as (Hbq & Hbp).
    assert (Hslots_ok : forallb (fun s =>
      let sl := es_slots st s in
      proxy_async_ok (sl_proxy sl) && slot_owner_allows_bulk_store r (sl_owner sl) && slot_has_visible_writer (rs_vc (es_roles st r)) sl) sls = true).
    { rewrite forallb_forall; intros s0 Hs0; unfold sls in Hs0; apply in_map_iff in Hs0 as ([sc x] & <- & Hx).
      assert (Hxm : In x (map snd ws)) by (apply in_map_iff; exists (sc, x); auto).
      destruct (Bsl x (Hws_in_bulk x Hxm)) as (_ & _ & Bin & _).
      destruct (Bin Hxm) as (_ & (we & Hwr & Hle) & Hboth & Ho1 & _).
      cbn zeta; cbn [snd]; rewrite (Hboth ltac:(clear; lia)), (Ho1 ltac:(clear; lia)); unfold slot_has_visible_writer; rewrite Hwr; cbn [proxy_async_ok slot_owner_allows_bulk_store andb].
      unfold vc_happens_after, r; apply Nat.leb_le; exact Hle. }
    set (rs := es_roles st r).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (sls ++ rs_bulk_pending rs)).
    set (st1 := upd_role st r rs').
    set (st' := fold_left (fun acc s => let sl := es_slots acc s in
                  upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r))) sls st1).
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; cbn zeta in Hslots_ok |- *; rewrite Hslots_ok; reflexivity. }
    pose proof (fold_bulk_store_issue sls st1 r) as Hfold.
    assert (Hmeta : es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
                    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st1 /\
                    es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\ es_unfenced st' = es_unfenced st).
    { destruct (Hfold 0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _); auto 7. }
    destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
    assert (Hsl_eq : forall s0, es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 sls
      then mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r)
      else sl).
    { intros s0; destruct (Hfold s0) as (_ & _ & _ & _ & _ & _ & _ & Asl); exact Asl. }
    assert (Hsls_eq : sls = map (cld_slot cp k) (map snd ws)) by (unfold sls; apply map_cld_slot_snd).
    assert (Hsl_notin : forall s0, ~ In s0 sls -> es_slots st' s0 = es_slots st s0).
    { intros s0 Hni; rewrite Hsl_eq; cbn zeta;
        rewrite (proj2 (nat_in_list_false_iff _ _) Hni); reflexivity. }
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; apply Hsl_notin; intro Hin; rewrite Hsls_eq in Hin;
        apply in_map_iff in Hin as (y & Heq & Hy); exact (cld_bulk_ne_stage k c y k0 s0 x Hk Hc (Hws_in_bulk y Hy) Hk0 Hs0 Hx Heq). }
    assert (Hvc_eq : forall r0, rs_vc (es_roles st' r0) = rs_vc (es_roles st r0)).
    { intros r0; rewrite M4; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try (rewrite ?M1, ?M2, ?M3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; cbn [cpc_wf]; split_and; try assumption; clear; lia
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; rewrite Hsl_eq in Hw; cbn zeta in Hw; rewrite Hvc_eq.
      destruct (nat_in_list s0 sls) in Hw; cbn [sl_writer] in Hw; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try (rewrite M5; exact Hmb_oth); try (rewrite M6; exact Hbars).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; rewrite M5; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Hvc_eq; exact (H7 r0 Hr0).
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; rewrite Hvc_eq; exact (G1 Hst0 Hpe0 q0)
            |split; intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
             [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; rewrite M5; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Hvc_eq; exact (H4 r0 Hr0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite M7; exact S1.
        * unfold slot_store_fenced, role_env; rewrite M1; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; rewrite M5 in Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Hvc_eq; auto.
          -- intros c0 Hc0; unfold role_wgmma_smem; rewrite M4; unfold st1;
               destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; unfold rs'; cbn [rs_wgmma_pending_smem rs_wgmma_queue]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
               |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; rewrite M4; unfold st1;
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; rewrite M4; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * (* Consumer (k, c): stage 2 -> 3 *)
          cbv zeta; unfold st1; fold r; rewrite upd_role_same; unfold rs'; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending].
          rewrite Hpc in K1, K2, K3, K4, K6, K7; unfold pc'; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in *.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0).
          -- intros t0 ck0 rem0 Hsub; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- intro H0; clear - H0; lia.
          -- intros _; unfold rs, r; rewrite Hbq, Hbp, app_nil_r, Hsls_eq; split; reflexivity.
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intros x Hx; rewrite Hsl_eq; cbn zeta.
             destruct K7 as (_ & _ & _ & _ & Ksl); destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin).
             assert (Hx_lt : x < S_) by (apply cld_bulk_slot_lt with (c := c); assumption).
             destruct (nat_in_list (cld_slot cp k x) sls) eqn:Ein.
             ++ apply nat_in_list_true_iff in Ein; rewrite Hsls_eq, cld_slot_in_map_iff in Ein by assumption.
                destruct (Win Ein) as (G1 & G2 & G3 & _ & _).
                cbn [sl_writer sl_readers sl_proxy sl_owner]; split_and; try assumption;
                  [intros _; split_and; try assumption; [intros _; exact (G3 ltac:(clear; lia)) | intro H0; clear - H0; lia | intros _; reflexivity]
                  |intro Hni; contradiction].
             ++ apply nat_in_list_false_iff in Ein; rewrite Hsls_eq, cld_slot_in_map_iff in Ein by assumption.
                split_and; try exact W1; try exact W2; [intro Hi; contradiction | intros _; exact (Wnin Ein)].
          -- intros x Hx; rewrite Hsl_notin; [exact (K8 x Hx)|].
             intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (y & Heq & Hy);
               exact (cld_bulk_ne_carry k c y k c x Hk Hc (Hws_in_bulk y Hy) Hk Hc Hx Heq).
        * (* Other consumers: st1 role and bulk/carry slots unchanged *)
          cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy (or_intror (or_introl (fun E => Hcne (eq_sym E)))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy (or_intror (or_introl (fun E => Hcne (eq_sym E)))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy Heq)].
        * cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy Heq)].
        * cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; rewrite Hsls_eq in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy Heq)].
  Qed.

  (** Epilogue bulk tail stage 3: [ActBulkCommit r] (stage [3 -> 4]). *)
  Lemma cld_step_phase1_epi_bulk_commit : forall st p ppc cpc wmap k c t ws post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    cpc k c = CPEpi t (Some (EIBulkTail ws 3 post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActBulkCommit r in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t ws post_sc rem_its HI Hk Hc Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hne_ws & Hnd & _ & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    set (pc' := CPEpi t (Some (EIBulkTail ws 4 post_sc)) rem_its).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc', a;
        cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; reflexivity. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; exact Hr_lt. }
    set (rs := es_roles st r).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs ++ [rs_bulk_pending rs]) []).
    set (st' := upd_role st r rs').
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; reflexivity. }
    assert (Hvc_eq : forall r0, rs_vc (es_roles st' r0) = rs_vc (es_roles st r0)).
    { intros r0; unfold st'; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; cbn [cpc_wf]; split_and; try assumption; clear; lia
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; rewrite Hvc_eq; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Hvc_eq; exact (H7 r0 Hr0).
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; unfold cpc' in Heq;
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; unfold cpc' in Heq;
            destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; rewrite Hvc_eq; exact (G1 Hst0 Hpe0 q0) | auto].
      + intros k0 s0 Hk0 Hs0; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Hvc_eq; exact (H4 r0 Hr0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
        intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
        intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Hvc_eq; auto.
        * intros c0 Hc0; unfold role_wgmma_smem, st';
            destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
            [rewrite Heq, upd_role_same; unfold rs'; cbn [rs_wgmma_pending_smem rs_wgmma_queue]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
            |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
        * unfold st'; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
          destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
          rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
          exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; unfold st';
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          [|unfold st'; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]); split_and; assumption..].
        cbv zeta; unfold st'; fold r; rewrite upd_role_same; unfold rs'; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending].
        rewrite Hpc in K1, K2, K3, K4, K6, K7; unfold pc'; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in *.
        destruct K7 as (_ & Bq3 & _ & _ & Ksl); destruct (Bq3 eq_refl) as [Hbq Hbp].
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3); try exact K4; try exact K6; try exact K8.
        * intros t0 ck0 rem0 Hsub; discriminate.
        * intro H0; clear - H0; lia.
        * intro H0; clear - H0; lia.
        * intros _; unfold rs, r; rewrite Hbq, Hbp; split; reflexivity.
        * intro H0; clear - H0; lia.
        * intros x Hx; destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin); split_and; try assumption.
          intro Hin; destruct (Win Hin) as (G1 & G2 & G3 & _ & G5); split_and; try assumption;
            [intros _; exact (G3 ltac:(clear; lia)) | intro H0; clear - H0; lia | intros _; exact (G5 ltac:(clear; lia))].
  Qed.

  (** Epilogue bulk tail stage 4: [ActBulkWait r 0] (stage [4 -> 5]). *)
  Lemma cld_step_phase1_epi_bulk_wait : forall st p ppc cpc wmap k c t ws post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    cpc k c = CPEpi t (Some (EIBulkTail ws 4 post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActBulkWait r 0 in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t ws post_sc rem_its HI Hk Hc Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hne_ws & Hnd & _ & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    assert (Hws_in_bulk : forall x, In x (map snd ws) -> In x (cld_bulk_slots cp c)).
    { intros x Hx; apply in_map_iff in Hx as ([sc y] & <- & Hy); rewrite Forall_forall in Hws_ok; exact (proj2 (Hws_ok _ Hy)). }
    assert (Hws_lt : Forall (fun x => x < S_) (map snd ws)).
    { rewrite Forall_forall; intros x Hx; apply cld_bulk_slot_lt with (c := c); [exact Hc | apply Hws_in_bulk; exact Hx]. }
    set (pc' := CPEpi t (Some (EIBulkTail ws 5 post_sc)) rem_its).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc', a;
        cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; reflexivity. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; exact Hr_lt. }
    destruct (Hcq k c Hk Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    rewrite Hpc in C7; cbn [cons_bulk_phase] in C7.
    destruct C7 as (_ & _ & Bq4 & _ & Bsl).
    destruct (Bq4 eq_refl) as (Hbq & Hbp).
    set (rs := es_roles st r).
    set (sls := map (cld_slot cp k) (map snd ws)).
    set (vc' := vc_inc r (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) [] []).
    set (st1 := upd_role st r rs').
    set (st' := fold_left (fun acc s =>
                  let sl := es_slots acc s in
                  match sl_owner sl with
                  | OwnerBulkStore r' =>
                      if Nat.eqb r' r
                      then upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) OwnerNone)
                      else acc
                  | _ => acc
                  end) sls st1).
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; cbn zeta; unfold r;
      rewrite Hbq, Hbp; cbn [length Nat.sub firstn skipn concat app nat_in_list existsb]; rewrite app_nil_r; reflexivity. }
    pose proof (fold_bulk_wait_clear sls st1 r (vc' r)) as Hfold.
    assert (Hmeta : es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
                    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st1 /\
                    es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\ es_unfenced st' = es_unfenced st).
    { destruct (Hfold 0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _); auto 7. }
    destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
    assert (Hsl_eq : forall s0, es_slots st' s0 =
      let sl := es_slots st s0 in
      if nat_in_list s0 sls then
        match sl_owner sl with
        | OwnerBulkStore r' =>
            if Nat.eqb r' r
            then mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) OwnerNone
            else sl
        | _ => sl
        end
      else sl).
    { intros s0; destruct (Hfold s0) as (_ & _ & _ & _ & _ & _ & _ & Asl); exact Asl. }
    assert (Hsl_notin : forall s0, ~ In s0 sls -> es_slots st' s0 = es_slots st s0).
    { intros s0 Hni; rewrite Hsl_eq; cbn zeta;
        rewrite (proj2 (nat_in_list_false_iff _ _) Hni); reflexivity. }
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; apply Hsl_notin; intro Hin; unfold sls in Hin;
        apply in_map_iff in Hin as (y & Heq & Hy); exact (cld_bulk_ne_stage k c y k0 s0 x Hk Hc (Hws_in_bulk y Hy) Hk0 Hs0 Hx Heq). }
    assert (Hvc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st' r0) q0).
    { intros r0 q0; rewrite M4; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; unfold rs', vc'; cbn [rs_vc]; apply vc_inc_ge_all
        |rewrite upd_role_other by exact Hne; clear; lia]. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try (rewrite ?M1, ?M2, ?M3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; cbn [cpc_wf]; split_and; try assumption; clear; lia
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; rewrite Hsl_eq in Hw; cbn zeta in Hw.
      rewrite M4; unfold st1; rewrite upd_role_other by (unfold env_r, n in *; clear - Hr_lt; lia).
      destruct (nat_in_list s0 sls) in Hw; [destruct (sl_owner (es_slots st s0)) in Hw; try (exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw)); destruct (r0 =? r) in Hw; cbn [sl_writer] in Hw|];
        exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try (rewrite M5; exact Hmb_oth); try (rewrite M6; exact Hbars).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; rewrite M5; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H7 r0 Hr0)].
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; rewrite M4; unfold st1;
             rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); exact (G1 Hst0 Hpe0 q0)
            |split; intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
             [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; rewrite M5; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H4 r0 Hr0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite M7; exact S1.
        * unfold slot_store_fenced, role_env; rewrite M1; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; rewrite M5 in Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; split; [exact Hc0 | split; [reflexivity|]];
               pose proof (Hvc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); clear - Hle H; lia.
          -- intros c0 Hc0; unfold role_wgmma_smem; rewrite M4; unfold st1;
               destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; unfold rs'; cbn [rs_wgmma_pending_smem rs_wgmma_queue]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
               |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; rewrite M4; unfold st1;
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; rewrite M4; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * (* Consumer (k, c): stage 4 -> 5 *)
          cbv zeta; unfold st1; fold r; rewrite upd_role_same; unfold rs'; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending].
          rewrite Hpc in K1, K2, K3, K4, K6, K7; unfold pc'; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in *.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; rewrite M5 in Hmb0;
               pose proof (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0) as Hle;
               pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r q0) as Hle2; unfold vc', rs, r in *; clear - Hle Hle2; lia.
          -- intros t0 ck0 rem0 Hsub; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
               eapply slot_vc_dominated_mono; [intros q0; unfold vc'; apply vc_inc_ge_all | exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)].
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intro H0; clear - H0; lia.
          -- intros _; split; reflexivity.
          -- intros x Hx; rewrite Hsl_eq; cbn zeta.
             destruct K7 as (_ & _ & _ & _ & Ksl); destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin).
             assert (Hx_lt : x < S_) by (apply cld_bulk_slot_lt with (c := c); assumption).
             destruct (nat_in_list (cld_slot cp k x) sls) eqn:Ein.
             ++ apply nat_in_list_true_iff in Ein; unfold sls in Ein; rewrite cld_slot_in_map_iff in Ein by assumption.
                destruct (Win Ein) as (G1 & (we & G2 & G3) & G4 & _ & G6).
                rewrite (G6 ltac:(clear; lia)), Nat.eqb_refl; cbn [sl_writer sl_readers sl_proxy sl_owner]; split_and.
                ** intros wr we0 Hw; destruct (W1 wr we0 Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (in_epoch_pair_add cp P r (vc' r) _ rr re Hrd) as [Hrd0 | (-> & [Hle | (e' & He' & Hle)])];
                     [destruct (W2 rr re Hrd0) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia]
                     |split; [reflexivity | exact Hle]
                     |destruct (W2 r e' He') as [_ Hle2]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle Hle2 H; lia]].
                ** intros _; split_and; try exact G1; [exists we; split; [exact G2 | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - G3 H; lia] | intros _; exact (G4 ltac:(clear; lia)) | intros _; reflexivity | intro H0; clear - H0; lia].
                ** intro Hni; contradiction.
             ++ apply nat_in_list_false_iff in Ein; unfold sls in Ein; rewrite cld_slot_in_map_iff in Ein by assumption.
                split_and.
                ** intros wr we0 Hw; destruct (W1 wr we0 Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (W2 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intro Hi; contradiction.
                ** intros _; exact (Wnin Ein).
          -- intros x Hx; rewrite Hsl_notin; [|intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (y & Heq & Hy); exact (cld_bulk_ne_carry k c y k c x Hk Hc (Hws_in_bulk y Hy) Hk Hc Hx Heq)].
             destruct (K8 x Hx) as (G1 & G2 & G3 & G4); split_and; try exact G1.
             ++ intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [exact Hp0|];
                  exists we; split; [exact Hwr | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros wr we Hw; destruct (G3 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros rr re Hrd; destruct (G4 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
        * (* Other consumers *)
          cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy (or_intror (or_introl (fun E => Hcne (eq_sym E)))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy (or_intror (or_introl (fun E => Hcne (eq_sym E)))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k c0 y Hk Hc (Hws_in_bulk z Hz) Hk Hc0 Hy Heq)].
        * cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k0 c y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc Hy Heq)].
        * cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite M5 in Hmb0; exact (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite M5 in Hmb0; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B5 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite Hsl_notin; [exact (B3 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_bulk k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy (or_introl (fun E => Hkne (eq_sym E))) Heq)]].
          -- intros y Hy; rewrite Hsl_notin; [exact (K8 y Hy) | intro Hin; unfold sls in Hin; apply in_map_iff in Hin as (z & Heq & Hz); exact (cld_bulk_ne_carry k c z k0 c0 y Hk Hc (Hws_in_bulk z Hz) Hk0 Hc0 Hy Heq)].
  Qed.

  (** Epilogue carry write: [EICarry s kind [] mid_sc post_sc] with [kind = 0] or [kind = 3]. *)
  Lemma cld_step_phase1_epi_carry_write : forall st p ppc cpc wmap k c t cs kind mid_sc post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    (kind = 0 \/ kind = 3) ->
    cpc k c = CPEpi t (Some (EICarry cs kind [] mid_sc post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActGenericWrite r (cld_slot cp k cs) in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t cs kind mid_sc post_sc rem_its HI Hk Hc Hkind Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hcar_in & _ & _ & _ & Hpost_sc & _ & Hrem_ok & Htiles_ok).
    assert (Hw_after_eq : ((kind =? 0) || (kind =? 2) || (kind =? 3)) = true) by (destruct Hkind as [-> | ->]; reflexivity).
    rewrite Hw_after_eq in Hrem_ok, Htiles_ok.
    assert (Hcs_lt : cs < S_) by (apply cld_carry_slot_lt with (c := c); assumption).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    assert (Hs_lt : cld_slot cp k cs < 2 * S_) by (apply cld_slot_lt; assumption).
    set (pc' := CPEpi t (Some (EISc post_sc)) rem_its).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc', a;
        destruct Hkind as [-> | ->]; cbn [cons_pc_acts epi_sub_acts app]; reflexivity. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; split; assumption. }
    destruct (Hcq k c Hk Hc) as (_ & _ & _ & _ & _ & _ & _ & C8).
    destruct (C8 cs Hcar_in) as (Hown0 & _ & Bwr & Brd).
    set (rs := es_roles st r).
    set (sl := es_slots st (cld_slot cp k cs)).
    assert (Hwr_ok : slot_writable_by (rs_vc rs) sl = true).
    { unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before, sl, rs.
      rewrite Hown0; cbn [andb]; rewrite andb_true_iff; split.
      - destruct (sl_writer (es_slots st (cld_slot cp k cs))) as [[wr we]|] eqn:Ew; [|reflexivity].
        destruct (Bwr wr we eq_refl) as [-> Hle]; unfold vc_happens_after, r; apply Nat.leb_le; exact Hle.
      - rewrite forallb_forall; intros [rr re] Hin.
        destruct (Brd rr re Hin) as [-> Hle]; unfold vc_happens_after, r; apply Nat.leb_le; exact Hle. }
    set (vc' := vc_inc r (rs_vc rs)).
    set (sl' := mk_slot_record (Some (r, vc' r)) [] VisGeneric OwnerNone).
    set (st' := upd_slot (upd_role st r (set_role_vc rs vc')) (cld_slot cp k cs) sl').
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; fold rs sl; rewrite Hwr_ok; reflexivity. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    set (wmap' := fun k0 c0 x => if (k0 =? k) && (c0 =? c) then (if x =? cs then true else wmap k c x) else wmap k0 c0 x).
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; unfold st'; rewrite upd_slot_other;
        [reflexivity | intro Heq; symmetry in Heq; exact (cld_carry_ne_stage k c cs k0 s0 x Hk Hc Hcar_in Hk0 Hs0 Hx Heq)]. }
    assert (Hvc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st' r0) q0).
    { intros r0 q0; unfold st'; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; cbn [rs_vc set_role_vc]; apply vc_inc_ge_all
        |rewrite upd_role_other by exact Hne; clear; lia]. }
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap', 1; constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc', wmap'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; cbn [cpc_wf]; split_and; assumption
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; unfold st' in *; unfold upd_slot; cbn [es_roles];
        rewrite upd_role_other by (unfold env_r, n in *; clear - Hr_lt; lia).
      destruct (Nat.eqb_spec s0 (cld_slot cp k cs)) as [-> | Hne];
        [rewrite upd_slot_same in Hw; unfold sl' in Hw; cbn [sl_writer] in Hw; injection Hw as Heq1 Heq2; unfold r, n, cld_n_roles_cta in *; clear - Hr_lt Heq1; lia
        |rewrite upd_slot_other in Hw by exact Hne; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw)].
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H7 r0 Hr0)].
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; unfold st'; cbn [es_roles upd_slot];
             rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); exact (G1 Hst0 Hpe0 q0)
            |split; intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
             [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H4 r0 Hr0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1.
        * unfold slot_store_fenced, role_env; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; split; [exact Hc0 | split; [reflexivity|]];
               pose proof (Hvc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); clear - Hle H; lia.
          -- intros c0 Hc0; unfold role_wgmma_smem, st'; cbn [es_roles upd_slot];
               destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; cbn [rs_wgmma_pending_smem rs_wgmma_queue set_role_vc]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
               |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; unfold st'; cbn [es_roles upd_slot];
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc', wmap'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * cbv zeta; unfold st'; cbn [es_roles upd_slot]; fold r; rewrite upd_role_same; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending set_role_vc].
          rewrite Hpc in K1, K2, K3, K4, K6, K7; unfold pc'; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in *.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; pose proof (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0) as Hle;
               pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r q0) as Hle2; unfold vc', rs, r in *; clear - Hle Hle2; lia.
          -- intros t0 ck0 rem0 Hsub; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
               eapply slot_vc_dominated_mono; [intros q0; unfold vc'; apply vc_inc_ge_all | exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)].
          -- exact (proj1 K7).
          -- exact (proj1 (proj2 K7)).
          -- intros x Hx; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c x k c cs Hk Hc Hx Hk Hc Hcar_in)).
             destruct (proj2 (proj2 K7) x Hx) as (G1 & G2 & G3); split_and; try exact G1.
             ++ intros wr we Hw; destruct (G2 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros rr re Hrd; destruct (G3 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
          -- intros x Hx; destruct (Nat.eqb_spec x cs) as [-> | Hxne].
             ++ rewrite upd_slot_same; unfold sl'; cbn [sl_writer sl_readers sl_proxy sl_owner]; split_and; try reflexivity.
                ** intros _; split; [reflexivity | exists (vc' r); split; [reflexivity | clear; lia]].
                ** intros wr0 we0 Heq; injection Heq as <- <-; split; [reflexivity | clear; lia].
                ** intros rr re Hin; contradiction.
             ++ rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c) (c0 := c); try assumption; right; right; exact Hxne).
                destruct (K8 x Hx) as (G1 & G2 & G3 & G4); split_and; try exact G1.
                ** intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [exact Hp0|];
                     exists we; split; [exact Hwr | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros wr we Hw; destruct (G3 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (G4 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
        * cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c0 y k c cs Hk Hc0 Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c0 y k c cs Hk Hc0 Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c0) (c0 := c); try assumption; right; left; exact Hcne); exact (K8 y Hy).
        * cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c y k c cs Hk0 Hc Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c y k c cs Hk0 Hc Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c) (c0 := c); try assumption; left; exact Hkne); exact (K8 y Hy).
        * cbv zeta; unfold st'; cbn [es_roles upd_slot];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c0 y k c cs Hk0 Hc0 Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c0 y k c cs Hk0 Hc0 Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c0) (c0 := c); try assumption; left; exact Hkne); exact (K8 y Hy).
  Qed.

  (** Epilogue carry read: [EICarry s kind [] mid_sc post_sc] with [kind = 2] or [kind = 4]. *)
  Lemma cld_step_phase1_epi_carry_read : forall st p ppc cpc wmap k c t cs kind mid_sc post_sc rem_its,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    (kind = 2 \/ kind = 4) ->
    cpc k c = CPEpi t (Some (EICarry cs kind [] mid_sc post_sc)) rem_its ->
    let r := cld_role cp k c in
    let a := ActGenericRead r (cld_slot cp k cs) in
    exists rest st',
      p r = a :: rest /\
      epoch_step st a = Some st' /\
      cld_inv cp P st' (set_prog p r rest).
  Proof.
    intros st p ppc cpc wmap k c t cs kind mid_sc post_sc rem_its HI Hk Hc Hkind Hpc r a.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    rewrite Hpc in Hcwf; cbn [cpc_wf] in Hcwf.
    destruct Hcwf as (Ht & Hcar_in & _ & _ & Hmid_sc & Hpost_sc & Hwritten & Hrem_ok & Htiles_ok).
    specialize (Hwritten Hkind).
    assert (Hcs_lt : cs < S_) by (apply cld_carry_slot_lt with (c := c); assumption).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia]).
    assert (Hs_lt : cld_slot cp k cs < 2 * S_) by (apply cld_slot_lt; assumption).
    set (pc' := match kind with
                | 2 => CPEpi t (Some (EICarry cs 3 mid_sc mid_sc post_sc)) rem_its
                | _ => CPEpi t (Some (EISc post_sc)) rem_its
                end).
    set (rest := cons_pc_acts cp P k c pc').
    assert (Hpr : p r = a :: rest).
    { unfold r; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hpc; unfold rest, pc', a;
        destruct Hkind as [-> | ->]; cbn [cons_pc_acts epi_sub_acts app]; repeat rewrite <- app_assoc; reflexivity. }
    assert (Hpc'_wf : cpc_wf cp P k c pc' (wmap k c)).
    { unfold pc'; destruct Hkind as [-> | ->]; cbn [cpc_wf] in *; split_and; try assumption; try (clear; lia);
        intro H0; destruct H0; discriminate. }
    assert (Hwf_a : act_wf st a = true).
    { apply cld_act_wf_simple with (cp := cp); try exact Hwf;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        cbn; split; assumption. }
    destruct (Hcq k c Hk Hc) as (_ & _ & _ & _ & _ & _ & _ & C8).
    destruct (C8 cs Hcar_in) as (Hown0 & Hw_props & Bwr & Brd).
    destruct (Hw_props Hwritten) as (Hprox & we0 & Hwr0 & Hle0).
    set (rs := es_roles st r).
    set (sl := es_slots st (cld_slot cp k cs)).
    assert (Hrd_ok : proxy_generic_ok (sl_proxy sl) && slot_owner_allows_generic_read (sl_owner sl) && slot_has_visible_writer (rs_vc rs) sl = true).
    { unfold sl, rs, slot_has_visible_writer; rewrite Hprox, Hown0, Hwr0; cbn [slot_owner_allows_generic_read andb].
      unfold vc_happens_after, r; apply Nat.leb_le; exact Hle0. }
    set (vc' := vc_inc r (rs_vc rs)).
    set (sl' := mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) (sl_owner sl)).
    set (st' := upd_slot (upd_role (set_unfenced st (unfenced_add r (cld_slot cp k cs) (es_unfenced st))) r (set_role_vc rs vc')) (cld_slot cp k cs) sl').
    assert (Hstep : epoch_step st a = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core]; fold rs sl; rewrite Hrd_ok; reflexivity. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      es_slots st' (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hx; unfold st'; rewrite upd_slot_other;
        [reflexivity | intro Heq; symmetry in Heq; exact (cld_carry_ne_stage k c cs k0 s0 x Hk Hc Hcar_in Hk0 Hs0 Hx Heq)]. }
    assert (Hvc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st' r0) q0).
    { intros r0 q0; unfold st', upd_slot; cbn [es_roles]; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; cbn [rs_vc set_role_vc]; apply vc_inc_ge_all
        |rewrite upd_role_other by exact Hne; unfold set_unfenced; cbn [es_roles]; clear; lia]. }
    exists rest, st'; split; [exact Hpr | split; [exact Hstep |]].
    exists ppc, cpc', wmap, 1; constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try (clear; lia).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [exact Hpc'_wf | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; unfold st' in *; unfold set_unfenced, upd_slot; cbn [es_roles];
        rewrite upd_role_other by (unfold env_r, n in *; clear - Hr_lt; lia).
      destruct (Nat.eqb_spec s0 (cld_slot cp k cs)) as [-> | Hne];
        [rewrite upd_slot_same in Hw; cbn [sl_writer] in Hw; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e Hw)
        |rewrite upd_slot_other in Hw by exact Hne; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw)].
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [unfold pc'; destruct Hkind as [-> | ->]; (split; [reflexivity | discriminate])
          |apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s0 Hk0 Hs0; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H7 r0 Hr0)].
        * intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc in H8'; unfold pc'; destruct Hkind as [-> | ->]; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
        * rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
            try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
            rewrite ?Hpc; unfold pc'; destruct Hkind as [-> | ->]; cbn [c_arrL c_arrR]; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc in H13'; unfold pc' in Heq; destruct Hkind as [-> | ->]; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
            pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc in H14'; unfold pc' in Heq; destruct Hkind as [-> | ->]; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; unfold st'; cbn [es_roles upd_slot set_unfenced];
             rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); exact (G1 Hst0 Hpe0 q0)
            |split; intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
             [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H4 r0 Hr0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
            pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc in H16'; unfold pc'; destruct Hkind as [-> | ->]; cbn [c_entered] in H16' |- *; exact H16'.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced, st'; cbn [es_unfenced upd_slot upd_role set_unfenced];
            apply unfenced_add_preserves_fenced;
            [exact (cld_carry_ne_stage k c cs k0 s0 x Hk Hc Hcar_in Hk0 Hs0 Hx) | exact S1].
        * unfold slot_store_fenced, role_env; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact S2.
        * intros mb Hmb; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; split; [exact Hc0 | split; [reflexivity|]];
               pose proof (Hvc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); clear - Hle H; lia.
          -- intros c0 Hc0; unfold role_wgmma_smem, st'; cbn [es_roles upd_slot set_unfenced];
               destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; cbn [rs_wgmma_pending_smem rs_wgmma_queue set_role_vc]; unfold rs; rewrite <- Heq; exact (P4 c0 Hc0)
               |rewrite upd_role_other by exact Hne; exact (P4 c0 Hc0)].
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Hpc in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
      + intros k0 Hk0; cbv zeta; unfold st'; cbn [es_roles upd_slot set_unfenced];
          rewrite upd_role_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * cbv zeta; unfold st'; cbn [es_roles upd_slot set_unfenced]; fold r; rewrite upd_role_same; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_vc rs_bulk_queue rs_bulk_pending set_role_vc].
          rewrite Hpc in K1, K2, K3, K4, K6, K7; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in K1, K2, K3, K7.
          assert (Hqs0 : cons_queued_stages cp P pc' = []) by (unfold pc'; destruct Hkind as [-> | ->]; reflexivity).
          assert (Hps0 : cons_pending_stage cp P pc' = None) by (unfold pc'; destruct Hkind as [-> | ->]; reflexivity).
          assert (Hbp0 : cons_bulk_phase pc' = None) by (unfold pc'; destruct Hkind as [-> | ->]; reflexivity).
          rewrite Hqs0, Hps0, Hbp0; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0;
               assert (Hp0' : p0 < rev_of R (S t * C) s0) by (unfold pc' in Hp0; destruct Hkind as [-> | ->]; exact Hp0);
               pose proof (K4 s0 p0 Hs0 Hp0' mb0 cvc0 Hmb0 Hcv0 q0) as Hle;
               pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r q0) as Hle2; unfold vc', rs, r in *; clear - Hle Hle2; lia.
          -- intros t0 ck0 rem0 Hsub; unfold pc' in Hsub; destruct Hkind as [-> | ->]; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]);
               assert (Hd' : rev_of R (S t * C) s0 = S p') by (unfold pc' in Hd; destruct Hkind as [-> | ->]; exact Hd);
               eapply slot_vc_dominated_mono; [intros q0; unfold vc'; apply vc_inc_ge_all | exact (K6 s0 p' Hs0 Hd' mb0 Hmb0 Hph x Hx)].
          -- exact (proj1 K7).
          -- exact (proj1 (proj2 K7)).
          -- intros x Hx; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c x k c cs Hk Hc Hx Hk Hc Hcar_in)).
             destruct (proj2 (proj2 K7) x Hx) as (G1 & G2 & G3); split_and; try exact G1.
             ++ intros wr we Hw; destruct (G2 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
             ++ intros rr re Hrd; destruct (G3 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
          -- intros x Hx; destruct (Nat.eqb_spec x cs) as [-> | Hxne].
             ++ rewrite upd_slot_same; unfold sl'; cbn [sl_writer sl_readers sl_proxy sl_owner]; split_and; try exact Hown0.
                ** intros _; split; [exact Hprox | exists we0; split; [exact Hwr0 | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle0 H; lia]].
                ** intros wr we Hw; destruct (Bwr wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (in_epoch_pair_add cp P r (vc' r) _ rr re Hrd) as [Hrd0 | (-> & [Hle | (e' & He' & Hle)])];
                     [destruct (Brd rr re Hrd0) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia]
                     |split; [reflexivity | exact Hle]
                     |destruct (Brd r e' He') as [_ Hle2]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle Hle2 H; lia]].
             ++ rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c) (c0 := c); try assumption; right; right; exact Hxne).
                destruct (K8 x Hx) as (G1 & G2 & G3 & G4); split_and; try exact G1.
                ** intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [exact Hp0|];
                     exists we; split; [exact Hwr | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros wr we Hw; destruct (G3 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (G4 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (vc_inc_ge_all (rs_vc (es_roles st r)) r r); unfold vc', rs, r in *; clear - Hle H; lia].
        * cbv zeta; unfold st'; cbn [es_roles upd_slot set_unfenced];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c0 y k c cs Hk Hc0 Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k c0 y k c cs Hk Hc0 Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c0) (c0 := c); try assumption; right; left; exact Hcne); exact (K8 y Hy).
        * cbv zeta; unfold st'; cbn [es_roles upd_slot set_unfenced];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c y k c cs Hk0 Hc Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c y k c cs Hk0 Hc Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c) (c0 := c); try assumption; left; exact Hkne); exact (K8 y Hy).
        * cbv zeta; unfold st'; cbn [es_roles upd_slot set_unfenced];
            rewrite upd_role_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; erewrite Hsl_stage_unch with (s0 := s0) by (first [exact Hk0 | exact Hk | exact Hs0 | exact Hx | clear - Hk0; lia | clear - Hk; lia]); exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws0 stg0]|];
               [destruct K7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c0 y k c cs Hk0 Hc0 Hy Hk Hc Hcar_in)); exact (B5 y Hy)
               |destruct K7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite upd_slot_other by (exact (cld_bulk_ne_carry k0 c0 y k c cs Hk0 Hc0 Hy Hk Hc Hcar_in)); exact (B3 y Hy)].
          -- intros y Hy; rewrite upd_slot_other by (apply cld_carry_ne_carry with (c := c0) (c0 := c); try assumption; left; exact Hkne); exact (K8 y Hy).
  Qed.

  (** ** 3. Unified Phase-1 Consumer Role Step *)

  Lemma cld_step_phase1_cons : forall st p ppc cpc wmap k c a rest,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    k < 2 -> c < cld_n_cons cp ->
    p (cld_role cp k c) = a :: rest ->
    act_role a = Some (cld_role cp k c) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_role cp k c) rest)).
  Proof.
    intros st p ppc cpc wmap k c a rest HI Hk Hc Hpr Hact.
    pose proof (cld_inv_norm_cpc cp P Hwf Hpok st p ppc cpc wmap k c Hk Hc HI) as HIn.
    pose proof (norm_cpc_nonempty_head P k c (cpc k c)) as Hne_norm.
    set (pc0 := norm_cpc P k c (cpc k c)) in *.
    set (cpc0 := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc0 else cpc k0 c0) in *.
    assert (Hpc0 : cpc0 k c = pc0) by (unfold cpc0; rewrite !Nat.eqb_refl; reflexivity).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HIn eq_refl) as (_ & Hc1 & _).
    destruct (Hc1 k c Hk Hc) as [Hni Hndone]; rewrite Hpc0 in Hni, Hndone.
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HIn k c Hk Hc) as Hcwf0; rewrite Hpc0 in Hcwf0.
    pose proof (ci_progs_cons _ _ _ _ _ _ _ _ HIn k c Hk Hc) as Hpr0; rewrite Hpc0, Hpr in Hpr0.
    Ltac finish_step_ok Hres Hpr :=
      destruct Hres as (rest' & st1 & Hpr' & Hstep & Hinv);
      rewrite Hpr in Hpr'; injection Hpr' as -> ->;
      split; [rewrite epoch_step_outcome_some with (st' := st1) by exact Hstep; discriminate
             |intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-; exact Hinv].
    destruct pc0 as [rem | | | rem | t ck sub | t sub rem_its | |];
      try discriminate Hni; try (exfalso; exact (Hndone eq_refl)).
    - (* CPPre *)
      destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
      cbn [cons_pc_acts app] in Hpr0; injection Hpr0 as -> ->.
      destruct Hcwf0 as [Hsc Htiles_ok]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1 Hr1].
      apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPPre r1) Hk Hc HIn Hpr);
        [right; rewrite Hpc0; split_and; [exact Ha1 | reflexivity | reflexivity]
        |reflexivity | cbn [cpc_wf]; split; [exact Hr1 | exact Htiles_ok]
        |reflexivity | discriminate
        |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
        |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
        |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
        |intros t0 ck0 rem0 H0; discriminate].
    - (* CPChunk t ck sub *)
      destruct Hcwf0 as (Ht & Hck & Htiles & Hsub).
      destruct sub as [rem | rem | | | rem | | rem | | | | | |].
      + (* CCTilePre *)
        destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        destruct Hsub as [Hck0 Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1 Hr1].
        apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPChunk t ck (CCTilePre r1)) Hk Hc HIn Hpr);
          [right; rewrite Hpc0; split_and; [exact Ha1 | subst ck; reflexivity | reflexivity]
          |cbn [cons_pc_acts cchunk_acts app]; reflexivity | cbn [cpc_wf]; split_and; assumption
          |reflexivity | discriminate
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
          |intros t0 ck0 rem0 H0; discriminate].
      + (* CCPre *)
        destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        cbn [forallb] in Hsub; apply andb_prop in Hsub as [Ha1 Hr1].
        apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPChunk t ck (CCPre r1)) Hk Hc HIn Hpr);
          [left; exact Ha1
          |cbn [cons_pc_acts cchunk_acts app]; reflexivity | cbn [cpc_wf]; split_and; assumption
          |reflexivity | discriminate
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
          |intros t0 ck0 rem0 H0; discriminate].
      + (* CCWait *)
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_wait cp P Hwf Hpok st p ppc cpc0 wmap k c t ck Hk Hc HIn Hpc0).
      + (* CCFence *)
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_fence cp P Hwf Hpok st p ppc cpc0 wmap k c t ck Hk Hc HIn Hpc0).
      + (* CCIss *)
        destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_iss cp P Hwf Hpok st p ppc cpc0 wmap k c t ck a1 r1 Hk Hc HIn Hpc0).
      + (* CCComm *)
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_comm cp P Hwf Hpok st p ppc cpc0 wmap k c t ck Hk Hc HIn Hpc0).
      + (* CCMid *)
        destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        cbn [forallb] in Hsub; apply andb_prop in Hsub as [Ha1 Hr1].
        apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPChunk t ck (CCMid r1)) Hk Hc HIn Hpr);
          [left; exact Ha1
          |cbn [cons_pc_acts cchunk_acts app]; reflexivity | cbn [cpc_wf]; split_and; assumption
          |reflexivity | discriminate
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
          |intros t0 ck0 rem0 H0; discriminate].
      + (* CCPipeWait *)
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_wwait cp P Hwf Hpok st p ppc cpc0 wmap k c t ck false Hk Hc HIn Hpc0).
      + (* CCPipeArrL *)
        pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & HR & _ & _ & _).
        set (sp := (t * C + ck - 1) mod R).
        assert (Hsp : sp < R) by (unfold sp; apply Nat.mod_upper_bound; clear - HR; lia).
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; fold C R in Hpr0; injection Hpr0 as -> ->.
        apply (cld_step_phase1_cons_arr cp P Hwf Hpok st p ppc cpc0 wmap k c k sp (CPChunk t ck CCPipeArrR) _ _
          Hk Hc Hk Hsp HIn).
        * rewrite Nat.eqb_refl; reflexivity.
        * exact Hpr.
        * reflexivity.
        * cbn [cpc_wf]; split_and; assumption.
        * reflexivity.
        * discriminate.
        * intros s0; rewrite Hpc0; reflexivity.
        * intros s0; rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * intros t0 ck0 rem0 H0; discriminate.
        * intros _; split_and.
          -- rewrite Hpc0; cbn [c_drained c_arrL]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_eq; [clear - HR; lia | unfold sp, gm1; reflexivity].
          -- rewrite Hpc0; cbn [c_arrL]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_eq; [clear - HR; lia | unfold sp, gm1; reflexivity].
          -- intros s0 Hs0 Hne; rewrite Hpc0; cbn [c_arrL]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_ne; [clear - HR; lia | exact Hs0 | exact Hne].
          -- intros s0 _; rewrite Hpc0; cbn [c_arrR]; reflexivity.
        * intros H0; clear - Hk H0; lia.
      + (* CCPipeArrR *)
        pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & HR & _ & _ & _).
        set (sp := (t * C + ck - 1) mod R).
        assert (Hsp : sp < R) by (unfold sp; apply Nat.mod_upper_bound; clear - HR; lia).
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; fold C R in Hpr0; injection Hpr0 as -> ->.
        set (pc_next := norm_cchunk_after_pipe P k c t ck).
        apply (cld_step_phase1_cons_arr cp P Hwf Hpok st p ppc cpc0 wmap k c (1 - k) sp pc_next _ _
          Hk Hc ltac:(clear - Hk; lia) Hsp HIn);
          try exact Hpr.
        * destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia | reflexivity].
        * unfold pc_next; apply norm_cchunk_after_pipe_acts; assumption.
        * unfold pc_next; apply norm_cchunk_after_pipe_wf; assumption.
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [reflexivity|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); reflexivity | clear - Hck n0 H; lia].
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [discriminate|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); discriminate | clear - Hck n0 H; lia].
        * intros s0; unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [c_entered]; rewrite Nat.add_succ_r; reflexivity | clear - Hck n0 H; lia].
        * intros s0; unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
            destruct (Nat.ltb_spec (S ck) C);
            [destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [c_drained Nat.eqb]; fold C R; replace (t * C + S ck - 1) with (t * C + ck) by (clear; lia); reflexivity
            |clear - Hck n0 H; lia].
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
            destruct (Nat.ltb_spec (S ck) C);
            [destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [cons_queued_stages Nat.eqb]; fold C R; replace (t * C + S ck - 1) with (t * C + ck) by (clear; lia); reflexivity
            |clear - Hck n0 H; lia].
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; reflexivity | clear - Hck n0 H; lia].
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; reflexivity | clear - Hck n0 H; lia].
        * unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [intros ? ? ? H0; discriminate|];
            destruct (Nat.ltb_spec (S ck) C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); intros ? ? ? H0; discriminate | clear - Hck n0 H; lia].
        * intro H0; clear - Hk H0; lia.
        * intros _; split_and.
          -- rewrite Hpc0; cbn [c_drained c_arrR]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_eq; [clear - HR; lia | unfold sp, gm1; reflexivity].
          -- unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1));
               [rewrite Hpc0; cbn [c_arrR]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e0; lia|];
                fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_eq; [clear - HR; lia | unfold sp, gm1; reflexivity]|];
               destruct (Nat.ltb_spec (S ck) C); [|clear - Hck n0 H; lia];
               destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [c_arrR Nat.eqb];
               rewrite (proj2 (Nat.eqb_neq ck 0) n1);
               fold C R; replace (t * C + S ck - 1) with (S (t * C + ck - 1)) by (clear - Hsub; lia); (apply rev_of_step_eq; [clear - HR; lia | unfold sp; reflexivity]).
          -- intros s0 Hs0 Hne; unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1));
               [rewrite Hpc0; cbn [c_arrR]; destruct (Nat.eqb_spec ck 0); [clear - Hsub e0; lia|];
                fold C R; set (gm1 := t * C + ck - 1); replace (t * C + ck) with (S gm1) by (unfold gm1; clear - Hsub; lia); apply rev_of_step_ne; [clear - HR; lia | exact Hs0 | exact Hne]|];
               destruct (Nat.ltb_spec (S ck) C); [|clear - Hck n0 H; lia];
               destruct (Nat.eqb_spec ck 0); [clear - Hsub e; lia|];
               destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [c_arrR Nat.eqb];
               rewrite (proj2 (Nat.eqb_neq ck 0) n1);
               fold C R; replace (t * C + S ck - 1) with (S (t * C + ck - 1)) by (clear - Hsub; lia); (apply rev_of_step_ne; [clear - HR; lia | exact Hs0 | exact Hne]).
          -- intros s0 _; unfold pc_next, norm_cchunk_after_pipe; fold C; destruct (Nat.eqb_spec ck (C - 1)); [rewrite Hpc0; reflexivity|];
               destruct (Nat.ltb_spec (S ck) C); [|clear - Hck n0 H; lia];
               destruct (cldp_cons_chunk_pre P k c t (S ck)); rewrite Hpc0; cbn [c_arrL Nat.eqb];
               fold C R; replace (t * C + S ck - 1) with (t * C + ck) by (clear; lia); reflexivity.
      + (* CCDrainWait *)
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as -> ->.
        exact (cld_step_phase1_cons_wwait cp P Hwf Hpok st p ppc cpc0 wmap k c t ck true Hk Hc HIn Hpc0).
      + (* CCDrainArrL *)
        pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & HR & _ & _ & _).
        set (sd := (t * C + ck) mod R).
        assert (Hsd : sd < R) by (unfold sd; apply Nat.mod_upper_bound; clear - HR; lia).
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; fold C R in Hpr0; injection Hpr0 as -> ->.
        apply (cld_step_phase1_cons_arr cp P Hwf Hpok st p ppc cpc0 wmap k c k sd (CPChunk t ck CCDrainArrR) _ _
          Hk Hc Hk Hsd HIn).
        * rewrite Nat.eqb_refl; reflexivity.
        * exact Hpr.
        * reflexivity.
        * cbn [cpc_wf]; split_and; assumption.
        * reflexivity.
        * discriminate.
        * intros s0; rewrite Hpc0; reflexivity.
        * intros s0; rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * intros t0 ck0 rem0 H0; discriminate.
        * intros _; split_and.
          -- rewrite Hpc0; cbn [c_drained c_arrL]; apply rev_of_step_eq; [clear - HR; lia | unfold sd; reflexivity].
          -- rewrite Hpc0; cbn [c_arrL]; apply rev_of_step_eq; [clear - HR; lia | unfold sd; reflexivity].
          -- intros s0 Hs0 Hne; rewrite Hpc0; cbn [c_arrL]; apply rev_of_step_ne; [clear - HR; lia | exact Hs0 | exact Hne].
          -- intros s0 _; rewrite Hpc0; cbn [c_arrR]; reflexivity.
        * intro H0; clear - Hk H0; lia.
      + (* CCDrainArrR *)
        pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & HR & HC & _ & _).
        set (sd := (t * C + ck) mod R).
        assert (Hsd : sd < R) by (unfold sd; apply Nat.mod_upper_bound; clear - HR; lia).
        cbn [cons_pc_acts cchunk_acts app] in Hpr0; fold C R in Hpr0; injection Hpr0 as -> ->.
        set (pc_next := CPEpi t None (cldp_cons_tile_epi P k c t)).
        assert (HSck : S (t * C + ck) = S t * C) by (subst ck; clear - HC; nia).
        assert (Htail_eq : cons_pc_acts cp P k c pc_next = cchunk_tail cp P k c t ck).
        { unfold pc_next, cchunk_tail; subst ck; fold C; replace (C - S (C - 1)) with 0 by (clear - HC; lia);
            cbn [cons_pc_acts seq flat_map app]; reflexivity. }
        assert (Hwf_next : cpc_wf cp P k c pc_next (wmap k c)).
        { unfold pc_next; cbn [cpc_wf]; split; [exact Ht|].
          fold T in Htiles |- *; replace (T - t) with (S (T - S t)) in Htiles by (clear - Ht; lia).
          cbn [cld_tiles_epi_ok] in Htiles; exact Htiles. }
        apply (cld_step_phase1_cons_arr cp P Hwf Hpok st p ppc cpc0 wmap k c (1 - k) sd pc_next _ _
          Hk Hc ltac:(clear - Hk; lia) Hsd HIn).
        * destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia | reflexivity].
        * exact Hpr.
        * exact Htail_eq.
        * exact Hwf_next.
        * reflexivity.
        * discriminate.
        * intros s0; rewrite Hpc0; unfold pc_next; cbn [c_entered]; fold C; rewrite HSck; reflexivity.
        * intros s0; rewrite Hpc0; unfold pc_next; cbn [c_drained]; fold C; rewrite HSck; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * rewrite Hpc0; reflexivity.
        * intros t0 ck0 rem0 H0; discriminate.
        * intro H0; clear - Hk H0; lia.
        * intros _; split_and.
          -- rewrite Hpc0; cbn [c_drained c_arrR]; fold C R; apply rev_of_step_eq; [clear - HR; lia | unfold sd; reflexivity].
          -- rewrite Hpc0; unfold pc_next; cbn [c_arrR]; fold C R; rewrite <- HSck; apply rev_of_step_eq; [clear - HR; lia | unfold sd; reflexivity].
          -- intros s0 Hs0 Hne; rewrite Hpc0; unfold pc_next; cbn [c_arrR]; fold C R; rewrite <- HSck; apply rev_of_step_ne; [clear - HR; lia | exact Hs0 | exact Hne].
          -- intros s0 _; rewrite Hpc0; unfold pc_next; cbn [c_arrL]; fold C; rewrite HSck; reflexivity.
    - (* CPEpi t sub rem_its *)
      destruct Hcwf0 as [Ht Hsub].
      destruct sub as [esub|]; [|cbn [cpc_nonempty_head] in Hne_norm; contradiction].
      destruct esub as [rem | done cur_sc cur_s todo post_sc | ws stg post_sc | cs kind rem mid_sc post_sc |];
        try (cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as -> _; cbn in Hact; discriminate).
      + (* EISc *)
        destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
        cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as -> ->.
        destruct Hsub as (Hsc & Hrem_ok & Htiles_ok); cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1 Hr1].
        apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPEpi t (Some (EISc r1)) rem_its) Hk Hc HIn Hpr);
          [right; rewrite Hpc0; split_and; [exact Ha1 | reflexivity | reflexivity]
          |cbn [cons_pc_acts epi_sub_acts app]; reflexivity | cbn [cpc_wf]; split_and; assumption
          |reflexivity | discriminate
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
          |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
          |intros t0 ck0 rem0 H0; discriminate].
      + (* EIBulkW *)
        destruct cur_sc as [|a1 r1].
        * pose proof (cld_step_phase1_epi_bulkw st p ppc cpc0 wmap k c t done cur_s todo post_sc rem_its HIn Hk Hc Hpc0) as Hres.
          finish_step_ok Hres Hpr.
        * cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as -> ->.
          destruct Hsub as (Hnd & Hws_ok & Hsc & Hpost_sc & Hrem_ok & Htiles_ok).
          cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1 Hr1].
          assert (Hws_ok' : Forall (fun q => forallb (is_sc_r (cld_role cp k c)) (fst q) = true /\ In (snd q) (cld_bulk_slots cp c)) (done ++ (r1, cur_s) :: todo)).
          { rewrite Forall_app in Hws_ok |- *; destruct Hws_ok as [Hd1 Ht1]; split; [exact Hd1|].
            inversion Ht1 as [|? ? [? ?] ?]; subst; constructor; [cbn; auto | assumption]. }
          apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPEpi t (Some (EIBulkW done r1 cur_s todo post_sc)) rem_its) Hk Hc HIn Hpr);
            [right; rewrite Hpc0; split_and; [exact Ha1 | reflexivity | reflexivity]
            |cbn [cons_pc_acts epi_sub_acts app]; unfold epi_bulk_tail_acts; rewrite !map_app; reflexivity
            |cbn [cpc_wf]; split_and; try assumption;
              [replace (map snd (done ++ (r1, cur_s) :: todo)) with (map snd (done ++ (a1 :: r1, cur_s) :: todo)) by (rewrite !map_app; reflexivity); exact Hnd]
            |reflexivity | discriminate
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
            |intros t0 ck0 rem0 H0; discriminate].
      + (* EIBulkTail *)
        destruct Hsub as (Hne_ws & Hnd & Hstg_le & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
        destruct stg as [|[|[|[|[|[|[|?]]]]]]]; [| | | | | | | clear - Hstg_le; lia].
        * pose proof (cld_step_phase1_epi_fence st p ppc cpc0 wmap k c t ws post_sc rem_its HIn Hk Hc Hpc0) as Hres.
          finish_step_ok Hres Hpr.
        * cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as -> _; cbn [act_role] in Hact; discriminate.
        * pose proof (cld_step_phase1_epi_bulk_issue st p ppc cpc0 wmap k c t ws post_sc rem_its HIn Hk Hc Hpc0) as Hres.
          finish_step_ok Hres Hpr.
        * pose proof (cld_step_phase1_epi_bulk_commit st p ppc cpc0 wmap k c t ws post_sc rem_its HIn Hk Hc Hpc0) as Hres.
          finish_step_ok Hres Hpr.
        * pose proof (cld_step_phase1_epi_bulk_wait st p ppc cpc0 wmap k c t ws post_sc rem_its HIn Hk Hc Hpc0) as Hres.
          finish_step_ok Hres Hpr.
        * cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as -> _; cbn [act_role] in Hact; discriminate.
        * destruct post_sc as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
          cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as -> ->.
          cbn [forallb] in Hpost_sc; apply andb_prop in Hpost_sc as [Ha1 Hr1].
          apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPEpi t (Some (EIBulkTail ws 6 r1)) rem_its) Hk Hc HIn Hpr);
            [right; rewrite Hpc0; split_and; [exact Ha1 | reflexivity | reflexivity]
            |cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; reflexivity | cbn [cpc_wf]; split_and; try assumption; clear; lia
            |reflexivity | discriminate
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
            |intros t0 ck0 rem0 H0; discriminate].
      + (* EICarry *)
        destruct Hsub as (Hcar_in & Hkind_le & Hrem_sc & Hmid_sc & Hpost_sc & Hwr_req & Hrem_ok & Htiles_ok).
        destruct rem as [|a1 r1].
        * destruct kind as [|[|[|[|[|?]]]]]; [| | | | | clear - Hkind_le; lia].
          -- pose proof (cld_step_phase1_epi_carry_write st p ppc cpc0 wmap k c t cs 0 mid_sc post_sc rem_its HIn Hk Hc (or_introl eq_refl) Hpc0) as Hres.
             finish_step_ok Hres Hpr.
          -- cbn [cpc_nonempty_head] in Hne_norm; contradiction.
          -- pose proof (cld_step_phase1_epi_carry_read st p ppc cpc0 wmap k c t cs 2 mid_sc post_sc rem_its HIn Hk Hc (or_introl eq_refl) Hpc0) as Hres.
             finish_step_ok Hres Hpr.
          -- pose proof (cld_step_phase1_epi_carry_write st p ppc cpc0 wmap k c t cs 3 mid_sc post_sc rem_its HIn Hk Hc (or_intror eq_refl) Hpc0) as Hres.
             finish_step_ok Hres Hpr.
          -- pose proof (cld_step_phase1_epi_carry_read st p ppc cpc0 wmap k c t cs 4 mid_sc post_sc rem_its HIn Hk Hc (or_intror eq_refl) Hpc0) as Hres.
             finish_step_ok Hres Hpr.
        * assert (Ha_head : a = a1 /\ rest = cons_pc_acts cp P k c (CPEpi t (Some (EICarry cs kind r1 mid_sc post_sc)) rem_its)).
          { destruct kind as [|[|[|[|[|?]]]]]; cbn [cons_pc_acts epi_sub_acts app] in Hpr0 |- *; try (clear - Hkind_le; lia);
              injection Hpr0 as -> ->; split; reflexivity. }
          destruct Ha_head as [-> ->].
          cbn [forallb] in Hrem_sc; apply andb_prop in Hrem_sc as [Ha1 Hr1].
          apply (cld_step_phase1_cons_sc cp P Hwf Hpok st p ppc cpc0 wmap k c _ _ (CPEpi t (Some (EICarry cs kind r1 mid_sc post_sc)) rem_its) Hk Hc HIn Hpr);
            [right; rewrite Hpc0; split_and; [exact Ha1 | reflexivity | reflexivity]
            |reflexivity | cbn [cpc_wf]; split_and; assumption
            |reflexivity | discriminate
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |intro; rewrite Hpc0; reflexivity | intro; rewrite Hpc0; reflexivity
            |rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity | rewrite Hpc0; reflexivity
            |intros t0 ck0 rem0 H0; discriminate].
    - (* CPCSyncEnd: head is ActClusterSync, act_role = None *)
      cbn [cons_pc_acts] in Hpr0; injection Hpr0 as -> _; cbn [act_role] in Hact; discriminate.
  Qed.

  (** ** 4. Phase-1 Barrier Step (Consumer Self-Barriers at Bulk Stages 1 and 5) *)

  Lemma prod_phase1_no_bar : forall k pc b ps n0 rest,
    k < 2 -> ppc_in_init pc = false -> ppc_wf cp P k pc ->
    prod_pc_acts cp P k pc <> ActBarSync b ps n0 :: rest.
  Proof.
    intros k pc b ps n0 rest Hk Hni Hw Heq.
    destruct pc as [rem | idx e | | | | rem | t ck sub | |]; try discriminate Hni;
      try (cbn [prod_pc_acts] in Heq; discriminate).
    - cbn [prod_pc_acts] in Heq; destruct rem as [|a1 r1].
      + cbn [app] in Heq; destruct (cldp_T P) as [|T'] eqn:ET; [cbn [seq flat_map app] in Heq; discriminate|].
        cbn [seq flat_map app] in Heq.
        destruct (cldp_prod_tile_pre P k 0) as [|a1 r1] eqn:Etp;
          [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC;
           [pose proof (cldp_HC cp P Hpok); lia
           |cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
            destruct (cldp_prod_chunk_pre P k 0 0) as [|a2 r2] eqn:Ecp;
              [cbn [app] in Heq; discriminate
              |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k 0 0 Hk ltac:(unfold T; lia) ltac:(unfold C; lia)) as Hsc;
               rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]]
          |cbn [app] in Heq; injection Heq as Ha1 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k 0 Hk ltac:(unfold T; lia)) as Hsc;
           rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate].
      + cbn [app] in Heq; injection Heq as Ha1 _; cbn [ppc_wf forallb] in Hw; apply andb_prop in Hw as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate.
    - destruct Hw as (Ht & Hck & Hsub).
      destruct sub as [rem | rem | | rem | | ts | rem]; cbn [prod_pc_acts pchunk_acts] in Heq.
      + destruct Hsub as [_ Hsc]; destruct rem as [|a1 r1];
          [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [pose proof (cldp_HC cp P Hpok); lia|];
           cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
           destruct (cldp_prod_chunk_pre P k t 0) as [|a2 r2] eqn:Ecp;
             [cbn [app] in Heq; discriminate
             |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t 0 Hk Ht ltac:(unfold C; lia)) as Hsc2;
              rewrite Ecp in Hsc2; cbn [forallb] in Hsc2; apply andb_prop in Hsc2 as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate].
      + destruct rem as [|a1 r1]; [cbn [app] in Heq; discriminate
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate].
      + discriminate.
      + destruct rem as [|a1 r1]; [cbn [app] in Heq; discriminate
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate].
      + discriminate.
      + destruct ts as [done todo | done [x|] todo]; cbn [ptma_acts app] in Heq;
          [destruct todo; [cbn [map app] in Heq; destruct (cld_mc_slots cp k ((t * cldp_C P + ck) mod cld_R cp)) eqn:Emc;
            [exfalso; eapply cld_Hmc_nonempty; [exact Hwf | exact Hk | apply Nat.mod_upper_bound; pose proof (cld_HR cp Hwf); lia | exact Emc]
            |cbn [flat_map app] in Heq; discriminate]
           |cbn [map app] in Heq; discriminate]
          |cbn [app] in Heq; discriminate
          |destruct todo; [|cbn [flat_map app] in Heq; discriminate];
           cbn [flat_map app] in Heq;
           (* tail is prod_chunk_post ++ pchunk_tail *)
           destruct (cldp_prod_chunk_post P k t ck) as [|a1 r1] eqn:Epst;
             [|cbn [app] in Heq; injection Heq as Ha1 _; pose proof (cldp_Hprod_chunk_post cp P Hpok k t ck Hk Ht Hck) as Hsc;
               rewrite Epst in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate];
           cbn [app] in Heq; unfold pchunk_tail in Heq;
           destruct (cldp_C P - S ck) as [|dck] eqn:Edck;
             [cbn [seq flat_map app] in Heq; destruct (cldp_T P - S t) as [|dt] eqn:Edt;
              [cbn [seq flat_map app] in Heq; discriminate
              |cbn [seq flat_map app] in Heq; destruct (cldp_prod_tile_pre P k (S t)) as [|a2 r2] eqn:Etp;
                [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [pose proof (cldp_HC cp P Hpok); lia|];
                 cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
                 destruct (cldp_prod_chunk_pre P k (S t) 0) as [|a3 r3] eqn:Ecp;
                   [cbn [app] in Heq; discriminate
                   |cbn [app] in Heq; injection Heq as Ha3 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k (S t) 0 Hk ltac:(lia) ltac:(unfold C; lia)) as Hsc;
                    rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha3_sc _]; rewrite Ha3 in Ha3_sc; discriminate]
                |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k (S t) Hk ltac:(lia)) as Hsc;
                 rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]]
             |cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
              destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a2 r2] eqn:Ecp;
                [cbn [app] in Heq; discriminate
                |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t (S ck) Hk Ht ltac:(lia)) as Hsc;
                 rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]]].
      + destruct rem as [|a1 r1];
          [cbn [app] in Heq; unfold pchunk_tail in Heq;
           destruct (cldp_C P - S ck) as [|dck] eqn:Edck;
             [cbn [seq flat_map app] in Heq; destruct (cldp_T P - S t) as [|dt] eqn:Edt;
              [cbn [seq flat_map app] in Heq; discriminate
              |cbn [seq flat_map app] in Heq; destruct (cldp_prod_tile_pre P k (S t)) as [|a2 r2] eqn:Etp;
                [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [pose proof (cldp_HC cp P Hpok); lia|];
                 cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
                 destruct (cldp_prod_chunk_pre P k (S t) 0) as [|a3 r3] eqn:Ecp;
                   [cbn [app] in Heq; discriminate
                   |cbn [app] in Heq; injection Heq as Ha3 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k (S t) 0 Hk ltac:(lia) ltac:(unfold C; lia)) as Hsc;
                    rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha3_sc _]; rewrite Ha3 in Ha3_sc; discriminate]
                |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k (S t) Hk ltac:(lia)) as Hsc;
                 rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]]
             |cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
              destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a2 r2] eqn:Ecp;
                [cbn [app] in Heq; discriminate
                |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t (S ck) Hk Ht ltac:(lia)) as Hsc;
                 rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha2_sc _]; rewrite Ha2 in Ha2_sc; discriminate]]
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [Ha1_sc _]; rewrite Ha1 in Ha1_sc; discriminate].
  Qed.

  Lemma cld_step_phase1_bar : forall st p ppc cpc wmap b ps n0,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActBarSync b ps n0 :: rest) ->
    epoch_step_outcome st (ActBarSync b ps n0) <> StepErr /\
    (forall st', epoch_step st (ActBarSync b ps n0) = Some st' ->
      cld_inv cp P st' (pass_barrier p ps)).
  Proof.
    intros st p ppc cpc wmap b ps n0 HI Hps_ne Hbar_r.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct ps as [|r0 ps_tl]; [contradiction|].
    destruct (Hbar_r r0 (or_introl eq_refl)) as [rest0 Hr0_eq].
    destruct (Nat.lt_ge_cases r0 (2 * n)) as [Hr0_lt | Hr0_oob];
      [|rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0_oob) in Hr0_eq; discriminate].
    destruct (cld_role_decomp cp P Hwf Hpok r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
    - exfalso; destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & _).
      rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hr0_eq.
      exact (prod_phase1_no_bar k (ppc k) b (cld_prod cp k :: ps_tl) n0 rest0 Hk
        (proj1 (Hp1 k Hk)) (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) Hr0_eq).
    - (* r0 = cld_role cp k c: normalize cpc k c! *)
      pose proof (cld_inv_norm_cpc cp P Hwf Hpok st p ppc cpc wmap k c Hk Hc HI) as HIn.
    pose proof (norm_cpc_nonempty_head P k c (cpc k c)) as Hne_norm.
      set (pc0 := norm_cpc P k c (cpc k c)) in *.
      set (cpc0 := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc0 else cpc k0 c0) in *.
      assert (Hpc0 : cpc0 k c = pc0) by (unfold cpc0; rewrite !Nat.eqb_refl; reflexivity).
      destruct (ci_phase1 _ _ _ _ _ _ _ _ HIn eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
      destruct (Hc1 k c Hk Hc) as [Hni Hndone]; rewrite Hpc0 in Hni, Hndone.
      pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HIn k c Hk Hc) as Hcwf0; rewrite Hpc0 in Hcwf0.
      pose proof (ci_progs_cons _ _ _ _ _ _ _ _ HIn k c Hk Hc) as Hpr0; rewrite Hpc0, Hr0_eq in Hpr0.
      set (r := cld_role cp k c) in *.
      (* Show pc0 MUST be either EIBulkTail (stg = 1 or 5) or EIConsBar *)
      assert (Hbar_sub : exists t rem_its (sub' : option epi_item_sub),
        b = cld_cons_bar cp k c /\ ps_tl = [] /\ n0 = 128 /\
        rest0 = cons_pc_acts cp P k c (CPEpi t sub' rem_its) /\
        cpc_wf cp P k c (CPEpi t sub' rem_its) (wmap k c) /\
        (exists sub0, pc0 = CPEpi t (Some sub0) rem_its) /\
        ((exists ws stg post_sc,
            pc0 = CPEpi t (Some (EIBulkTail ws stg post_sc)) rem_its /\
            sub' = Some (EIBulkTail ws (S stg) post_sc) /\ (stg = 1 \/ stg = 5)) \/
         (pc0 = CPEpi t (Some EIConsBar) rem_its /\ sub' = None))).
      { destruct pc0 as [rem | | | rem | t ck sub | t sub rem_its | |];
          try discriminate Hni; try (exfalso; exact (Hndone eq_refl));
          try (cbn [cons_pc_acts] in Hpr0; discriminate).
        - destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
          cbn [cons_pc_acts app] in Hpr0; injection Hpr0 as Ha1 _; destruct Hcwf0 as [Hsc _];
            cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
        - destruct Hcwf0 as (_ & _ & _ & Hsub); destruct sub as [rem | rem | | | rem | | rem | | | | | |];
            try (cbn [cons_pc_acts cchunk_acts app] in Hpr0; discriminate).
          + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
            cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as Ha1 _; destruct Hsub as [_ Hsc];
              cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
            cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as Ha1 _;
              cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
            cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as Ha1 _;
              cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
            cbn [cons_pc_acts cchunk_acts app] in Hpr0; injection Hpr0 as Ha1 _;
              cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite <- Ha1 in H1; discriminate.
        - destruct Hcwf0 as [Ht Hsub]; destruct sub as [esub|];
            [|cbn [cpc_nonempty_head] in Hne_norm; contradiction].
          destruct esub as [rem | done cur_sc cur_s todo post_sc | ws stg post_sc | cs kind rem mid_sc post_sc |].
          + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
            cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as Ha1 _; destruct Hsub as [Hsc _];
              cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct cur_sc as [|a1 r1]; [cbn [cons_pc_acts epi_sub_acts app] in Hpr0; discriminate|].
            cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as Ha1 _; destruct Hsub as (_ & _ & Hsc & _);
              cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct Hsub as (Hne_ws & Hnd & Hstg_le & Hws_ok & Hpost_sc & Hrem_ok & Htiles_ok).
            destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try (clear - Hstg_le; lia);
              try (cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; discriminate).
            * cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as Hb Hps Hn0 Hrest.
              exists t, rem_its, (Some (EIBulkTail ws 2 post_sc)); split_and; try assumption;
                [cbn [cpc_wf]; split_and; try assumption; clear; lia | eexists; reflexivity | left; exists ws, 1, post_sc; auto].
            * cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as Hb Hps Hn0 Hrest.
              exists t, rem_its, (Some (EIBulkTail ws 6 post_sc)); split_and; try assumption;
                [cbn [cpc_wf]; split_and; try assumption; clear; lia | eexists; reflexivity | left; exists ws, 5, post_sc; auto].
            * destruct post_sc as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne_norm; contradiction|].
              cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Hpr0; injection Hpr0 as Ha1 _;
                cbn [forallb] in Hpost_sc; apply andb_prop in Hpost_sc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + destruct Hsub as (_ & Hkind_le & Hrem_sc & _); destruct rem as [|a1 r1].
            * destruct kind as [|[|[|[|[|?]]]]]; try (clear - Hkind_le; lia);
                try (cbn [cons_pc_acts epi_sub_acts app] in Hpr0; discriminate).
              cbn [cpc_nonempty_head] in Hne_norm; contradiction.
            * destruct kind as [|[|[|[|[|?]]]]]; try (clear - Hkind_le; lia);
                cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as Ha1 _;
                cbn [forallb] in Hrem_sc; apply andb_prop in Hrem_sc as [H1 _]; rewrite <- Ha1 in H1; discriminate.
          + cbn [cons_pc_acts epi_sub_acts app] in Hpr0; injection Hpr0 as Hb Hps Hn0 Hrest.
            exists t, rem_its, None; split_and; try assumption;
              [cbn [cpc_wf]; split; [exact Ht | exact Hsub] | eexists; reflexivity | right; auto]. }
      destruct Hbar_sub as (t & rem_its & sub' & -> & -> & -> & Hrest0_eq & Hcwf' & [sub0 Hpc0_eq] & Hbar_kind).
      assert (Hwf_bar : act_wf st (ActBarSync (cld_cons_bar cp k c) [r] 128) = true).
      { unfold act_wf; rewrite (cld_layout_okb cp st (ci_n_roles _ _ _ _ _ _ _ _ HIn) (ci_threads _ _ _ _ _ _ _ _ HIn)).
        unfold act_shape_ok, role_ok, nodupb, role_threads_sum.
        rewrite (ci_n_roles _ _ _ _ _ _ _ _ HIn), (ci_threads _ _ _ _ _ _ _ _ HIn).
        cbn [forallb nat_in_list existsb fold_right negb andb cld_threads].
        unfold n in Hr0_lt; rewrite (proj2 (Nat.ltb_lt _ _) Hr0_lt), Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) (cld_cons_bar_lt16 cp P Hwf Hpok k c Hk Hc)); reflexivity. }
      assert (Hbar_ok : bar_ok st (cld_cons_bar cp k c) [r] 128 = true).
      { destruct (Hbars (cld_cons_bar cp k c)) as [Hnone | [(k0 & Hk0 & Heq & _) | (k0 & c0 & Hk0 & Hc0 & Heq & Hsome)]].
        - apply bar_ok_fresh; exact Hnone.
        - exfalso; exact (cld_cons_bar_ne_bar0 k c k0 Hc Heq).
        - apply cld_cons_bar_inj in Heq; try assumption; destruct Heq as [-> ->].
          apply bar_ok_bound_same; exact Hsome. }
      set (st1 := bar_bind st (cld_cons_bar cp k c) [r] 128).
      set (st' := bar_sync_apply st1 [r]).
      assert (Hstep : epoch_step st (ActBarSync (cld_cons_bar cp k c) [r] 128) = Some st').
      { rewrite epoch_step_unfold_wf by exact Hwf_bar; cbn [epoch_step_core]; rewrite Hbar_ok; reflexivity. }
      assert (Hpass : forall q0, pass_barrier p [r] q0 = set_prog p r rest0 q0).
      { intros q0; unfold pass_barrier, set_prog; cbn [nat_in_list existsb orb]; destruct (Nat.eqb_spec q0 r) as [-> | Hne];
          [cbn [orb]; rewrite Hr0_eq; reflexivity | cbn [orb]; reflexivity]. }
      split; [rewrite epoch_step_outcome_some with (st' := st') by exact Hstep; discriminate|].
      intros st'' Hs''; rewrite Hstep in Hs''; injection Hs'' as <-.
      (* Characterize [st' = bar_sync_apply (bar_bind st (cld_cons_bar cp k c) [r] 128) [r]] *)
      assert (Hst1_meta : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                          es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                          es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\ es_unfenced st1 = es_unfenced st).
      { unfold st1, bar_bind; destruct (es_bars st _); split_and; reflexivity. }
      destruct Hst1_meta as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
      assert (Hbm : forall q0,
        es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
        es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
        es_mbars st' = es_mbars st /\ es_unfenced st' = es_unfenced st /\
        es_bars st' = es_bars st1 /\
        rs_wgmma_queue (es_roles st' q0) = rs_wgmma_queue (es_roles st q0) /\
        rs_wgmma_pending_smem (es_roles st' q0) = rs_wgmma_pending_smem (es_roles st q0) /\
        rs_wgmma_pending_regs (es_roles st' q0) = rs_wgmma_pending_regs (es_roles st q0) /\
        rs_wgmma_touched_regs (es_roles st' q0) = rs_wgmma_touched_regs (es_roles st q0) /\
        rs_bulk_queue (es_roles st' q0) = rs_bulk_queue (es_roles st q0) /\
        rs_bulk_pending (es_roles st' q0) = rs_bulk_pending (es_roles st q0)).
      { intros q0; destruct (bar_sync_keeps_meta st1 [r] q0) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12);
          destruct (bar_sync_keeps_bulk_syncs st1 [r] q0) as (Mb1 & Mb2 & _);
          unfold st'; rewrite ?M1, ?M2, ?M3, ?M4, ?M5, ?M6, ?M7, ?M8, ?M9, ?M10, ?M11, ?M12, ?Mb1, ?Mb2, ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7;
          split_and; try reflexivity;
          unfold bar_sync_apply; cbn [fold_left];
          destruct (Nat.eqb_spec q0 r) as [-> | Hne];
          [rewrite !upd_role_same; cbn [rs_wgmma_touched_regs set_role_vc es_roles log_sync]; rewrite ?B4; reflexivity
          | rewrite !upd_role_other by exact Hne; cbn [es_roles log_sync]; rewrite ?B4; reflexivity]. }
      assert (Hvc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st' r0) q0).
      { intros r0 q0; unfold st'; pose proof (proj1 (bar_sync_vc_ge cp P st1 [r] r0 q0 ltac:(constructor; [intro Hx; inversion Hx | constructor]))) as Hle; rewrite B4 in Hle; exact Hle. }
      assert (Hroles_other : forall r0, r0 <> r -> es_roles st' r0 = es_roles st r0).
      { intros r0 Hne; unfold st', bar_sync_apply; cbn [fold_left];
          rewrite !upd_role_other by exact Hne; cbn [es_roles log_sync]; rewrite B4; reflexivity. }
      set (pc' := CPEpi t sub' rem_its).
      set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc0 k0 c0).
      exists ppc, cpc', wmap, 1; constructor;
        try (destruct (Hbm 0) as (A1 & A2 & A3 & _); rewrite ?A1, ?A2, ?A3;
             first [apply (ci_n_roles _ _ _ _ _ _ _ _ HIn) | apply (ci_n_slots _ _ _ _ _ _ _ _ HIn) | apply (ci_threads _ _ _ _ _ _ _ _ HIn)]);
        try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HIn); try (clear; lia).
      + intros k0 Hk0; rewrite Hpass; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq));
          apply (ci_progs_prod _ _ _ _ _ _ _ _ HIn k0 Hk0).
      + intros k0 c0 Hk0 Hc0; rewrite Hpass; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (unfold r; rewrite Nat.eqb_refl; exact Hrest0_eq);
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
          apply (ci_progs_cons _ _ _ _ _ _ _ _ HIn); assumption.
      + intros r1 Hr1; rewrite Hpass; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr0_lt Hr1; lia);
          apply (ci_progs_oob _ _ _ _ _ _ _ _ HIn r1 Hr1).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [exact Hcwf'
          |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HIn) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HIn) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HIn)]; assumption.
      + intros s0 e Hw; destruct (Hbm 0) as (_ & _ & _ & A4 & _); rewrite A4 in Hw;
          rewrite Hroles_other by (unfold env_r, n in *; clear - Hr0_lt; lia); exact (ci_env_wr _ _ _ _ _ _ _ _ HIn s0 e Hw).
      + intros _. destruct (Hbm 0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _).
        repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try (rewrite A5; exact Hmb_oth).
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
        * intros k0 s0 Hk0 Hs0; rewrite A5; destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r1 Hr1; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H7 r1 Hr1)].
          -- intros c0 Hc0; pose proof (H8 c0 Hc0) as H8'; unfold cpc';
               destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
               try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
               try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
               rewrite ?Hpc0, ?Hpc0_eq in H8'; unfold pc'; cbn [c_arrL c_arrR] in H8' |- *; exact H8'.
          -- rewrite H9; apply sum_cons_ext; intros c0 Hc0; unfold cpc';
               destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
               try (destruct (Nat.eqb_spec (1 - k0) k0); [lia | cbn [andb]]);
               try (destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; cbn [andb]);
               rewrite ?Hpc0, ?Hpc0_eq; unfold pc'; cbn [c_arrL c_arrR]; reflexivity.
          -- intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite A4; unfold cpc' in Heq;
               destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
               pose proof (H13 c0 Hc0) as H13'; rewrite ?Hpc0, ?Hpc0_eq in H13'; unfold pc' in Heq; cbn [c_arrL] in Heq, H13'; exact (H13' Heq mbf0 Hmbf0 Hpf0 x Hx).
          -- intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite A4; unfold cpc' in Heq;
               destruct (Nat.eqb_spec (1 - k0) k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb] in Heq;
               pose proof (H14 c0 Hc0) as H14'; rewrite ?Hpc0, ?Hpc0_eq in H14'; unfold pc' in Heq; cbn [c_arrR] in Heq, H14'; exact (H14' Heq mbf0 Hmbf0 Hpf0 x Hx).
          -- intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
               [intros Hst0 Hpe0 q0; rewrite Hroles_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); exact (G1 Hst0 Hpe0 q0)
               |split; intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; rewrite A4; [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
        * intros k0 s0 Hk0 Hs0; rewrite A5; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r1 Hr1; eapply mbar_visible_to_mono; [intros q0; apply Hvc_ge | exact (H4 r1 Hr1)].
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [<- |]; destruct (Nat.eqb_spec c0 c) as [<- |]; cbn [andb];
               pose proof (H16 c0 Hc0) as H16'; rewrite ?Hpc0, ?Hpc0_eq in H16'; unfold pc'; cbn [c_entered] in H16' |- *; exact H16'.
        * intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- unfold slot_reads_fenced; rewrite A6; exact S1.
          -- unfold slot_store_fenced, role_env; rewrite A1, A4; exact S2.
          -- intros mb Hmb; rewrite A5 in Hmb; rewrite A4; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
             intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5); repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r1 e0 Hin; destruct (P3 r1 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; split; [exact Hc0 | split; [reflexivity|]];
                  pose proof (Hvc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); clear - Hle H; lia.
             ++ intros c0 Hc0; unfold role_wgmma_smem; destruct (Hbm (cld_role cp k0 c0)) as (_ & _ & _ & _ & _ & _ & _ & Mq & Mps & _);
                  rewrite Mq, Mps; exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); split_and; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r1 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
                exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
                  [rewrite Hpc0, Hpc0_eq in Hinf; cbn in Hinf; destruct Hinf as [Hinf | Hinf]; [contradiction | discriminate] | | |]; auto.
        * intros k0 Hk0; cbv zeta; rewrite Hroles_other by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok _ _ _ Hc Heq)); apply Hpq; exact Hk0.
        * intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
            [|rewrite Hroles_other by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]); rewrite A4, A5; split_and; assumption..].
          destruct (Hbm r) as (_ & _ & _ & _ & _ & _ & _ & Mq & Mps & Mpr & Mtr & Mbq & Mbp).
          cbv zeta; fold r; rewrite Mq, Mps, Mpr, Mtr, Mbq, Mbp, A4, A5.
          rewrite Hpc0, Hpc0_eq in K1, K2, K3, K4, K6; unfold pc'; cbn [cons_queued_stages cons_pending_stage] in *.
          split_and; try exact K1; try exact K2; try exact (proj1 K3); try exact (proj2 K3).
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; pose proof (K4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0) as Hle;
               pose proof (Hvc_ge r q0) as Hle2; unfold r in Hle, Hle2 |- *; clear - Hle Hle2; lia.
          -- intros t0 ck0 rem0 Hsub; discriminate.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; eapply slot_vc_dominated_mono; [intros q0; apply Hvc_ge | exact (K6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)].
          -- destruct Hbar_kind as [(ws & stg & post_sc & Hpc0_b & -> & Hstg_cases) | (Hpc0_b & ->)].
             ++ rewrite Hpc0, Hpc0_b in K7; cbn [cons_bulk_phase] in K7 |- *; split_and.
                ** intro Hle2; destruct Hstg_cases as [-> | ->]; [exact (proj1 K7 ltac:(clear; lia)) | clear - Hle2; lia].
                ** intro Heq3; destruct Hstg_cases as [-> | ->]; clear - Heq3; lia.
                ** intro Heq4; destruct Hstg_cases as [-> | ->]; clear - Heq4; lia.
                ** intro Hge5; destruct Hstg_cases as [-> | ->]; [clear - Hge5; lia | destruct K7 as (_ & _ & _ & KB5 & _); exact (KB5 ltac:(clear; lia))].
                ** intros x Hx; destruct K7 as (_ & _ & _ & _ & Ksl); destruct (Ksl x Hx) as (W1 & W2 & Win & Wnin); split_and.
                   --- intros wr we Hw; destruct (W1 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
                   --- intros rr re Hrd; destruct (W2 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
                   --- intro Hin; destruct (Win Hin) as (G1 & (we & G2 & G3) & G4 & G5 & G6); split_and; try exact G1.
                       +++ exists we; split; [exact G2 | pose proof (Hvc_ge r r); unfold r in G3, H |- *; clear - G3 H; lia].
                       +++ intros _; apply G4; destruct Hstg_cases as [-> | ->]; clear; lia.
                       +++ intros _; apply G5; destruct Hstg_cases as [-> | ->]; clear; lia.
                       +++ intro H34; destruct Hstg_cases as [-> | ->]; clear - H34; lia.
                   --- exact Wnin.
             ++ rewrite Hpc0, Hpc0_b in K7; cbn [cons_bulk_phase] in K7 |- *; destruct K7 as (Kbq & Kbp & Ksl); split_and; try assumption.
                intros x Hx; destruct (Ksl x Hx) as (Kow & W1 & W2); split_and; try exact Kow.
                ** intros wr we Hw; destruct (W1 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
                ** intros rr re Hrd; destruct (W2 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
          -- intros x Hx; destruct (K8 x Hx) as (G1 & G2 & G3 & G4); split_and; try exact G1.
             ++ intro Hw; destruct (G2 Hw) as (Hp0 & we & Hwr & Hle); split; [exact Hp0|];
                  exists we; split; [exact Hwr | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
             ++ intros wr we Hw; destruct (G3 wr we Hw) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
             ++ intros rr re Hrd; destruct (G4 rr re Hrd) as [-> Hle]; split; [reflexivity | pose proof (Hvc_ge r r); unfold r in Hle, H |- *; clear - Hle H; lia].
        * intros b0; rewrite A7; unfold st1; rewrite bar_bind_bars; destruct (Nat.eqb_spec b0 (cld_cons_bar cp k c)) as [-> | Hne];
            [destruct (Hbars (cld_cons_bar cp k c)) as [Hnone | [(k0 & Hk0 & Heq & _) | (k0 & c0 & Hk0 & Hc0 & Heq & Hsome)]];
             [rewrite Hnone; right; right; exists k, c; split_and; try reflexivity; assumption
             |exfalso; exact (cld_cons_bar_ne_bar0 k c k0 Hc Heq)
             |rewrite Hsome; right; right; exists k0, c0; split_and; try reflexivity; assumption]
            |apply Hbars].
  Qed.

  (** ** 5. Phase-1 Closing Cluster Barrier ([gphase = 1 -> 2]) *)

  Lemma prod_phase1_csync_end : forall k pc ps n0 rest,
    k < 2 -> ppc_in_init pc = false -> ppc_wf cp P k pc ->
    prod_pc_acts cp P k pc = ActClusterSync ps n0 :: rest ->
    ps = PtxClusterWf.all_roles L /\ n0 = cl_T L /\ rest = [] /\
    (forall s, s < R -> p_exp cp P pc s = rev_of R (T * C) s /\
               p_own_legs_total cp P k pc s = rev_of R (T * C) s * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) /\
               p_peer_legs_total cp P k pc s = rev_of R (T * C) s * length (cld_mc_slots cp k s)).
  Proof.
    intros k pc ps n0 rest Hk Hni Hw Heq.
    pose proof (cld_pos cp P Hwf Hpok) as (_ & _ & _ & _ & HR & HC & _ & _).
    destruct pc as [rem | idx e | | | | rem | t ck sub | |]; try discriminate Hni;
      try (cbn [prod_pc_acts] in Heq; discriminate).
    - (* PPPre rem: only possible if rem = [] and T = 0! *)
      cbn [prod_pc_acts] in Heq; destruct rem as [|a1 r1].
      + cbn [app] in Heq; destruct (cldp_T P) as [|T'] eqn:ET.
        * cbn [seq flat_map app] in Heq; unfold csync in Heq; injection Heq as <- <- <-; split_and; try reflexivity;
            intros s _; unfold p_exp, p_own_legs_total, p_peer_legs_total; cbn [ppc_g ppc_past_exp ppc_own_legs_cur ppc_peer_legs_cur andb];
            unfold T; rewrite ?ET; cbn [Nat.mul]; fold R; rewrite ?andb_false_r;
            rewrite !rev_of_0 by (clear - HR; lia); split_and; clear; lia.
        * cbn [seq flat_map app] in Heq; destruct (cldp_prod_tile_pre P k 0) as [|a1 r1] eqn:Etp;
            [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [clear - HC EC; lia|];
             cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
             destruct (cldp_prod_chunk_pre P k 0 0) as [|a2 r2] eqn:Ecp;
               [cbn [app] in Heq; discriminate
               |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k 0 0 Hk ltac:(unfold T; lia) ltac:(unfold C; lia)) as Hsc;
                rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha2 in H1; discriminate]
            |cbn [app] in Heq; injection Heq as Ha1 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k 0 Hk ltac:(unfold T; lia)) as Hsc;
             rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate].
      + cbn [app] in Heq; injection Heq as Ha1 _; cbn [ppc_wf forallb] in Hw; apply andb_prop in Hw as [H1 _]; rewrite Ha1 in H1; discriminate.
    - (* PPChunk t ck sub: only possible if at very end of last chunk (PCTma PTmaMc _ None [] or PCPost []) with C = S ck, T = S t, prod_chunk_post = [] *)
      destruct Hw as (Ht & Hck & Hsub).
      destruct sub as [rem | rem | | rem | | ts | rem]; cbn [prod_pc_acts pchunk_acts] in Heq.
      + destruct Hsub as [_ Hsc]; destruct rem as [|a1 r1];
          [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [clear - HC EC; lia|];
           cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
           destruct (cldp_prod_chunk_pre P k t 0) as [|a2 r2] eqn:Ecp;
             [cbn [app] in Heq; discriminate
             |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t 0 Hk Ht ltac:(unfold C; lia)) as Hsc2;
              rewrite Ecp in Hsc2; cbn [forallb] in Hsc2; apply andb_prop in Hsc2 as [H1 _]; rewrite Ha2 in H1; discriminate]
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate].
      + destruct rem as [|a1 r1]; [cbn [app] in Heq; discriminate
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate].
      + discriminate.
      + destruct rem as [|a1 r1]; [cbn [app] in Heq; discriminate
          |cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate].
      + discriminate.
      + destruct ts as [done todo | done [x|] todo]; cbn [ptma_acts app] in Heq;
          [destruct todo; [cbn [map app] in Heq; destruct (cld_mc_slots cp k ((t * cldp_C P + ck) mod cld_R cp)) eqn:Emc;
            [exfalso; eapply cld_Hmc_nonempty; [exact Hwf | exact Hk | apply Nat.mod_upper_bound; clear - HR; lia | exact Emc]
            |cbn [flat_map app] in Heq; discriminate]
           |cbn [map app] in Heq; discriminate]
          |cbn [app] in Heq; discriminate
          |destruct todo; [|cbn [flat_map app] in Heq; discriminate]].
        cbn [flat_map app] in Heq; rewrite app_nil_r in Hsub.
        destruct (cldp_prod_chunk_post P k t ck) as [|a1 r1] eqn:Epst;
          [|cbn [app] in Heq; injection Heq as Ha1 _; pose proof (cldp_Hprod_chunk_post cp P Hpok k t ck Hk Ht Hck) as Hsc;
            rewrite Epst in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate].
        cbn [app] in Heq; unfold pchunk_tail in Heq.
        destruct (cldp_C P - S ck) as [|dck] eqn:Edck;
          [|cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
            destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a2 r2] eqn:Ecp;
              [cbn [app] in Heq; discriminate
              |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t (S ck) Hk Ht ltac:(clear - Edck; lia)) as Hsc;
               rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha2 in H1; discriminate]].
        cbn [seq flat_map app] in Heq.
        destruct (cldp_T P - S t) as [|dt] eqn:Edt;
          [|cbn [seq flat_map app] in Heq; destruct (cldp_prod_tile_pre P k (S t)) as [|a2 r2] eqn:Etp;
            [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [clear - HC EC; lia|];
             cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
             destruct (cldp_prod_chunk_pre P k (S t) 0) as [|a3 r3] eqn:Ecp;
               [cbn [app] in Heq; discriminate
               |cbn [app] in Heq; injection Heq as Ha3 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k (S t) 0 Hk ltac:(clear - Edt; lia) ltac:(unfold C; lia)) as Hsc;
                rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha3 in H1; discriminate]
            |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k (S t) Hk ltac:(clear - Edt; lia)) as Hsc;
             rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha2 in H1; discriminate]].
        cbn [seq flat_map app] in Heq; unfold csync in Heq; injection Heq as <- <- <-.
        assert (Hlast : S (t * C + ck) = T * C) by (clear - Ht Hck Edck Edt; nia).
        split_and; try reflexivity; intros s Hs; unfold p_exp, p_own_legs_total, p_peer_legs_total; cbn [ppc_g ppc_past_exp ppc_own_legs_cur ppc_peer_legs_cur]; rewrite ?andb_false_r, ?andb_true_r; fold T C R; split_and.
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); clear; lia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite Hsub, <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); fold C R; clear; nia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite Hsub, <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); fold C R; clear; nia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
      + destruct rem as [|a1 r1];
          [|cbn [app] in Heq; injection Heq as Ha1 _; cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate].
        cbn [app] in Heq; unfold pchunk_tail in Heq.
        destruct (cldp_C P - S ck) as [|dck] eqn:Edck;
          [|cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
            destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a2 r2] eqn:Ecp;
              [cbn [app] in Heq; discriminate
              |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k t (S ck) Hk Ht ltac:(clear - Edck; lia)) as Hsc;
               rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha2 in H1; discriminate]].
        cbn [seq flat_map app] in Heq.
        destruct (cldp_T P - S t) as [|dt] eqn:Edt;
          [|cbn [seq flat_map app] in Heq; destruct (cldp_prod_tile_pre P k (S t)) as [|a2 r2] eqn:Etp;
            [cbn [app] in Heq; destruct (cldp_C P) as [|C'] eqn:EC; [clear - HC EC; lia|];
             cbn [seq flat_map app] in Heq; unfold cld_prod_chunk_acts in Heq; cbn [app] in Heq;
             destruct (cldp_prod_chunk_pre P k (S t) 0) as [|a3 r3] eqn:Ecp;
               [cbn [app] in Heq; discriminate
               |cbn [app] in Heq; injection Heq as Ha3 _; pose proof (cldp_Hprod_chunk_pre cp P Hpok k (S t) 0 Hk ltac:(clear - Edt; lia) ltac:(unfold C; lia)) as Hsc;
                rewrite Ecp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha3 in H1; discriminate]
            |cbn [app] in Heq; injection Heq as Ha2 _; pose proof (cldp_Hprod_tile_pre cp P Hpok k (S t) Hk ltac:(clear - Edt; lia)) as Hsc;
             rewrite Etp in Hsc; cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha2 in H1; discriminate]].
        cbn [seq flat_map app] in Heq; unfold csync in Heq; injection Heq as <- <- <-.
        assert (Hlast : S (t * C + ck) = T * C) by (clear - Ht Hck Edck Edt; nia).
        split_and; try reflexivity; intros s Hs; unfold p_exp, p_own_legs_total, p_peer_legs_total; cbn [ppc_g ppc_past_exp ppc_own_legs_cur ppc_peer_legs_cur]; rewrite ?andb_false_r, ?andb_true_r; fold T C R; split_and.
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); clear; lia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); clear; nia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
        * destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [<- | Hne];
            [rewrite <- Hlast, rev_of_step_eq by (first [clear - HR; lia | reflexivity]); clear; nia
            |rewrite <- Hlast, rev_of_step_ne by (first [clear - HR; lia | exact Hs | intro Heq; symmetry in Heq; exact (Hne Heq)]); clear; lia].
    - (* PPCSyncEnd *)
      cbn [prod_pc_acts] in Heq; unfold csync in Heq; injection Heq as <- <- <-;
        split_and; try reflexivity; intros s _; unfold p_exp, p_own_legs_total, p_peer_legs_total; cbn [ppc_g ppc_past_exp ppc_own_legs_cur ppc_peer_legs_cur]; rewrite ?andb_false_r; fold T C R; split_and; clear; lia.
  Qed.

  Lemma cons_phase1_csync_end : forall k c pc wm ps n0 rest,
    k < 2 -> c < cld_n_cons cp ->
    cpc_in_init pc = false -> cpc_wf cp P k c pc wm ->
    cons_pc_acts cp P k c pc = ActClusterSync ps n0 :: rest ->
    ps = PtxClusterWf.all_roles L /\ n0 = cl_T L /\ rest = [] /\
    (forall s, c_entered cp P pc s = rev_of R (T * C) s).
  Proof.
    intros k c pc wm ps n0 rest Hk Hc Hni Hw Heq.
    pose proof (norm_cpc_acts cp P Hwf Hpok k c pc wm Hw) as Hna.
    pose proof (norm_cpc_wf cp P Hwf Hpok k c pc wm Hk Hc Hw) as Hnw.
    pose proof (norm_cpc_nonempty_head P k c pc) as Hne.
    assert (Hni0 : cpc_in_init (norm_cpc P k c pc) = false).
    { unfold norm_cpc; destruct pc; try exact Hni; try reflexivity.
      - destruct rem; [|reflexivity]; destruct (0 <? cldp_T P); [|reflexivity];
          destruct (cldp_cons_tile_pre P k c 0); [|reflexivity]; destruct (cldp_cons_chunk_pre P k c 0 0); reflexivity.
      - destruct sub; try reflexivity; destruct rem; try reflexivity.
        + destruct (cldp_cons_chunk_pre P k c t ck); reflexivity.
        + destruct Hw as (Ht & Hck & _); destruct (norm_cchunk_after_mid_counters cp P k c t ck 0 Ht Hck) as (_ & _ & _ & _ & _ & _ & _ & Hni_m & _); exact Hni_m.
      - destruct Hw as [Ht _]; pose proof (norm_epi_items_counters_gen cp P k c t rem_its 0 Ht) as (_ & _ & _ & _ & _ & _ & _ & Hni_e & _).
        destruct sub as [esub|]; [|exact Hni_e]; destruct esub; try reflexivity;
          [destruct rem; [exact Hni_e | reflexivity]
          |destruct stage as [|[|[|[|[|[|[|?]]]]]]]; try reflexivity; destruct post_sc; [exact Hni_e | reflexivity]
          |destruct kind as [|[|?]]; try reflexivity; destruct rem; [exact Hni_e | reflexivity]]. }
    assert (Hent0 : forall s, c_entered cp P (norm_cpc P k c pc) s = c_entered cp P pc s).
    { intros s; unfold norm_cpc; destruct pc; try reflexivity.
      - destruct rem; [|reflexivity]. destruct (Nat.ltb_spec 0 (cldp_T P)) as [Hlt | Hge].
        + destruct (cldp_cons_tile_pre P k c 0); [destruct (cldp_cons_chunk_pre P k c 0 0) |];
            cbn [c_entered]; rewrite rev_of_0 by (pose proof (cld_HR cp Hwf); lia); reflexivity.
        + unfold c_entered; cbn [cpc_g]; unfold T; replace (cldp_T P) with 0 by lia; cbn [Nat.mul]; rewrite rev_of_0 by (pose proof (cld_HR cp Hwf); lia); reflexivity.
      - destruct sub; try reflexivity; destruct rem; try reflexivity;
          [destruct (cldp_cons_chunk_pre P k c t ck); reflexivity |].
        destruct Hw as (Ht & Hck & _); exact (proj1 (norm_cchunk_after_mid_counters cp P k c t ck s Ht Hck)).
      - destruct Hw as [Ht _]; pose proof (norm_epi_items_counters_gen cp P k c t rem_its s Ht) as [He_e _].
        destruct sub as [esub|];
          [destruct esub; try reflexivity;
            [destruct rem; [exact He_e | reflexivity]
            |destruct stage as [|[|[|[|[|[|[|?]]]]]]]; try reflexivity; destruct post_sc; [exact He_e | reflexivity]
            |destruct kind as [|[|?]]; try reflexivity; destruct rem; [exact He_e | reflexivity]]| exact He_e]. }
    rewrite <- Hna in Heq; set (pc0 := norm_cpc P k c pc) in *.
    assert (Hpc0_eq : pc0 = CPCSyncEnd).
    { destruct pc0 as [rem | | | rem | t ck sub | t sub rem_its | |]; try discriminate Hni0;
        try (cbn [cons_pc_acts] in Heq; discriminate); try reflexivity.
      - destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
        cbn [cons_pc_acts app] in Heq; injection Heq as Ha1 _; destruct Hnw as [Hsc _];
          cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate.
      - destruct Hnw as (_ & _ & _ & Hsub); destruct sub as [rem | rem | | | rem | | rem | | | | | |];
          try (cbn [cons_pc_acts cchunk_acts app] in Heq; discriminate).
        + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts cchunk_acts app] in Heq; injection Heq as Ha1 _; destruct Hsub as [_ Hsc];
            cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts cchunk_acts app] in Heq; injection Heq as Ha1 _;
            cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts cchunk_acts app] in Heq; injection Heq as Ha1 _;
            cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts cchunk_acts app] in Heq; injection Heq as Ha1 _;
            cbn [forallb] in Hsub; apply andb_prop in Hsub as [H1 _]; rewrite Ha1 in H1; discriminate.
      - destruct Hnw as [_ Hsub]; destruct sub as [esub|];
          [|cbn [cpc_nonempty_head] in Hne; contradiction].
        destruct esub as [rem | done cur_sc cur_s todo post_sc | ws stg post_sc | cs kind rem mid_sc post_sc |];
          try (cbn [cons_pc_acts epi_sub_acts app] in Heq; discriminate).
        + destruct rem as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts epi_sub_acts app] in Heq; injection Heq as Ha1 _; destruct Hsub as [Hsc _];
            cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct cur_sc as [|a1 r1]; [cbn [cons_pc_acts epi_sub_acts app] in Heq; discriminate|].
          cbn [cons_pc_acts epi_sub_acts app] in Heq; injection Heq as Ha1 _; destruct Hsub as (_ & _ & Hsc & _);
            cbn [forallb] in Hsc; apply andb_prop in Hsc as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct Hsub as (_ & _ & Hstg_le & _ & Hpost_sc & _);
            destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try (clear - Hstg_le; lia);
            try (cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Heq; discriminate).
          destruct post_sc as [|a1 r1]; [cbn [cpc_nonempty_head] in Hne; contradiction|].
          cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app] in Heq; injection Heq as Ha1 _;
            cbn [forallb] in Hpost_sc; apply andb_prop in Hpost_sc as [H1 _]; rewrite Ha1 in H1; discriminate.
        + destruct Hsub as (_ & Hkind_le & Hrem_sc & _); destruct rem as [|a1 r1].
          * destruct kind as [|[|[|[|[|?]]]]]; try (clear - Hkind_le; lia);
              try (cbn [cons_pc_acts epi_sub_acts app] in Heq; discriminate).
            cbn [cpc_nonempty_head] in Hne; contradiction.
          * destruct kind as [|[|[|[|[|?]]]]]; try (clear - Hkind_le; lia);
              cbn [cons_pc_acts epi_sub_acts app] in Heq; injection Heq as Ha1 _;
              cbn [forallb] in Hrem_sc; apply andb_prop in Hrem_sc as [H1 _]; rewrite Ha1 in H1; discriminate. }
    rewrite Hpc0_eq in Heq, Hent0; cbn [cons_pc_acts] in Heq; unfold csync in Heq; injection Heq as <- <- <-.
    split_and; try reflexivity; intros s; rewrite <- Hent0; reflexivity.
  Qed.

  Lemma cld_step_phase1_cluster : forall st p ppc cpc wmap ps n0,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActClusterSync ps n0 :: rest) ->
    epoch_step_outcome st (ActClusterSync ps n0) <> StepErr /\
    (forall st', epoch_step st (ActClusterSync ps n0) = Some st' ->
      cld_inv cp P st' (pass_barrier p ps) /\ tma_quiet st' = true).
  Proof.
    intros st p ppc cpc wmap ps n0 HI Hps_ne Hcs_r.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    destruct (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    destruct ps as [|r0 ps_tl]; [contradiction|].
    destruct (Hcs_r r0 (or_introl eq_refl)) as [rest0 Hr0_eq].
    destruct (Nat.lt_ge_cases r0 (2 * n)) as [Hr0_lt | Hr0_oob];
      [|rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0_oob) in Hr0_eq; discriminate].
    assert (Hps_eq : r0 :: ps_tl = PtxClusterWf.all_roles L /\ n0 = cl_T L).
    { destruct (cld_role_decomp cp P Hwf Hpok r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
      - rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hr0_eq;
          destruct (prod_phase1_csync_end k (ppc k) _ _ _ Hk (proj1 (Hp1 k Hk)) (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) Hr0_eq) as (E1 & E2 & _); auto.
      - rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hr0_eq;
          destruct (cons_phase1_csync_end k c (cpc k c) (wmap k c) _ _ _ Hk Hc (proj1 (Hc1 k c Hk Hc)) (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) Hr0_eq) as (E1 & E2 & _); auto. }
    destruct Hps_eq as [Hps_all ->].
    assert (Hall_in : forall r, r < 2 * n -> In r (PtxClusterWf.all_roles L)) by (intros r Hr; unfold PtxClusterWf.all_roles; apply in_seq; unfold L; cbn [cl_n cld_layout]; fold n; lia).
    assert (Hprod_end : forall k, k < 2 ->
      p (cld_prod cp k) = [csync L] /\
      (forall s, s < R -> p_exp cp P (ppc k) s = rev_of R (T * C) s /\
                 p_own_legs_total cp P k (ppc k) s = rev_of R (T * C) s * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) /\
                 p_peer_legs_total cp P k (ppc k) s = rev_of R (T * C) s * length (cld_mc_slots cp k s))).
    { intros k Hk; destruct (Hcs_r (cld_prod cp k) ltac:(rewrite Hps_all; apply Hall_in, cld_prod_lt; exact Hk)) as [rk Hrk].
      rewrite Hps_all in Hrk; pose proof Hrk as Hrk2; rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hrk2.
      destruct (prod_phase1_csync_end k (ppc k) _ _ _ Hk (proj1 (Hp1 k Hk)) (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) Hrk2) as (_ & _ & -> & Hcnt);
        split; [exact Hrk | exact Hcnt]. }
    assert (Hcons_end : forall k c, k < 2 -> c < cld_n_cons cp ->
      p (cld_role cp k c) = [csync L] /\
      (forall s, c_entered cp P (cpc k c) s = rev_of R (T * C) s)).
    { intros k c Hk Hc; destruct (Hcs_r (cld_role cp k c) ltac:(rewrite Hps_all; apply Hall_in, cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc; lia])) as [rk Hrk].
      rewrite Hps_all in Hrk; pose proof Hrk as Hrk2; rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hrk2.
      destruct (cons_phase1_csync_end k c (cpc k c) (wmap k c) _ _ _ Hk Hc (proj1 (Hc1 k c Hk Hc)) (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) Hrk2) as (_ & _ & -> & Hcnt);
        split; [exact Hrk | exact Hcnt]. }
    (* Prove [tma_quiet st = true]! *)
    assert (Htq : tma_quiet st = true).
    { unfold tma_quiet; rewrite forallb_forall; intros m _.
      destruct (Nat.lt_ge_cases m (2 * M_)) as [Hltm | Hgem].
      - set (km := m / M_); set (lm := m mod M_).
        assert (Hkm : km < 2) by (unfold km; apply Nat.Div0.div_lt_upper_bound; clear - HM Hltm; lia).
        assert (Hlm : lm < M_) by (unfold lm; apply Nat.mod_upper_bound; clear - HM; lia).
        assert (Heqm : m = km * M_ + lm) by (unfold km, lm; pose proof (Nat.div_mod m M_ ltac:(clear - HM; lia)); lia).
        destruct (Nat.lt_ge_cases lm R) as [Hlr | Hgr].
        + destruct (Hfull km lm Hkm Hlr) as (mb & Hmb & _ & _ & _ & Fpe & _ & _ & _ & _ & _ & Hiss & _ & Hcle & _ & _ & Hce & _).
          replace (cld_mfull cp km lm) with m in Hmb by (unfold cld_mfull; fold M_; clear - Heqm; lia).
          rewrite Hmb.
          destruct (Hprod_end km Hkm) as [_ Hpkm]; destruct (Hprod_end (1 - km) ltac:(clear - Hkm; lia)) as [_ Hpo].
          destruct (Hcons_end km 0 Hkm ltac:(clear - Hclo; lia)) as [_ Hc0].
          destruct (Hpkm lm Hlr) as (Hexp & Hown & _); destruct (Hpo lm Hlr) as (_ & _ & Hpeer).
          specialize (Hc0 lm); specialize (Hce 0 ltac:(clear - Hclo; lia)).
          assert (Hpf_eq : mb_phase mb = rev_of R (T * C) lm) by (clear - Fpe Hce Hexp Hc0; lia).
          rewrite Hpf_eq, Hown, Hpeer in Hiss; replace (1 - km) with (1 - km) in Hiss by reflexivity.
          assert (Hiss0 : mb_issued_tmas mb = 0) by (clear - Hiss; lia).
          apply Nat.eqb_eq; clear - Hcle Hiss0; lia.
        + destruct (Hempt km (lm - R) Hkm ltac:(unfold M_, R, cld_n_mbars_cta in *; clear - Hlm Hgr; lia)) as (mb & Hmb & _ & _ & _ & Hiss & Hcmp & _).
          replace (cld_mempty cp km (lm - R)) with m in Hmb by (unfold cld_mempty; fold M_ R; clear - Heqm Hgr; lia).
          rewrite Hmb, Hiss, Hcmp; reflexivity.
      - rewrite Hmb_oth; [reflexivity|].
        intros k0 s0 Hk0 Hs0; destruct k0 as [|[|?]]; try (clear - Hk0; lia);
          split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; clear - Hgem Hs0; lia. }
    assert (Hwf_cs : act_wf st (ActClusterSync (r0 :: ps_tl) (cl_T L)) = true).
    { rewrite Hps_all.
      apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      split_and.
      - apply Forall_forall; intros r Hr; unfold PtxClusterWf.all_roles in Hr; apply in_seq in Hr; unfold L in Hr; cbn [cl_n cld_layout] in Hr; lia.
      - unfold PtxClusterWf.all_roles; apply seq_NoDup.
      - unfold PtxClusterWf.all_roles; rewrite length_seq; unfold L; cbn [cl_n cld_layout]; lia.
      - unfold PtxClusterWf.all_roles; rewrite length_seq; unfold L; cbn [cl_n cl_T cld_layout]; unfold cld_cta_threads; lia. }
    set (st' := bar_sync_apply st (PtxClusterWf.all_roles L)).
    assert (Hstep : epoch_step st (ActClusterSync (r0 :: ps_tl) (cl_T L)) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf_cs; cbn [epoch_step_core]; rewrite Htq, Hps_all; reflexivity. }
    split; [rewrite epoch_step_outcome_some with (st' := st') by exact Hstep; discriminate|].
    intros st'' Hs''; rewrite Hstep in Hs''; injection Hs'' as <-.
    assert (Hbm0 : es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
                   es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
                   es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st).
    { destruct (bar_sync_keeps_meta st (PtxClusterWf.all_roles L) 0) as (M1 & M2 & M3 & M4 & M5 & M6 & _);
        destruct (bar_sync_keeps_bulk_syncs st (PtxClusterWf.all_roles L) 0) as (_ & _ & Mmb);
        unfold st'; auto 6. }
    destruct Hbm0 as (A1 & A2 & A3 & A4 & A5 & A6).
    split.
    - exists (fun _ => PPDone), (fun _ _ => CPDone), wmap, 2; constructor;
        try (rewrite ?A1, ?A2, ?A3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try (intros; cbn; exact I); try (clear; lia); try (intro H0; discriminate H0).
      + intros k Hk; unfold pass_barrier; rewrite Hps_all, (proj2 (nat_in_list_true_iff _ _) (Hall_in _ (cld_prod_lt k Hk)));
          rewrite (proj1 (Hprod_end k Hk)); reflexivity.
      + intros k c Hk Hc; unfold pass_barrier; rewrite Hps_all, (proj2 (nat_in_list_true_iff _ _) (Hall_in _ (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; clear - Hc; lia))));
          rewrite (proj1 (Hcons_end k c Hk Hc)); reflexivity.
      + intros r Hr; unfold pass_barrier; rewrite Hps_all, (proj2 (nat_in_list_false_iff r (PtxClusterWf.all_roles L)) ltac:(unfold PtxClusterWf.all_roles; intro Hin; apply in_seq in Hin; unfold L in Hin; cbn [cl_n cld_layout] in Hin; clear - Hr Hin; lia));
          apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r Hr).
      + intros s0 e Hw; rewrite A4 in Hw; pose proof (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw) as Hle;
          pose proof (proj1 (bar_sync_vc_ge cp P st (PtxClusterWf.all_roles L) env_r env_r ltac:(unfold PtxClusterWf.all_roles; apply seq_NoDup))) as Hge;
          fold st' in Hge; unfold env_r, n in Hge; clear - Hle Hge; lia.
      + intros _; split; [intros; reflexivity | intros; reflexivity].
    - unfold tma_quiet; rewrite A5, A6; exact Htq.
  Qed.

  (** ** 6. Combined Single-Step Preservation & Top-Level [cld_program_safe] *)

  Lemma cld_step_preserves : forall st p a p',
    cld_inv cp P st p ->
    cluster_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' p').
  Proof.
    intros st p a p' (ppc & cpc & wmap & gphase & HI) Hready.
    pose proof (ci_gphase_bound _ _ _ _ _ _ _ _ HI) as Hgp.
    destruct gphase as [|[|[|?]]]; [| | | clear - Hgp; lia].
    - (* Phase 0 *)
      exact (cld_step_phase0 cp P Hwf Hpok st p ppc cpc wmap a p' HI Hready).
    - (* Phase 1 *)
      destruct Hready as [r a rest Hpr Hact | b ps n0 Hps Hbr | ps n0 Hps Hcs | m mb Hm Hlt Htx].
      + destruct (Nat.lt_ge_cases r (2 * n)) as [Hr_lt | Hr_oob];
          [|rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r Hr_oob) in Hpr; discriminate].
        destruct (cld_role_decomp cp P Hwf Hpok r Hr_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
        * exact (cld_step_phase1_prod cp P Hwf Hpok st p ppc cpc wmap k a rest Hk HI Hpr Hact).
        * exact (cld_step_phase1_cons st p ppc cpc wmap k c a rest HI Hk Hc Hpr Hact).
      + exact (cld_step_phase1_bar st p ppc cpc wmap b ps n0 HI Hps Hbr).
      + destruct (cld_step_phase1_cluster st p ppc cpc wmap ps n0 HI Hps Hcs) as [Hne Hnext];
          split; [exact Hne | intros st' Hs'; exact (proj1 (Hnext st' Hs'))].
      + exact (cld_step_phase1_tma_complete cp P Hwf Hpok st p ppc cpc wmap m mb HI Hm Hlt Htx).
    - (* Phase 2: all programs are [], no Tma ready either! *)
      destruct (ci_phase2 _ _ _ _ _ _ _ _ HI eq_refl) as [Hp2 Hc2].
      assert (Hall_nil : forall r, p r = []).
      { intros r; destruct (Nat.lt_ge_cases r (2 * n)) as [Hr_lt | Hr_oob];
          [|exact (ci_progs_oob _ _ _ _ _ _ _ _ HI r Hr_oob)].
        destruct (cld_role_decomp cp P Hwf Hpok r Hr_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)];
          [rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk), (Hp2 k Hk); reflexivity
          |rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), (Hc2 k c Hk Hc); reflexivity]. }
      destruct Hready as [r a rest Hpr _ | b ps n0 Hps Hbr | ps n0 Hps Hcs | m mb Hm Hlt Htx];
        try (rewrite Hall_nil in Hpr; discriminate);
        try (destruct ps as [|r0 ?]; [contradiction | destruct (Hbr r0 (or_introl eq_refl)) as [? Heq]; rewrite Hall_nil in Heq; discriminate]);
        try (destruct ps as [|r0 ?]; [contradiction | destruct (Hcs r0 (or_introl eq_refl)) as [? Heq]; rewrite Hall_nil in Heq; discriminate]).
      (* Wait: what if CReadyTma is called in phase 2? Wait - does cld_inv record tma_quiet in phase 2?
         Wait: in phase 2, ActMbarTmaComplete is NEVER ready because tma_quiet st = true was established on gphase 1 -> 2,
         OR even simpler: for ActMbarTmaComplete m, when [es_mbars st m = Some mb], [mb_completed_tmas < mb_issued_tmas], [0 < mb_pending_tx],
         epoch_step_outcome st (ActMbarTmaComplete m) is NEVER StepErr AND preserves Phase 2! *)
      assert (Hwf_tma : act_wf st (ActMbarTmaComplete m) = true).
      { unfold act_wf; cbn [act_shape_ok]; rewrite andb_true_r;
          exact (cld_layout_okb cp st (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)). }
      assert (Hstep_tma : exists st', epoch_step st (ActMbarTmaComplete m) = Some st' /\
        es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
        (forall s0 e, sl_writer (es_slots st' s0) = Some (env_r, e) -> e <= rs_vc (es_roles st' env_r) env_r)).
      { destruct (mb_pending_tx mb) as [|tx'] eqn:Etx; [clear - Htx Etx; lia|].
        rewrite epoch_step_unfold_wf by exact Hwf_tma; cbn [epoch_step_core]; rewrite Hm, Etx, (proj2 (Nat.ltb_lt _ _) Hlt).
        set (mb1 := mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (mb_init_vc mb) (mb_fenced_init mb)
          (mb_phase mb) (mb_arrived mb) tx' (mb_issued_tmas mb) (S (mb_completed_tmas mb))
          (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb)).
        exists (mbar_maybe_complete st m mb1); split; [reflexivity|].
        unfold mbar_maybe_complete; cbv zeta; destruct (_ && _ && _).
        - unfold role_env; rewrite (ci_n_roles _ _ _ _ _ _ _ _ HI); fold env_r.
          match goal with |- context [fold_left _ _ ?e] => set (st1 := e) end.
          pose proof (fold_tma_complete_slots cp (mb_phase_slots mb1) st1 m (mb_phase mb1) (S (rs_vc (es_roles st env_r) env_r))) as Hfl.
          split_and.
          + destruct (Hfl 0) as (X1 & _); etransitivity; [exact X1 | exact (ci_n_roles _ _ _ _ _ _ _ _ HI)].
          + destruct (Hfl 0) as (_ & X2 & _); etransitivity; [exact X2 | reflexivity].
          + destruct (Hfl 0) as (_ & _ & X3 & _); etransitivity; [exact X3 | reflexivity].
          + intros s0 e Hw; destruct (Hfl s0) as (_ & _ & _ & X4 & _ & _ & _ & Xsl).
            match goal with |- context [es_roles ?f] => assert (HX4 : es_roles f = es_roles st1) by exact X4; rewrite HX4 end.
            match type of Hw with context [es_slots ?f s0] => assert (HXsl : es_slots f s0 = _) by exact Xsl; rewrite HXsl in Hw end.
            unfold st1; cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl.
            unfold st1 in Hw; cbn [es_slots upd_mbar upd_role] in Hw.
            destruct (_ && _) in Hw; [cbn [sl_writer] in Hw; injection Hw as <-; unfold env_r, n; clear; lia
              |pose proof (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw) as Hle; unfold env_r, n in *; clear - Hle; lia].
        - split_and; try reflexivity; intros s0 e Hw; exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw). }
      destruct Hstep_tma as (st1 & Hs1 & E1 & E2 & E3 & Ewr).
      split; [rewrite epoch_step_outcome_some with (st' := st1) by exact Hs1; discriminate|].
      intros st' Hs'; rewrite Hs1 in Hs'; injection Hs' as <-.
      exists ppc, cpc, wmap, 2; constructor;
        try (rewrite ?E1, ?E2, ?E3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try apply (ci_progs_prod _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_cons _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_oob _ _ _ _ _ _ _ _ HI);
        try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI);
        try apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI);
        try exact Ewr; try (clear; lia); try (intro H0; discriminate H0); exact (ci_phase2 _ _ _ _ _ _ _ _ HI).
  Qed.

  Lemma cld_sched_inv : forall acts st p,
    cluster_sched (cld_st0 cp) (cld_progs cp P) acts st p ->
    cld_inv cp P st p.
  Proof.
    intros acts st p Hsched.
    assert (Hgen : forall st0 p0 acts st1 p1,
      cluster_sched st0 p0 acts st1 p1 -> cld_inv cp P st0 p0 -> cld_inv cp P st1 p1).
    { induction 1 as [st0 p0 | st0 p0 a st1 p1 acts0 st2 p2 Hrd Hstep Hrest IH]; intro HI; [exact HI|].
      apply IH; exact (proj2 (cld_step_preserves st0 p0 a p1 HI Hrd) st1 Hstep). }
    eapply Hgen; [exact Hsched | exact (cld_inv_init cp P Hwf Hpok)].
  Qed.

  Theorem cld_program_safe : cluster_safe (cld_st0 cp) (cld_progs cp P).
  Proof.
    intros acts st p a p' Hsched Hready.
    exact (proj1 (cld_step_preserves st p a p' (cld_sched_inv acts st p Hsched) Hready)).
  Qed.

End CldSafeEnd.

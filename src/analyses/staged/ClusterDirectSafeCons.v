(** * ClusterDirectSafeCons: Consumer Ring Safety Preservation (Phase 1)

    Proves:
    1. Exact [OwnerWgmma] multiset algebra ([add_wgmma_owner] / [release_wgmma_owner]).
    2. Consumer PC normalization ([norm_cpc]) and invariant invariance ([cld_inv_norm_cpc]).
    3. Consumer scalar/local step ([cld_step_phase1_cons_sc]).
    4. Consumer WGMMA ring steps:
       - [CCWait] ([ActMbarTryWait] on [full[k, s]], success & blocked)
       - [CCFence] ([ActWgmmaFence])
       - [CCIss] ([ActWgmmaIssue] on stage [s] slots + [cld_AR])
       - [CCComm] ([ActWgmmaCommit])
       - [CCPipeWait] / [CCDrainWait] ([ActWgmmaWait] keep=1 / keep=0)
       - [CCPipeArrL] / [CCPipeArrR] / [CCDrainArrL] / [CCDrainArrR]
         ([ActMbarArrive] local / [ActMbarArriveWarps] remote on [empty],
          both partial and phase-completing). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxBarSync PtxClusterWf PtxClusterSched.
From Kcert.Analyses.staged Require Import PhasedRingDef ClusterLower ClusterDirectDef ClusterDirectSafe ClusterDirectSafeInit ClusterDirectSafeProd.
Import ListNotations.

Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Section CldSafeCons.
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

  Local Lemma cld_pos_c :
    0 < n /\ 0 < S_ /\ 0 < M_ /\ 0 < B_ /\ 2 <= R /\ 1 <= C /\
    1 <= cld_n_cons cp /\ cld_n_cons cp <= 2.
  Proof. exact (cld_pos cp P Hwf Hpok). Qed.

  Local Lemma cld_role_lt : forall k lr, k < 2 -> lr < n -> cld_role cp k lr < 2 * n.
  Proof. intros [|[|?]] lr Hk Hlr; unfold cld_role, n in *; lia. Qed.
  Local Lemma cld_prod_lt : forall k, k < 2 -> cld_prod cp k < 2 * n.
  Proof. intros [|[|?]] Hk; unfold cld_prod, cld_role, n, cld_n_roles_cta; lia. Qed.
  Local Lemma cld_slot_lt : forall k x, k < 2 -> x < S_ -> cld_slot cp k x < 2 * S_.
  Proof. intros [|[|?]] x Hk Hx; unfold cld_slot, S_ in *; lia. Qed.
  Local Lemma mbar_visible_to_mono : forall vc1 vc2 r mb,
    (forall q, vc1 q <= vc2 q) ->
    mbar_visible_to vc1 r mb = true ->
    mbar_visible_to vc2 r mb = true.
  Proof.
    intros vc1 vc2 r mb Hle Hv. unfold mbar_visible_to in *.
    destruct (r =? mb_init_role mb); [reflexivity|].
    apply andb_prop in Hv as [Hf Hha]. rewrite Hf; cbn [andb].
    apply vc_happens_after_iff in Hha. apply vc_happens_after_iff.
    eapply Nat.le_trans; [exact Hha | apply Hle].
  Qed.
  Local Definition cld_role_inj := ClusterDirectSafeInit.cld_role_inj cp P Hwf Hpok.
  Local Definition cld_slot_inj := ClusterDirectSafeInit.cld_slot_inj cp P Hwf Hpok.
  Local Definition cld_mfull_inj := ClusterDirectSafeInit.cld_mfull_inj cp P Hwf Hpok.
  Local Definition cld_mempty_inj := ClusterDirectSafeInit.cld_mempty_inj cp P Hwf Hpok.
  Local Definition cld_mfull_ne_mempty := ClusterDirectSafeInit.cld_mfull_ne_mempty cp P Hwf Hpok.

  Lemma cld_stage_slot_lt_c : forall k s x,
    k < 2 -> s < R -> In x (cld_stage_slots cp k s) -> x < S_.
  Proof. exact (cld_stage_slot_lt cp Hwf). Qed.

  Local Lemma rev_of_S_same : forall g s, 0 < R -> g mod R = s -> rev_of R (S g) s = S (rev_of R g s).
  Proof. exact (ClusterDirectSafeProd.rev_of_S_same cp P). Qed.
  Local Lemma rev_of_S_other : forall g s, 0 < R -> s < R -> g mod R <> s -> rev_of R (S g) s = rev_of R g s.
  Proof. exact (ClusterDirectSafeProd.rev_of_S_other cp P). Qed.
  Local Lemma rev_of_mod_eq : forall g s, 0 < R -> g mod R = s -> rev_of R g s = g / R.
  Proof. exact (ClusterDirectSafeProd.rev_of_mod_eq cp P). Qed.
  Local Lemma rev_of_mono : forall g1 g2 s, 0 < R -> g1 <= g2 -> rev_of R g1 s <= rev_of R g2 s.
  Proof. exact (ClusterDirectSafeProd.rev_of_mono cp P). Qed.
  Local Lemma S_mod_ne : forall m, 2 <= R -> S m mod R <> m mod R.
  Proof.
    intros m HR Heq. pose proof (Nat.div_mod m R ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound m R ltac:(lia)) as Hmu.
    destruct (Nat.eqb_spec (m mod R) (R - 1)) as [Hrm | Hrn].
    - replace (S m) with (S (m / R) * R) in Heq by lia. rewrite Nat.Div0.mod_mul in Heq. lia.
    - replace (S m) with (m / R * R + S (m mod R)) in Heq by lia.
      rewrite <- Nat.Div0.add_mod_idemp_l, Nat.Div0.mod_mul, Nat.add_0_l, Nat.mod_small in Heq by lia. lia.
  Qed.
  Local Lemma p_exp_le_started : forall pc s, p_exp cp P pc s <= p_started cp P pc s.
  Proof.
    intros pc s; unfold p_exp, p_started; destruct pc as [| | | | | |t0 ck0 [| | | | | |]| |];
      cbn [ppc_g ppc_past_exp ppc_past_wait andb];
      try destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb]; lia.
  Qed.
  Local Lemma p_leg_own_le_started : forall k pc s y, p_leg_own cp P k pc s y <= p_started cp P pc s.
  Proof.
    intros k pc s y; unfold p_leg_own, p_started;
      destruct pc as [| | | | | |t0 ck0 [| | | | |[? ?|? [?|] ?]|]| |];
      cbn [ppc_g ppc_own_issued ppc_past_wait andb]; try lia;
      destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb];
      try destruct (_ || _); try destruct (nat_in_list _ _); lia.
  Qed.
  Local Lemma p_leg_peer_le_started : forall k pc s y, p_leg_peer cp P k pc s y <= p_started cp P pc s.
  Proof.
    intros k pc s y; unfold p_leg_peer, p_started;
      destruct pc as [| | | | | |t0 ck0 [| | | | |[? ?|? [?|] ?]|]| |];
      cbn [ppc_g ppc_peer_issued ppc_past_wait andb]; try lia;
      destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb];
      try destruct (nat_in_list _ _); lia.
  Qed.

  Lemma sum_cons_ext : forall f g,
    (forall c, c < cld_n_cons cp -> f c = g c) ->
    sum_cons cp f = sum_cons cp g.
  Proof.
    intros f g H. destruct cld_pos_c as (_ & _ & _ & _ & _ & _ & Hlo & Hhi).
    unfold sum_cons.
    destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq fold_right];
      [rewrite (H 0 ltac:(lia)) | rewrite (H 0 ltac:(lia)), (H 1 ltac:(lia))]; reflexivity.
  Qed.

  Lemma sum_cons_point_add : forall f g c0 d,
    c0 < cld_n_cons cp ->
    g c0 = f c0 + d ->
    (forall c, c < cld_n_cons cp -> c <> c0 -> g c = f c) ->
    sum_cons cp g = sum_cons cp f + d.
  Proof.
    intros f g c0 d Hc0 H0 Hoth. destruct cld_pos_c as (_ & _ & _ & _ & _ & _ & Hlo & Hhi).
    unfold sum_cons.
    destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq fold_right].
    - assert (c0 = 0) by lia; subst; rewrite H0; lia.
    - destruct c0 as [|[|?]]; try lia;
        [rewrite H0, (Hoth 1 ltac:(lia) ltac:(lia)) | rewrite H0, (Hoth 0 ltac:(lia) ltac:(lia))]; lia.
  Qed.

  Lemma sum_cons_shift_all : forall (f1 f2 : nat -> nat) (a b : nat),
    (forall c, c < cld_n_cons cp -> f1 c = a /\ f2 c = b) ->
    sum_cons cp (fun c => 128 * f1 c + 4 * f2 c) = cld_n_cons cp * (128 * a + 4 * b).
  Proof.
    intros f1 f2 a b H. destruct cld_pos_c as (_ & _ & _ & _ & _ & _ & Hlo & Hhi).
    unfold sum_cons.
    destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq fold_right];
      [destruct (H 0 ltac:(lia)) as [-> ->] | destruct (H 0 ltac:(lia)) as [-> ->]; destruct (H 1 ltac:(lia)) as [-> ->]]; lia.
  Qed.

  Lemma cld_cons_threads : forall k c,
    k < 2 -> c < cld_n_cons cp -> cld_threads (cld_role cp k c) = 128.
  Proof. intros; reflexivity. Qed.

  Lemma slot_vc_dominated_mono : forall vc1 vc2 sl r env0,
    (forall q, vc1 q <= vc2 q) ->
    slot_vc_dominated vc1 sl r env0 ->
    slot_vc_dominated vc2 sl r env0.
  Proof.
    intros vc1 vc2 sl r env0 Hle [Hw Hr]. split.
    - intros e He; pose proof (Hw e He); pose proof (Hle env0); lia.
    - intros e He; pose proof (Hr e He); pose proof (Hle r); lia.
  Qed.

  Lemma count_occ_app : forall (l1 l2 : list nat) x,
    count_occ Nat.eq_dec (l1 ++ l2) x = count_occ Nat.eq_dec l1 x + count_occ Nat.eq_dec l2 x.
  Proof.
    induction l1 as [|a r IH]; intros l2 x; [reflexivity|].
    cbn [app count_occ]; destruct (Nat.eq_dec a x); rewrite IH; lia.
  Qed.

  Lemma count_occ_concat_app : forall (l1 l2 : list (list nat)) x,
    count_occ Nat.eq_dec (concat (l1 ++ l2)) x =
    count_occ Nat.eq_dec (concat l1) x + count_occ Nat.eq_dec (concat l2) x.
  Proof.
    intros l1 l2 x; rewrite concat_app, count_occ_app; reflexivity.
  Qed.

  (** ** 1. Exact [OwnerWgmma] Multiset Algebra *)

  Definition wgmma_owner_wf (ow : async_owner) : Prop :=
    match ow with
    | OwnerNone => True
    | OwnerWgmma rds =>
        rds <> [] /\ NoDup (map fst rds) /\ Forall (fun '(_, cnt) => 0 < cnt) rds
    | _ => False
    end.

  Lemma find_inc_same : forall r rds,
    NoDup (map fst rds) ->
    match find (fun p => fst p =? r) (inc_wgmma_reader r rds) with
    | Some (_, cnt) => cnt
    | None => 0
    end =
    S (match find (fun p => fst p =? r) rds with
       | Some (_, cnt) => cnt
       | None => 0
       end).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hnd; cbn [inc_wgmma_reader find fst].
    - rewrite Nat.eqb_refl; reflexivity.
    - inversion Hnd as [|? ? Hnin Hnd']; subst.
      destruct (Nat.eqb_spec r' r) as [-> | Hne]; cbn [find fst].
      + rewrite Nat.eqb_refl; reflexivity.
      + rewrite (proj2 (Nat.eqb_neq r' r) Hne). exact (IH Hnd').
  Qed.

  Lemma find_inc_other : forall r r0 rds,
    r0 <> r ->
    find (fun p => fst p =? r0) (inc_wgmma_reader r rds) =
    find (fun p => fst p =? r0) rds.
  Proof.
    intros r r0; induction rds as [|[r' c'] rest IH]; intros Hne; cbn [inc_wgmma_reader find fst].
    - rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); reflexivity.
    - destruct (Nat.eqb_spec r' r) as [-> | Hner]; cbn [find fst].
      + rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); reflexivity.
      + destruct (r' =? r0); [reflexivity | exact (IH Hne)].
  Qed.

  Lemma map_fst_inc_in : forall r rds x,
    In x (map fst (inc_wgmma_reader r rds)) <-> x = r \/ In x (map fst rds).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros x; cbn [inc_wgmma_reader map fst In].
    - intuition lia.
    - destruct (Nat.eqb_spec r' r) as [-> | Hne]; cbn [map fst In].
      + intuition lia.
      + rewrite IH; intuition lia.
  Qed.

  Lemma NoDup_inc : forall r rds,
    NoDup (map fst rds) -> NoDup (map fst (inc_wgmma_reader r rds)).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hnd; cbn [inc_wgmma_reader map fst].
    - constructor; [intros [] | constructor].
    - inversion Hnd as [|? ? Hnin Hnd']; subst.
      destruct (Nat.eqb_spec r' r) as [-> | Hne]; cbn [map fst].
      + constructor; assumption.
      + constructor; [intro Hin; apply map_fst_inc_in in Hin as [-> | Hin]; contradiction | exact (IH Hnd')].
  Qed.

  Lemma Forall_pos_inc : forall r rds,
    Forall (fun '(_, cnt) => 0 < cnt) rds ->
    Forall (fun '(_, cnt) => 0 < cnt) (inc_wgmma_reader r rds).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hfa; cbn [inc_wgmma_reader].
    - constructor; [lia | constructor].
    - inversion Hfa as [|? ? Hh Ht]; subst.
      destruct (r' =? r); constructor; try lia; auto.
  Qed.

  Lemma inc_nonempty : forall r rds, inc_wgmma_reader r rds <> [].
  Proof.
    intros r [|[r' c'] rest]; cbn [inc_wgmma_reader]; [discriminate|].
    destruct (r' =? r); discriminate.
  Qed.

  Lemma Forall_inc_pred : forall (Q : role_id -> Prop) r rds,
    Q r -> Forall (fun '(r0, _) => Q r0) rds ->
    Forall (fun '(r0, _) => Q r0) (inc_wgmma_reader r rds).
  Proof.
    intros Q r; induction rds as [|[r' c'] rest IH]; intros Hr Hfa; cbn [inc_wgmma_reader].
    - constructor; [exact Hr | constructor].
    - inversion Hfa as [|? ? Hh Ht]; subst.
      destruct (r' =? r); constructor; auto.
  Qed.

  Lemma find_None_notin_map_fst : forall r (rds : list (role_id * nat)),
    find (fun p => fst p =? r) rds = None <-> ~ In r (map fst rds).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; cbn [find map fst In].
    - split; [intros _ [] | reflexivity].
    - destruct (Nat.eqb_spec r' r) as [-> | Hne].
      + split; [discriminate | intro H; exfalso; apply H; left; reflexivity].
      + rewrite IH; split; [intros H [<- | H1]; [apply Hne; reflexivity | exact (H H1)]
                           |intros H Hin; apply H; right; exact Hin].
  Qed.

  Lemma find_dec_same : forall r rds,
    NoDup (map fst rds) ->
    Forall (fun '(_, cnt) => 0 < cnt) rds ->
    match find (fun p => fst p =? r) (dec_wgmma_reader r rds) with
    | Some (_, cnt) => cnt
    | None => 0
    end =
    (match find (fun p => fst p =? r) rds with
     | Some (_, cnt) => cnt
     | None => 0
     end) - 1.
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hnd Hpos; cbn [dec_wgmma_reader find fst]; [reflexivity|].
    inversion Hnd as [|? ? Hnin Hnd']; subst.
    inversion Hpos as [|? ? Hc' Hpos']; subst.
    destruct (Nat.eqb_spec r' r) as [-> | Hne].
    - destruct c' as [|[|k']]; [lia| |].
      + rewrite (proj2 (find_None_notin_map_fst r rest) Hnin); reflexivity.
      + cbn [find fst]; rewrite Nat.eqb_refl; lia.
    - cbn [find fst]; rewrite (proj2 (Nat.eqb_neq r' r) Hne). exact (IH Hnd' Hpos').
  Qed.

  Lemma find_dec_other : forall r r0 rds,
    r0 <> r ->
    find (fun p => fst p =? r0) (dec_wgmma_reader r rds) =
    find (fun p => fst p =? r0) rds.
  Proof.
    intros r r0; induction rds as [|[r' c'] rest IH]; intros Hne; cbn [dec_wgmma_reader find fst]; [reflexivity|].
    destruct (Nat.eqb_spec r' r) as [-> | Hner].
    - rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)).
      destruct c' as [|[|k']]; try reflexivity; cbn [find fst]; rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); reflexivity.
    - cbn [find fst]; destruct (r' =? r0); [reflexivity | exact (IH Hne)].
  Qed.

  Lemma map_fst_dec_incl : forall r rds x,
    In x (map fst (dec_wgmma_reader r rds)) -> In x (map fst rds).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros x Hin; [exact Hin|].
    cbn [dec_wgmma_reader] in Hin; destruct (Nat.eqb_spec r' r) as [-> | Hne].
    - destruct c' as [|[|k']]; cbn [map fst In] in *; [right; exact Hin | right; exact Hin | exact Hin].
    - cbn [map fst In] in *; destruct Hin as [-> | Hin]; [left; reflexivity | right; exact (IH _ Hin)].
  Qed.

  Lemma NoDup_dec : forall r rds,
    NoDup (map fst rds) -> NoDup (map fst (dec_wgmma_reader r rds)).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hnd; cbn [dec_wgmma_reader map fst]; [constructor|].
    inversion Hnd as [|? ? Hnin Hnd']; subst.
    destruct (Nat.eqb_spec r' r) as [-> | Hne].
    - destruct c' as [|[|k']]; try exact Hnd'; cbn [map fst]; constructor; assumption.
    - cbn [map fst]; constructor; [intro Hin; apply Hnin; exact (map_fst_dec_incl r rest r' Hin) | exact (IH Hnd')].
  Qed.

  Lemma Forall_pos_dec : forall r rds,
    Forall (fun '(_, cnt) => 0 < cnt) rds ->
    Forall (fun '(_, cnt) => 0 < cnt) (dec_wgmma_reader r rds).
  Proof.
    intros r; induction rds as [|[r' c'] rest IH]; intros Hfa; cbn [dec_wgmma_reader]; [constructor|].
    inversion Hfa as [|? ? Hh Ht]; subst.
    destruct (r' =? r).
    - destruct c' as [|[|k']]; try exact Ht; constructor; [lia | exact Ht].
    - constructor; [exact Hh | exact (IH Ht)].
  Qed.

  Lemma Forall_dec_pred : forall (Q : role_id -> Prop) r rds,
    Forall (fun '(r0, _) => Q r0) rds ->
    Forall (fun '(r0, _) => Q r0) (dec_wgmma_reader r rds).
  Proof.
    intros Q r; induction rds as [|[r' c'] rest IH]; intros Hfa; cbn [dec_wgmma_reader]; [constructor|].
    inversion Hfa as [|? ? Hh Ht]; subst.
    destruct (r' =? r) eqn:E.
    - apply Nat.eqb_eq in E; subst; destruct c' as [|[|k']]; try exact Ht; constructor; auto.
    - constructor; [exact Hh | exact (IH Ht)].
  Qed.

  Lemma wgmma_owner_count_zero_notin : forall r rds,
    NoDup (map fst rds) ->
    Forall (fun '(_, cnt) => 0 < cnt) rds ->
    wgmma_owner_count r (OwnerWgmma rds) = 0 ->
    ~ In r (map fst rds).
  Proof.
    intros r rds Hnd Hpos Hz Hin. cbn [wgmma_owner_count] in Hz.
    destruct (find (fun p => fst p =? r) rds) as [[r' cnt]|] eqn:Ef.
    - apply find_some in Ef as [Hmem _].
      rewrite Forall_forall in Hpos; specialize (Hpos _ Hmem); cbn in Hpos; lia.
    - apply find_None_notin_map_fst in Ef; exact (Ef Hin).
  Qed.

  Lemma fold_add_wgmma_owner : forall sls st r s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         upd_slot acc s
           (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl)
              (add_wgmma_owner r (sl_owner sl)))) sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
    sl_readers (es_slots st' s0) = sl_readers (es_slots st s0) /\
    sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0) /\
    (wgmma_owner_wf (sl_owner (es_slots st s0)) ->
      wgmma_owner_wf (sl_owner (es_slots st' s0)) /\
      wgmma_owner_count r (sl_owner (es_slots st' s0)) =
        wgmma_owner_count r (sl_owner (es_slots st s0)) + count_occ Nat.eq_dec sls s0 /\
      (forall r0, r0 <> r ->
        wgmma_owner_count r0 (sl_owner (es_slots st' s0)) =
        wgmma_owner_count r0 (sl_owner (es_slots st s0))) /\
      (forall (Q : role_id -> Prop), Q r ->
        (match sl_owner (es_slots st s0) with
         | OwnerWgmma rds => Forall (fun '(r1, _) => Q r1) rds
         | _ => True
         end) ->
        match sl_owner (es_slots st' s0) with
        | OwnerWgmma rds => Forall (fun '(r1, _) => Q r1) rds
        | _ => True
        end)) /\
    (~ In s0 sls -> es_slots st' s0 = es_slots st s0).
  Proof.
    induction sls as [|x sls IH]; intros st r s0; cbv zeta; cbn [fold_left count_occ].
    - repeat split; intros; try lia; try assumption; reflexivity.
    - set (slx := es_slots st x).
      set (st1 := upd_slot st x (mk_slot_record (sl_writer slx) (sl_readers slx) (sl_proxy slx) (add_wgmma_owner r (sl_owner slx)))).
      destruct (IH st1 r s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      cbv zeta in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12; fold slx st1.
      repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
      + rewrite A8; unfold st1; destruct (Nat.eqb_spec s0 x) as [-> | Hne]; [rewrite upd_slot_same; reflexivity | rewrite upd_slot_other by exact Hne; reflexivity].
      + rewrite A9; unfold st1; destruct (Nat.eqb_spec s0 x) as [-> | Hne]; [rewrite upd_slot_same; reflexivity | rewrite upd_slot_other by exact Hne; reflexivity].
      + rewrite A10; unfold st1; destruct (Nat.eqb_spec s0 x) as [-> | Hne]; [rewrite upd_slot_same; reflexivity | rewrite upd_slot_other by exact Hne; reflexivity].
      + intros Hw0. destruct (Nat.eq_dec x s0) as [-> | Hne].
        * assert (Hw1 : wgmma_owner_wf (sl_owner (es_slots st1 s0))).
          { unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
            destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [add_wgmma_owner wgmma_owner_wf].
            - repeat split; [discriminate | constructor; [intros [] | constructor] | constructor; [lia | constructor]].
            - destruct Hw0 as (_ & Hnd & Hpos); repeat split; [apply inc_nonempty | apply NoDup_inc; exact Hnd | apply Forall_pos_inc; exact Hpos]. }
          destruct (A11 Hw1) as (B1 & B2 & B3 & B4).
          repeat (match goal with |- _ /\ _ => split end); [exact B1| | |].
          -- rewrite B2; unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [add_wgmma_owner wgmma_owner_count find fst].
             ++ rewrite Nat.eqb_refl; lia.
             ++ destruct Hw0 as (_ & Hnd & _); rewrite find_inc_same by exact Hnd; lia.
          -- intros r0 Hr0; rewrite B3 by exact Hr0; unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [add_wgmma_owner wgmma_owner_count find fst].
             ++ cbn [find fst]; rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); reflexivity.
             ++ rewrite find_inc_other by exact Hr0; reflexivity.
          -- intros Q HQ Hfa; apply B4; [exact HQ|].
             unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [add_wgmma_owner].
             ++ constructor; [exact HQ | constructor].
             ++ apply Forall_inc_pred; assumption.
        * assert (Hs1 : es_slots st1 s0 = es_slots st s0)
            by (unfold st1; rewrite upd_slot_other by (intro; apply Hne; symmetry; assumption); reflexivity).
          rewrite Hs1 in A11; exact (A11 Hw0).
      + intros Hnin; rewrite A12 by (intro H; apply Hnin; right; exact H).
        unfold st1; rewrite upd_slot_other by (intro H; apply Hnin; left; symmetry; exact H); reflexivity.
  Qed.

  Lemma in_epoch_pair_add : forall r e ps rr re,
    In (rr, re) (epoch_pair_add r e ps) ->
    In (rr, re) ps \/ (rr = r /\ (re <= e \/ exists e', In (r, e') ps /\ re <= e')).
  Proof.
    intros r e; induction ps as [|[r' e'] rest IH]; intros rr re Hin; cbn [epoch_pair_add In] in *.
    - destruct Hin as [Heq | []]; injection Heq as <- <-; right; split; [reflexivity | left; lia].
    - destruct (Nat.eqb_spec r' r) as [-> | Hne]; cbn [In] in Hin.
      + destruct Hin as [Heq | Hin]; [injection Heq as <- <- | left; right; exact Hin].
        right; split; [reflexivity | destruct (Nat.le_ge_cases e e'); [right; exists e'; split; [left; reflexivity | lia] | left; lia]].
      + destruct Hin as [Heq | Hin]; [left; left; exact Heq|].
        destruct (IH rr re Hin) as [H1 | (Hrr & [Hle | (e'' & He'' & Hle)])];
          [left; right; exact H1 | right; split; [exact Hrr | left; exact Hle] | right; split; [exact Hrr | right; exists e''; split; [right; exact He'' | exact Hle]]].
  Qed.

  Lemma fold_release_wgmma_owner : forall sls st r e s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         upd_slot acc s
           (mk_slot_record (sl_writer sl) (epoch_pair_add r e (sl_readers sl)) (sl_proxy sl)
              (release_wgmma_owner r (sl_owner sl)))) sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
    sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0) /\
    (forall rr re, In (rr, re) (sl_readers (es_slots st' s0)) ->
      In (rr, re) (sl_readers (es_slots st s0)) \/
      (In s0 sls /\ rr = r /\ (re <= e \/ exists e', In (r, e') (sl_readers (es_slots st s0)) /\ re <= e'))) /\
    (wgmma_owner_wf (sl_owner (es_slots st s0)) ->
      wgmma_owner_wf (sl_owner (es_slots st' s0)) /\
      wgmma_owner_count r (sl_owner (es_slots st' s0)) =
        wgmma_owner_count r (sl_owner (es_slots st s0)) - count_occ Nat.eq_dec sls s0 /\
      (forall r0, r0 <> r ->
        wgmma_owner_count r0 (sl_owner (es_slots st' s0)) =
        wgmma_owner_count r0 (sl_owner (es_slots st s0))) /\
      (forall (Q : role_id -> Prop),
        (match sl_owner (es_slots st s0) with
         | OwnerWgmma rds => Forall (fun '(r1, _) => Q r1) rds
         | _ => True
         end) ->
        match sl_owner (es_slots st' s0) with
        | OwnerWgmma rds => Forall (fun '(r1, _) => Q r1) rds
        | _ => True
        end)) /\
    (~ In s0 sls -> es_slots st' s0 = es_slots st s0).
  Proof.
    induction sls as [|x sls IH]; intros st r e s0; cbv zeta; cbn [fold_left count_occ].
    - repeat (intros; match goal with |- _ /\ _ => split end); intros; try lia; try assumption; try reflexivity; left; exact H.
    - set (slx := es_slots st x).
      set (st1 := upd_slot st x (mk_slot_record (sl_writer slx) (epoch_pair_add r e (sl_readers slx)) (sl_proxy slx) (release_wgmma_owner r (sl_owner slx)))).
      destruct (IH st1 r e s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      cbv zeta in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12; fold slx st1.
      repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
      + rewrite A8; unfold st1; destruct (Nat.eqb_spec s0 x) as [-> | Hne]; [rewrite upd_slot_same; reflexivity | rewrite upd_slot_other by exact Hne; reflexivity].
      + rewrite A9; unfold st1; destruct (Nat.eqb_spec s0 x) as [-> | Hne]; [rewrite upd_slot_same; reflexivity | rewrite upd_slot_other by exact Hne; reflexivity].
      + intros rr re Hin; destruct (A10 rr re Hin) as [H1 | (H1 & -> & Hle)].
        * unfold st1 in H1; destruct (Nat.eqb_spec s0 x) as [-> | Hne].
          -- rewrite upd_slot_same in H1; cbn [sl_readers] in H1; unfold slx in H1.
             destruct (in_epoch_pair_add r e _ rr re H1) as [H2 | (-> & H2)]; [left; exact H2 | right; split; [left; reflexivity | split; [reflexivity | exact H2]]].
          -- rewrite upd_slot_other in H1 by exact Hne; left; exact H1.
        * right; split; [right; exact H1 | split; [reflexivity|]].
          destruct Hle as [Hle | (e' & He' & Hle)]; [left; exact Hle|].
          unfold st1 in He'; destruct (Nat.eqb_spec s0 x) as [-> | Hne].
          -- rewrite upd_slot_same in He'; cbn [sl_readers] in He'; unfold slx in He'.
             destruct (in_epoch_pair_add r e _ r e' He') as [H2 | (_ & [H2 | (e'' & He'' & H2)])];
               [right; exists e'; split; [exact H2 | exact Hle]
               |left; lia
               |right; exists e''; split; [exact He'' | lia]].
          -- rewrite upd_slot_other in He' by exact Hne; right; exists e'; split; [exact He' | exact Hle].
      + intros Hw0. destruct (Nat.eq_dec x s0) as [-> | Hne].
        * assert (Hw1 : wgmma_owner_wf (sl_owner (es_slots st1 s0))).
          { unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
            destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; [exact I|].
            destruct Hw0 as (_ & Hnd & Hpos); cbn [release_wgmma_owner].
            destruct (dec_wgmma_reader r rds) as [|h t'] eqn:Ed; [exact I|].
            cbn [wgmma_owner_wf]; repeat split; [discriminate | rewrite <- Ed; apply NoDup_dec; exact Hnd | rewrite <- Ed; apply Forall_pos_dec; exact Hpos]. }
          destruct (A11 Hw1) as (B1 & B2 & B3 & B4).
          repeat (match goal with |- _ /\ _ => split end); [exact B1| | |].
          -- rewrite B2; unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [release_wgmma_owner wgmma_owner_count]; [lia|].
             destruct Hw0 as (_ & Hnd & Hpos).
             pose proof (find_dec_same r rds Hnd Hpos) as Hfd.
             destruct (dec_wgmma_reader r rds) as [|h t'] eqn:Ed; cbn [wgmma_owner_count find] in *; lia.
          -- intros r0 Hr0; rewrite B3 by exact Hr0; unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; cbn [release_wgmma_owner wgmma_owner_count]; [reflexivity|].
             pose proof (find_dec_other r r0 rds Hr0) as Hfd.
             destruct (dec_wgmma_reader r rds) as [|h t'] eqn:Ed; cbn [wgmma_owner_count find] in *; rewrite <- Hfd; reflexivity.
          -- intros Q Hfa; apply B4.
             unfold st1; rewrite upd_slot_same; cbn [sl_owner]; unfold slx.
             destruct (sl_owner (es_slots st s0)) as [| | |rds| |] eqn:Eo; try contradiction; [exact I|].
             cbn [release_wgmma_owner]; pose proof (Forall_dec_pred Q r rds Hfa) as Hfd.
             destruct (dec_wgmma_reader r rds) as [|h t'] eqn:Ed; [exact I | exact Hfd].
        * assert (Hs1 : es_slots st1 s0 = es_slots st s0)
            by (unfold st1; rewrite upd_slot_other by (intro; apply Hne; symmetry; assumption); reflexivity).
          rewrite Hs1 in A11; exact (A11 Hw0).
      + intros Hnin; rewrite A12 by (intro H; apply Hnin; right; exact H).
        unfold st1; rewrite upd_slot_other by (intro H; apply Hnin; left; symmetry; exact H); reflexivity.
  Qed.

  (** ** 2. Consumer PC Normalization *)

  Definition norm_epi_list (k c t : nat) (rem_its : list cld_epi_item) : cons_pc :=
    match rem_its with
    | [] =>
        if S t <? T then
          match cldp_cons_tile_pre P k c (S t) with
          | [] =>
              match cldp_cons_chunk_pre P k c (S t) 0 with
              | [] => CPChunk (S t) 0 CCWait
              | pre => CPChunk (S t) 0 (CCPre pre)
              end
          | tp => CPChunk (S t) 0 (CCTilePre tp)
          end
        else CPCSyncEnd
    | it :: rest =>
        match it with
        | CldEpiSc sc =>
            match sc with
            | [] => CPEpi t None rest
            | _ => CPEpi t (Some (EISc sc)) rest
            end
        | CldEpiBulk writes post_sc =>
            match writes with
            | [] => CPEpi t (Some (EIBulkTail [] 0 post_sc)) rest
            | (sc0, s0) :: ws => CPEpi t (Some (EIBulkW [] sc0 s0 ws post_sc)) rest
            end
        | CldEpiCarryWrite s pre_sc post_sc => CPEpi t (Some (EICarry s 0 pre_sc [] post_sc)) rest
        | CldEpiCarryRW s pre_sc mid_sc post_sc => CPEpi t (Some (EICarry s 2 pre_sc mid_sc post_sc)) rest
        | CldEpiCarryRead s pre_sc post_sc => CPEpi t (Some (EICarry s 4 pre_sc [] post_sc)) rest
        | CldEpiConsBar => CPEpi t (Some EIConsBar) rest
        end
    end.

  Fixpoint norm_epi_items (k c t : nat) (rem_its : list cld_epi_item) : cons_pc :=
    match rem_its with
    | [] =>
        if S t <? T then
          match cldp_cons_tile_pre P k c (S t) with
          | [] =>
              match cldp_cons_chunk_pre P k c (S t) 0 with
              | [] => CPChunk (S t) 0 CCWait
              | pre => CPChunk (S t) 0 (CCPre pre)
              end
          | tp => CPChunk (S t) 0 (CCTilePre tp)
          end
        else CPCSyncEnd
    | it :: rest =>
        match it with
        | CldEpiSc [] => norm_epi_items k c t rest
        | CldEpiSc sc => CPEpi t (Some (EISc sc)) rest
        | CldEpiBulk ((sc0, s0) :: ws) post_sc => CPEpi t (Some (EIBulkW [] sc0 s0 ws post_sc)) rest
        | CldEpiBulk [] post_sc => CPEpi t (Some (EIBulkTail [] 0 post_sc)) rest
        | CldEpiCarryWrite s pre_sc post_sc => CPEpi t (Some (EICarry s 0 pre_sc [] post_sc)) rest
        | CldEpiCarryRW s pre_sc mid_sc post_sc => CPEpi t (Some (EICarry s 2 pre_sc mid_sc post_sc)) rest
        | CldEpiCarryRead s pre_sc post_sc => CPEpi t (Some (EICarry s 4 pre_sc [] post_sc)) rest
        | CldEpiConsBar => CPEpi t (Some EIConsBar) rest
        end
    end.

  Definition norm_cchunk_after_mid (k c t ck : nat) : cons_pc :=
    if negb (ck =? 0) then CPChunk t ck CCPipeWait
    else if ck =? C - 1 then CPChunk t ck CCDrainWait
    else if S ck <? C then
      match cldp_cons_chunk_pre P k c t (S ck) with
      | [] => CPChunk t (S ck) CCWait
      | pre => CPChunk t (S ck) (CCPre pre)
      end
    else norm_epi_items k c t (cldp_cons_tile_epi P k c t).

  Definition norm_cchunk_after_pipe (k c t ck : nat) : cons_pc :=
    if ck =? C - 1 then CPChunk t ck CCDrainWait
    else if S ck <? C then
      match cldp_cons_chunk_pre P k c t (S ck) with
      | [] => CPChunk t (S ck) CCWait
      | pre => CPChunk t (S ck) (CCPre pre)
      end
    else norm_epi_items k c t (cldp_cons_tile_epi P k c t).

  Definition norm_cpc (k c : nat) (pc : cons_pc) : cons_pc :=
    match pc with
    | CPPre [] =>
        if 0 <? T then
          match cldp_cons_tile_pre P k c 0 with
          | [] =>
              match cldp_cons_chunk_pre P k c 0 0 with
              | [] => CPChunk 0 0 CCWait
              | pre => CPChunk 0 0 (CCPre pre)
              end
          | tp => CPChunk 0 0 (CCTilePre tp)
          end
        else CPCSyncEnd
    | CPChunk t ck (CCTilePre []) =>
        match cldp_cons_chunk_pre P k c t ck with
        | [] => CPChunk t ck CCWait
        | pre => CPChunk t ck (CCPre pre)
        end
    | CPChunk t ck (CCPre []) => CPChunk t ck CCWait
    | CPChunk t ck (CCIss []) => CPChunk t ck CCComm
    | CPChunk t ck (CCMid []) => norm_cchunk_after_mid k c t ck
    | CPEpi t None rem_its => norm_epi_items k c t rem_its
    | CPEpi t (Some (EISc [])) rem_its => norm_epi_items k c t rem_its
    | CPEpi t (Some (EIBulkTail _ 6 [])) rem_its => norm_epi_items k c t rem_its
    | CPEpi t (Some (EICarry _ 1 [] _ _)) rem_its => norm_epi_items k c t rem_its
    | _ => pc
    end.

  Definition cpc_nonempty_head (pc : cons_pc) : Prop :=
    match pc with
    | CPPre [] => False
    | CPChunk _ _ (CCTilePre []) => False
    | CPChunk _ _ (CCPre []) => False
    | CPChunk _ _ (CCIss []) => False
    | CPChunk _ _ (CCMid []) => False
    | CPEpi _ None _ => False
    | CPEpi _ (Some (EISc [])) _ => False
    | CPEpi _ (Some (EIBulkTail _ 6 [])) _ => False
    | CPEpi _ (Some (EICarry _ 1 [] _ _)) _ => False
    | _ => True
    end.

  Lemma norm_epi_items_ne : forall k c t rem_its,
    cpc_nonempty_head (norm_epi_items k c t rem_its).
  Proof.
    intros k c t; induction rem_its as [|it rest IH]; cbn [norm_epi_items].
    - destruct (S t <? T); [destruct (cldp_cons_tile_pre P k c (S t)); [destruct (cldp_cons_chunk_pre P k c (S t) 0)|]|]; exact I.
    - destruct it as [[|a sc]|[|[sc0 s0] ws] post_sc|s pre post|s pre mid post|s pre post|]; try exact IH; exact I.
  Qed.

  Lemma norm_cpc_nonempty_head : forall k c pc,
    cpc_nonempty_head (norm_cpc k c pc).
  Proof.
    intros k c pc. destruct pc as [| | |rem|t ck sub|t [sb|] rem_its| |]; cbn [norm_cpc]; try exact I.
    - destruct rem; [|exact I].
      destruct (0 <? T); [destruct (cldp_cons_tile_pre P k c 0); [destruct (cldp_cons_chunk_pre P k c 0 0)|]|]; exact I.
    - destruct sub as [rem|rem| | |rem| |rem| | | | | |]; try exact I.
      + destruct rem; [destruct (cldp_cons_chunk_pre P k c t ck)|]; exact I.
      + destruct rem; exact I.
      + destruct rem; exact I.
      + destruct rem; [|exact I]; unfold norm_cchunk_after_mid.
        destruct (negb (ck =? 0)); [exact I|].
        destruct (ck =? C - 1); [exact I|].
        destruct (S ck <? C); [destruct (cldp_cons_chunk_pre P k c t (S ck)); exact I | apply norm_epi_items_ne].
    - destruct sb as [rem| |ws stg post_sc|s kind rem mid post|]; try exact I.
      + destruct rem; [apply norm_epi_items_ne | exact I].
      + destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try exact I; destruct post_sc; [apply norm_epi_items_ne | exact I].
      + destruct kind as [|[|?]]; try exact I; destruct rem; [apply norm_epi_items_ne | exact I].
    - apply norm_epi_items_ne.
  Qed.

  Lemma norm_epi_items_acts : forall k c t rem_its,
    t < T ->
    cons_pc_acts cp P k c (norm_epi_items k c t rem_its) =
    flat_map (cld_epi_item_acts cp k c) rem_its ++ ctile_tail cp P k c t.
  Proof.
    intros k c t; induction rem_its as [|it rest IH]; intros Ht; cbn [norm_epi_items flat_map app].
    - destruct (Nat.ltb_spec (S t) T) as [Hlt | Hge].
      + unfold ctile_tail. replace (cldp_T P - S t) with (S (cldp_T P - S (S t))) by (unfold T in *; lia).
        cbn [seq flat_map].
        destruct (cldp_cons_tile_pre P k c (S t)) as [|a1 r1] eqn:Etp;
          [|cbn [cons_pc_acts cchunk_acts]; unfold ctile_tail; repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity].
        cbn [app]. destruct cld_pos_c as (_ & _ & _ & _ & _ & HC & _).
        replace (cldp_C P) with (S (cldp_C P - 1)) at 1 by (unfold C in *; lia).
        cbn [seq flat_map]. unfold cld_cons_chunk_acts at 1.
        destruct (cldp_cons_chunk_pre P k c (S t) 0) as [|a2 r2] eqn:Ecp;
          cbn [cons_pc_acts cchunk_acts app]; unfold cchunk_tail, ctile_tail;
          replace (cldp_C P - 1) with (cldp_C P - S 0) by lia;
          repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity.
      + unfold ctile_tail; replace (cldp_T P - S t) with 0 by (unfold T in *; lia); reflexivity.
    - destruct it as [[|a sc]|[|[sc0 s0] ws] post_sc|s pre post|s pre mid post|s pre post|];
        try (cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts cld_epi_item_acts flat_map app];
             repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity).
      exact (IH Ht).
  Qed.

  Lemma norm_cchunk_after_pipe_acts : forall k c t ck,
    t < T -> ck < C ->
    cons_pc_acts cp P k c (norm_cchunk_after_pipe k c t ck) =
    (if ck =? C - 1 then [ActWgmmaWait (cld_role cp k c) 0] ++ cld_cons_release_acts cp k c ((t * C + ck) mod R) else []) ++
    cchunk_tail cp P k c t ck.
  Proof.
    intros k c t ck Ht Hck. unfold norm_cchunk_after_pipe.
    destruct (Nat.eqb_spec ck (C - 1)) as [Heq | Hne].
    - cbn [cons_pc_acts cchunk_acts app]; reflexivity.
    - assert (Hlt : S ck < C) by lia. rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
      unfold cchunk_tail; replace (cldp_C P - S ck) with (S (cldp_C P - S (S ck))) by (unfold C in *; lia).
      cbn [seq flat_map app]. unfold cld_cons_chunk_acts at 1.
      destruct (cldp_cons_chunk_pre P k c t (S ck));
        cbn [cons_pc_acts cchunk_acts app]; unfold cchunk_tail;
        repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity.
  Qed.

  Lemma norm_cchunk_after_mid_acts : forall k c t ck,
    t < T -> ck < C ->
    cons_pc_acts cp P k c (norm_cchunk_after_mid k c t ck) =
    (if negb (ck =? 0) then [ActWgmmaWait (cld_role cp k c) 1] ++ cld_cons_release_acts cp k c ((t * C + ck - 1) mod R) else []) ++
    (if ck =? C - 1 then [ActWgmmaWait (cld_role cp k c) 0] ++ cld_cons_release_acts cp k c ((t * C + ck) mod R) else []) ++
    cchunk_tail cp P k c t ck.
  Proof.
    intros k c t ck Ht Hck. unfold norm_cchunk_after_mid.
    destruct (Nat.eqb_spec ck 0) as [-> | Hne]; cbn [negb].
    - cbn [app]; exact (norm_cchunk_after_pipe_acts k c t 0 Ht Hck).
    - cbn [cons_pc_acts cchunk_acts app]; repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity.
  Qed.

  Lemma norm_cpc_acts : forall k c pc wm,
    cpc_wf cp P k c pc wm ->
    cons_pc_acts cp P k c (norm_cpc k c pc) = cons_pc_acts cp P k c pc.
  Proof.
    intros k c pc wm Hcwf.
    destruct pc as [| | |rem|t ck sub|t [sb|] rem_its| |]; cbn [norm_cpc]; try reflexivity.
    - destruct rem; [|reflexivity].
      destruct (Nat.ltb_spec 0 T) as [Hlt | Hge].
      + cbn [cons_pc_acts app]. replace (cldp_T P) with (S (cldp_T P - 1)) by (unfold T in *; lia).
        cbn [seq flat_map].
        destruct (cldp_cons_tile_pre P k c 0) as [|a1 r1] eqn:Etp;
          [|cbn [cons_pc_acts cchunk_acts]; unfold ctile_tail; replace (cldp_T P - 1) with (cldp_T P - S 0) by lia;
            repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity].
        cbn [app]. destruct cld_pos_c as (_ & _ & _ & _ & _ & HC & _).
        replace (cldp_C P) with (S (cldp_C P - 1)) at 1 by (unfold C in *; lia).
        cbn [seq flat_map]. unfold cld_cons_chunk_acts at 1.
        destruct (cldp_cons_chunk_pre P k c 0 0);
          cbn [cons_pc_acts cchunk_acts app]; unfold cchunk_tail, ctile_tail;
          replace (cldp_C P - 1) with (cldp_C P - S 0) by lia; replace (cldp_T P - 1) with (cldp_T P - S 0) by lia;
          repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity.
      + cbn [cons_pc_acts app]; replace (cldp_T P) with 0 by (unfold T in *; lia); reflexivity.
    - destruct Hcwf as (Ht & Hck & _ & Hsub).
      destruct sub as [rem|rem| | |rem| |rem| | | | | |]; try reflexivity.
      + destruct rem; [|reflexivity]. destruct Hsub as [-> _].
        destruct cld_pos_c as (_ & _ & _ & _ & _ & HC & _).
        cbn [cons_pc_acts cchunk_acts app].
        replace (cldp_C P) with (S (cldp_C P - 1)) at 1 by (unfold C in *; lia). cbn [seq flat_map]. unfold cld_cons_chunk_acts at 1.
        destruct (cldp_cons_chunk_pre P k c t 0);
          cbn [cons_pc_acts cchunk_acts app]; unfold cchunk_tail; replace (cldp_C P - 1) with (cldp_C P - S 0) by lia;
          repeat (rewrite <- app_assoc || rewrite <- app_comm_cons); reflexivity.
      + destruct rem; reflexivity.
      + destruct rem; reflexivity.
      + destruct rem; [|reflexivity]. cbn [cons_pc_acts cchunk_acts app]. exact (norm_cchunk_after_mid_acts k c t ck Ht Hck).
    - destruct Hcwf as [Ht Hsb].
      destruct sb as [rem| |ws stg post_sc|s kind rem mid post|]; try reflexivity.
      + destruct rem; [cbn [cons_pc_acts epi_sub_acts app]; exact (norm_epi_items_acts k c t rem_its Ht) | reflexivity].
      + destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try reflexivity.
        destruct post_sc; [cbn [cons_pc_acts epi_sub_acts epi_bulk_tail_acts skipn app]; exact (norm_epi_items_acts k c t rem_its Ht) | reflexivity].
      + destruct kind as [|[|?]]; try reflexivity.
        destruct rem; [cbn [cons_pc_acts epi_sub_acts app]; exact (norm_epi_items_acts k c t rem_its Ht) | reflexivity].
    - destruct Hcwf as [Ht _]. cbn [cons_pc_acts app]. exact (norm_epi_items_acts k c t rem_its Ht).
  Qed.

  Lemma norm_epi_items_wf : forall k c t rem_its wm,
    k < 2 -> c < cld_n_cons cp -> t < T ->
    cld_epi_items_ok cp k c wm rem_its ->
    cld_tiles_epi_ok cp k c (cld_epi_items_written wm rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t) ->
    cpc_wf cp P k c (norm_epi_items k c t rem_its) wm.
  Proof.
    intros k c t; induction rem_its as [|it rest IH]; intros wm Hk Hc Ht Hio Hto; cbn [norm_epi_items].
    - cbn [cld_epi_items_written] in Hto.
      destruct (Nat.ltb_spec (S t) T) as [Hlt | Hge]; [|exact I].
      destruct cld_pos_c as (_ & _ & _ & _ & _ & HC & _).
      destruct (cldp_cons_tile_pre P k c (S t)) as [|a1 r1] eqn:Etp.
      + destruct (cldp_cons_chunk_pre P k c (S t) 0) as [|a2 r2] eqn:Ecp;
          cbn [cpc_wf]; repeat split; try assumption; try lia;
          rewrite <- Ecp; apply (cldp_Hcons_chunk_pre cp P Hpok k c (S t) 0 Hk Hc Hlt ltac:(lia)).
      + cbn [cpc_wf]; repeat split; try assumption; try lia;
          rewrite <- Etp; apply (cldp_Hcons_tile_pre cp P Hpok k c (S t) Hk Hc Hlt).
    - cbn [cld_epi_items_ok cld_epi_item_ok cld_epi_items_written cld_epi_step_written] in Hio, Hto.
      destruct it as [[|a sc]|[|[sc0 s0] ws] post_sc|s pre post|s pre mid post|s pre post|]; cbn [cld_epi_item_ok cld_epi_step_written] in Hio, Hto.
      + destruct Hio as [_ Hrest]; exact (IH wm Hk Hc Ht Hrest Hto).
      + destruct Hio as [Hsc Hrest]; cbn [cpc_wf]; repeat split; assumption.
      + destruct Hio as [[Hne _] _]; exfalso; exact (Hne eq_refl).
      + destruct Hio as [(_ & Hnd & Hfa & Hpost) Hrest].
        inversion Hfa as [|? ? [Hsc0 _] _]; subst; cbn [fst] in Hsc0.
        cbn [cpc_wf]; repeat split; assumption.
      + destruct Hio as [(Hs & Hpre & Hpost) Hrest].
        cbn [cpc_wf]; repeat split; try assumption; try lia; intros [H | H]; lia.
      + destruct Hio as [(Hs & Hwm & Hpre & Hmid & Hpost) Hrest].
        cbn [cpc_wf]; repeat split; try assumption; try lia; intros _; exact Hwm.
      + destruct Hio as [(Hs & Hwm & Hpre & Hpost) Hrest].
        cbn [cpc_wf]; repeat split; try assumption; try lia; intros _; exact Hwm.
      + destruct Hio as [_ Hrest]. cbn [cpc_wf]; repeat split; assumption.
  Qed.

  Lemma norm_cchunk_after_pipe_wf : forall k c t ck wm,
    k < 2 -> c < cld_n_cons cp -> t < T -> ck < C ->
    cld_tiles_epi_ok cp k c wm (cldp_cons_tile_epi P k c) t (T - t) ->
    cpc_wf cp P k c (norm_cchunk_after_pipe k c t ck) wm.
  Proof.
    intros k c t ck wm Hk Hc Ht Hck Hto. unfold norm_cchunk_after_pipe.
    destruct (Nat.eqb_spec ck (C - 1)) as [Heq | Hne].
    - cbn [cpc_wf]; repeat split; assumption.
    - assert (Hlt : S ck < C) by lia. rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
      destruct (cldp_cons_chunk_pre P k c t (S ck)) as [|a1 r1] eqn:Ecp;
        cbn [cpc_wf]; repeat split; try assumption; rewrite <- Ecp; apply (cldp_Hcons_chunk_pre cp P Hpok k c t (S ck) Hk Hc Ht Hlt).
  Qed.

  Lemma norm_cchunk_after_mid_wf : forall k c t ck wm,
    k < 2 -> c < cld_n_cons cp -> t < T -> ck < C ->
    cld_tiles_epi_ok cp k c wm (cldp_cons_tile_epi P k c) t (T - t) ->
    cpc_wf cp P k c (norm_cchunk_after_mid k c t ck) wm.
  Proof.
    intros k c t ck wm Hk Hc Ht Hck Hto. unfold norm_cchunk_after_mid.
    destruct (Nat.eqb_spec ck 0) as [-> | Hne]; cbn [negb].
    - exact (norm_cchunk_after_pipe_wf k c t 0 wm Hk Hc Ht Hck Hto).
    - cbn [cpc_wf]; repeat split; try assumption; lia.
  Qed.

  Lemma norm_cpc_wf : forall k c pc wm,
    k < 2 -> c < cld_n_cons cp ->
    cpc_wf cp P k c pc wm ->
    cpc_wf cp P k c (norm_cpc k c pc) wm.
  Proof.
    intros k c pc wm Hk Hc Hcwf.
    destruct pc as [| | |rem|t ck sub|t [sb|] rem_its| |]; cbn [norm_cpc]; try exact Hcwf.
    - destruct rem; [|exact Hcwf]. destruct Hcwf as [_ ->].
      destruct (Nat.ltb_spec 0 T) as [Hlt | Hge]; [|exact I].
      destruct cld_pos_c as (_ & _ & _ & _ & _ & HC & _).
      pose proof (cldp_Hcons_epi cp P Hpok k c Hk Hc) as Hto. replace (cldp_T P) with (T - 0) in Hto by (unfold T; lia).
      destruct (cldp_cons_tile_pre P k c 0) as [|a1 r1] eqn:Etp.
      + destruct (cldp_cons_chunk_pre P k c 0 0) as [|a2 r2] eqn:Ecp;
          cbn [cpc_wf]; repeat split; try assumption; try lia;
          rewrite <- Ecp; apply (cldp_Hcons_chunk_pre cp P Hpok k c 0 0 Hk Hc Hlt ltac:(lia)).
      + cbn [cpc_wf]; repeat split; try assumption; try lia;
          rewrite <- Etp; apply (cldp_Hcons_tile_pre cp P Hpok k c 0 Hk Hc Hlt).
    - destruct Hcwf as (Ht & Hck & Hto & Hsub).
      destruct sub as [rem|rem| | |rem| |rem| | | | | |]; try (cbn [cpc_wf]; tauto).
      + destruct rem; [|cbn [cpc_wf]; tauto].
        destruct Hsub as [-> _].
        destruct (cldp_cons_chunk_pre P k c t 0) as [|a2 r2] eqn:Ecp;
          cbn [cpc_wf]; repeat split; try assumption;
          rewrite <- Ecp; apply (cldp_Hcons_chunk_pre cp P Hpok k c t 0 Hk Hc Ht Hck).
      + destruct rem; cbn [cpc_wf]; tauto.
      + destruct rem; cbn [cpc_wf]; tauto.
      + destruct rem; [exact (norm_cchunk_after_mid_wf k c t ck wm Hk Hc Ht Hck Hto) | cbn [cpc_wf]; tauto].
    - destruct Hcwf as [Ht Hsb].
      destruct sb as [rem| |ws stg post_sc|s kind rem mid post|]; try (cbn [cpc_wf]; split; assumption).
      + destruct rem; [destruct Hsb as (_ & Hio & Hto); exact (norm_epi_items_wf k c t rem_its wm Hk Hc Ht Hio Hto)
                      |cbn [cpc_wf]; split; assumption].
      + destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try (cbn [cpc_wf]; split; assumption).
        destruct post_sc; [destruct Hsb as (_ & _ & _ & _ & _ & Hio & Hto); exact (norm_epi_items_wf k c t rem_its wm Hk Hc Ht Hio Hto)
                          |cbn [cpc_wf]; split; assumption].
      + destruct kind as [|[|?]]; try (cbn [cpc_wf]; split; assumption).
        destruct rem; [destruct Hsb as (_ & _ & _ & _ & _ & _ & Hio & Hto); cbn in Hio, Hto; exact (norm_epi_items_wf k c t rem_its wm Hk Hc Ht Hio Hto)
                      |cbn [cpc_wf]; split; assumption].
    - destruct Hcwf as (Ht & Hio & Hto); exact (norm_epi_items_wf k c t rem_its wm Hk Hc Ht Hio Hto).
  Qed.

  Lemma norm_epi_items_counters_gen : forall k c t rem_its s,
    t < T ->
    let pc' := norm_epi_items k c t rem_its in
    c_entered cp P pc' s = rev_of R (S t * C) s /\
    c_drained cp P pc' s = rev_of R (S t * C) s /\
    c_arrL cp P pc' s = rev_of R (S t * C) s /\
    c_arrR cp P pc' s = rev_of R (S t * C) s /\
    cons_queued_stages cp P pc' = [] /\
    cons_pending_stage cp P pc' = None /\
    (cons_bulk_phase pc' = None \/ cons_bulk_phase pc' = Some ([], 0)) /\
    cpc_in_init pc' = false /\
    pc' <> CPDone /\
    (forall t0 ck0 sub0, pc' = CPChunk t0 ck0 sub0 ->
      match sub0 with CCTilePre _ | CCPre _ | CCWait => True | _ => False end).
  Proof.
    intros k c t; induction rem_its as [|it rest IH]; intros s Ht; cbn [norm_epi_items].
    - destruct (Nat.ltb_spec (S t) T) as [Hlt | Hge].
      + destruct (cldp_cons_tile_pre P k c (S t));
          [destruct (cldp_cons_chunk_pre P k c (S t) 0)|];
          cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
          fold C R; rewrite ?Nat.add_0_r; repeat split; try reflexivity; try discriminate; try (left; reflexivity);
          intros t0 ck0 sub0 Heq; injection Heq as _ _ <-; exact I.
      + assert (Hst : S t = T) by (unfold T in *; lia).
        cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
          fold T C R; rewrite Hst; repeat split; try reflexivity; try discriminate; try (left; reflexivity);
          intros t0 ck0 sub0 Heq; discriminate.
    - destruct it as [[|a sc]|[|[sc0 s0] ws] post_sc|s0 pre post|s0 pre mid post|s0 pre post|];
        try (exact (IH s Ht));
        cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
        fold C R; repeat split; try reflexivity; try discriminate;
        try (left; reflexivity); try (right; reflexivity);
        intros t0 ck0 sub0 Heq; discriminate.
  Qed.

  Lemma norm_cchunk_after_mid_counters : forall k c t ck s,
    t < T -> ck < C ->
    let pc' := norm_cchunk_after_mid k c t ck in
    c_entered cp P pc' s = rev_of R (S (t * C + ck)) s /\
    c_drained cp P pc' s = rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s /\
    c_arrL cp P pc' s = rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s /\
    c_arrR cp P pc' s = rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s /\
    cons_queued_stages cp P pc' =
      (if ck =? 0 then [(t * C + ck) mod R] else [(t * C + ck - 1) mod R; (t * C + ck) mod R]) /\
    cons_pending_stage cp P pc' = None /\
    cons_bulk_phase pc' = None /\
    cpc_in_init pc' = false /\
    pc' <> CPDone /\
    (forall t0 ck0 sub0, pc' = CPChunk t0 ck0 sub0 ->
      (t0 = t /\ ck0 = ck) \/
      (ck = 0 /\ t0 = t /\ ck0 = 1 /\ match sub0 with CCPre _ | CCWait => True | _ => False end)).
  Proof.
    intros k c t ck s Ht Hck. unfold norm_cchunk_after_mid.
    destruct (Nat.eqb_spec ck 0) as [-> | Hne]; cbn [negb].
    - destruct (Nat.eqb_spec 0 (C - 1)) as [Hc1 | Hc2].
      + cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
          fold C R; rewrite ?Nat.add_0_r; repeat split; try reflexivity; try discriminate.
        intros t0 ck0 sub0 Heq; injection Heq as <- <- _; left; auto.
      + assert (H1lt : 1 < C) by lia. rewrite (proj2 (Nat.ltb_lt 1 C) H1lt).
        destruct (cldp_cons_chunk_pre P k c t 1);
          cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
          fold C R; replace (t * C + 1 - 1) with (t * C) by lia; replace (t * C + 0) with (t * C) by lia;
          replace (S (t * C)) with (t * C + 1) by lia;
          repeat split; try reflexivity; try discriminate;
          intros t0 ck0 sub0 Heq; injection Heq as <- <- <-; right; repeat split; exact I.
    - cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
        fold C R; rewrite (proj2 (Nat.eqb_neq ck 0) Hne); repeat split; try reflexivity; try discriminate.
      intros t0 ck0 sub0 Heq; injection Heq as <- <- _; left; auto.
  Qed.

  Lemma cld_inv_norm_cpc : forall st p ppc cpc wmap k c,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cld_inv_body cp P st p ppc (fun k0 c0 => if (k0 =? k) && (c0 =? c) then norm_cpc k c (cpc k c) else cpc k0 c0) wmap 1.
  Proof.
    intros st p ppc cpc wmap k c Hk Hc HI.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
    destruct (Hc1 k c Hk Hc) as [Hni Hnd].
    set (pc := cpc k c). set (pc' := norm_cpc k c pc).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    (* All counters & structural projections are preserved (and bulk_phase only goes None / Some(_,6) -> None / Some([],0)) *)
    assert (Hcnt :
      (forall s, c_entered cp P pc' s = c_entered cp P pc s) /\
      (forall s, c_drained cp P pc' s = c_drained cp P pc s) /\
      (forall s, c_arrL cp P pc' s = c_arrL cp P pc s) /\
      (forall s, c_arrR cp P pc' s = c_arrR cp P pc s) /\
      cons_queued_stages cp P pc' = cons_queued_stages cp P pc /\
      cons_pending_stage cp P pc' = cons_pending_stage cp P pc /\
      cpc_in_init pc' = false /\
      pc' <> CPDone /\
      (cons_bulk_phase pc' = cons_bulk_phase pc \/
       ((cons_bulk_phase pc = None \/ exists ws, cons_bulk_phase pc = Some (ws, 6)) /\
        (cons_bulk_phase pc' = None \/ cons_bulk_phase pc' = Some ([], 0)))) /\
      (forall t0 ck0 sub0, pc' = CPChunk t0 ck0 sub0 ->
        (match sub0 with CCTilePre _ | CCPre _ | CCWait => True | _ => False end) \/
        (exists sub1, pc = CPChunk t0 ck0 sub1 /\
          match sub1 with CCTilePre _ | CCPre _ | CCWait => False | _ => True end)) /\
      (forall t0 ck0 rem0, pc' = CPChunk t0 ck0 (CCIss rem0) -> pc = CPChunk t0 ck0 (CCIss rem0))).
    { unfold pc', pc in *; clear pc' pc.
      destruct (cpc k c) as [| | |rem|t ck sub|t [sb|] rem_its| |] eqn:Epc; try discriminate Hni; try contradiction.
      - destruct rem as [|a1 r1].
        + cbn [norm_cpc]. destruct (Nat.ltb_spec 0 T) as [Hlt | Hge].
          * destruct (cldp_cons_tile_pre P k c 0); [destruct (cldp_cons_chunk_pre P k c 0 0)|];
              cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
              repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity);
              try (rewrite rev_of_0 by lia; reflexivity);
              left; injection H as _ _ <-; exact I.
          * assert (HT0 : T = 0) by (unfold T in *; lia).
            cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
              fold T C R; rewrite HT0, Nat.mul_0_l;
              repeat split; intros; try reflexivity; try discriminate; try (rewrite rev_of_0 by lia; reflexivity); left; reflexivity.
        + cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity).
      - destruct Hcwf as (Ht & Hck & _ & Hsub).
        destruct sub as [rem|rem| | |rem| |rem| | | | | |];
          try solve [cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity);
               injection H as <- <- <-; first [left; exact I | right; eexists; split; [reflexivity | exact I]]].
        + destruct rem; [|cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity); left; injection H as _ _ <-; exact I].
          destruct Hsub as [-> _]; cbn [norm_cpc].
          destruct (cldp_cons_chunk_pre P k c t 0);
            cbn [c_entered c_drained c_arrL c_arrR cons_queued_stages cons_pending_stage cons_bulk_phase cpc_in_init];
            rewrite ?Nat.add_0_r; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity);
            left; injection H as _ _ <-; exact I.
        + destruct rem; cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity);
            left; injection H as _ _ <-; exact I.
        + destruct rem; cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity); try exact H;
            (right; injection H as <- <- _; eexists; split; [reflexivity | exact I]).
        + destruct rem; [|cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity);
                          right; injection H as <- <- _; eexists; split; [reflexivity | exact I]].
          cbn [norm_cpc]. pose proof (norm_cchunk_after_mid_counters k c t ck) as Hnc.
          repeat split; intros; try (destruct (Hnc s Ht Hck) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10); exact X1 || exact X2 || exact X3 || exact X4);
            try (destruct (Hnc 0 Ht Hck) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10); exact X5 || exact X6 || exact X8 || exact X9).
          * left; destruct (Hnc 0 Ht Hck) as (_ & _ & _ & _ & _ & _ & X7 & _); exact X7.
          * destruct (Hnc 0 Ht Hck) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X10).
            destruct (X10 t0 ck0 sub0 H) as [[-> ->] | (_ & _ & _ & Htr)];
              [right; exists (CCMid []); split; [reflexivity | exact I] | left; destruct sub0; try contradiction; exact I].
          * destruct (Hnc 0 Ht Hck) as (_ & _ & _ & _ & _ & X6 & _); rewrite H in X6; discriminate.
      - destruct Hcwf as [Ht Hsb].
        destruct sb as [rem| |ws stg post_sc|sc kind rem mid post|];
          try solve [cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
        + destruct rem; [|cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
          cbn [norm_cpc]; pose proof (norm_epi_items_counters_gen k c t rem_its) as Hne.
          repeat split; intros;
            try (destruct (Hne s Ht) as (X1 & X2 & X3 & X4 & _); exact X1 || exact X2 || exact X3 || exact X4);
            try (destruct (Hne 0 Ht) as (_ & _ & _ & _ & X5 & X6 & X7 & X8 & X9 & X10); exact X5 || exact X6 || exact X8 || exact X9).
          * right; split; [left; reflexivity | destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & X7 & _); exact X7].
          * left; destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X10); exact (X10 t0 ck0 sub0 H).
          * destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & X6 & _); rewrite H in X6; discriminate.
        + destruct stg as [|[|[|[|[|[|[|?]]]]]]]; try solve [cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
          destruct post_sc; [|cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
          cbn [norm_cpc]; pose proof (norm_epi_items_counters_gen k c t rem_its) as Hne.
          repeat split; intros;
            try (destruct (Hne s Ht) as (X1 & X2 & X3 & X4 & _); exact X1 || exact X2 || exact X3 || exact X4);
            try (destruct (Hne 0 Ht) as (_ & _ & _ & _ & X5 & X6 & X7 & X8 & X9 & X10); exact X5 || exact X6 || exact X8 || exact X9).
          * right; split; [right; exists (map snd ws); reflexivity | destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & X7 & _); exact X7].
          * left; destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X10); exact (X10 t0 ck0 sub0 H).
          * destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & X6 & _); rewrite H in X6; discriminate.
        + destruct kind as [|[|?]]; try solve [cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
          destruct rem; [|cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity)].
          cbn [norm_cpc]; pose proof (norm_epi_items_counters_gen k c t rem_its) as Hne.
          repeat split; intros;
            try (destruct (Hne s Ht) as (X1 & X2 & X3 & X4 & _); exact X1 || exact X2 || exact X3 || exact X4);
            try (destruct (Hne 0 Ht) as (_ & _ & _ & _ & X5 & X6 & X7 & X8 & X9 & X10); exact X5 || exact X6 || exact X8 || exact X9).
          * right; split; [left; reflexivity | destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & X7 & _); exact X7].
          * left; destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X10); exact (X10 t0 ck0 sub0 H).
          * destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & X6 & _); rewrite H in X6; discriminate.
      - destruct Hcwf as [Ht _]; cbn [norm_cpc]; pose proof (norm_epi_items_counters_gen k c t rem_its) as Hne.
        repeat split; intros;
          try (destruct (Hne s Ht) as (X1 & X2 & X3 & X4 & _); exact X1 || exact X2 || exact X3 || exact X4);
          try (destruct (Hne 0 Ht) as (_ & _ & _ & _ & X5 & X6 & X7 & X8 & X9 & X10); exact X5 || exact X6 || exact X8 || exact X9).
        + right; split; [left; reflexivity | destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & X7 & _); exact X7].
        + left; destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X10); exact (X10 t0 ck0 sub0 H).
        + destruct (Hne 0 Ht) as (_ & _ & _ & _ & _ & X6 & _); rewrite H in X6; discriminate.
      - cbn [norm_cpc]; repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity). }
    destruct Hcnt as (Hent & Hdr & HarrL & HarrR & Hqs & Hps & Hni' & Hnd' & Hbp & Hdom_sub & Hiss_eq).
    assert (Hent_all : forall k0 c0 s, c_entered cp P (cpc' k0 c0) s = c_entered cp P (cpc k0 c0) s)
      by (intros k0 c0 s; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hent | reflexivity | reflexivity | reflexivity]).
    assert (Hdr_all : forall k0 c0 s, c_drained cp P (cpc' k0 c0) s = c_drained cp P (cpc k0 c0) s)
      by (intros k0 c0 s; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hdr | reflexivity | reflexivity | reflexivity]).
    assert (HarrL_all : forall k0 c0 s, c_arrL cp P (cpc' k0 c0) s = c_arrL cp P (cpc k0 c0) s)
      by (intros k0 c0 s; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply HarrL | reflexivity | reflexivity | reflexivity]).
    assert (HarrR_all : forall k0 c0 s, c_arrR cp P (cpc' k0 c0) s = c_arrR cp P (cpc k0 c0) s)
      by (intros k0 c0 s; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply HarrR | reflexivity | reflexivity | reflexivity]).
    assert (Hqs_all : forall k0 c0, cons_queued_stages cp P (cpc' k0 c0) = cons_queued_stages cp P (cpc k0 c0))
      by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hqs | reflexivity | reflexivity | reflexivity]).
    assert (Hps_all : forall k0 c0, cons_pending_stage cp P (cpc' k0 c0) = cons_pending_stage cp P (cpc k0 c0))
      by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hps | reflexivity | reflexivity | reflexivity]).
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_progs_prod _ _ _ _ _ _ _ _ HI);
      try apply (ci_progs_oob _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI);
      try apply (ci_env_wr _ _ _ _ _ _ _ _ HI);
      try lia.
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption).
      unfold pc', pc; rewrite norm_cpc_acts with (wm := wmap k c) by exact Hcwf; apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI); assumption).
      unfold pc', pc; apply norm_cpc_wf; assumption.
    - intros _. repeat (match goal with |- _ /\ _ => split end);
        try exact Hp1; try exact Hmb_oth; try exact Hpq; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [auto | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s Hk0 Hs; destruct (Hempt k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros c0 Hc0; rewrite HarrL_all, HarrR_all; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_all, HarrR_all; reflexivity.
        * intros c0 Hc0 Heq; rewrite HarrL_all in Heq; apply H13; assumption.
        * intros c0 Hc0 Heq; rewrite HarrR_all in Heq; apply H14; assumption.
      + intros k0 s Hk0 Hs; destruct (Hfull k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        intros c0 Hc0; rewrite Hent_all; apply H16; exact Hc0.
      + intros k0 s x Hk0 Hs Hx; destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
        intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
        intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
          repeat (match goal with |- _ /\ _ => split end); try assumption.
        destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
        destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
        rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
        exists c0; rewrite Hqs_all, Hps_all; auto.
      + intros k0 c0 Hk0 Hc0. destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact C8.
        * rewrite Hqs; exact C1.
        * rewrite Hqs; exact C2.
        * rewrite Hps; exact C3.
        * intros s0 p0 Hs0 Hp0; rewrite Hent in Hp0; exact (C4 s0 p0 Hs0 Hp0).
        * intros t0 ck0 rem0 Hsub; exact (C5 t0 ck0 rem0 (Hiss_eq t0 ck0 rem0 Hsub)).
        * intros s0 p' Hs0 Hd; rewrite Hdr in Hd; exact (C6 s0 p' Hs0 Hd).
        * fold pc in C7; destruct Hbp as [Heqb | [[Hb0 | [ws0 Hb6]] [Hb'0 | Hb'e]]].
          -- rewrite Heqb; exact C7.
          -- rewrite Hb0 in C7; rewrite Hb'0; exact C7.
          -- rewrite Hb0 in C7; rewrite Hb'e.
             destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end);
               try (intros _; split; assumption); try (intros H; clear - H; lia).
             intros x Hx; destruct (B3 x Hx) as (O1 & O2 & O3); cbv zeta.
             split; [exact O2 | split; [exact O3 | split; [intros Hin; inversion Hin | intros _; exact O1]]].
          -- rewrite Hb6 in C7; rewrite Hb'0.
             destruct C7 as (_ & _ & _ & B4 & B5); destruct (B4 ltac:(clear; lia)) as [Bq Bp].
             split; [exact Bq | split; [exact Bp |]].
             intros x0 Hx0; destruct (B5 x0 Hx0) as (W1 & R1 & Hin & Hnin); cbv zeta.
             split; [|split; [exact W1 | exact R1]].
             destruct (in_dec Nat.eq_dec x0 ws0) as [Hi | Hni0];
               [destruct (Hin Hi) as (_ & _ & _ & Ho & _); apply Ho; clear; lia | apply Hnin; exact Hni0].
          -- rewrite Hb6 in C7; rewrite Hb'e.
             destruct C7 as (_ & _ & _ & B4 & B5); destruct (B4 ltac:(clear; lia)) as [Bq Bp]; repeat (match goal with |- _ /\ _ => split end);
               try (intros _; split; assumption); try (intros H; clear - H; lia).
             intros x0 Hx0; destruct (B5 x0 Hx0) as (W1 & R1 & Hin & Hnin); cbv zeta.
             split; [exact W1 | split; [exact R1 | split; [intros Hin0; inversion Hin0 |]]].
             intros _; destruct (in_dec Nat.eq_dec x0 ws0) as [Hi | Hni0];
               [destruct (Hin Hi) as (_ & _ & _ & Ho & _); apply Ho; clear; lia | apply Hnin; exact Hni0].
  Qed.

  (** ** 3. Consumer Scalar / Local Step ([is_scx_r (cld_AR cp) r]) *)

  Lemma step_scalar_cons : forall st p ppc cpc wmap k c a,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    (is_scx_r (cld_AR cp) (cld_role cp k c) a = true \/
     (is_sc_r (cld_role cp k c) a = true /\
      cons_queued_stages cp P (cpc k c) = [] /\
      cons_pending_stage cp P (cpc k c) = None)) ->
    exists st',
      epoch_step st a = Some st' /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      es_bars st' = es_bars st /\
      es_unfenced st' = es_unfenced st /\
      (forall r0, r0 <> cld_role cp k c -> es_roles st' r0 = es_roles st r0) /\
      let rs := es_roles st (cld_role cp k c) in
      let rs' := es_roles st' (cld_role cp k c) in
      rs_vc rs' = rs_vc rs /\
      rs_wgmma_queue rs' = rs_wgmma_queue rs /\
      rs_wgmma_pending_smem rs' = rs_wgmma_pending_smem rs /\
      rs_wgmma_pending_regs rs' = rs_wgmma_pending_regs rs /\
      rs_bulk_queue rs' = rs_bulk_queue rs /\
      rs_bulk_pending rs' = rs_bulk_pending rs /\
      (is_scx_r (cld_AR cp) (cld_role cp k c) a = true ->
       Forall (fun rg => ~ In rg (cld_AR cp)) (rs_wgmma_touched_regs rs) ->
       Forall (fun rg => ~ In rg (cld_AR cp)) (rs_wgmma_touched_regs rs')).
  Proof.
    intros st p ppc cpc wmap k c a Hk Hc HI Hsc.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (_ & _ & _ & _ & _ & _ & _ & Hcq & _).
    set (r := cld_role cp k c).
    assert (Hr_lt : r < 2 * n) by (apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    destruct (Hcq k c Hk Hc) as (Cq1 & Hfa2 & Hpend & _). fold r in Cq1, Hfa2, Hpend.
    assert (Hnot_if_scx : forall reg, ~ In reg (cld_AR cp) -> reg_in_flight (es_roles st r) reg = false).
    { intros reg Hnin. unfold reg_in_flight, reg_in_wgmma_queue. apply orb_false_iff; split.
      - apply nat_in_list_false_iff; intro Hin.
        destruct (cons_pending_stage cp P (cpc k c)); [destruct Hpend as [_ Hpr]; rewrite Forall_forall in Hpr; exact (Hnin (Hpr _ Hin)) | destruct Hpend as [_ Hp0]; rewrite Hp0 in Hin; exact Hin].
      - destruct (existsb (fun grp => nat_in_list reg (wg_regs grp)) (rs_wgmma_queue (es_roles st r))) eqn:Eex; [|reflexivity].
        apply existsb_exists in Eex as (grp & Hgrp & Hin); apply nat_in_list_true_iff in Hin; exfalso.
        clear - Hfa2 Hgrp Hin Hnin; revert Hgrp; induction Hfa2 as [|g0 stg0 gs stgs [_ Hr0] _ IH]; intros Hgrp; [destruct Hgrp|].
        destruct Hgrp as [-> | Hgrp]; [rewrite Forall_forall in Hr0; exact (Hnin (Hr0 _ Hin)) | exact (IH Hgrp)]. }
    assert (Hnot_if_empty : cons_queued_stages cp P (cpc k c) = [] -> cons_pending_stage cp P (cpc k c) = None ->
      forall reg, reg_in_flight (es_roles st r) reg = false).
    { intros Hq0 Hp0 reg; rewrite Hq0 in Cq1; rewrite Hp0 in Hpend; destruct Hpend as [_ Hpr0].
      destruct (rs_wgmma_queue (es_roles st r)) eqn:Eq; [|cbn in Cq1; lia].
      unfold reg_in_flight; rewrite Hpr0, Eq; reflexivity. }
    assert (Hcase :
      (exists r0 reg, a = ActScalarRegRead r0 reg /\ r0 = r /\ reg_in_flight (es_roles st r) reg = false) \/
      (exists r0 reg, a = ActScalarRegWrite r0 reg /\ r0 = r /\ reg_in_flight (es_roles st r) reg = false)).
    { destruct Hsc as [Hscx | (Hsc0 & Hq0 & Hp0)]; destruct a; cbn in *; try discriminate.
      - left; apply andb_prop in Hscx as [Er Hnin]; apply Nat.eqb_eq in Er; apply negb_true_iff, nat_in_list_false_iff in Hnin;
          eexists _, _; repeat split; [exact Er | apply Hnot_if_scx; exact Hnin].
      - right; apply andb_prop in Hscx as [Er Hnin]; apply Nat.eqb_eq in Er; apply negb_true_iff, nat_in_list_false_iff in Hnin;
          eexists _, _; repeat split; [exact Er | apply Hnot_if_scx; exact Hnin].
      - left; apply Nat.eqb_eq in Hsc0; eexists _, _; repeat split; [exact Hsc0 | apply Hnot_if_empty; assumption].
      - right; apply Nat.eqb_eq in Hsc0; eexists _, _; repeat split; [exact Hsc0 | apply Hnot_if_empty; assumption]. }
    destruct Hcase as [(r0 & reg & -> & -> & Hnif) | (r0 & reg & -> & -> & Hnif)].
    - assert (Hwf_a : act_wf st (ActScalarRegRead r reg) = true)
        by (apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
      exists st; repeat split; try reflexivity; [unfold epoch_step; rewrite Hwf_a; cbn [epoch_step_core]; rewrite Hnif; reflexivity | auto].
    - assert (Hwf_a : act_wf st (ActScalarRegWrite r reg) = true)
        by (apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
      set (rs := es_roles st r).
      set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
                    (nat_list_add reg (rs_wgmma_touched_regs rs)) (rs_bulk_queue rs) (rs_bulk_pending rs)).
      exists (upd_role st r rs'); repeat split; try reflexivity.
      + unfold epoch_step; rewrite Hwf_a; cbn [epoch_step_core]; rewrite Hnif; reflexivity.
      + intros r0 Hne; apply upd_role_other; exact Hne.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; reflexivity.
      + rewrite upd_role_same; intros Hscx Hfa; cbn [is_scx_r] in Hscx; apply andb_prop in Hscx as [_ Hnin];
          apply negb_true_iff, nat_in_list_false_iff in Hnin;
          unfold rs'; cbn [rs_wgmma_touched_regs]; unfold nat_list_add;
          destruct (nat_in_list reg (rs_wgmma_touched_regs rs)); [exact Hfa | constructor; assumption].
  Qed.

  Lemma cld_step_phase1_cons_sc : forall st p ppc cpc wmap k c a rest pc',
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    p (cld_role cp k c) = a :: rest ->
    (is_scx_r (cld_AR cp) (cld_role cp k c) a = true \/
     (is_sc_r (cld_role cp k c) a = true /\
      cons_queued_stages cp P (cpc k c) = [] /\
      cons_pending_stage cp P (cpc k c) = None)) ->
    cons_pc_acts cp P k c pc' = rest ->
    cpc_wf cp P k c pc' (wmap k c) ->
    cpc_in_init pc' = false -> pc' <> CPDone ->
    (forall s, c_entered cp P pc' s = c_entered cp P (cpc k c) s) ->
    (forall s, c_drained cp P pc' s = c_drained cp P (cpc k c) s) ->
    (forall s, c_arrL cp P pc' s = c_arrL cp P (cpc k c) s) ->
    (forall s, c_arrR cp P pc' s = c_arrR cp P (cpc k c) s) ->
    cons_queued_stages cp P pc' = cons_queued_stages cp P (cpc k c) ->
    cons_pending_stage cp P pc' = cons_pending_stage cp P (cpc k c) ->
    cons_bulk_phase pc' = cons_bulk_phase (cpc k c) ->
    (forall t0 ck0 rem0, pc' = CPChunk t0 ck0 (CCIss rem0) ->
       is_scx_r (cld_AR cp) (cld_role cp k c) a = true /\
       exists rem1, cpc k c = CPChunk t0 ck0 (CCIss rem1)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_role cp k c) rest)).
  Proof.
    intros st p ppc cpc wmap k c a rest pc' Hk Hc HI Hpr Hsc Hrest Hwf' Hni' Hnd'
           Hent Hdr HarrL HarrR Hqs Hps Hbp Hiss.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    destruct (step_scalar_cons st p ppc cpc wmap k c a Hk Hc HI Hsc)
      as (st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & Eoth & Evc & Ewq & Ewps & Ewpr & Ebq & Ebp & Etch).
    split; [eapply step_some_not_err; exact Hst1|].
    intros st' Hs'; rewrite Hst1 in Hs'; injection Hs' as <-.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Evc_all : forall r0, rs_vc (es_roles st1 r0) = rs_vc (es_roles st r0))
      by (intros r0; destruct (Nat.eq_dec r0 (cld_role cp k c)) as [-> | Hne]; [exact Evc | rewrite Eoth by exact Hne; reflexivity]).
    assert (Esmem_all : forall r0, role_wgmma_smem (es_roles st1 r0) = role_wgmma_smem (es_roles st r0))
      by (intros r0; destruct (Nat.eq_dec r0 (cld_role cp k c)) as [-> | Hne]; [unfold role_wgmma_smem; rewrite Ewq, Ewps; reflexivity | rewrite Eoth by exact Hne; reflexivity]).
    exists ppc, cpc', wmap, 1.
    constructor;
      try (rewrite ?E1, ?E2, ?E3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (rewrite Nat.eqb_refl; symmetry; exact Hrest);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)); lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [exact Hwf' | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; rewrite E4 in Hw; rewrite Evc_all; apply (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [auto | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros m0 Hm0; rewrite E5; apply Hmb_oth; exact Hm0.
      + intros k0 s Hk0 Hs; rewrite E5; destruct (Hempt k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H7; exact Hr0.
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, HarrR; rewrite <- Heq |]);
            try (destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia |]);
            rewrite ?andb_false_r, ?HarrL; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; unfold cpc';
            destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            try (destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, HarrR; rewrite <- Heq |]);
            try (destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia |]);
            rewrite ?andb_false_r, ?HarrL; reflexivity.
        * intros c0 Hc0 Heq mbf Hmbf Hpf x Hx; rewrite ?E4, ?E5 in *;
            unfold cpc' in Heq; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb] in Heq;
            rewrite ?HarrL in Heq; exact (H13 _ Hc0 Heq mbf Hmbf Hpf x Hx).
        * intros c0 Hc0 Heq mbf Hmbf Hpf x Hx; rewrite ?E4, ?E5 in *;
            unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - k0) k) as [Heq1 |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb] in Heq;
            try (rewrite HarrR in Heq; rewrite <- Heq1 in Heq); exact (H14 _ Hc0 Heq mbf Hmbf Hpf x Hx).
        * intros p' cvc Hp' Hcv; destruct (H15 p' cvc Hp' Hcv) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; rewrite Evc_all; apply G1; assumption
            |split; [intros c0 Hc0 mbf Hmbf Hpf x Hx; rewrite ?E4, ?E5 in *; exact (G2 c0 Hc0 mbf Hmbf Hpf x Hx)
                    |intros c0 Hc0 mbf Hmbf Hpf x Hx; rewrite ?E4, ?E5 in *; exact (G3 c0 Hc0 mbf Hmbf Hpf x Hx)]].
      + intros k0 s Hk0 Hs; rewrite E5; destruct (Hfull k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H4; exact Hr0.
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            rewrite ?Hent; apply H16; exact Hc0.
      + intros k0 s x Hk0 Hs Hx; destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite E7; exact S1.
        * unfold slot_store_fenced, role_env; rewrite E1, E4; exact S2.
        * intros mb Hmb; rewrite E5 in Hmb; rewrite E4; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
            repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
          -- intros c0 Hc0; rewrite Esmem_all; apply P4; exact Hc0.
          -- destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               rewrite ?Hqs, ?Hps; auto.
      + intros k0 Hk0; cbv zeta; rewrite Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- rewrite Ewq, Hqs; exact C1.
          -- rewrite Ewq, Hqs; exact C2.
          -- rewrite Hps, Ewps, Ewpr; exact C3.
          -- intros s0 p0 Hs0 Hp0 mb cvc Hmb Hcv; rewrite Hent in Hp0; rewrite E5 in Hmb; rewrite Evc; exact (C4 s0 p0 Hs0 Hp0 mb cvc Hmb Hcv).
          -- intros t0 ck0 rem0 Hsub; destruct (Hiss t0 ck0 rem0 Hsub) as (Hscx & rem1 & Hc1');
               exact (Etch Hscx (C5 t0 ck0 rem1 Hc1')).
          -- intros s0 p' Hs0 Hd mb Hmb Hph x Hx; rewrite Hdr in Hd; rewrite E5 in Hmb; rewrite E4, Evc; exact (C6 s0 p' Hs0 Hd mb Hmb Hph x Hx).
          -- rewrite Hbp, Ebq, Ebp, E4, Evc; exact C7.
          -- intros x Hx; rewrite E4, Evc; exact (C8 x Hx).
        * rewrite Eoth, E4, E5 by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
            repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
        * rewrite Eoth, E4, E5 by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
            repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
        * rewrite Eoth, E4, E5 by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
            repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
      + intros b0; rewrite E6; apply Hbars.
  Qed.

  (** ** 4. Consumer [CCWait] Step ([ActMbarTryWait] on [full[k, s]]) *)

  Lemma cld_step_phase1_cons_wait : forall st p ppc cpc wmap k c t ck,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cpc k c = CPChunk t ck CCWait ->
    let r := cld_role cp k c in
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    let a := ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false in
    let rest := cons_pc_acts cp P k c (CPChunk t ck CCFence) in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c t ck Hk Hc HI Epc r g s q a rest.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf; rewrite Epc in Hcwf; destruct Hcwf as (Ht & Hck & Hto & _).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    destruct (Hfull k s Hk Hs) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    assert (Hcent_q : c_entered cp P (cpc k c) s = q)
      by (rewrite Epc; cbn [c_entered]; fold C R g; rewrite rev_of_mod_eq by (lia || reflexivity); reflexivity).
    assert (Hpf_ge : q <= mb_phase mbf) by (pose proof (Fcent c Hc) as Hfc; clear - Hcent_q Hfc; lia).
    assert (Hwf_a : act_wf st a = true)
      by (unfold a; apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
    assert (Hvis : mbar_visible_to (rs_vc (es_roles st r)) r mbf = true) by (apply Fvis; exact Hr_lt).
    destruct (Bool.eqb (Nat.odd (mb_phase mbf)) (Nat.odd q)) eqn:Epar.
    - (* Blocked: phase has same parity as q -> StepBlocked! *)
      split.
      + unfold epoch_step_outcome; rewrite Hwf_a; unfold a; cbn; rewrite Hmbf, Hvis, Epar; discriminate.
      + intros st' Hs'; unfold epoch_step in Hs'; rewrite Hwf_a in Hs'; unfold a in Hs'; cbn in Hs'; rewrite Hmbf, Hvis, Epar in Hs'; discriminate.
    - (* Ready: phase has opposite parity from q -> since q <= pf, pf >= S q! *)
      assert (Hq_lt_pf : q < mb_phase mbf).
      { destruct (Nat.eq_dec (mb_phase mbf) q) as [Heq | Hne]; [rewrite Heq, Bool.eqb_reflx in Epar; discriminate | clear - Hpf_ge Hne; lia]. }
      destruct (mb_phase mbf) as [|prev] eqn:Epf; [clear - Hq_lt_pf; lia|].
      assert (Hprev_q : prev = q).
      { destruct (Hempt k s Hk Hs) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
        destruct (Earrb c Hc) as (HpeL & _).
        assert (Hpexp_le_st : p_exp cp P (ppc k) s <= p_started cp P (ppc k) s).
        { unfold p_exp, p_started; destruct (ppc k) as [| | | | | |t0 ck0 [| | | | | |]| |];
            cbn [ppc_g ppc_past_exp ppc_past_wait andb];
            try destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb]; clear; lia. }
        pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s) as Hld.
        pose proof (c_drained_le_entered cp P Hwf Hpok (cpc k c) s Hs) as Hde.
        clear - Hq_lt_pf Epf Fpf_le HpeL Hpexp_le_st Epst Hld Hde Hcent_q; lia. }
      subst prev.
      destruct (Fcvcs q ltac:(clear - Epf; lia)) as [cvc Hcvc].
      set (rs := es_roles st r).
      set (vc' := vc_join (rs_vc rs) cvc).
      set (rs' := set_role_vc rs vc').
      set (st1 := upd_role st r rs').
      assert (Hstep : epoch_step st a = Some st1).
      { unfold epoch_step; rewrite Hwf_a; unfold a; cbn [epoch_step_core]; rewrite Hmbf, Hvis, Epf, Epar, Hcvc; reflexivity. }
      split; [eapply step_some_not_err; exact Hstep|].
      intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
      set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then CPChunk t ck CCFence else cpc k0 c0).
      assert (Evc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st1 r0) q0).
      { intros r0 q0; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
          [rewrite upd_role_same; unfold rs', vc', vc_join, set_role_vc, rs; cbn [rs_vc]; clear; lia | rewrite upd_role_other by exact Hne; clear; lia]. }
      assert (Hent' : forall s0, s0 < R -> c_entered cp P (CPChunk t ck CCFence) s0 = if s0 =? s then S q else c_entered cp P (cpc k c) s0).
      { intros s0 Hs0; rewrite Epc; cbn [c_entered]; fold C R g.
        destruct (Nat.eqb_spec s0 s) as [-> | Hne];
          [rewrite rev_of_S_same, rev_of_mod_eq by (clear - HR; lia || reflexivity); fold q; clear; lia
          |rewrite rev_of_S_other by (clear - HR Hs0 Hne; lia || exact Hne); reflexivity]. }
      exists ppc, cpc', wmap, 1.
      constructor;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
          apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          try (unfold r; rewrite Nat.eqb_refl; reflexivity);
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
          apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
          apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [cbn [cpc_wf]; repeat split; assumption | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
      + intros s0 e Hw; unfold st1 in *; cbn [es_slots upd_role] in Hw; rewrite upd_role_other by (unfold env_r; lia);
          apply (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
      + intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
        * intros k0 s0 Hk0 Hs0; destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
          assert (HarrL_eq : forall c0, c_arrL cp P (cpc' k0 c0) s0 = c_arrL cp P (cpc k0 c0) s0)
            by (intros c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Epc | | |]; reflexivity).
          assert (HarrR_eq : forall c0, c_arrR cp P (cpc' (1 - k0) c0) s0 = c_arrR cp P (cpc (1 - k0) c0) s0)
            by (intros c0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Heq, Epc | | |]; reflexivity).
          exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 Hr0; eapply mbar_visible_to_mono; [apply Evc_ge | apply H7; exact Hr0].
          -- intros c0 Hc0; rewrite HarrL_eq, HarrR_eq; apply H8; exact Hc0.
          -- rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_eq, HarrR_eq; reflexivity.
          -- intros c0 Hc0 Heq; rewrite HarrL_eq in Heq; apply H13; assumption.
          -- intros c0 Hc0 Heq; rewrite HarrR_eq in Heq; apply H14; assumption.
          -- intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [|split; [exact G2 | exact G3]].
             intros Hst0 Hpe0 q0; pose proof (G1 Hst0 Hpe0 q0) as Hg1; pose proof (Evc_ge (cld_prod cp k0) q0) as Hge; clear - Hg1 Hge; lia.
        * intros k0 s0 Hk0 Hs0; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 Hr0; eapply mbar_visible_to_mono; [apply Evc_ge | apply H4; exact Hr0].
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               try (apply H16; exact Hc0).
             rewrite Hent' by exact Hs0; destruct (Nat.eqb_spec s0 s) as [-> | Hnes];
               [rewrite Hmbf in H1; injection H1 as <-; clear - Epf; lia | apply H16; exact Hc0].
        * intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
          intros mb Hmb; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
            repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0;
               pose proof (Evc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)) as Hge; split; [exact Hc0 | split; [reflexivity | clear - Hle Hge; lia]].
          -- intros c0 Hc0; unfold st1; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne];
               [rewrite Heq, upd_role_same; unfold rs', set_role_vc, role_wgmma_smem, rs; cbn [es_slots upd_role rs_wgmma_pending_smem rs_wgmma_queue]; rewrite <- Heq; apply P4; exact Hc0
               |rewrite upd_role_other by exact Hne; apply P4; exact Hc0].
          -- unfold st1; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
             destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
             rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
             exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [rewrite Epc in Hinf; auto | auto | auto | auto].
        * intros k0 Hk0; cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hk0 Hc Hn Heq; lia);
            apply Hpq; exact Hk0.
        * intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
          -- unfold st1; rewrite upd_role_same; unfold rs'; cbn [es_mbars es_slots upd_role rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc set_role_vc].
             repeat (cbv zeta; match goal with |- _ /\ _ => split end).
             ++ rewrite Epc in C1; exact C1.
             ++ rewrite Epc in C2; exact C2.
             ++ rewrite Epc in C3; exact C3.
             ++ intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0.
                rewrite Hent' in Hp0 by exact Hs0.
                destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
                ** destruct (Nat.eq_dec p0 q) as [-> | Hneq].
                   --- rewrite Hmbf in Hmb0; injection Hmb0 as <-; rewrite Hcvc in Hcv0; injection Hcv0 as <-;
                         intros q0; unfold vc', vc_join; clear; lia.
                   --- assert (Hlt_q : p0 < c_entered cp P (cpc k c) s) by (clear - Hp0 Hneq Hcent_q; lia).
                       intros q0; pose proof (C4 s p0 Hs Hlt_q mb0 cvc0 Hmb0 Hcv0 q0) as Hc4; unfold vc', vc_join, rs, r; clear - Hc4; lia.
                ** intros q0; pose proof (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0) as Hc4; unfold vc', vc_join, rs, r; clear - Hc4; lia.
             ++ intros t0 ck0 rem0 Hsub; discriminate.
             ++ intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx;
                  replace (c_drained cp P (CPChunk t ck CCFence) s0) with (c_drained cp P (cpc k c) s0) in Hd by (rewrite Epc; reflexivity);
                  eapply slot_vc_dominated_mono; [| apply (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)]; intros q0; unfold vc', vc_join, rs, r; clear; lia.
             ++ rewrite Epc in C7; cbn [cons_bulk_phase] in C7 |- *; destruct C7 as (B1 & B2 & B3); split; [exact B1 | split; [exact B2 |]].
                intros x Hx; destruct (B3 x Hx) as (O1 & O2 & O3); cbv zeta; split; [exact O1 | split];
                  [intros wr we Hw; destruct (O2 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', vc_join, rs, r; clear - Hle; lia]
                  |intros rr re Hr; destruct (O3 rr re Hr) as [-> Hle]; split; [reflexivity | unfold vc', vc_join, rs, r; clear - Hle; lia]].
             ++ intros x Hx; destruct (C8 x Hx) as (O1 & O2 & O3 & O4); cbv zeta; split; [exact O1 | split; [| split]].
                ** intros Hw; destruct (O2 Hw) as (Hp & we & Hwe & Hle); split; [exact Hp | exists we; split; [exact Hwe | unfold vc', vc_join, rs, r; clear - Hle; lia]].
                ** intros wr we Hw; destruct (O3 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', vc_join, rs, r; clear - Hle; lia].
                ** intros rr re Hr; destruct (O4 rr re Hr) as [-> Hle]; split; [reflexivity | unfold vc', vc_join, rs, r; clear - Hle; lia].
          -- unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hc Hc0 Hcne Heq; lia);
               repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
          -- unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hk0 Hc Hc0 Hkne Heq; lia);
               repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
          -- unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hk0 Hc Hc0 Hkne Heq; lia);
               repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption.
  Qed.

  (** ** 5. Consumer [CCFence] Step ([ActWgmmaFence]) *)

  Lemma cld_step_phase1_cons_fence : forall st p ppc cpc wmap k c t ck,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cpc k c = CPChunk t ck CCFence ->
    let r := cld_role cp k c in
    let a := ActWgmmaFence r in
    let rest := cons_pc_acts cp P k c (CPChunk t ck (CCIss (cldp_cons_chunk_iss P k c t ck))) in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c t ck Hk Hc HI Epc r a rest.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf; rewrite Epc in Hcwf; destruct Hcwf as (Ht & Hck & Hto & _).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    assert (Hwf_a : act_wf st a = true)
      by (unfold a; apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
    set (rs := es_roles st r).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) []
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st r rs').
    assert (Hstep : epoch_step st a = Some st1) by (unfold epoch_step; rewrite Hwf_a; unfold a; reflexivity).
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (pc' := CPChunk t ck (CCIss (cldp_cons_chunk_iss P k c t ck))).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Evc_all : forall r0, rs_vc (es_roles st1 r0) = rs_vc (es_roles st r0))
      by (intros r0; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]).
    assert (Esmem_all : forall r0, role_wgmma_smem (es_roles st1 r0) = role_wgmma_smem (es_roles st r0))
      by (intros r0; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]).
    exists ppc, cpc', wmap, 1.
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [cbn [cpc_wf]; repeat split; try assumption; apply (cldp_Hcons_chunk_iss cp P Hpok k c t ck Hk Hc Ht Hck)
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; unfold st1; cbn [es_slots upd_role] in Hw; rewrite Evc_all; apply (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s Hk0 Hs; destruct (Hempt k0 s Hk0 Hs) as (mbe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        assert (HarrL_eq : forall c0, c_arrL cp P (cpc' k0 c0) s = c_arrL cp P (cpc k0 c0) s)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Epc | | |]; reflexivity).
        assert (HarrR_eq : forall c0, c_arrR cp P (cpc' (1 - k0) c0) s = c_arrR cp P (cpc (1 - k0) c0) s)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Heq, Epc | | |]; reflexivity).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H7; exact Hr0.
        * intros c0 Hc0; rewrite HarrL_eq, HarrR_eq; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_eq, HarrR_eq; reflexivity.
        * intros c0 Hc0 Heq; rewrite HarrL_eq in Heq; apply H13; assumption.
        * intros c0 Hc0 Heq; rewrite HarrR_eq in Heq; apply H14; assumption.
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [|split; [exact G2 | exact G3]].
          intros Hst0 Hpe0 q0; rewrite Evc_all; apply G1; assumption.
      + intros k0 s Hk0 Hs; destruct (Hfull k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H4; exact Hr0.
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [replace (c_entered cp P pc' s) with (c_entered cp P (cpc k c) s) by (rewrite Epc; reflexivity) | | |];
            apply H16; exact Hc0.
      + intros k0 s x Hk0 Hs Hx; destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
        intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
        intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
          repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
        * intros c0 Hc0; rewrite Esmem_all; apply P4; exact Hc0.
        * unfold st1; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
          destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
          rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
          exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [rewrite Epc in Hinf; destruct Hinf as [Hinf | Hinf]; [split; [exact Hc0 | split; [reflexivity | left; exact Hinf]] | discriminate] | auto | auto | auto].
      + intros k0 Hk0; cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
          apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
               repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption).
        unfold st1; rewrite upd_role_same; unfold rs', rs, r; cbn [es_mbars es_slots upd_role rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * rewrite Epc in C1; exact C1.
        * rewrite Epc in C2; exact C2.
        * rewrite Epc in C3; cbn [cons_pending_stage] in C3 |- *; destruct C3 as [Hp1' Hp2']; rewrite Hp1', Hp2'; split; constructor.
        * intros s0 p0 Hs0 Hp0; replace (c_entered cp P pc' s0) with (c_entered cp P (cpc k c) s0) in Hp0 by (rewrite Epc; reflexivity); exact (C4 s0 p0 Hs0 Hp0).
        * intros t0 ck0 rem0 _; constructor.
        * intros s0 p' Hs0 Hd; replace (c_drained cp P pc' s0) with (c_drained cp P (cpc k c) s0) in Hd by (rewrite Epc; reflexivity); exact (C6 s0 p' Hs0 Hd).
        * rewrite Epc in C7; exact C7.
        * exact C8.
  Qed.

  (** ** 6. Consumer [CCIss] Step ([ActWgmmaIssue] on stage [s] slots + [cld_AR]) *)

  Lemma cld_step_phase1_cons_iss : forall st p ppc cpc wmap k c t ck a1 r1,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cpc k c = CPChunk t ck (CCIss (a1 :: r1)) ->
    let r := cld_role cp k c in
    let rest := cons_pc_acts cp P k c (CPChunk t ck (CCIss r1)) in
    epoch_step_outcome st a1 <> StepErr /\
    (forall st', epoch_step st a1 = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c t ck a1 r1 Hk Hc HI Epc r rest.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf; rewrite Epc in Hcwf; destruct Hcwf as (Ht & Hck & Hto & Hiss).
    cbn [forallb] in Hiss; apply andb_prop in Hiss as [Ha1 Hr1].
    set (g := t * C + ck). set (s := g mod R). set (q := g / R).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    unfold cld_is_iss in Ha1; apply orb_prop in Ha1 as [Hscx | Ha1].
    { apply (cld_step_phase1_cons_sc st p ppc cpc wmap k c a1 rest (CPChunk t ck (CCIss r1)));
        try assumption; try reflexivity; try (intros ?; rewrite Epc; reflexivity); try (rewrite Epc; reflexivity); try discriminate.
      - pose proof (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hpr; rewrite Epc in Hpr; exact Hpr.
      - left; exact Hscx.
      - cbn [cpc_wf]; repeat split; assumption.
      - intros t0 ck0 rem0 Heq; injection Heq as <- <- _; split; [exact Hscx | exists (a1 :: r1); exact Epc]. }
    assert (Hiss_eq : exists smem regs, a1 = ActWgmmaIssue r smem regs /\
      forallb (fun x => nat_in_list x (map (cld_slot cp k) (cld_stage_slots cp k s))) smem = true /\
      forallb (fun rg => nat_in_list rg (cld_AR cp)) regs = true).
    { destruct a1; try discriminate.
      apply andb_prop in Ha1 as [Ha1 Hregs]; apply andb_prop in Ha1 as [Ha1 Hsmem];
        apply andb_prop in Ha1 as [Ha1 _]; apply andb_prop in Ha1 as [Er _].
      apply Nat.eqb_eq in Er; subst; fold C R g s in Hsmem; eexists _, _; auto. }
    destruct Hiss_eq as (smem & regs & -> & Hsmem & Hregs).
    (* Every slot in [smem] is [cld_slot cp k x] for some [x ∈ cld_stage_slots cp k s] *)
    assert (Hsmem_fa : Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k s)) smem).
    { rewrite Forall_forall; intros s0 Hin; rewrite forallb_forall in Hsmem; specialize (Hsmem s0 Hin).
      apply nat_in_list_true_iff, in_map_iff in Hsmem as (x & Ex & Hx); exists x; auto. }
    assert (Hregs_fa : Forall (fun rg => In rg (cld_AR cp)) regs).
    { rewrite Forall_forall; intros rg Hin; rewrite forallb_forall in Hregs; apply nat_in_list_true_iff; exact (Hregs rg Hin). }
    assert (Hwf_a : act_wf st (ActWgmmaIssue r smem regs) = true).
    { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      split; [exact Hr_lt |].
      rewrite Forall_forall in Hsmem_fa |- *; intros s0 Hin; destruct (Hsmem_fa s0 Hin) as (x & -> & Hx).
      apply cld_slot_lt; [exact Hk | exact (cld_stage_slot_lt_c k s x Hk Hs Hx)]. }
    destruct (Hcq k c Hk Hc) as (Cq1 & Cq2 & Cq3 & Cq4 & Cq5 & Cq6 & Cq7 & Cq8).
    pose proof (Cq5 t ck _ Epc) as Htched.
    assert (Hent_sq : c_entered cp P (cpc k c) s = S q)
      by (rewrite Epc; cbn [c_entered]; fold C R g; rewrite rev_of_S_same, rev_of_mod_eq by (lia || reflexivity); fold q; lia).
    pose proof (Cq4 s q Hs ltac:(lia)) as Hdom_f.
    (* Check regs_ok = true *)
    assert (Hregs_ok : forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles st r)))) regs = true).
    { rewrite forallb_forall; intros rg Hin; apply negb_true_iff, nat_in_list_false_iff; intro Ht0.
      rewrite Forall_forall in Htched, Hregs_fa; exact (Htched rg Ht0 (Hregs_fa rg Hin)). }
    (* Check smem_ok = true: full[k, s] has phase = S q and producer has NOT started revolution S q yet! *)
    destruct (Hfull k s Hk Hs) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    assert (Hpf_sq : mb_phase mbf = S q).
    { destruct (Hempt k s Hk Hs) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
      destruct (Earrb c Hc) as (HpeL & _).
      pose proof (p_exp_le_started (ppc k) s) as Hpexp_le_st.
      pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s) as Hld.
      assert (Hdr_q : c_drained cp P (cpc k c) s = q).
      { rewrite Epc; cbn [c_drained]; fold C R.
        destruct (Nat.eqb_spec ck 0) as [-> | Hck0].
        - assert (Hg0 : g = t * C) by (unfold g; clear; lia).
          unfold q, s; rewrite Hg0; rewrite rev_of_mod_eq by (clear - HR; lia || reflexivity); reflexivity.
        - assert (Hne_sp : (g - 1) mod R <> s)
            by (unfold s; replace g with (S (g - 1)) at 2 by (unfold g; clear - Hck0; lia); intro Heq; symmetry in Heq; exact (S_mod_ne (g - 1) HR Heq)).
          assert (H1 : t * C + ck - 1 = g - 1) by reflexivity; rewrite H1.
          assert (H2 : rev_of R g s = q) by (unfold q, s; rewrite rev_of_mod_eq by (clear - HR; lia || reflexivity); reflexivity).
          rewrite <- H2; replace g with (S (g - 1)) at 2 by (unfold g; clear - Hck0; lia);
            rewrite rev_of_S_other by (clear - HR Hs Hne_sp; lia || exact Hne_sp); reflexivity. }
      pose proof (Fcent c Hc) as Hfc; clear - Hfc Hent_sq Fpf_le Hpexp_le_st Epst HpeL Hld Hdr_q; lia. }
    assert (Hleg_idle : forall x, In x (cld_stage_slots cp k s) ->
      (if nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)
       then p_leg_own cp P k (ppc k) s x else p_leg_peer cp P (1 - k) (ppc (1 - k)) s x) = S q).
    { intros x Hx.
      destruct (Hempt k s Hk Hs) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
      destruct (Earrb c Hc) as (HpeL & _).
      assert (Hdr_q : c_drained cp P (cpc k c) s <= q).
      { rewrite Epc; cbn [c_drained]; fold C R; destruct (Nat.eqb_spec ck 0) as [-> | Hck0].
        - assert (Hg0 : g = t * C) by (unfold g; clear; lia).
          unfold q, s; rewrite Hg0, rev_of_mod_eq by (clear - HR; lia || reflexivity); clear; lia.
        - transitivity (rev_of R g s); [apply rev_of_mono; [clear - HR; lia | unfold g; clear - Hck0; lia]|].
          unfold q, s; rewrite rev_of_mod_eq by (clear - HR; lia || reflexivity); clear; lia. }
      pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s) as Hld.
      assert (Hpe_le_q : mb_phase mbe <= q) by (clear - HpeL Hld Hdr_q; lia).
      assert (Hpst_le : p_started cp P (ppc k) s <= S q) by (clear - Epst Hpe_le_q; lia).
      destruct (nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)) eqn:Ef.
      - apply orb_prop in Ef as [E1 | E1]; apply nat_in_list_true_iff in E1;
          [destruct (FownL x E1) as [Fl _] | destruct (FownM x E1) as [Fl _]];
          pose proof (p_leg_own_le_started k (ppc k) s x) as Hle; clear - Fl Hpf_sq Hle Hpst_le; lia.
      - (* Peer leg: check Hempt (1 - k) s! *)
        destruct (Hempt (1 - k) s ltac:(clear - Hk; lia) Hs) as (mbe' & _ & _ & _ & _ & _ & _ & _ & Earrb' & _ & _ & Epst' & _).
        destruct (Earrb' c Hc) as (_ & _ & HpeR' & _).
        replace (1 - (1 - k)) with k in HpeR' by (clear - Hk; lia).
        pose proof (c_arrR_le_drained cp P Hwf Hpok (cpc k c) s) as Hrd.
        pose proof (p_leg_peer_le_started (1 - k) (ppc (1 - k)) s x) as Hpeer_le_st.
        apply (cld_stage_slots_in_iff cp P k s x Hk) in Hx as [Hx | [Hx | Hx]];
          try (apply nat_in_list_true_iff in Hx; rewrite Hx in Ef; cbn in Ef; try rewrite orb_true_r in Ef; discriminate).
        destruct (FpeerM x Hx) as [Fp _]; clear - Fp Hpf_sq Hpeer_le_st Epst' HpeR' Hrd Hdr_q; lia. }
    destruct (Fcvcs q ltac:(clear - Hpf_sq; lia)) as [cvc Hcvc].
    pose proof (Hdom_f mbf cvc Hmbf Hcvc) as Hvc_cvc.
    assert (Hsmem_ok : forallb (fun s0 =>
      let sl := es_slots st s0 in
      proxy_async_ok (sl_proxy sl) && slot_owner_allows_wgmma (sl_owner sl) && slot_has_visible_writer (rs_vc (es_roles st r)) sl) smem = true).
    { rewrite forallb_forall; intros s0 Hin.
      rewrite Forall_forall in Hsmem_fa; destruct (Hsmem_fa s0 Hin) as (x & -> & Hx).
      destruct (Hsl k s x Hk Hs Hx) as (_ & _ & S3); destruct (S3 mbf Hmbf) as [_ S3b].
      rewrite Hleg_idle, Hpf_sq in S3b by exact Hx; destruct (S3b eq_refl) as [_ S3b1].
      destruct (S3b1 q eq_refl) as (Hprox & (e & Hwr & He_cvc) & _ & _ & Hown).
      cbv zeta; rewrite Hprox; cbn [proxy_async_ok andb].
      assert (How_ok : slot_owner_allows_wgmma (sl_owner (es_slots st (cld_slot cp k x))) = true)
        by (destruct (sl_owner (es_slots st (cld_slot cp k x))); try contradiction; reflexivity).
      rewrite How_ok; cbn [andb].
      unfold slot_has_visible_writer; rewrite Hwr; apply vc_happens_after_iff;
        pose proof (He_cvc cvc Hcvc) as H1; pose proof (Hvc_cvc env_r) as H2; unfold env_r, n, r in *; clear - H1 H2; lia. }
    set (rs := es_roles st r).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs)
                  (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st_pre := upd_role st r rs').
    set (st1 := fold_left
                  (fun acc s0 =>
                     let sl := es_slots acc s0 in
                     upd_slot acc s0
                       (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl)
                          (add_wgmma_owner r (sl_owner sl)))) smem st_pre).
    assert (Hstep : epoch_step st (ActWgmmaIssue r smem regs) = Some st1).
    { unfold epoch_step; rewrite Hwf_a; cbn [epoch_step_core]; cbv zeta in Hsmem_ok |- *; rewrite Hregs_ok, Hsmem_ok; reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    pose proof (fold_add_wgmma_owner smem st_pre r) as Hfold; fold st1 in Hfold.
    assert (Hroles_eq : es_roles st1 = es_roles st_pre) by (destruct (Hfold 0) as (_ & _ & _ & A4 & _); exact A4).
    assert (Hmbars_eq : es_mbars st1 = es_mbars st) by (destruct (Hfold 0) as (_ & _ & _ & _ & A5 & _); exact A5).
    assert (Hbars_eq : es_bars st1 = es_bars st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & A6 & _); exact A6).
    assert (Hunf_eq : es_unfenced st1 = es_unfenced st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & _ & A7 & _); exact A7).
    assert (Evc_all : forall r0, rs_vc (es_roles st1 r0) = rs_vc (es_roles st r0))
      by (intros r0; rewrite Hroles_eq; unfold st_pre; destruct (Nat.eqb_spec r0 r) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]).
    set (pc' := CPChunk t ck (CCIss r1)).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', wmap, 1.
    constructor;
      try (destruct (Hfold 0) as (A1 & A2 & A3 & _); rewrite ?A1, ?A2, ?A3;
           first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [cbn [cpc_wf]; repeat split; assumption | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; destruct (Hfold s0) as (_ & _ & _ & _ & _ & _ & _ & A8 & _); rewrite A8 in Hw; rewrite Evc_all;
        apply (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros m0 Hm0; rewrite Hmbars_eq; apply Hmb_oth; exact Hm0.
      + intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        assert (HarrL_eq : forall c0, c_arrL cp P (cpc' k0 c0) s0 = c_arrL cp P (cpc k0 c0) s0)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Epc | | |]; reflexivity).
        assert (HarrR_eq : forall c0, c_arrR cp P (cpc' (1 - k0) c0) s0 = c_arrR cp P (cpc (1 - k0) c0) s0)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Heq, Epc | | |]; reflexivity).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H7; exact Hr0.
        * intros c0 Hc0; rewrite HarrL_eq, HarrR_eq; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_eq, HarrR_eq; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite HarrL_eq in Heq;
            destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
            unfold slot_vc_dominated; rewrite A8, A9; exact (H13 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite HarrR_eq in Heq;
            destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
            unfold slot_vc_dominated; rewrite A8, A9; exact (H14 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; rewrite Evc_all; apply G1; assumption
            |split; [intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
                     unfold slot_vc_dominated; rewrite A8, A9; exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)
                    |intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
                     unfold slot_vc_dominated; rewrite A8, A9; exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)]].
      + intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H4; exact Hr0.
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [replace (c_entered cp P pc' s0) with (c_entered cp P (cpc k c) s0) by (rewrite Epc; reflexivity) | | |]; apply H16; exact Hc0.
      + (* Stage slots: slots in [smem] belong to [(k, s)], where [leg_cnt = pf = S q] and [wgmma_owner_count] adds [count_occ smem]! *)
        intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        destruct (Hfold (cld_slot cp k0 x)) as (A1 & _ & _ & _ & _ & _ & _ & A8 & A9 & A10 & A11 & A12).
        assert (Hnin_other : k0 <> k \/ s0 <> s -> ~ In (cld_slot cp k0 x) smem).
        { intros Hne Hin; rewrite Forall_forall in Hsmem_fa; destruct (Hsmem_fa _ Hin) as (x' & Ex' & Hx').
          apply cld_slot_inj in Ex'; [|exact (cld_stage_slot_lt_c k0 s0 x Hk0 Hs0 Hx) | exact (cld_stage_slot_lt_c k s x' Hk Hs Hx')].
          destruct Ex' as [-> ->]; destruct Hne as [H1 | H1]; [contradiction|].
          exact (cld_Hstage_disj _ Hwf k s0 s x' Hk Hs0 Hs H1 Hx Hx'). }
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite Hunf_eq; exact S1.
        * unfold slot_store_fenced, role_env; rewrite A1, A8, A10; exact S2.
        * intros mb Hmb; rewrite Hmbars_eq in Hmb; destruct (S3 mb Hmb) as [S3a S3b].
          destruct (Nat.eq_dec k0 k) as [-> | Hkne]; [destruct (Nat.eq_dec s0 s) as [-> | Hsne]|].
          -- (* Stage (k, s)! *)
             rewrite Hmbf in Hmb; injection Hmb as <-; rewrite Hleg_idle, Hpf_sq by exact Hx.
             split; [intro H; lia|].
             intros _; split; [intro H; discriminate|].
             intros p' Hp'; injection Hp' as <-.
             rewrite Hleg_idle, Hpf_sq in S3b by exact Hx; destruct (S3b eq_refl) as [_ S3b1].
             destruct (S3b1 q eq_refl) as (P1 & P2 & P3 & P4 & P5).
             assert (Hw0 : wgmma_owner_wf (sl_owner (es_slots st_pre (cld_slot cp k x)))).
             { unfold st_pre; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact P5; destruct P5 as (Q1 & Q2 & Q3 & _); repeat split; assumption. }
             destruct (A11 Hw0) as (Bw1 & Bw2 & Bw3 & Bw4).
             repeat (match goal with |- _ /\ _ => split end).
             ++ rewrite A10; exact P1.
             ++ rewrite A8; exact P2.
             ++ intros r0 e0 Hin; rewrite A9 in Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre.
                destruct (Nat.eqb_spec c0 c) as [-> | Hcne].
                ** fold r; rewrite upd_role_same; unfold rs', role_wgmma_smem; cbn [rs_wgmma_pending_smem rs_wgmma_queue].
                   rewrite <- app_assoc, count_occ_app, Bw2; unfold st_pre, rs, r; cbn [es_slots upd_role]; rewrite (P4 c Hc); unfold role_wgmma_smem; clear; lia.
                ** assert (Hrne : cld_role cp k c0 <> r) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hc Hc0 Hcne Heq; lia).
                   rewrite upd_role_other by exact Hrne; rewrite Bw3 by exact Hrne; exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st1 (cld_slot cp k x))); try exact Bw1.
                destruct Bw1 as (Q1 & Q2 & Q3); repeat split; try assumption.
                apply (Bw4 (fun r0 => exists c0, c0 < cld_n_cons cp /\ r0 = cld_role cp k c0 /\
                  (In s (cons_queued_stages cp P (cpc' k c0)) \/ cons_pending_stage cp P (cpc' k c0) = Some s))).
                ** exists c; split; [exact Hc | split; [reflexivity | right; unfold cpc'; rewrite !Nat.eqb_refl; reflexivity]].
                ** unfold st_pre; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact I.
                   destruct P5 as (_ & _ & _ & Q4); rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin;
                     destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf); exists c0; unfold cpc';
                     destruct (Nat.eqb_spec c0 c) as [-> |]; rewrite ?Nat.eqb_refl; cbn [andb]; [rewrite Epc in Hinf |]; auto.
          -- (* Other stage (k, s0 <> s): NOT in smem! *)
             assert (Hni0 : ~ In (cld_slot cp k x) smem) by (apply Hnin_other; right; exact Hsne).
             rewrite A12 by exact Hni0; unfold st_pre; cbn [es_slots upd_role].
             split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre; destruct (Nat.eqb_spec c0 c) as [-> | Hcne].
                ** fold r; rewrite upd_role_same; unfold rs', rs, r, role_wgmma_smem; cbn [rs_wgmma_pending_smem rs_wgmma_queue].
                   rewrite <- app_assoc, count_occ_app, (proj1 (count_occ_not_In Nat.eq_dec smem _) Hni0); exact (P4 c Hc).
                ** rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf);
                  exists c0; unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> |]; rewrite ?Nat.eqb_refl; cbn [andb];
                  [rewrite Epc in Hinf |]; auto.
          -- (* Other CTA (k0 <> k): NOT in smem! *)
             assert (Hni0 : ~ In (cld_slot cp k0 x) smem) by (apply Hnin_other; left; exact Hkne).
             rewrite A12 by exact Hni0; unfold st_pre; cbn [es_slots upd_role].
             split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre;
                  rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf);
                  exists c0; unfold cpc'; rewrite (proj2 (Nat.eqb_neq k0 k) Hkne); auto.
      + intros k0 Hk0; cbv zeta; rewrite Hroles_eq; unfold st_pre;
          rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hni_bulk : forall y, In y (cld_bulk_slots cp c0) -> ~ In (cld_slot cp k0 y) smem).
        { intros y Hy Hin; rewrite Forall_forall in Hsmem_fa; destruct (Hsmem_fa _ Hin) as (x' & Ex' & Hx').
          exact (cld_bulk_slot_ne_stage cp P Hwf Hpok k0 c0 k s y x' Hk Hs Hc0 Hy Hx' Ex'). }
        assert (Hni_carry : forall y, In y (cld_carry_slots cp c0) -> ~ In (cld_slot cp k0 y) smem).
        { intros y Hy Hin; rewrite Forall_forall in Hsmem_fa; destruct (Hsmem_fa _ Hin) as (x' & Ex' & Hx').
          exact (cld_carry_slot_ne_stage cp P Hwf Hpok k0 c0 k s y x' Hk Hs Hc0 Hy Hx' Ex'). }
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_same; unfold rs', rs, r;
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- rewrite Epc in C1; exact C1.
          -- rewrite Epc in C2; exact C2.
          -- rewrite Epc in C3; cbn [cons_pending_stage] in C3 |- *; destruct C3 as [Cs Cr];
               split; [apply Forall_app; split; assumption | apply Forall_app; split; assumption].
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0;
               replace (c_entered cp P pc' s0) with (c_entered cp P (cpc k c) s0) in Hp0 by (rewrite Epc; reflexivity);
               rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0).
          -- intros t0 ck0 rem0 Hsub; injection Hsub as <- <- _; exact Htched.
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               replace (c_drained cp P pc' s0) with (c_drained cp P (cpc k c) s0) in Hd by (rewrite Epc; reflexivity);
               destruct (Hfold (cld_slot cp k x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
               unfold slot_vc_dominated; rewrite A8, A9; exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- rewrite Epc in C7; cbn [cons_bulk_phase] in C7 |- *; destruct C7 as (B1 & B2 & B3); split; [exact B1 | split; [exact B2 |]].
             intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy).
          -- intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
               unfold slot_vc_dominated; rewrite A8, A9; exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
               unfold slot_vc_dominated; rewrite A8, A9; exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & A9 & _);
               unfold slot_vc_dominated; rewrite A8, A9; exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
      + intros b0; rewrite Hbars_eq; apply Hbars.
  Qed.

  (** ** 7. Consumer [CCComm] Step ([ActWgmmaCommit]) *)

  Lemma cld_step_phase1_cons_comm : forall st p ppc cpc wmap k c t ck,
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cpc k c = CPChunk t ck CCComm ->
    let r := cld_role cp k c in
    let a := ActWgmmaCommit r in
    let rest := cons_pc_acts cp P k c (CPChunk t ck (CCMid (cldp_cons_chunk_mid P k c t ck))) in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c t ck Hk Hc HI Epc r a rest.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf; rewrite Epc in Hcwf; destruct Hcwf as (Ht & Hck & Hto & _).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    assert (Hwf_a : act_wf st a = true)
      by (unfold a; apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
    set (rs := es_roles st r).
    set (grp := mk_wgmma_group (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs ++ [grp]) [] [] (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st r rs').
    assert (Hstep : epoch_step st a = Some st1) by (unfold epoch_step; rewrite Hwf_a; unfold a; reflexivity).
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (pc' := CPChunk t ck (CCMid (cldp_cons_chunk_mid P k c t ck))).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Evc_all : forall r0, rs_vc (es_roles st1 r0) = rs_vc (es_roles st r0))
      by (intros r0; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]).
    assert (Ecnt_smem : forall r0 s0, count_occ Nat.eq_dec (role_wgmma_smem (es_roles st1 r0)) s0 = count_occ Nat.eq_dec (role_wgmma_smem (es_roles st r0)) s0).
    { intros r0 s0; unfold st1; destruct (Nat.eqb_spec r0 r) as [-> | Hne]; [|rewrite upd_role_other by exact Hne; reflexivity].
      rewrite upd_role_same; unfold rs', role_wgmma_smem, grp, rs; cbn [rs_wgmma_pending_smem rs_wgmma_queue app].
      rewrite map_app, concat_app, count_occ_app, count_occ_app; cbn [map concat wg_smem_slots app]; rewrite app_nil_r; clear; lia. }
    exists ppc, cpc', wmap, 1.
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [cbn [cpc_wf]; repeat split; try assumption; apply (cldp_Hcons_chunk_mid cp P Hpok k c t ck Hk Hc Ht Hck)
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; unfold st1; cbn [es_slots upd_role] in Hw; rewrite Evc_all; apply (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hmb_oth; try exact Hbars.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [split; [reflexivity | discriminate] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros k0 s Hk0 Hs; destruct (Hempt k0 s Hk0 Hs) as (mbe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        assert (HarrL_eq : forall c0, c_arrL cp P (cpc' k0 c0) s = c_arrL cp P (cpc k0 c0) s)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Epc | | |]; reflexivity).
        assert (HarrR_eq : forall c0, c_arrR cp P (cpc' (1 - k0) c0) s = c_arrR cp P (cpc (1 - k0) c0) s)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Heq, Epc | | |]; reflexivity).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H7; exact Hr0.
        * intros c0 Hc0; rewrite HarrL_eq, HarrR_eq; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_eq, HarrR_eq; reflexivity.
        * intros c0 Hc0 Heq; rewrite HarrL_eq in Heq; apply H13; assumption.
        * intros c0 Hc0 Heq; rewrite HarrR_eq in Heq; apply H14; assumption.
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [|split; [exact G2 | exact G3]].
          intros Hst0 Hpe0 q0; rewrite Evc_all; apply G1; assumption.
      + intros k0 s Hk0 Hs; destruct (Hfull k0 s Hk0 Hs) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; rewrite Evc_all; apply H4; exact Hr0.
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [replace (c_entered cp P pc' s) with (c_entered cp P (cpc k c) s) by (rewrite Epc; reflexivity) | | |]; apply H16; exact Hc0.
      + intros k0 s x Hk0 Hs Hx; destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb; destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
        intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
        intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
          repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Evc_all; auto.
        * intros c0 Hc0; rewrite Ecnt_smem; apply P4; exact Hc0.
        * unfold st1; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
          destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
          rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
          exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            try auto.
          rewrite Epc in Hinf; unfold pc'; cbn [cons_queued_stages cons_pending_stage] in Hinf |- *.
          destruct (ck =? 0); cbn [In] in Hinf |- *; repeat split; try assumption; try reflexivity; [left; destruct Hinf as [[] | H1]; injection H1 as <-; left; reflexivity
            |left; destruct Hinf as [[<- | []] | H1]; [left; reflexivity | injection H1 as <-; right; left; reflexivity]].
      + intros k0 Hk0; cbv zeta; unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
          apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (unfold st1; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
               repeat (cbv zeta; match goal with |- _ /\ _ => split end); assumption).
        unfold st1; rewrite upd_role_same; unfold rs', rs, r; cbn [es_mbars es_slots upd_role rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
        rewrite Epc in C1, C2, C3, C7; cbn [cons_queued_stages cons_pending_stage cons_bulk_phase] in C1, C2, C3, C7.
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold pc'; cbn [cons_queued_stages]; rewrite length_app, C1; destruct (ck =? 0); reflexivity.
        * unfold pc'; cbn [cons_queued_stages]; replace (if ck =? 0 then [(t * cldp_C P + ck) mod cld_R cp] else [(t * cldp_C P + ck - 1) mod cld_R cp; (t * cldp_C P + ck) mod cld_R cp])
            with ((if ck =? 0 then [] else [(t * cldp_C P + ck - 1) mod cld_R cp]) ++ [(t * cldp_C P + ck) mod cld_R cp]) by (destruct (ck =? 0); reflexivity).
          apply Forall2_app; [exact C2 | constructor; [exact C3 | constructor]].
        * split; reflexivity.
        * intros s0 p0 Hs0 Hp0; replace (c_entered cp P pc' s0) with (c_entered cp P (cpc k c) s0) in Hp0 by (rewrite Epc; reflexivity); exact (C4 s0 p0 Hs0 Hp0).
        * intros t0 ck0 rem0 Hsub; discriminate.
        * intros s0 p' Hs0 Hd; replace (c_drained cp P pc' s0) with (c_drained cp P (cpc k c) s0) in Hd by (rewrite Epc; reflexivity); exact (C6 s0 p' Hs0 Hd).
        * exact C7.
        * exact C8.
  Qed.

  (** ** 8. Consumer [CCPipeWait] / [CCDrainWait] Step ([ActWgmmaWait]) *)

  Lemma cld_step_phase1_cons_wwait : forall st p ppc cpc wmap k c t ck (is_drain : bool),
    k < 2 -> c < cld_n_cons cp ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cpc k c = CPChunk t ck (if is_drain then CCDrainWait else CCPipeWait) ->
    let r := cld_role cp k c in
    let keep := if is_drain then 0 else 1 in
    let pc' := CPChunk t ck (if is_drain then CCDrainArrL else CCPipeArrL) in
    let a := ActWgmmaWait r keep in
    let rest := cons_pc_acts cp P k c pc' in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c t ck is_drain Hk Hc HI Epc r keep pc' a rest.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf; rewrite Epc in Hcwf; destruct Hcwf as (Ht & Hck & Hto & Hsub).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    assert (Hwf_a : act_wf st a = true)
      by (unfold a; apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact Hr_lt).
    set (g := t * C + ck).
    set (g_ret := if is_drain then g else g - 1).
    set (s_ret := g_ret mod R).
    set (q_ret := g_ret / R).
    assert (Hs_ret : s_ret < R) by (unfold s_ret; apply Nat.mod_upper_bound; lia).
    assert (Hck_cond : if is_drain then ck = C - 1 else 0 < ck) by (destruct is_drain; exact Hsub).
    destruct (Hcq k c Hk Hc) as (Cq1 & Cq2 & Cq3 & Cq4 & Cq5 & Cq6 & Cq7 & Cq8).
    rewrite Epc in Cq1, Cq2, Cq3.
    (* Analyze rs_wgmma_queue (es_roles st r) *)
    set (rs := es_roles st r).
    assert (Hq_shape : exists grp_ret kept_q,
      rs_wgmma_queue rs = grp_ret :: kept_q /\
      length (rs_wgmma_queue rs) - keep = 1 /\
      firstn (length (rs_wgmma_queue rs) - keep) (rs_wgmma_queue rs) = [grp_ret] /\
      skipn (length (rs_wgmma_queue rs) - keep) (rs_wgmma_queue rs) = kept_q /\
      Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k s_ret)) (wg_smem_slots grp_ret) /\
      Forall (fun rg => In rg (cld_AR cp)) (wg_regs grp_ret) /\
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k stg)) (wg_smem_slots grp) /\
        Forall (fun rg => In rg (cld_AR cp)) (wg_regs grp)) kept_q (cons_queued_stages cp P pc')).
    { fold r rs in Cq1, Cq2; destruct is_drain; cbn [cons_queued_stages] in Cq1, Cq2; unfold keep, pc', s_ret, g_ret, g; fold C R.
      - destruct (rs_wgmma_queue rs) as [|g0 [|? ?]] eqn:Eq; cbn [length] in Cq1; try (clear - Cq1; lia).
        inversion Cq2 as [|? ? ? ? [Hg0 Hr0] _]; subst.
        exists g0, []; repeat split; try assumption; try constructor; reflexivity.
      - rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(clear - Hck_cond; lia)) in Cq1, Cq2.
        destruct (rs_wgmma_queue rs) as [|g0 [|g1 [|? ?]]] eqn:Eq; cbn [length] in Cq1; try (clear - Cq1; lia).
        inversion Cq2 as [|? ? ? ? [Hg0 Hr0] Htl]; subst; inversion Htl as [|? ? ? ? H1 _]; subst.
        exists g0, [g1]; repeat split; try assumption; reflexivity. }
    destruct Hq_shape as (grp_ret & kept_q & Eq_rs & Hrn & Hfn & Hsk & Hret_smem & Hret_regs & Hkept_fa2).
    assert (Hret_concat : concat (map wg_smem_slots (firstn (length (rs_wgmma_queue rs) - keep) (rs_wgmma_queue rs))) = wg_smem_slots grp_ret)
      by (rewrite Hfn; cbn; rewrite app_nil_r; reflexivity).
    set (vc' := vc_inc r (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) kept_q
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st_pre := upd_role st r rs').
    set (st1 := fold_left
                  (fun acc s0 =>
                     let sl := es_slots acc s0 in
                     upd_slot acc s0
                       (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl))
                          (sl_proxy sl) (release_wgmma_owner r (sl_owner sl))))
                  (wg_smem_slots grp_ret) st_pre).
    assert (Hstep : epoch_step st a = Some st1).
    { unfold epoch_step; rewrite Hwf_a; unfold a; cbn [epoch_step_core]; cbv zeta; fold rs; rewrite Hret_concat, Hsk; reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    pose proof (fold_release_wgmma_owner (wg_smem_slots grp_ret) st_pre r (vc' r)) as Hfold; fold st1 in Hfold.
    assert (Hroles_eq : es_roles st1 = es_roles st_pre) by (destruct (Hfold 0) as (_ & _ & _ & A4 & _); exact A4).
    assert (Hmbars_eq : es_mbars st1 = es_mbars st) by (destruct (Hfold 0) as (_ & _ & _ & _ & A5 & _); exact A5).
    assert (Hbars_eq : es_bars st1 = es_bars st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & A6 & _); exact A6).
    assert (Hunf_eq : es_unfenced st1 = es_unfenced st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & _ & A7 & _); exact A7).
    assert (Evc_ge : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st1 r0) q0).
    { intros r0 q0; rewrite Hroles_eq; unfold st_pre; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
        [rewrite upd_role_same; unfold rs', vc', vc_inc, rs; cbn [rs_vc]; destruct (Nat.eqb_spec q0 r) as [-> |]; clear; lia | rewrite upd_role_other by exact Hne; clear; lia]. }
    assert (Hvc_r_inc : rs_vc (es_roles st1 r) r = vc' r)
      by (rewrite Hroles_eq; unfold st_pre; rewrite upd_role_same; reflexivity).
    (* Check c_drained delta: ONLY stage [s_ret] increments from [q_ret] to [S q_ret]! *)
    assert (Hdr_delta : forall s0, s0 < R ->
      c_drained cp P pc' s0 = if s0 =? s_ret then S q_ret else c_drained cp P (cpc k c) s0).
    { intros s0 Hs0; rewrite Epc; destruct is_drain; unfold pc', s_ret, q_ret, g_ret, g; cbn [c_drained]; fold C R.
      - destruct (Nat.eqb_spec s0 ((t * C + ck) mod R)) as [-> | Hne];
          [rewrite rev_of_S_same, rev_of_mod_eq by (lia || reflexivity); lia
          |rewrite rev_of_S_other by (lia || exact Hne); reflexivity].
      - rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)).
        replace (t * C + ck) with (S (t * C + ck - 1)) at 1 by lia.
        destruct (Nat.eqb_spec s0 ((t * C + ck - 1) mod R)) as [-> | Hne];
          [rewrite rev_of_S_same, rev_of_mod_eq by (lia || reflexivity); lia
          |rewrite rev_of_S_other by (lia || exact Hne); reflexivity]. }
    assert (Hni_other_stg : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      (k0 <> k \/ s0 <> s_ret) -> ~ In (cld_slot cp k0 x) (wg_smem_slots grp_ret)).
    { intros k0 s0 x Hk0 Hs0 Hx Hne Hin; rewrite Forall_forall in Hret_smem; destruct (Hret_smem _ Hin) as (x' & Ex' & Hx').
      apply cld_slot_inj in Ex'; [|exact (cld_stage_slot_lt_c k0 s0 x Hk0 Hs0 Hx) | exact (cld_stage_slot_lt_c k s_ret x' Hk Hs_ret Hx')].
      destruct Ex' as [-> ->]; destruct Hne as [H1 | H1]; [contradiction|].
      exact (cld_Hstage_disj _ Hwf k s0 s_ret x' Hk Hs0 Hs_ret H1 Hx Hx'). }
    (* Key fact: for stage [s_ret], after removing [grp_ret], consumer [r] has ZERO remaining occurrences of any slot of [(k, s_ret)]! *)
    assert (Hkept_disj : forall x, In x (cld_stage_slots cp k s_ret) ->
      count_occ Nat.eq_dec (role_wgmma_smem rs') (cld_slot cp k x) = 0).
    { intros x Hx; apply count_occ_not_In; intro Hin.
      unfold rs', role_wgmma_smem in Hin; cbn [rs_wgmma_pending_smem rs_wgmma_queue] in Hin.
      assert (Hp0 : rs_wgmma_pending_smem rs = []) by (destruct is_drain; destruct Cq3 as [H1 _]; exact H1).
      rewrite Hp0 in Hin; cbn [app] in Hin.
      apply in_concat in Hin as (sls & Hsls & Hins); apply in_map_iff in Hsls as (grp & <- & Hgrp).
      unfold pc' in Hkept_fa2; destruct is_drain; cbn [cons_queued_stages] in Hkept_fa2;
        [destruct kept_q; [exact Hgrp | inversion Hkept_fa2]|].
      destruct kept_q as [|g1 [|? ?]]; try (inversion Hkept_fa2; fail);
        [inversion Hkept_fa2 as [|? ? ? ? [Hg1 _] Htl1]; subst; inversion Htl1; subst|];
        try (inversion Hkept_fa2 as [|? ? ? ? _ Htl1]; inversion Htl1).
      destruct Hgrp as [-> | []]; rewrite Forall_forall in Hg1; destruct (Hg1 _ Hins) as (x' & Ex' & Hx').
      assert (Hstg_lt : (t * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      apply cld_slot_inj in Ex'; [|exact (cld_stage_slot_lt_c k s_ret x Hk Hs_ret Hx) | exact (cld_stage_slot_lt_c k ((t * C + ck) mod R) x' Hk Hstg_lt Hx')].
      destruct Ex' as [_ <-].
      assert (Hne_s : (t * C + ck) mod R <> s_ret)
        by (unfold s_ret, g_ret, g; fold C R; replace (t * C + ck) with (S (t * C + ck - 1)) at 1 by (clear - Hck_cond; lia); apply S_mod_ne; exact HR).
      exact (cld_Hstage_disj _ Hwf k ((t * C + ck) mod R) s_ret x Hk Hstg_lt Hs_ret Hne_s Hx' Hx). }
    (* Also show [full[k, s_ret]] has phase = S q_ret and [leg_cnt = S q_ret] (so stage [s_ret] is NOT OwnerTma)! *)
    destruct (Hfull k s_ret Hk Hs_ret) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    assert (Hpf_sq : mb_phase mbf = S q_ret).
    { assert (Hent_sq : c_entered cp P (cpc k c) s_ret = S q_ret).
      { rewrite Epc; destruct is_drain; cbn [c_entered]; unfold s_ret, q_ret, g_ret, g; fold C R.
        - rewrite rev_of_S_same, rev_of_mod_eq by (clear - HR; lia || reflexivity); clear; lia.
        - replace (S (t * C + ck)) with (S (S (t * C + ck - 1))) by (clear - Hck_cond; lia).
          assert (Hne_s : (S (t * C + ck - 1)) mod R <> (t * C + ck - 1) mod R) by (apply S_mod_ne; exact HR).
          rewrite rev_of_S_other, rev_of_S_same, rev_of_mod_eq by (clear - HR Hs_ret Hne_s; unfold s_ret, g_ret, g in *; lia || exact Hne_s || reflexivity); clear; lia. }
      assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret).
      { rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
          [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(clear - Hck_cond; lia))];
          rewrite rev_of_mod_eq by (clear - HR; lia || reflexivity); reflexivity. }
      destruct (Hempt k s_ret Hk Hs_ret) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
      destruct (Earrb c Hc) as (HpeL & _).
      pose proof (p_exp_le_started (ppc k) s_ret) as Hpexp_le_st.
      pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s_ret) as Hld.
      pose proof (Fcent c Hc) as Hfc; clear - Hfc Hent_sq Fpf_le Hpexp_le_st Epst HpeL Hld Hdr_q; lia. }
    assert (Hleg_idle : forall x, In x (cld_stage_slots cp k s_ret) ->
      (if nat_in_list x (cld_local_slots cp k s_ret) || nat_in_list x (cld_mc_slots cp k s_ret)
       then p_leg_own cp P k (ppc k) s_ret x else p_leg_peer cp P (1 - k) (ppc (1 - k)) s_ret x) = S q_ret).
    { intros x Hx.
      assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret)
        by (rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
            [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(clear - Hck_cond; lia))]; rewrite rev_of_mod_eq by (clear - HR; lia || reflexivity); reflexivity).
      destruct (Hempt k s_ret Hk Hs_ret) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
      destruct (Earrb c Hc) as (HpeL & _); pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s_ret) as Hld.
      destruct (nat_in_list x (cld_local_slots cp k s_ret) || nat_in_list x (cld_mc_slots cp k s_ret)) eqn:Ef.
      - apply orb_prop in Ef as [E1 | E1]; apply nat_in_list_true_iff in E1;
          [destruct (FownL x E1) as [Fl _] | destruct (FownM x E1) as [Fl _]];
          pose proof (p_leg_own_le_started k (ppc k) s_ret x) as Hle; clear - Fl Hpf_sq Hle Epst HpeL Hld Hdr_q; lia.
      - destruct (Hempt (1 - k) s_ret ltac:(clear - Hk; lia) Hs_ret) as (mbe' & _ & _ & _ & _ & _ & _ & _ & Earrb' & _ & _ & Epst' & _).
        destruct (Earrb' c Hc) as (_ & _ & HpeR' & _); replace (1 - (1 - k)) with k in HpeR' by (clear - Hk; lia).
        pose proof (c_arrR_le_drained cp P Hwf Hpok (cpc k c) s_ret) as Hrd.
        pose proof (p_leg_peer_le_started (1 - k) (ppc (1 - k)) s_ret x) as Hle.
        apply (cld_stage_slots_in_iff cp P k s_ret x Hk) in Hx as [Hx | [Hx | Hx]];
          try (apply nat_in_list_true_iff in Hx; rewrite Hx in Ef; cbn in Ef; try rewrite orb_true_r in Ef; discriminate).
        destruct (FpeerM x Hx) as [Fp _]; clear - Fp Hpf_sq Hle Epst' HpeR' Hrd Hdr_q; lia. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', wmap, 1.
    constructor;
      try (destruct (Hfold 0) as (A1 & A2 & A3 & _); rewrite ?A1, ?A2, ?A3;
           first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI); try lia.
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        try (unfold r; rewrite Nat.eqb_refl; reflexivity);
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
        [unfold pc'; destruct is_drain; cbn [cpc_wf]; repeat split; assumption
        |apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
    - intros s0 e Hw; destruct (Hfold s0) as (_ & _ & _ & _ & _ & _ & _ & A8 & _); rewrite A8 in Hw;
        unfold st_pre in Hw; cbn [es_slots upd_role] in Hw;
        pose proof (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw) as H1; pose proof (Evc_ge env_r env_r) as H2; unfold env_r, n in *; clear - H1 H2; lia.
    - intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [unfold pc'; destruct is_drain; (split; [reflexivity | discriminate]) | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
      + intros m0 Hm0; rewrite Hmbars_eq; apply Hmb_oth; exact Hm0.
      + intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
        assert (HarrL_eq : forall c0, c_arrL cp P (cpc' k0 c0) s0 = c_arrL cp P (cpc k0 c0) s0)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Epc; destruct is_drain | | |]; reflexivity).
        assert (HarrR_eq : forall c0, c_arrR cp P (cpc' (1 - k0) c0) s0 = c_arrR cp P (cpc (1 - k0) c0) s0)
          by (intros c0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [rewrite Heq, Epc; destruct is_drain | | |]; reflexivity).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [apply Evc_ge | apply H7; exact Hr0].
        * intros c0 Hc0; rewrite HarrL_eq, HarrR_eq; apply H8; exact Hc0.
        * rewrite H9; apply sum_cons_ext; intros c0 _; rewrite HarrL_eq, HarrR_eq; reflexivity.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite HarrL_eq in Heq.
          destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _).
          destruct (H13 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|].
          intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (Hsm & Er & _)]; [exact (Dr e0 H1')|].
          (* Impossible: if [r = cld_role cp k0 c0], then [k0 = k /\ c0 = c] AND [s0 = s_ret],
             contradicting [c_arrL (cpc k c) s_ret = S pe = S q_ret] since [c_arrL <= c_drained = q_ret]! *)
          exfalso. apply cld_role_inj in Er; [|unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia]; destruct Er as [-> ->].
          assert (Hs0_eq : s0 = s_ret)
            by (destruct (Nat.eq_dec s0 s_ret) as [-> | Hsne]; [reflexivity | exfalso; exact (Hni_other_stg k s0 x Hk Hs0 Hx (or_intror Hsne) Hsm)]).
          subst s0; rewrite Hmbf in Hmbf0; injection Hmbf0 as <-.
          assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret)
            by (rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
                [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia))]; rewrite rev_of_mod_eq by (lia || reflexivity); reflexivity).
          pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s_ret); lia.
        * intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite HarrR_eq in Heq.
          destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _).
          destruct (H14 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|].
          intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (Hsm & Er & _)]; [exact (Dr e0 H1')|].
          exfalso. apply cld_role_inj in Er; [|unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia]; destruct Er as [Ek ->].
          assert (Hs0_eq : s0 = s_ret)
            by (destruct (Nat.eq_dec s0 s_ret) as [-> | Hsne]; [reflexivity | exfalso; rewrite Ek in Hsm, Hx; exact (Hni_other_stg k s0 x Hk Hs0 Hx (or_intror Hsne) Hsm)]).
          subst s0; rewrite Ek in Hmbf0, Heq; rewrite Hmbf in Hmbf0; injection Hmbf0 as <-.
          assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret)
            by (rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
                [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia))]; rewrite rev_of_mod_eq by (lia || reflexivity); reflexivity).
          pose proof (c_arrR_le_drained cp P Hwf Hpok (cpc k c) s_ret); lia.
        * intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
            [intros Hst0 Hpe0 q0; pose proof (G1 Hst0 Hpe0 q0); pose proof (Evc_ge (cld_prod cp k0) q0); lia | split].
          -- intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _).
             destruct (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|].
             intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (Hsm & Er & _)]; [exact (Dr e0 H1')|].
             exfalso. apply cld_role_inj in Er; [|unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia]; destruct Er as [-> ->].
             assert (Hs0_eq : s0 = s_ret)
               by (destruct (Nat.eq_dec s0 s_ret) as [-> | Hsne]; [reflexivity | exfalso; exact (Hni_other_stg k s0 x Hk Hs0 Hx (or_intror Hsne) Hsm)]).
             subst s0; rewrite Hmbf in Hmbf0; injection Hmbf0 as <-.
             destruct (H8 c Hc) as (HpeL & _).
             assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret)
               by (rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
                   [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia))]; rewrite rev_of_mod_eq by (lia || reflexivity); reflexivity).
             pose proof (c_arrL_le_drained cp P Hwf Hpok (cpc k c) s_ret); lia.
          -- intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _).
             destruct (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|].
             intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (Hsm & Er & _)]; [exact (Dr e0 H1')|].
             exfalso. apply cld_role_inj in Er; [|unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia]; destruct Er as [Ek ->].
             assert (Hs0_eq : s0 = s_ret)
               by (destruct (Nat.eq_dec s0 s_ret) as [-> | Hsne]; [reflexivity | exfalso; rewrite Ek in Hsm, Hx; exact (Hni_other_stg k s0 x Hk Hs0 Hx (or_intror Hsne) Hsm)]).
             subst s0; rewrite Ek in Hmbf0; rewrite Hmbf in Hmbf0; injection Hmbf0 as <-.
             destruct (H8 c Hc) as (_ & _ & HpeR & _); rewrite Ek in HpeR.
             assert (Hdr_q : c_drained cp P (cpc k c) s_ret = q_ret)
               by (rewrite Epc; destruct is_drain; cbn [c_drained]; unfold s_ret, q_ret, g_ret, g; fold C R;
                   [|rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia))]; rewrite rev_of_mod_eq by (lia || reflexivity); reflexivity).
             pose proof (c_arrR_le_drained cp P Hwf Hpok (cpc k c) s_ret); lia.
      + (* Full mbarriers *)
        intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r0 Hr0; eapply mbar_visible_to_mono; [apply Evc_ge | apply H4; exact Hr0].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [replace (c_entered cp P pc' s0) with (c_entered cp P (cpc k c) s0) by (rewrite Epc; unfold pc'; destruct is_drain; reflexivity) | | |]; apply H16; exact Hc0.
      + (* Stage slots *)
        intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        destruct (Hfold (cld_slot cp k0 x)) as (A1 & _ & _ & _ & _ & _ & _ & A8 & A9 & A10 & A11 & A12).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite Hunf_eq; exact S1.
        * unfold slot_store_fenced, role_env; rewrite A1, A8, A9; exact S2.
        * intros mb Hmb; rewrite Hmbars_eq in Hmb; destruct (S3 mb Hmb) as [S3a S3b].
          destruct (Nat.eq_dec k0 k) as [-> | Hkne]; [destruct (Nat.eq_dec s0 s_ret) as [-> | Hsne]|].
          -- (* Stage (k, s_ret)! *)
             rewrite Hmbf in Hmb; injection Hmb as <-; rewrite Hleg_idle, Hpf_sq by exact Hx.
             split; [intro H; lia|].
             intros _; split; [intro H; discriminate|].
             intros p' Hp'; injection Hp' as <-.
             rewrite Hleg_idle, Hpf_sq in S3b by exact Hx; destruct (S3b eq_refl) as [_ S3b1].
             destruct (S3b1 q_ret eq_refl) as (P1 & P2 & P3 & P4 & P5).
             assert (Hw0 : wgmma_owner_wf (sl_owner (es_slots st_pre (cld_slot cp k x)))).
             { unfold st_pre; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact P5; destruct P5 as (Q1 & Q2 & Q3 & _); repeat split; assumption. }
             destruct (A11 Hw0) as (Bw1 & Bw2 & Bw3 & Bw4).
             repeat (match goal with |- _ /\ _ => split end).
             ++ rewrite A9; exact P1.
             ++ rewrite A8; exact P2.
             ++ intros r0 e0 Hin; destruct (A10 r0 e0 Hin) as [H1' | (_ & -> & [Hle | (e' & He' & Hle)])].
                ** destruct (P3 r0 e0 H1') as (c0 & Hc0 & -> & Hle); exists c0;
                     pose proof (Evc_ge (cld_role cp k c0) (cld_role cp k c0)); split; [exact Hc0 | split; [reflexivity | lia]].
                ** exists c; split; [exact Hc | split; [reflexivity | rewrite Hvc_r_inc; lia]].
                ** destruct (P3 r e' He') as (c0 & Hc0 & Ec0 & Hle'); exists c; split; [exact Hc | split; [reflexivity | pose proof (Evc_ge r r) as Hge; unfold r in *; clear - Hle Hle' Hge; lia]].
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre.
                destruct (Nat.eqb_spec c0 c) as [-> | Hcne].
                ** fold r; rewrite upd_role_same, Bw2; unfold st_pre; cbn [es_slots upd_role]; unfold r; rewrite (P4 c Hc);
                     unfold rs', role_wgmma_smem; cbn [rs_wgmma_pending_smem rs_wgmma_queue];
                     fold r rs; rewrite Eq_rs; cbn [map concat]; rewrite !count_occ_app; clear; lia.
                ** assert (Hrne : cld_role cp k c0 <> r) by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hc Hc0 Hcne Heq; lia).
                   rewrite upd_role_other by exact Hrne; rewrite Bw3 by exact Hrne; exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st1 (cld_slot cp k x))) eqn:Eo1; try exact Bw1.
                destruct Bw1 as (Q1 & Q2 & Q3); repeat split; try assumption.
                (* Every remaining reader r0 in rds must be <> r (since wgmma_owner_count r = count_occ rs' = 0)! *)
                assert (Hr_not_in : ~ In r (map fst readers)).
                { apply (wgmma_owner_count_zero_notin r readers Q2 Q3).
                  rewrite Bw2; unfold st_pre; cbn [es_slots upd_role]; unfold r; rewrite (P4 c Hc); pose proof (Hkept_disj x Hx) as Hkd;
                    unfold rs', role_wgmma_smem in Hkd |- *; cbn [rs_wgmma_pending_smem rs_wgmma_queue] in Hkd |- *;
                    fold r rs; rewrite Eq_rs; cbn [map concat]; rewrite !count_occ_app in *; clear - Hkd; lia. }
                assert (Hfa_old : Forall (fun '(r0, _) => exists c0, c0 < cld_n_cons cp /\ r0 = cld_role cp k c0 /\
                  (In s_ret (cons_queued_stages cp P (cpc k c0)) \/ cons_pending_stage cp P (cpc k c0) = Some s_ret)) readers).
                { apply (Bw4 (fun r0 => exists c0, c0 < cld_n_cons cp /\ r0 = cld_role cp k c0 /\
                    (In s_ret (cons_queued_stages cp P (cpc k c0)) \/ cons_pending_stage cp P (cpc k c0) = Some s_ret)));
                    unfold st_pre; cbn [es_slots upd_role]; destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact I; destruct P5 as (_ & _ & _ & Q4); exact Q4. }
                rewrite Forall_forall in Hfa_old |- *; intros [r0 cnt0] Hin; destruct (Hfa_old _ Hin) as (c0 & Hc0 & -> & Hinf).
                exists c0; unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; rewrite ?Nat.eqb_refl; cbn [andb]; [|auto].
                exfalso; apply Hr_not_in; change r with (fst (r, cnt0)); apply in_map; exact Hin.
          -- (* Other stage (k, s0 <> s_ret): NOT in wg_smem_slots grp_ret! *)
             assert (Hni0 : ~ In (cld_slot cp k x) (wg_smem_slots grp_ret)) by (apply (Hni_other_stg k s0 x Hk Hs0 Hx); right; exact Hsne).
             rewrite A12 by exact Hni0; unfold st_pre; cbn [es_slots upd_role].
             split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0;
                  pose proof (Evc_ge (cld_role cp k c0) (cld_role cp k c0)) as Hge; split; [exact Hc0 | split; [reflexivity | clear - Hle Hge; lia]].
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre; destruct (Nat.eqb_spec c0 c) as [-> | Hcne].
                ** fold r; rewrite upd_role_same; unfold r; rewrite (P4 c Hc); unfold rs', role_wgmma_smem; cbn [rs_wgmma_pending_smem rs_wgmma_queue];
                     fold r rs; rewrite Eq_rs; cbn [map concat]; rewrite !count_occ_app, (proj1 (count_occ_not_In Nat.eq_dec _ _) Hni0); clear; lia.
                ** rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; clear - Hk Hc Hc0 Hcne Heq; lia); exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
                exists c0; unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> |]; rewrite ?Nat.eqb_refl; cbn [andb]; [|auto].
                split; [exact Hc0 | split; [reflexivity |]].
                rewrite Epc in Hinf; unfold pc'; destruct is_drain; cbn [cons_queued_stages cons_pending_stage In] in Hinf |- *;
                  [destruct Hinf as [[<- | []] | H1]; [exfalso; apply Hsne; reflexivity | discriminate]
                  |rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(clear - Hck_cond; lia)) in Hinf; cbn [In] in Hinf;
                   destruct Hinf as [[<- | [<- | []]] | H1]; [exfalso; apply Hsne; reflexivity | left; left; reflexivity | discriminate]].
          -- (* Other CTA (k0 <> k): NOT in wg_smem_slots grp_ret! *)
             assert (Hni0 : ~ In (cld_slot cp k0 x) (wg_smem_slots grp_ret)) by (apply (Hni_other_stg k0 s0 x Hk0 Hs0 Hx); left; exact Hkne).
             rewrite A12 by exact Hni0; unfold st_pre; cbn [es_slots upd_role].
             split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0;
                  pose proof (Evc_ge (cld_role cp k0 c0) (cld_role cp k0 c0)); split; [exact Hc0 | split; [reflexivity | lia]].
             ++ intros c0 Hc0; rewrite Hroles_eq; unfold st_pre;
                  rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
                exists c0; unfold cpc'; rewrite (proj2 (Nat.eqb_neq k0 k) Hkne); auto.
      + intros k0 Hk0; cbv zeta; rewrite Hroles_eq; unfold st_pre;
          rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); apply Hpq; exact Hk0.
      + intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hni_bulk : forall y, In y (cld_bulk_slots cp c0) -> ~ In (cld_slot cp k0 y) (wg_smem_slots grp_ret)).
        { intros y Hy Hin; rewrite Forall_forall in Hret_smem; destruct (Hret_smem _ Hin) as (x' & Ex' & Hx').
          exact (cld_bulk_slot_ne_stage cp P Hwf Hpok k0 c0 k s_ret y x' Hk Hs_ret Hc0 Hy Hx' Ex'). }
        assert (Hni_carry : forall y, In y (cld_carry_slots cp c0) -> ~ In (cld_slot cp k0 y) (wg_smem_slots grp_ret)).
        { intros y Hy Hin; rewrite Forall_forall in Hret_smem; destruct (Hret_smem _ Hin) as (x' & Ex' & Hx').
          exact (cld_carry_slot_ne_stage cp P Hwf Hpok k0 c0 k s_ret y x' Hk Hs_ret Hc0 Hy Hx' Ex'). }
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb].
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_same; unfold rs';
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- apply Forall2_length in Hkept_fa2; exact Hkept_fa2.
          -- exact Hkept_fa2.
          -- rewrite Epc in C3; unfold pc'; destruct is_drain; exact C3.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0 Hcv0 q0; rewrite Hmbars_eq in Hmb0;
               assert (Hp0' : p0 < c_entered cp P (cpc k c) s0) by (rewrite Epc; unfold pc' in Hp0; destruct is_drain; exact Hp0);
               pose proof (C4 s0 p0 Hs0 Hp0' mb0 cvc0 Hmb0 Hcv0 q0) as Hc4; unfold vc', vc_inc, rs, r; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> |]; clear - Hc4; lia.
          -- intros t0 ck0 rem0 Hsub0; unfold pc' in Hsub0; destruct is_drain; discriminate.
          -- (* Drained stage slot domination: new stage [(s_ret, q_ret)] AND old drained stages! *)
             intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0.
             rewrite Hdr_delta in Hd by exact Hs0.
             destruct (Nat.eqb_spec s0 s_ret) as [-> | Hsne].
             ++ (* Newly drained stage (s_ret, q_ret)! *)
                injection Hd as <-; rewrite Hmbf in Hmb0; injection Hmb0 as <-.
                destruct (Hsl k s_ret x Hk Hs_ret Hx) as (_ & _ & S3); destruct (S3 mbf Hmbf) as [_ S3b].
                rewrite Hleg_idle, Hpf_sq in S3b by exact Hx; destruct (S3b eq_refl) as [_ S3b1].
                destruct (S3b1 q_ret eq_refl) as (_ & (we & Hwr & Hwe_cvc) & Hrds & _).
                destruct (Fcvcs q_ret ltac:(clear - Hpf_sq; lia)) as [cvc Hcvc].
                assert (Hq_lt_ent : q_ret < c_entered cp P (cpc k c) s_ret).
                { rewrite Epc; destruct is_drain; cbn [c_entered]; unfold s_ret, q_ret, g_ret, g; fold C R.
                  - rewrite rev_of_S_same, rev_of_mod_eq by (clear - HR; lia || reflexivity); clear; lia.
                  - replace (S (t * C + ck)) with (S (S (t * C + ck - 1))) by (clear - Hck_cond; lia).
                    assert (Hne_s : (S (t * C + ck - 1)) mod R <> (t * C + ck - 1) mod R) by (apply S_mod_ne; exact HR).
                    rewrite rev_of_S_other, rev_of_S_same, rev_of_mod_eq by (clear - HR Hs_ret Hne_s; unfold s_ret, g_ret, g in *; lia || exact Hne_s || reflexivity); clear; lia. }
                destruct (Hfold (cld_slot cp k x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _).
                split.
                ** intros e0 He0; rewrite A8 in He0; unfold st_pre in He0; cbn [es_slots upd_role] in He0; rewrite Hwr in He0; injection He0 as <-.
                   pose proof (Hwe_cvc cvc Hcvc) as H1; pose proof (C4 s_ret q_ret Hs_ret Hq_lt_ent mbf cvc Hmbf Hcvc env_r) as H2.
                   unfold vc', vc_inc, rs, env_r, n, r in *; destruct (Nat.eqb_spec (2 * cld_n_roles_cta cp) (cld_role cp k c)) as [Heq |]; [exfalso; clear - Hr_lt Heq; lia | clear - H1 H2; lia].
                ** intros e0 Hin; destruct (A10 _ e0 Hin) as [H1' | (_ & _ & [Hle | (e' & He' & Hle)])];
                     [destruct (Hrds _ e0 H1') as (_ & _ & _ & Hle); unfold vc', vc_inc, rs, r in *; rewrite Nat.eqb_refl; clear - Hle; lia
                     |exact Hle
                     |destruct (Hrds _ e' He') as (_ & _ & _ & Hle'); unfold vc', vc_inc, rs, r in *; rewrite Nat.eqb_refl; clear - Hle Hle'; lia].
             ++ (* Other stage (s0 <> s_ret): slot unchanged and vc increased! *)
                destruct (Hfold (cld_slot cp k x)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12).
                rewrite A12 by (apply (Hni_other_stg k s0 x Hk Hs0 Hx); right; exact Hsne); unfold st_pre; cbn [es_slots upd_role].
                eapply slot_vc_dominated_mono; [| exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx)]; intros q0; unfold vc', vc_inc, rs, r; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> |]; clear; lia.
          -- rewrite Epc in C7; unfold pc'; destruct is_drain;
               (cbn [cons_bulk_phase] in C7 |- *; destruct C7 as (B1 & B2 & B3); split; [exact B1 | split; [exact B2 |]];
                intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); destruct (B3 y Hy) as (O1 & O2 & O3); cbv zeta; split; [exact O1 | split];
                [intros wr we Hw; destruct (O2 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', vc_inc, rs, r; rewrite Nat.eqb_refl; clear - Hle; lia]
                |intros rr re Hr; destruct (O3 rr re Hr) as [-> Hle]; split; [reflexivity | unfold vc', vc_inc, rs, r; rewrite Nat.eqb_refl; clear - Hle; lia]]).
          -- intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); destruct (C8 y Hy) as (O1 & O2 & O3 & O4); cbv zeta; split; [exact O1 | split; [| split]].
             ++ intros Hw; destruct (O2 Hw) as (Hp & we & Hwe & Hle); split; [exact Hp | exists we; split; [exact Hwe | unfold vc', vc_inc, rs, r; rewrite Nat.eqb_refl; clear - Hle; lia]].
             ++ intros wr we Hw; destruct (O3 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', vc_inc, rs, r; rewrite Nat.eqb_refl; clear - Hle; lia].
             ++ intros rr re Hr; destruct (O4 rr re Hr) as [-> Hle]; split; [reflexivity | unfold vc', vc_inc, rs, r; rewrite Nat.eqb_refl; clear - Hle; lia].
        * (* Other consumers: role unchanged, only stage (k, s_ret) gets reader (r, vc' r) with r <> cld_role cp k0 c0! *)
          rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _);
               destruct (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|];
               intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (_ & Er & _)]; [exact (Dr e0 H1')|];
               exfalso; unfold r in Er; apply cld_role_inj in Er; unfold n, cld_n_roles_cta; lia.
          -- destruct (cons_bulk_phase (cpc k c0)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _);
               destruct (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|];
               intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (_ & Er & _)]; [exact (Dr e0 H1')|];
               exfalso; unfold r in Er; apply cld_role_inj in Er; unfold n, cld_n_roles_cta; lia.
          -- destruct (cons_bulk_phase (cpc k0 c)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
        * rewrite Hroles_eq; unfold st_pre; rewrite upd_role_other by (unfold r; intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hmbars_eq in Hmb0; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hmbars_eq in Hmb0;
               destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & A10 & _);
               destruct (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx) as [Dw Dr]; split; [rewrite A8; exact Dw|];
               intros e0 Hin; destruct (A10 _ _ Hin) as [H1' | (_ & Er & _)]; [exact (Dr e0 H1')|];
               exfalso; unfold r in Er; apply cld_role_inj in Er; unfold n, cld_n_roles_cta; lia.
          -- destruct (cons_bulk_phase (cpc k0 c0)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
                rewrite A12 by (apply Hni_bulk; exact Hy); exact (B3 y Hy)].
          -- intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12);
               rewrite A12 by (apply Hni_carry; exact Hy); exact (C8 y Hy).
      + intros b0; rewrite Hbars_eq; apply Hbars.
  Qed.

  (** ** 9. Consumer Empty-Mbarrier Arrive Step (Unified Local & Remote, Pipe & Drain) *)

  Lemma cld_step_phase1_cons_arr : forall st p ppc cpc wmap k c tk s pc' a rest,
    k < 2 -> c < cld_n_cons cp -> tk < 2 -> s < R ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    let r := cld_role cp k c in
    let delta := if tk =? k then 128 else 4 in
    a = (if tk =? k then ActMbarArrive r (cld_mempty cp k s) 1 false
                     else ActMbarArriveWarps r (cld_mempty cp (1 - k) s)) ->
    p r = a :: rest ->
    cons_pc_acts cp P k c pc' = rest ->
    cpc_wf cp P k c pc' (wmap k c) ->
    cpc_in_init pc' = false -> pc' <> CPDone ->
    (forall s0, c_entered cp P pc' s0 = c_entered cp P (cpc k c) s0) ->
    (forall s0, c_drained cp P pc' s0 = c_drained cp P (cpc k c) s0) ->
    cons_queued_stages cp P pc' = cons_queued_stages cp P (cpc k c) ->
    cons_pending_stage cp P pc' = cons_pending_stage cp P (cpc k c) ->
    cons_bulk_phase pc' = cons_bulk_phase (cpc k c) ->
    (forall t0 ck0 rem0, pc' = CPChunk t0 ck0 (CCIss rem0) -> False) ->
    (tk = k ->
      c_drained cp P (cpc k c) s = S (c_arrL cp P (cpc k c) s) /\
      c_arrL cp P pc' s = S (c_arrL cp P (cpc k c) s) /\
      (forall s0, s0 < R -> s0 <> s -> c_arrL cp P pc' s0 = c_arrL cp P (cpc k c) s0) /\
      (forall s0, s0 < R -> c_arrR cp P pc' s0 = c_arrR cp P (cpc k c) s0)) ->
    (tk = 1 - k ->
      c_drained cp P (cpc k c) s = S (c_arrR cp P (cpc k c) s) /\
      c_arrR cp P pc' s = S (c_arrR cp P (cpc k c) s) /\
      (forall s0, s0 < R -> s0 <> s -> c_arrR cp P pc' s0 = c_arrR cp P (cpc k c) s0) /\
      (forall s0, s0 < R -> c_arrL cp P pc' s0 = c_arrL cp P (cpc k c) s0)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p r rest)).
  Proof.
    intros st p ppc cpc wmap k c tk s pc' a rest Hk Hc Htk Hs HI r delta Ha Hpr Hrest Hwf' Hni' Hnd'
           Hent Hdr Hqs Hps Hbp Hno_iss HdelL HdelR.
    destruct cld_pos_c as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    assert (Hr_lt : r < 2 * n) by (unfold r; apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
    assert (Htk_ne : tk <> k -> tk = 1 - k) by (clear - Hk Htk; lia).
    destruct (Hempt tk s Htk Hs) as (mbe & Hembe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr & Earrlt & Epst & Ecvcs & EdomL & EdomR & Ecomp).
    assert (Hwf_a : act_wf st a = true).
    { rewrite Ha; destruct (Nat.eqb_spec tk k);
        apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI));
        exact Hr_lt. }
    assert (Hvis : mbar_visible_to (rs_vc (es_roles st r)) r mbe = true) by (apply Evis; exact Hr_lt).
    (* Show the arriving consumer's counter (arrL or arrR) is currently [pe = mb_phase mbe], and [mb_arrived + delta <= cld_empty_arrivals]! *)
    set (pe := mb_phase mbe).
    assert (Hcur_pe : (if tk =? k then c_arrL cp P (cpc k c) s else c_arrR cp P (cpc k c) s) = pe).
    { destruct (Nat.eqb_spec tk k) as [-> | Hne].
      - destruct (Earrb c Hc) as (Hlo & Hhi & _).
        destruct (HdelL eq_refl) as (Hdr_s & _).
        destruct (Hfull k s Hk Hs) as (mbf & _ & _ & _ & _ & Fpf_le & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fcent & _).
        assert (Hpexp_le_st : p_exp cp P (ppc k) s <= p_started cp P (ppc k) s).
        { unfold p_exp, p_started; destruct (ppc k) as [| | | | | |t0 ck0 [| | | | | |]| |];
            cbn [ppc_g ppc_past_exp ppc_past_wait andb]; try destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb]; lia. }
        pose proof (c_drained_le_entered cp P Hwf Hpok (cpc k c) s Hs); pose proof (Fcent c Hc); lia.
      - assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne).
        destruct (Earrb c Hc) as (_ & _ & Hlo & Hhi); replace (1 - tk) with k in Hlo, Hhi by lia.
        destruct (HdelR Htk1) as (Hdr_s & _).
        destruct (Hfull k s Hk Hs) as (mbf & _ & _ & _ & _ & Fpf_le & _ & _ & _ & _ & FpeerM & _ & _ & _ & _ & _ & Fcent & _).
        (* Use [cld_Hmc_nonempty]: CTA [1 - k] has at least one multicast slot [x0] targeting CTA [k] at stage [s]! *)
        pose proof (cld_Hmc_nonempty _ Hwf (1 - k) s ltac:(lia) Hs) as Hmc_ne.
        destruct (cld_mc_slots cp (1 - k) s) as [|x0 xs0] eqn:Emc; [contradiction|].
        destruct (FpeerM x0 (or_introl eq_refl)) as [Hpf_le_p _].
        pose proof (p_leg_peer_le_started (1 - k) (ppc (1 - k)) s x0) as Hpeer_le_st.
        rewrite Htk1 in Epst; pose proof (c_drained_le_entered cp P Hwf Hpok (cpc k c) s Hs) as Hde; pose proof (Fcent c Hc) as Hfc;
          clear - Hlo Hhi Hdr_s Hpf_le_p Hpeer_le_st Epst Hde Hfc; lia. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    (* Compute new arrived count [mb_arrived mbe + delta] and show [<= cld_empty_arrivals cp]! *)
    assert (Harr_new :
      mb_arrived mbe + delta =
      sum_cons cp (fun c0 => 128 * (c_arrL cp P (cpc' tk c0) s - pe) + 4 * (c_arrR cp P (cpc' (1 - tk) c0) s - pe))).
    { rewrite Earr. symmetry; eapply sum_cons_point_add with (c0 := c); [exact Hc| |].
      - unfold cpc', delta; destruct (Nat.eqb_spec tk k) as [-> | Hne].
        + rewrite !Nat.eqb_refl; cbn [andb].
          destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia|]; cbn [andb].
          destruct (HdelL eq_refl) as (_ & Hsl' & _); rewrite Hsl', Hcur_pe; lia.
        + assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne).
          assert (H1tk : 1 - tk = k) by (clear - Hk Htk Hne; lia).
          rewrite (proj2 (Nat.eqb_eq (1 - tk) k) H1tk), Nat.eqb_refl; cbn [andb].
          rewrite H1tk; destruct (HdelR Htk1) as (_ & Hsr' & _); rewrite Hsr', Hcur_pe; lia.
      - intros c0 Hc0 Hcne; unfold cpc'; rewrite (proj2 (Nat.eqb_neq c0 c) Hcne), !andb_false_r; reflexivity. }
    assert (Harr_le : mb_arrived mbe + delta <= cld_empty_arrivals cp).
    { rewrite Harr_new; unfold cld_empty_arrivals.
      assert (Hbd : forall c0, c0 < cld_n_cons cp ->
        128 * (c_arrL cp P (cpc' tk c0) s - pe) + 4 * (c_arrR cp P (cpc' (1 - tk) c0) s - pe) <= 132).
      { intros c0 Hc0; destruct (Earrb c0 Hc0) as (A1 & A2 & A3 & A4).
        unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; [|rewrite !andb_false_r; lia].
        destruct (Nat.eqb_spec tk k) as [-> | Hne].
        - rewrite ?Nat.eqb_refl; destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia|]; cbn [andb].
          destruct (HdelL eq_refl) as (_ & Hsl' & _); rewrite Hsl', Hcur_pe; clear - A1 A2 A3 A4; lia.
        - assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne).
          assert (H1tk : 1 - tk = k) by (clear - Hk Htk Hne; lia).
          rewrite (proj2 (Nat.eqb_eq (1 - tk) k) H1tk), ?Nat.eqb_refl; cbn [andb].
          rewrite H1tk in *; destruct (HdelR Htk1) as (_ & Hsr' & _); rewrite Hsr', Hcur_pe; clear - A1 A2 A3 A4; lia. }
      unfold sum_cons; destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq fold_right];
        [pose proof (Hbd 0 ltac:(lia)); lia | pose proof (Hbd 0 ltac:(lia)); pose proof (Hbd 1 ltac:(lia)); lia]. }
    assert (Hthr_r : es_role_threads st r = 128)
      by (rewrite (ci_threads _ _ _ _ _ _ _ _ HI); unfold r; apply cld_cons_threads; assumption).
    set (mb1 := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                  pe (mb_arrived mbe + delta) (mb_pending_tx mbe) (mb_issued_tmas mbe) (mb_completed_tmas mbe)
                  (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st r))) (mb_phase_slots mbe) (mb_completed_vcs mbe)).
    assert (Hstep : epoch_step st a = Some (mbar_maybe_complete st (cld_mempty cp tk s) mb1)).
    { unfold epoch_step; rewrite Hwf_a, Ha; destruct (Nat.eqb_spec tk k) as [-> | Hne].
      - cbn [epoch_step_core]; rewrite Hembe; cbv zeta; rewrite Hthr_r, Nat.mul_1_r, Hvis; unfold delta in Harr_le |- *; rewrite ?Nat.eqb_refl in Harr_le |- *;
          cbn [Nat.eqb negb andb]; unfold mb1; rewrite Eia, (proj2 (Nat.leb_le _ _) Harr_le); reflexivity.
      - assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne).
        cbn [epoch_step_core]; rewrite <- Htk1, Hembe; cbv zeta; rewrite Hthr_r; change (128 / 32) with 4; rewrite Hvis; unfold delta in Harr_le |- *; rewrite ?(proj2 (Nat.eqb_neq tk k) Hne) in Harr_le |- *;
          cbn [Nat.eqb negb andb]; unfold mb1; rewrite Eia, (proj2 (Nat.leb_le _ _) Harr_le); reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    (* Check whether [mbe] completes phase [pe -> S pe] ([mb_arrived mbe + delta = cld_empty_arrivals cp]) or stays in [pe]! *)
    destruct (Hcq k c Hk Hc) as (_ & _ & _ & _ & _ & C6_self & _).
    assert (Hself_dom : forall mbf0, es_mbars st (cld_mfull cp k s) = Some mbf0 -> mb_phase mbf0 = S pe ->
      forall x, In x (cld_stage_slots cp k s) ->
        slot_vc_dominated (rs_vc (es_roles st r)) (es_slots st (cld_slot cp k x)) r env_r).
    { intros mbf0 Hmbf0 Hpf0 x Hx; refine (C6_self s pe Hs _ mbf0 Hmbf0 Hpf0 x Hx).
      destruct (Nat.eqb_spec tk k) as [-> | Hne];
        [destruct (HdelL eq_refl) as [Hd _]; rewrite Hd, Hcur_pe; reflexivity
        |destruct (HdelR (Htk_ne Hne)) as [Hd _]; rewrite Hd, Hcur_pe; reflexivity]. }
    assert (Harr_other_L : forall k0 s0 c0, k0 < 2 -> s0 < R -> c0 < cld_n_cons cp ->
      (k0 <> tk \/ s0 <> s) -> c_arrL cp P (cpc' k0 c0) s0 = c_arrL cp P (cpc k0 c0) s0).
    { intros k0 s0 c0 Hk0 Hs0 Hc0 Hne; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; try reflexivity.
      destruct (Nat.eq_dec tk k) as [-> | Hnek];
        [destruct Hne as [H1 | H1]; [contradiction | destruct (HdelL eq_refl) as (_ & _ & Ho & _); apply Ho; assumption]
        |destruct (HdelR (Htk_ne Hnek)) as (_ & _ & _ & Ho); apply Ho; exact Hs0]. }
    assert (Harr_other_R : forall k0 s0 c0, k0 < 2 -> s0 < R -> c0 < cld_n_cons cp ->
      (k0 <> tk \/ s0 <> s) -> c_arrR cp P (cpc' (1 - k0) c0) s0 = c_arrR cp P (cpc (1 - k0) c0) s0).
    { intros k0 s0 c0 Hk0 Hs0 Hc0 Hne; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; try reflexivity.
      rewrite Heq; destruct (Nat.eq_dec tk k) as [-> | Hnek];
        [destruct (HdelL eq_refl) as (_ & _ & _ & Ho); apply Ho; exact Hs0
        |destruct Hne as [H1 | H1]; [exfalso; clear - Hk Hk0 Htk Heq Hnek H1; lia | destruct (HdelR (Htk_ne Hnek)) as (_ & _ & Ho & _); apply Ho; assumption]]. }
    destruct (Nat.eq_dec (mb_arrived mbe + delta) (cld_empty_arrivals cp)) as [Hfull_arr | Hpart_arr].
    - (* Phase [pe -> S pe] completes! *)
      assert (Hcond : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) && (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (unfold mb1; cbn; rewrite Eia, Etx, Eiss, Ecmp, Hfull_arr, !Nat.eqb_refl; reflexivity).
      (* Note: [mb_phase_slots mbe = []] (wait: we didn't assert [mb_phase_slots mbe = []], ONLY [mb_issued_tmas = 0]!
         Wait: does [mbar_maybe_complete] touch any slot when [mb_phase_slots mbe] could be non-empty?
         NO! Because NO slot EVER has [OwnerTma (cld_mempty cp tk s) pe] — only [cld_mfull] slots ever get [OwnerTma]!!
         Even better: let's prove [fold_left ... (mb_phase_slots mbe) st_pre] is the IDENTITY on EVERY slot!! *)
      set (env_e := S (rs_vc (es_roles st env_r) env_r)).
      set (env_rs' := set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r)))).
      set (cvc_new := vc_set env_r env_e (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st r)))).
      set (cvcs' := fun p' => if p' =? pe then Some cvc_new else mb_completed_vcs mbe p').
      set (mb_next := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                        (S pe) 0 0 0 0 vc_empty [] cvcs').
      set (st_pre := upd_mbar (upd_role st env_r env_rs') (cld_mempty cp tk s) mb_next).
      set (st_fin :=
        fold_left
          (fun acc s0 =>
             let sl := es_slots acc s0 in
             match sl_owner sl with
             | OwnerTma m' p' =>
                 if Nat.eqb m' (cld_mempty cp tk s) && Nat.eqb p' pe
                 then upd_slot acc s0 (mk_slot_record (Some (2 * cld_n_roles_cta cp, env_e)) [] VisBoth OwnerNone)
                 else acc
             | _ => acc
             end)
          (mb_phase_slots mbe) st_pre).
      assert (Hmmc : mbar_maybe_complete st (cld_mempty cp tk s) mb1 = st_fin).
      { unfold mbar_maybe_complete, st_fin; rewrite Hcond; unfold role_env, env_r, n; rewrite (ci_n_roles _ _ _ _ _ _ _ _ HI); reflexivity. }
      rewrite Hmmc.
      pose proof (fold_tma_complete_slots cp (mb_phase_slots mbe) st_pre (cld_mempty cp tk s) pe env_e) as Hfold; fold st_fin in Hfold.
      (* Show NO stage/bulk/carry slot has [OwnerTma (cld_mempty cp tk s) pe]! *)
      assert (Hno_tma_stage : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
        match sl_owner (es_slots st_pre (cld_slot cp k0 x)) with
        | OwnerTma m' p' => (m' =? cld_mempty cp tk s) && (p' =? pe)
        | _ => false
        end = false).
      { intros k0 s0 x Hk0 Hs0 Hx; unfold st_pre; cbn [es_slots upd_mbar upd_role].
        destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (_ & _ & S3); destruct (Hfull k0 s0 Hk0 Hs0) as (mbf0 & Hmbf0 & _ & _ & _ & _ & _ & _ & F1 & F2 & F3 & _).
        destruct (S3 mbf0 Hmbf0) as [S3a S3b].
        assert (Hleg_cases : (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                              then p_leg_own cp P k0 (ppc k0) s0 x else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s0 x) = S (mb_phase mbf0) \/
                             (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                              then p_leg_own cp P k0 (ppc k0) s0 x else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s0 x) = mb_phase mbf0).
        { destruct (nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)) eqn:Ef.
          - apply orb_prop in Ef as [E1 | E1]; apply nat_in_list_true_iff in E1; [destruct (F1 x E1) | destruct (F2 x E1)]; lia.
          - apply (cld_stage_slots_in_iff cp P k0 s0 x Hk0) in Hx as [Hx | [Hx | Hx]];
              try (apply nat_in_list_true_iff in Hx; rewrite Hx in Ef; cbn in Ef; try rewrite orb_true_r in Ef; discriminate);
              destruct (F3 x Hx); lia. }
        destruct Hleg_cases as [H1 | H1].
        - destruct (S3a H1) as [Hown _]; rewrite Hown; rewrite (proj2 (Nat.eqb_neq _ _) (cld_mfull_ne_mempty k0 s0 tk s Hs0 Hs)); reflexivity.
        - destruct (S3b H1) as [H0 HS1]; destruct (mb_phase mbf0) as [|p'];
            [rewrite (H0 eq_refl); reflexivity
            |destruct (HS1 p' eq_refl) as (_ & _ & _ & _ & Hown); destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try contradiction; reflexivity]. }
      assert (Hsl_stage_unch : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
        es_slots st_fin (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
      { intros k0 s0 x Hk0 Hs0 Hx; destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl);
          rewrite Asl, (Hno_tma_stage k0 s0 x Hk0 Hs0 Hx), andb_false_r; reflexivity. }
      assert (Hsl_bulk_unch : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) ->
        es_slots st_fin (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
      { intros k0 c0 x Hk0 Hc0 Hx; destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
        destruct (Hcq k0 c0 Hk0 Hc0) as (_ & _ & _ & _ & _ & _ & C7 & _); unfold st_pre; cbn [es_slots upd_mbar upd_role].
        assert (Hnt : match sl_owner (es_slots st (cld_slot cp k0 x)) with | OwnerTma _ _ => false | _ => true end = true).
        { destruct (cons_bulk_phase (cpc k0 c0)) as [[ws stg]|];
            [destruct C7 as (_ & _ & _ & _ & B5); destruct (B5 x Hx) as (_ & _ & Hin & Hnin);
             destruct (in_dec Nat.eq_dec x ws) as [Hi | Hni];
               [destruct (Hin Hi) as (_ & _ & _ & Ho1 & Ho2); destruct (Nat.le_gt_cases stg 2);
                [rewrite Ho1 by (clear - H; lia) | destruct (Nat.le_gt_cases 5 stg); [rewrite Ho1 by (clear - H0; lia) | rewrite Ho2 by (clear - H H0; lia)]]; reflexivity
               |rewrite Hnin by exact Hni; reflexivity]
            |destruct C7 as (_ & _ & B3); destruct (B3 x Hx) as [Ho _]; rewrite Ho; reflexivity]. }
        destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try discriminate Hnt; rewrite andb_false_r; reflexivity. }
      assert (Hsl_carry_unch : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_carry_slots cp c0) ->
        es_slots st_fin (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
      { intros k0 c0 x Hk0 Hc0 Hx; destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
        destruct (Hcq k0 c0 Hk0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & C8); destruct (C8 x Hx) as [Ho _].
        unfold st_pre; cbn [es_slots upd_mbar upd_role]; rewrite Ho, andb_false_r; reflexivity. }
      (* Since [mb_arrived mbe + delta = cld_empty_arrivals cp = cld_n_cons cp * 132], ALL consumers reached [S pe]! *)
      assert (Hall_Spe : forall c0, c0 < cld_n_cons cp ->
        c_arrL cp P (cpc' tk c0) s = S pe /\ c_arrR cp P (cpc' (1 - tk) c0) s = S pe).
      { assert (Hbd : forall c0, c0 < cld_n_cons cp ->
          pe <= c_arrL cp P (cpc' tk c0) s /\ c_arrL cp P (cpc' tk c0) s <= S pe /\
          pe <= c_arrR cp P (cpc' (1 - tk) c0) s /\ c_arrR cp P (cpc' (1 - tk) c0) s <= S pe).
        { intros c0 Hc0; destruct (Earrb c0 Hc0) as (A1 & A2 & A3 & A4).
          unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; [|rewrite !andb_false_r; clear - A1 A2 A3 A4; lia].
          destruct (Nat.eqb_spec tk k) as [-> | Hne];
            [rewrite ?Nat.eqb_refl; destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia|]; cbn [andb];
             destruct (HdelL eq_refl) as (_ & Hsl' & _); rewrite Hsl', Hcur_pe; clear - A1 A2 A3 A4; lia
            |assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne); assert (H1tk : 1 - tk = k) by (clear - Hk Htk Hne; lia);
             rewrite (proj2 (Nat.eqb_eq (1 - tk) k) H1tk), ?Nat.eqb_refl; cbn [andb];
             rewrite H1tk in *; destruct (HdelR Htk1) as (_ & Hsr' & _); rewrite Hsr', Hcur_pe; clear - A1 A2 A3 A4; lia]. }
        rewrite Harr_new in Hfull_arr; unfold cld_empty_arrivals, sum_cons in Hfull_arr.
        intros c0 Hc0; destruct (cld_n_cons cp) as [|[|[|nc0]]] eqn:Enc; [clear - Hc0; lia | | | clear - Hchi Enc; lia];
          cbn [seq fold_right] in Hfull_arr;
          [assert (c0 = 0) by (clear - Hc0; lia); subst; pose proof (Hbd 0 ltac:(clear; lia)) as H0; clear - H0 Hfull_arr; lia
          |pose proof (Hbd 0 ltac:(clear; lia)) as H0; pose proof (Hbd 1 ltac:(clear; lia)) as H1;
           destruct c0 as [|[|?]]; clear - H0 H1 Hfull_arr Hc0; lia]. }
      assert (Hroles_user : forall r0, r0 < 2 * n -> es_roles st_fin r0 = es_roles st r0)
        by (intros r0 Hr0; destruct (Hfold 0) as (_ & _ & _ & A4 & _); rewrite A4; unfold st_pre; cbn [es_roles upd_mbar]; rewrite upd_role_other by (unfold env_r; clear - Hr0; lia); reflexivity).
      assert (Hmbars_eq : es_mbars st_fin = es_mbars st_pre) by (destruct (Hfold 0) as (_ & _ & _ & _ & A5 & _); exact A5).
      assert (Hbars_eq : es_bars st_fin = es_bars st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & A6 & _); exact A6).
      assert (Hunf_eq : es_unfenced st_fin = es_unfenced st) by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & _ & A7 & _); exact A7).
      assert (Henv_wr : forall s0 e, sl_writer (es_slots st_fin s0) = Some (env_r, e) -> e <= rs_vc (es_roles st_fin env_r) env_r).
      { intros s0 e Hw; destruct (Hfold s0) as (_ & _ & _ & A4 & _ & _ & _ & Asl).
        rewrite A4; unfold st_pre; cbn [es_roles upd_mbar]; rewrite upd_role_same; unfold env_rs'; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl.
        rewrite Asl in Hw; unfold st_pre in Hw; cbn [es_slots upd_mbar upd_role] in Hw.
        destruct (nat_in_list s0 (mb_phase_slots mbe) &&
                  match sl_owner (es_slots st s0) with
                  | OwnerTma m' p' => (m' =? cld_mempty cp tk s) && (p' =? pe)
                  | _ => false
                  end) in Hw;
          [cbn [sl_writer] in Hw; injection Hw as <-; unfold env_e; clear; lia
          |pose proof (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw) as Hwe; unfold env_e, env_r, n in *; clear - Hwe; lia]. }
      (* Key helper: [cvc_new] dominates BOTH [mb_phase_vc mbe] (at user roles) AND [rs_vc (es_roles st r)] (at user roles),
         AND at [env_r] dominates EVERY slot writer [(env_r, e)] via [ci_env_wr]! *)
      assert (Hcvc_dom_from : forall vc0 sl0 r0,
        r0 < 2 * n ->
        (forall q0, q0 < 2 * n -> vc0 q0 <= cvc_new q0) ->
        (forall e, sl_writer sl0 = Some (env_r, e) -> e <= rs_vc (es_roles st env_r) env_r) ->
        slot_vc_dominated vc0 sl0 r0 env_r ->
        slot_vc_dominated cvc_new sl0 r0 env_r).
      { intros vc0 sl0 r0 Hr0 Hvc_le Hwr_le [_ Hdr0]; split.
        - intros e He; pose proof (Hwr_le e He) as Hw; unfold cvc_new, vc_set; rewrite Nat.eqb_refl; unfold env_e; clear - Hw; lia.
        - intros e He; pose proof (Hdr0 e He) as Hd; pose proof (Hvc_le r0 Hr0) as Hv; clear - Hd Hv; lia. }
      destruct (Hfold 0) as (HF1 & HF2 & HF3 & _).
      clear Hfold Hmmc. clearbody st_fin.
      exists ppc, cpc', wmap, 1.
      constructor.
      + rewrite HF1; exact (ci_n_roles _ _ _ _ _ _ _ _ HI).
      + rewrite HF2; exact (ci_n_slots _ _ _ _ _ _ _ _ HI).
      + rewrite HF3; exact (ci_threads _ _ _ _ _ _ _ _ HI).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok k c k0 Hc Heq));
          apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (unfold r; rewrite Nat.eqb_refl; symmetry; exact Hrest);
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
          apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
          apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
      + exact (ci_ppc_wf _ _ _ _ _ _ _ _ HI).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [exact Hwf' | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
      + clear; lia.
      + exact Henv_wr.
      + intro H0; discriminate H0.
      + intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [split; [exact Hni' | exact Hnd'] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
        * intros m0 Hm0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role];
            rewrite upd_mbar_other by (destruct (Hm0 tk s Htk Hs); auto); apply Hmb_oth; exact Hm0.
        * (* Empty mbarriers *)
          intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role].
          destruct (Nat.eqb_spec (cld_mempty cp k0 s0) (cld_mempty cp tk s)) as [Heqm | Hnem].
          -- apply cld_mempty_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same; exists mb_next.
             repeat (cbv zeta; match goal with |- _ /\ _ => split end); unfold mb_next; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; try reflexivity; try assumption.
             ++ intros r0 Hr0; rewrite Hroles_user by exact Hr0; apply Evis; exact Hr0.
             ++ intros c0 Hc0; destruct (Hall_Spe c0 Hc0) as [H1 H2]; clear - H1 H2; lia.
             ++ symmetry; rewrite (sum_cons_shift_all (fun c0 => c_arrL cp P (cpc' tk c0) s - S pe) (fun c0 => c_arrR cp P (cpc' (1 - tk) c0) s - S pe) 0 0);
                  [clear; lia | intros c0 Hc0; destruct (Hall_Spe c0 Hc0) as [H1 H2]; clear - H1 H2; lia].
             ++ unfold cld_empty_arrivals; clear - Hclo; lia.
             ++ clear - Epst; lia.
             ++ intros p' Hp'; unfold cvcs'; destruct (Nat.eqb_spec p' pe) as [-> | Hne];
                  [exists cvc_new; reflexivity | apply Ecvcs; clear - Hp' Hne; lia].
             ++ intros c0 Hc0 Heq; destruct (Hall_Spe c0 Hc0) as [H1 _]; clear - H1 Heq; lia.
             ++ intros c0 Hc0 Heq; destruct (Hall_Spe c0 Hc0) as [_ H2]; clear - H2 Heq; lia.
             ++ intros p' cvc0 Hp' Hcv0; unfold cvcs' in Hcv0; destruct (Nat.eqb_spec p' pe) as [-> | Hne].
                ** injection Hcv0 as <-; split; [| split].
                   --- intros Hst0 _; clear - Epst Hst0; lia.
                   --- intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                         rewrite (Hsl_stage_unch tk s x0 Htk Hs Hx0).
                       destruct (Nat.eq_dec tk k) as [-> | Hnek]; [destruct (Nat.eq_dec c2 c) as [-> | Hcne]|].
                       +++ apply (Hcvc_dom_from (rs_vc (es_roles st r)));
                             [exact Hr_lt
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |exact (Hself_dom mbf0 Hmbf0 Hpf0 x0 Hx0)].
                       +++ apply (Hcvc_dom_from (mb_phase_vc mbe));
                             [apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; clear - Hc2; lia]
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |destruct (Hall_Spe c2 Hc2) as [H1 _]; unfold cpc' in H1; rewrite (proj2 (Nat.eqb_neq c2 c) Hcne), andb_false_r in H1; exact (EdomL c2 Hc2 H1 mbf0 Hmbf0 Hpf0 x0 Hx0)].
                       +++ apply (Hcvc_dom_from (mb_phase_vc mbe));
                             [apply cld_role_lt; [exact Htk | unfold n, cld_n_roles_cta; clear - Hc2; lia]
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |destruct (Hall_Spe c2 Hc2) as [H1 _]; unfold cpc' in H1; rewrite (proj2 (Nat.eqb_neq tk k) Hnek) in H1; exact (EdomL c2 Hc2 H1 mbf0 Hmbf0 Hpf0 x0 Hx0)].
                   --- intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                         rewrite (Hsl_stage_unch (1 - tk) s x0 ltac:(clear - Htk; lia) Hs Hx0).
                       destruct (Nat.eq_dec (1 - tk) k) as [Heqk | Hnek]; [destruct (Nat.eq_dec c2 c) as [-> | Hcne]|].
                       +++ rewrite Heqk in *; apply (Hcvc_dom_from (rs_vc (es_roles st r)));
                             [exact Hr_lt
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |exact (Hself_dom mbf0 Hmbf0 Hpf0 x0 Hx0)].
                       +++ apply (Hcvc_dom_from (mb_phase_vc mbe));
                             [apply cld_role_lt; [clear - Htk; lia | unfold n, cld_n_roles_cta; clear - Hc2; lia]
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |destruct (Hall_Spe c2 Hc2) as [_ H2]; unfold cpc' in H2; rewrite (proj2 (Nat.eqb_neq c2 c) Hcne), andb_false_r in H2; exact (EdomR c2 Hc2 H2 mbf0 Hmbf0 Hpf0 x0 Hx0)].
                       +++ apply (Hcvc_dom_from (mb_phase_vc mbe));
                             [apply cld_role_lt; [clear - Htk; lia | unfold n, cld_n_roles_cta; clear - Hc2; lia]
                             |intros q0 Hq0; unfold cvc_new, vc_set, vc_join; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; clear - Hq0; lia)); clear; lia
                             |intros e He; exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ e He)
                             |destruct (Hall_Spe c2 Hc2) as [_ H2]; unfold cpc' in H2; rewrite (proj2 (Nat.eqb_neq (1 - tk) k) Hnek) in H2; exact (EdomR c2 Hc2 H2 mbf0 Hmbf0 Hpf0 x0 Hx0)].
                ** destruct (Ecomp p' cvc0 ltac:(clear - Hp' Hne; lia) Hcv0) as (G1 & G2 & G3); split; [| split].
                   --- intros Hst0 Hpe0; clear - Hp' Hne Hpe0; lia.
                   --- intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                         rewrite (Hsl_stage_unch tk s x0 Htk Hs Hx0); exact (G2 c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0).
                   --- intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                         rewrite (Hsl_stage_unch (1 - tk) s x0 ltac:(clear - Htk; lia) Hs Hx0); exact (G3 c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0).
          -- (* Other empty mbarrier [(k0, s0) <> (tk, s)] *)
             rewrite upd_mbar_other by exact Hnem.
             assert (Hother_ks : k0 <> tk \/ s0 <> s)
               by (destruct (Nat.eq_dec k0 tk); [destruct (Nat.eq_dec s0 s); [subst; exfalso; apply Hnem; reflexivity | right; exact n0] | left; exact n0]).
             destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
             exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 Hr0; rewrite Hroles_user by exact Hr0; apply H7; exact Hr0.
             ++ intros c2 Hc2; rewrite Harr_other_L, Harr_other_R by assumption; apply H8; exact Hc2.
             ++ rewrite H9; apply sum_cons_ext; intros c2 Hc2; rewrite Harr_other_L, Harr_other_R by assumption; reflexivity.
             ++ intros c2 Hc2 Heq mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite Harr_other_L in Heq by assumption;
                  rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                  rewrite (Hsl_stage_unch k0 s0 x0 Hk0 Hs0 Hx0); exact (H13 c2 Hc2 Heq mbf0 Hmbf0 Hpf0 x0 Hx0).
             ++ intros c2 Hc2 Heq mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite Harr_other_R in Heq by assumption;
                  rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                  rewrite (Hsl_stage_unch (1 - k0) s0 x0 ltac:(clear - Hk0; lia) Hs0 Hx0); exact (H14 c2 Hc2 Heq mbf0 Hmbf0 Hpf0 x0 Hx0).
             ++ intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split;
                  [intros Hst0 Hpe0 q0; rewrite Hroles_user by (apply cld_prod_lt; exact Hk0); exact (G1 Hst0 Hpe0 q0)
                  |split; [intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                           rewrite (Hsl_stage_unch k0 s0 x0 Hk0 Hs0 Hx0); exact (G2 c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0)
                          |intros c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                           rewrite (Hsl_stage_unch (1 - k0) s0 x0 ltac:(clear - Hk0; lia) Hs0 Hx0); exact (G3 c2 Hc2 mbf0 Hmbf0 Hpf0 x0 Hx0)]].
        * (* Full mbarriers *)
          intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role];
            rewrite upd_mbar_other by (apply cld_mfull_ne_mempty; assumption).
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r0 Hr0; rewrite Hroles_user by exact Hr0; apply H4; exact Hr0.
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               rewrite ?Hent; apply H16; exact Hc0.
        * (* Stage slots *)
          intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- unfold slot_reads_fenced; rewrite Hunf_eq; exact S1.
          -- unfold slot_store_fenced, role_env; rewrite HF1, (Hsl_stage_unch k0 s0 x Hk0 Hs0 Hx); exact S2.
          -- intros mb Hmb; rewrite Hmbars_eq in Hmb; unfold st_pre in Hmb; cbn [es_mbars upd_role] in Hmb;
               rewrite upd_mbar_other in Hmb by (apply cld_mfull_ne_mempty; assumption); rewrite (Hsl_stage_unch k0 s0 x Hk0 Hs0 Hx).
             destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 e0 Hin; destruct (P3 r0 e0 Hin) as (c0 & Hc0 & -> & Hle); exists c0;
                  rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; clear - Hc0; lia]); split; [exact Hc0 | split; [reflexivity | exact Hle]].
             ++ intros c0 Hc0; rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; clear - Hc0; lia]); exact (P4 c0 Hc0).
             ++ destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
                destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
                rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
                exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
                  rewrite ?Hqs, ?Hps; (split; [exact Hc0 | split; [reflexivity | exact Hinf]]).
        * intros k0 Hk0; cbv zeta; rewrite Hroles_user by (apply cld_prod_lt; exact Hk0); apply Hpq; exact Hk0.
        * intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          cbv zeta; rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; clear - Hc0; lia]).
          assert (Hqs0 : cons_queued_stages cp P (cpc' k0 c0) = cons_queued_stages cp P (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hqs | | |]; reflexivity).
          assert (Hps0 : cons_pending_stage cp P (cpc' k0 c0) = cons_pending_stage cp P (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hps | | |]; reflexivity).
          assert (Hbp0 : cons_bulk_phase (cpc' k0 c0) = cons_bulk_phase (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hbp | | |]; reflexivity).
          assert (Hent0 : forall s0, c_entered cp P (cpc' k0 c0) s0 = c_entered cp P (cpc k0 c0) s0)
            by (intros s0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hent | | |]; reflexivity).
          assert (Hdr0 : forall s0, c_drained cp P (cpc' k0 c0) s0 = c_drained cp P (cpc k0 c0) s0)
            by (intros s0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hdr | | |]; reflexivity).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- rewrite Hqs0; exact C1.
          -- rewrite Hqs0; exact C2.
          -- rewrite Hps0; exact C3.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hent0 in Hp0; rewrite Hmbars_eq in Hmb0; unfold st_pre in Hmb0; cbn [es_mbars upd_role] in Hmb0;
               rewrite upd_mbar_other in Hmb0 by (apply cld_mfull_ne_mempty; assumption); exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros t0 ck0 rem0 Hsub; unfold cpc' in Hsub; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb] in Hsub;
               [exfalso; exact (Hno_iss t0 ck0 rem0 Hsub) | | |]; exact (C5 t0 ck0 rem0 Hsub).
          -- intros s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx; rewrite Hdr0 in Hd; rewrite Hmbars_eq in Hmb0; unfold st_pre in Hmb0; cbn [es_mbars upd_role] in Hmb0;
               rewrite upd_mbar_other in Hmb0 by (apply cld_mfull_ne_mempty; assumption); rewrite (Hsl_stage_unch k0 s0 x Hk0 Hs0 Hx); exact (C6 s0 p' Hs0 Hd mb0 Hmb0 Hph x Hx).
          -- rewrite Hbp0; destruct (cons_bulk_phase (cpc k0 c0)) as [[ws stg]|];
               [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite (Hsl_bulk_unch k0 c0 y Hk0 Hc0 Hy); exact (B5 y Hy)
               |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
                intros y Hy; rewrite (Hsl_bulk_unch k0 c0 y Hk0 Hc0 Hy); exact (B3 y Hy)].
          -- intros y Hy; rewrite (Hsl_carry_unch k0 c0 y Hk0 Hc0 Hy); exact (C8 y Hy).
        * intros b0; rewrite Hbars_eq; apply Hbars.
      + intro H0; discriminate H0.
    - (* Partial arrival: [mb_arrived mbe + delta < cld_empty_arrivals cp] -> [mbar_maybe_complete] takes [else] branch! *)
      assert (Hmmc : mbar_maybe_complete st (cld_mempty cp tk s) mb1 = upd_mbar st (cld_mempty cp tk s) mb1)
        by (unfold mbar_maybe_complete, mb1; cbn; rewrite Eia, (proj2 (Nat.eqb_neq _ _) Hpart_arr); reflexivity).
      rewrite Hmmc.
      exists ppc, cpc', wmap, 1.
      constructor.
      + exact (ci_n_roles _ _ _ _ _ _ _ _ HI).
      + exact (ci_n_slots _ _ _ _ _ _ _ _ HI).
      + exact (ci_threads _ _ _ _ _ _ _ _ HI).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; intro Heq; symmetry in Heq; exact (cld_role_ne_prod cp P Hwf Hpok k c k0 Hc Heq));
          apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
          try (unfold r; rewrite Nat.eqb_refl; symmetry; exact Hrest);
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold r; apply cld_role_ne_role with (P := P); try exact Hwf; try exact Hpok; first [exact Hc0 | exact Hc | left; exact Hkne | right; exact Hcne]);
          apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr_lt Hr0; lia);
          apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
      + exact (ci_ppc_wf _ _ _ _ _ _ _ _ HI).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
          [exact Hwf' | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
      + clear; lia.
      + exact (ci_env_wr _ _ _ _ _ _ _ _ HI).
      + intro H0; discriminate H0.
      + intros _. repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hpq; try exact Hbars.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            [split; [exact Hni' | exact Hnd'] | apply Hc1 | apply Hc1 | apply Hc1]; assumption.
        * intros m0 Hm0; rewrite upd_mbar_other by (destruct (Hm0 tk s Htk Hs); auto); apply Hmb_oth; exact Hm0.
        * intros k0 s0 Hk0 Hs0; destruct (Nat.eqb_spec (cld_mempty cp k0 s0) (cld_mempty cp tk s)) as [Heqm | Hnem].
          -- apply cld_mempty_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same; exists mb1; repeat (cbv zeta; match goal with |- _ /\ _ => split end);
               unfold mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs];
               try reflexivity; try assumption.
             ++ intros c0 Hc0; destruct (Earrb c0 Hc0) as (A1 & A2 & A3 & A4).
                unfold cpc'; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; [|rewrite !andb_false_r; clear - A1 A2 A3 A4; lia].
                destruct (Nat.eqb_spec tk k) as [-> | Hne];
                  [rewrite ?Nat.eqb_refl; destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia|]; cbn [andb];
                   destruct (HdelL eq_refl) as (_ & Hsl' & _); rewrite Hsl', Hcur_pe; clear - A1 A2 A3 A4; lia
                  |assert (Htk1 : tk = 1 - k) by (apply Htk_ne; exact Hne); assert (H1tk : 1 - tk = k) by (clear - Hk Htk Hne; lia);
                   rewrite (proj2 (Nat.eqb_eq (1 - tk) k) H1tk), ?Nat.eqb_refl; cbn [andb];
                   rewrite H1tk in *; destruct (HdelR Htk1) as (_ & Hsr' & _); rewrite Hsr', Hcur_pe; clear - A1 A2 A3 A4; lia].
             ++ clear - Harr_le Hpart_arr; lia.
             ++ intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption).
                unfold cpc' in Heq; destruct (Nat.eqb_spec tk k) as [-> | Hnek]; [destruct (Nat.eqb_spec c0 c) as [-> | Hcne]|]; cbn [andb] in Heq.
                ** eapply slot_vc_dominated_mono; [| exact (Hself_dom mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
                ** eapply slot_vc_dominated_mono; [| exact (EdomL c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
                ** eapply slot_vc_dominated_mono; [| exact (EdomL c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
             ++ intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption).
                unfold cpc' in Heq; destruct (Nat.eqb_spec (1 - tk) k) as [Heqk | Hnek]; [destruct (Nat.eqb_spec c0 c) as [-> | Hcne]|]; cbn [andb] in Heq.
                ** rewrite Heqk in *; eapply slot_vc_dominated_mono; [| exact (Hself_dom mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
                ** eapply slot_vc_dominated_mono; [| exact (EdomR c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
                ** eapply slot_vc_dominated_mono; [| exact (EdomR c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx)]; intros q0; unfold vc_join; clear; lia.
             ++ intros p' cvc0 Hp' Hcv0; destruct (Ecomp p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [exact G1 | split];
                  intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                  [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)].
          -- rewrite upd_mbar_other by exact Hnem.
             assert (Hother_ks : k0 <> tk \/ s0 <> s)
               by (destruct (Nat.eq_dec k0 tk); [destruct (Nat.eq_dec s0 s); [subst; exfalso; apply Hnem; reflexivity | right; exact n0] | left; exact n0]).
             destruct (Hempt k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
             exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
             ++ intros c0 Hc0; rewrite Harr_other_L, Harr_other_R by assumption; apply H8; exact Hc0.
             ++ rewrite H9; apply sum_cons_ext; intros c0 Hc0; rewrite Harr_other_L, Harr_other_R by assumption; reflexivity.
             ++ intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite Harr_other_L in Heq by assumption;
                  rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption); exact (H13 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
             ++ intros c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx; rewrite Harr_other_R in Heq by assumption;
                  rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption); exact (H14 c0 Hc0 Heq mbf0 Hmbf0 Hpf0 x Hx).
             ++ intros p' cvc0 Hp' Hcv0; destruct (H15 p' cvc0 Hp' Hcv0) as (G1 & G2 & G3); split; [exact G1 | split];
                  intros c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx; rewrite upd_mbar_other in Hmbf0 by (apply cld_mfull_ne_mempty; assumption);
                  [exact (G2 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx) | exact (G3 c0 Hc0 mbf0 Hmbf0 Hpf0 x Hx)].
        * intros k0 s0 Hk0 Hs0; rewrite upd_mbar_other by (apply cld_mfull_ne_mempty; assumption).
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            rewrite ?Hent; apply H16; exact Hc0.
        * intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
          intros mb Hmb; rewrite upd_mbar_other in Hmb by (apply cld_mfull_ne_mempty; assumption).
          destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a | intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|]].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
            repeat (match goal with |- _ /\ _ => split end); try assumption.
          cbn [es_slots upd_mbar] in *; destruct (sl_owner (es_slots st (cld_slot cp k0 x))); try exact P5.
          destruct P5 as (Q1 & Q2 & Q3 & Q4); repeat split; try assumption.
          rewrite Forall_forall in Q4 |- *; intros [r0 cnt0] Hin; destruct (Q4 _ Hin) as (c0 & Hc0 & -> & Hinf).
          exists c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
            rewrite ?Hqs, ?Hps; (split; [exact Hc0 | split; [reflexivity | exact Hinf]]).
        * intros k0 c0 Hk0 Hc0; destruct (Hcq k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          assert (Hqs0 : cons_queued_stages cp P (cpc' k0 c0) = cons_queued_stages cp P (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hqs | | |]; reflexivity).
          assert (Hps0 : cons_pending_stage cp P (cpc' k0 c0) = cons_pending_stage cp P (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hps | | |]; reflexivity).
          assert (Hbp0 : cons_bulk_phase (cpc' k0 c0) = cons_bulk_phase (cpc k0 c0))
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [exact Hbp | | |]; reflexivity).
          assert (Hent0 : forall s0, c_entered cp P (cpc' k0 c0) s0 = c_entered cp P (cpc k0 c0) s0)
            by (intros s0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hent | | |]; reflexivity).
          assert (Hdr0 : forall s0, c_drained cp P (cpc' k0 c0) s0 = c_drained cp P (cpc k0 c0) s0)
            by (intros s0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb]; [apply Hdr | | |]; reflexivity).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact C8.
          -- rewrite Hqs0; exact C1.
          -- rewrite Hqs0; exact C2.
          -- rewrite Hps0; exact C3.
          -- intros s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0; rewrite Hent0 in Hp0;
               rewrite upd_mbar_other in Hmb0 by (apply cld_mfull_ne_mempty; assumption); exact (C4 s0 p0 Hs0 Hp0 mb0 cvc0 Hmb0).
          -- intros t0 ck0 rem0 Hsub; unfold cpc' in Hsub; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb] in Hsub;
               [exfalso; exact (Hno_iss t0 ck0 rem0 Hsub) | | |]; exact (C5 t0 ck0 rem0 Hsub).
          -- intros s0 p' Hs0 Hd mb0 Hmb0; rewrite Hdr0 in Hd;
               rewrite upd_mbar_other in Hmb0 by (apply cld_mfull_ne_mempty; assumption); exact (C6 s0 p' Hs0 Hd mb0 Hmb0).
          -- rewrite Hbp0; exact C7.
      + intro H0; discriminate H0.
  Qed.

End CldSafeCons.


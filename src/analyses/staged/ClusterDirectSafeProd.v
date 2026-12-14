(** * 2-CTA Direct-RNE Cluster Ring — Safety Phase 1 Producer & TMA Steps

    Proves preservation of [cld_inv] under:
    - every producer role step in Phase 1 ([CReadyRole] for [cld_prod cp k]):
      scalar pre/mid/post, [ActMbarTryWait] on [empty[k, s]],
      [ActMbarExpectTx] on [full[k, s]], local and multicast [ActMbarTmaIssue]
      (both own-CTA and peer-CTA legs);
    - every TMA completion step in Phase 1 ([CReadyTma] on [full[k, s]]),
      including phase completion via [mbar_maybe_complete]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxBarSync PtxClusterWf PtxClusterSched.
From Kcert.Analyses.staged Require Import PhasedRingDef ClusterLower ClusterDirectDef ClusterDirectSafe ClusterDirectSafeInit.
Import ListNotations.

Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Section CldSafeProd.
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

  (** ** 1. Arithmetic, Stage Counter & Producer PC Normalization Helpers *)

  Lemma cld_pos_p :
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
  Local Lemma in_nat_list_union_iff : forall xs ys z,
    In z (nat_list_union xs ys) <-> In z xs \/ In z ys.
  Proof.
    induction xs as [|a rest IH]; intros ys z; cbn [nat_list_union].
    - split; [right; exact H | intros [[] | H]; exact H].
    - unfold nat_list_add; destruct (nat_in_list a (nat_list_union rest ys)) eqn:Ein.
      + rewrite IH; split; [intros [H | H]; [left; right; exact H | right; exact H]|].
        intros [[-> | H] | H].
        * apply nat_in_list_true_iff in Ein; apply IH in Ein; exact Ein.
        * left; exact H.
        * right; exact H.
      + cbn [In]; rewrite IH; tauto.
  Qed.
  Local Lemma Forall_nat_list_union : forall (Q : nat -> Prop) xs ys,
    Forall Q xs -> Forall Q ys -> Forall Q (nat_list_union xs ys).
  Proof.
    intros Q xs ys Hx Hy. rewrite Forall_forall in *.
    intros z Hz; apply in_nat_list_union_iff in Hz as [Hz | Hz]; [apply Hx | apply Hy]; exact Hz.
  Qed.
  Local Definition cld_role_inj := ClusterDirectSafeInit.cld_role_inj cp P Hwf Hpok.
  Local Definition cld_slot_inj := ClusterDirectSafeInit.cld_slot_inj cp P Hwf Hpok.
  Local Definition cld_mfull_inj := ClusterDirectSafeInit.cld_mfull_inj cp P Hwf Hpok.
  Local Definition cld_mfull_ne_mempty := ClusterDirectSafeInit.cld_mfull_ne_mempty cp P Hwf Hpok.

  Lemma cld_stage_slots_in_iff : forall k s x, k < 2 ->
    In x (cld_stage_slots cp k s) <->
    In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s) \/ In x (cld_mc_slots cp (1 - k) s).
  Proof.
    intros k s x Hk. unfold cld_stage_slots. rewrite !in_app_iff.
    destruct k as [|[|?]]; try lia; cbn [Nat.sub]; tauto.
  Qed.

  Lemma cld_total_legs_pos : forall k s, k < 2 -> s < R -> 0 < cld_total_legs cp k s.
  Proof.
    intros k s Hk Hs. pose proof (cld_Hstage_nonempty _ Hwf k s Hk Hs) as Hne.
    unfold cld_stage_slots in Hne. unfold cld_total_legs.
    destruct k as [|[|?]]; try lia; cbn [Nat.sub] in *;
      destruct (cld_local_slots cp _ s) eqn:E1;
      destruct (cld_mc_slots cp 0 s) eqn:E2;
      destruct (cld_mc_slots cp 1 s) eqn:E3;
      try (cbn [length]; lia); exfalso; apply Hne; reflexivity.
  Qed.

  Lemma cld_stage_slot_lt : forall k s x, k < 2 -> s < R -> In x (cld_stage_slots cp k s) -> x < S_.
  Proof.
    intros k s x Hk Hs Hin. pose proof (cld_Hstage_bound _ Hwf k s Hk Hs) as Hb.
    rewrite Forall_forall in Hb; exact (Hb x Hin).
  Qed.

  Lemma cld_stage_slot_not_in_psl : forall k0 s0 k s x psl,
    k0 < 2 -> s0 < R -> k < 2 -> s < R ->
    cld_mfull cp k0 s0 <> cld_mfull cp k s ->
    In x (cld_stage_slots cp k0 s0) ->
    Forall (fun s1 => exists x1, s1 = cld_slot cp k x1 /\ In x1 (cld_stage_slots cp k s)) psl ->
    nat_in_list (cld_slot cp k0 x) psl = false.
  Proof.
    intros k0 s0 k s x psl Hk0 Hs0 Hk Hs Hnem Hx Hfa.
    apply nat_in_list_false_iff; intro Hin.
    rewrite Forall_forall in Hfa; destruct (Hfa _ Hin) as (x1 & Heq & Hx1).
    pose proof (cld_stage_slot_lt k0 s0 x Hk0 Hs0 Hx) as Hx_lt.
    pose proof (cld_stage_slot_lt k s x1 Hk Hs Hx1) as Hx1_lt.
    apply cld_slot_inj in Heq; try assumption; destruct Heq as [-> ->].
    assert (Hsne : s0 <> s) by (intro; subst; apply Hnem; reflexivity).
    exact (cld_Hstage_disj _ Hwf k s0 s x1 Hk Hs0 Hs Hsne Hx Hx1).
  Qed.

  Lemma cld_bulk_slot_ne_stage : forall k0 c k s y x,
    k < 2 -> s < R -> c < cld_n_cons cp ->
    In y (cld_bulk_slots cp c) -> In x (cld_stage_slots cp k s) ->
    cld_slot cp k0 y <> cld_slot cp k x.
  Proof.
    intros k0 c k s y x Hk Hs Hc Hy Hx Heq.
    destruct (cld_Hbulk_ok _ Hwf c Hc) as (_ & Hbb & Hdisj).
    rewrite Forall_forall in Hbb; pose proof (Hbb y Hy) as Hy_lt.
    pose proof (cld_stage_slot_lt k s x Hk Hs Hx) as Hx_lt.
    apply cld_slot_inj in Heq; try assumption; destruct Heq as [-> ->].
    destruct (Hdisj x Hy) as [Hds _]; exact (Hds k s Hk Hs Hx).
  Qed.

  Lemma cld_carry_slot_ne_stage : forall k0 c k s y x,
    k < 2 -> s < R -> c < cld_n_cons cp ->
    In y (cld_carry_slots cp c) -> In x (cld_stage_slots cp k s) ->
    cld_slot cp k0 y <> cld_slot cp k x.
  Proof.
    intros k0 c k s y x Hk Hs Hc Hy Hx Heq.
    destruct (cld_Hcarry_ok _ Hwf c Hc) as (_ & Hcb & Hdisj).
    rewrite Forall_forall in Hcb; pose proof (Hcb y Hy) as Hy_lt.
    pose proof (cld_stage_slot_lt k s x Hk Hs Hx) as Hx_lt.
    apply cld_slot_inj in Heq; try assumption; destruct Heq as [-> ->].
    destruct (Hdisj x Hy) as [Hds _]; exact (Hds k s Hk Hs Hx).
  Qed.

  Lemma cld_bulk_slot_not_in_psl : forall k0 c k s y psl,
    k < 2 -> s < R -> c < cld_n_cons cp ->
    In y (cld_bulk_slots cp c) ->
    Forall (fun s1 => exists x1, s1 = cld_slot cp k x1 /\ In x1 (cld_stage_slots cp k s)) psl ->
    nat_in_list (cld_slot cp k0 y) psl = false.
  Proof.
    intros k0 c k s y psl Hk Hs Hc Hy Hfa.
    apply nat_in_list_false_iff; intro Hin; rewrite Forall_forall in Hfa; destruct (Hfa _ Hin) as (x1 & Heq & Hx1).
    exact (cld_bulk_slot_ne_stage k0 c k s y x1 Hk Hs Hc Hy Hx1 Heq).
  Qed.

  Lemma cld_carry_slot_not_in_psl : forall k0 c k s y psl,
    k < 2 -> s < R -> c < cld_n_cons cp ->
    In y (cld_carry_slots cp c) ->
    Forall (fun s1 => exists x1, s1 = cld_slot cp k x1 /\ In x1 (cld_stage_slots cp k s)) psl ->
    nat_in_list (cld_slot cp k0 y) psl = false.
  Proof.
    intros k0 c k s y psl Hk Hs Hc Hy Hfa.
    apply nat_in_list_false_iff; intro Hin; rewrite Forall_forall in Hfa; destruct (Hfa _ Hin) as (x1 & Heq & Hx1).
    exact (cld_carry_slot_ne_stage k0 c k s y x1 Hk Hs Hc Hy Hx1 Heq).
  Qed.

  Lemma NoDup_app_split : forall {A} (l1 l2 : list A),
    NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ forall x, In x l1 -> ~ In x l2.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 Hnd; cbn in Hnd.
    - repeat split; [constructor | exact Hnd | intros ? []].
    - inversion Hnd as [|? ? Hnin Hnd']; subst.
      destruct (IH l2 Hnd') as (N1 & N2 & D).
      repeat split; [constructor; [intro H; apply Hnin; apply in_app_iff; left; exact H | exact N1] | exact N2 |].
      intros x [-> | Hx] H2; [apply Hnin; apply in_app_iff; right; exact H2 | exact (D x Hx H2)].
  Qed.

  Lemma cld_stage_parts_nodup : forall k s, k < 2 -> s < R ->
    NoDup (cld_local_slots cp k s) /\
    NoDup (cld_mc_slots cp k s) /\
    NoDup (cld_mc_slots cp (1 - k) s) /\
    (forall x, In x (cld_local_slots cp k s) -> ~ In x (cld_mc_slots cp k s)) /\
    (forall x, In x (cld_local_slots cp k s) -> ~ In x (cld_mc_slots cp (1 - k) s)) /\
    (forall x, In x (cld_mc_slots cp k s) -> ~ In x (cld_mc_slots cp (1 - k) s)).
  Proof.
    intros k s Hk Hs. pose proof (cld_Hstage_nodup _ Hwf k s Hk Hs) as Hnd.
    unfold cld_stage_slots in Hnd.
    apply NoDup_app_split in Hnd as (N1 & N23 & D1_23).
    apply NoDup_app_split in N23 as (N2 & N3 & D2_3).
    destruct k as [|[|?]]; try lia; cbn [Nat.sub];
      repeat split; try assumption;
      try (intros x H1 H2; apply (D1_23 x H1); apply in_app_iff; auto);
      intros x H1 H2; exact (D2_3 x H2 H1).
  Qed.

  Lemma rev_of_S_same : forall g s, 0 < R -> g mod R = s -> rev_of R (S g) s = S (rev_of R g s).
  Proof.
    intros g s HR Hm. unfold rev_of.
    assert (Hlt : s < R) by (rewrite <- Hm; apply Nat.mod_upper_bound; lia).
    pose proof (Nat.div_mod g R ltac:(lia)) as Hdm.
    destruct (Nat.eq_dec (S s) R) as [Hwrap | Hnowr].
    - replace (S g) with (S (g / R) * R + 0) by lia.
      rewrite div_shift, mod_shift by lia.
      rewrite (proj2 (Nat.ltb_ge s 0)) by lia.
      rewrite Hm, (proj2 (Nat.ltb_ge s s)) by lia. lia.
    - replace (S g) with ((g / R) * R + S s) by lia.
      rewrite div_shift, mod_shift by lia.
      rewrite (proj2 (Nat.ltb_lt s (S s))) by lia.
      rewrite Hm, (proj2 (Nat.ltb_ge s s)) by lia. lia.
  Qed.

  Lemma rev_of_S_other : forall g s, 0 < R -> s < R -> g mod R <> s -> rev_of R (S g) s = rev_of R g s.
  Proof.
    intros g s HR Hs Hne. unfold rev_of.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hlt.
    pose proof (Nat.div_mod g R ltac:(lia)) as Hdm.
    destruct (Nat.eq_dec (S (g mod R)) R) as [Hwrap | Hnowr].
    - replace (S g) with (S (g / R) * R + 0) by lia.
      rewrite div_shift, mod_shift by lia.
      rewrite (proj2 (Nat.ltb_ge s 0)) by lia.
      rewrite (proj2 (Nat.ltb_lt s (g mod R))) by lia. lia.
    - replace (S g) with ((g / R) * R + S (g mod R)) by lia.
      rewrite div_shift, mod_shift by lia.
      destruct (Nat.ltb_spec s (S (g mod R))); destruct (Nat.ltb_spec s (g mod R)); lia.
  Qed.

  Lemma rev_of_mod_eq : forall g s, 0 < R -> g mod R = s -> rev_of R g s = g / R.
  Proof.
    intros g s HR Hm. unfold rev_of. rewrite Hm, (proj2 (Nat.ltb_ge s s)) by lia. lia.
  Qed.

  Lemma rev_of_mono : forall g1 g2 s, 0 < R -> g1 <= g2 -> rev_of R g1 s <= rev_of R g2 s.
  Proof.
    intros g1 g2 s HR Hle. destruct (Nat.lt_ge_cases s R) as [Hs | Hs].
    - induction Hle as [|g2 Hle IH]; [lia|].
      destruct (Nat.eq_dec (g2 mod R) s) as [Heq | Hne].
      + rewrite rev_of_S_same by assumption; lia.
      + rewrite rev_of_S_other by assumption; lia.
    - unfold rev_of.
      rewrite (proj2 (Nat.ltb_ge s (g1 mod R))) by (pose proof (Nat.mod_upper_bound g1 R ltac:(lia)); lia).
      rewrite (proj2 (Nat.ltb_ge s (g2 mod R))) by (pose proof (Nat.mod_upper_bound g2 R ltac:(lia)); lia).
      rewrite !Nat.add_0_r. apply Nat.Div0.div_le_mono; exact Hle.
  Qed.

  Lemma rev_of_le_S : forall g s, 0 < R -> s < R -> rev_of R (S g) s <= S (rev_of R g s).
  Proof.
    intros g s HR Hs. destruct (Nat.eq_dec (g mod R) s) as [Heq | Hne];
      [rewrite rev_of_S_same by assumption; lia | rewrite rev_of_S_other by assumption; lia].
  Qed.

  Lemma c_arrR_le_drained : forall pc s, c_arrR cp P pc s <= c_drained cp P pc s.
  Proof.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & _).
    intros pc s. destruct pc as [| | | |t ck sub| | |]; cbn [c_arrR c_drained]; try lia.
    destruct sub; try lia; apply rev_of_mono; try lia;
      (destruct (ck =? 0) eqn:Ec; [apply Nat.eqb_eq in Ec | apply Nat.eqb_neq in Ec]); lia.
  Qed.

  Lemma c_arrL_le_drained : forall pc s, c_arrL cp P pc s <= c_drained cp P pc s.
  Proof.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & _).
    intros pc s. destruct pc as [| | | |t ck sub| | |]; cbn [c_arrL c_drained]; try lia.
    destruct sub; try lia; apply rev_of_mono; try lia;
      (destruct (ck =? 0) eqn:Ec; [apply Nat.eqb_eq in Ec | apply Nat.eqb_neq in Ec]); lia.
  Qed.

  Lemma c_drained_le_entered : forall pc s, s < R -> c_drained cp P pc s <= c_entered cp P pc s.
  Proof.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & _).
    intros pc s Hs. destruct pc as [| | | |t ck sub| | |]; cbn [c_drained c_entered]; try lia.
    destruct sub; try lia; apply rev_of_mono; try lia;
      (destruct (ck =? 0) eqn:Ec; [apply Nat.eqb_eq in Ec | apply Nat.eqb_neq in Ec]); lia.
  Qed.

  Lemma c_drained_eq_entered_no_inflight : forall pc s,
    s < R ->
    c_drained cp P pc s = c_entered cp P pc s ->
    ~ In s (cons_queued_stages cp P pc) /\ cons_pending_stage cp P pc <> Some s.
  Proof.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & _).
    intros pc s Hs Heq.
    destruct pc as [| | | |t ck sub| | |]; cbn [c_drained c_entered cons_queued_stages cons_pending_stage] in *;
      try (split; [intros H; exact H | discriminate]).
    fold R C in Heq |- *.
    destruct sub; cbn [In] in *;
      try (split; [intros H; exact H | discriminate]);
      try (split; [intro Hin; destruct Hin as [Hmod | []]; pose proof (rev_of_S_same (t * C + ck) s ltac:(lia) Hmod); lia | discriminate]).
    all: destruct (ck =? 0) eqn:Ec;
      [apply Nat.eqb_eq in Ec; subst ck; rewrite Nat.add_0_r in *; cbn [In]; split;
       [try (intros H; exact H); intro Hin; destruct Hin as [Hmod | []];
        pose proof (rev_of_S_same (t * C) s ltac:(lia) Hmod); lia
       |try discriminate; intro Hinj; injection Hinj as Hmod;
        rewrite rev_of_S_same in Heq by (lia || exact Hmod); lia]
      |apply Nat.eqb_neq in Ec;
       assert (Hpre : S (t * C + ck - 1) = t * C + ck) by lia;
       cbn [In]; split;
       [intro Hin;
        repeat (destruct Hin as [Hmod | Hin];
          [try (pose proof (rev_of_S_same (t * C + ck - 1) s ltac:(lia) Hmod) as Hs1;
                rewrite Hpre in Hs1;
                pose proof (rev_of_mono (t * C + ck) (S (t * C + ck)) s ltac:(lia) ltac:(lia)) as Hm;
                lia);
           try (pose proof (rev_of_S_same (t * C + ck) s ltac:(lia) Hmod) as Hs2;
                pose proof (rev_of_mono (t * C + ck - 1) (t * C + ck) s ltac:(lia) ltac:(lia)) as Hm;
                lia)|]); try contradiction
       |try discriminate; intro Hinj; injection Hinj as Hmod;
        pose proof (rev_of_S_same (t * C + ck) s ltac:(lia) Hmod) as Hs2;
        pose proof (rev_of_mono (t * C + ck - 1) (t * C + ck) s ltac:(lia) ltac:(lia)) as Hm;
        lia]].
  Qed.

  (** ** 2. Producer PC Normalization (eliminates empty scalar/TMA sublists) *)

  Definition norm_pchunk_post (k t ck : nat) (rem : list epoch_action) : prod_pc :=
    match rem with
    | a :: r => PPChunk t ck (PCPost (a :: r))
    | [] =>
        if S ck <? C then
          match cldp_prod_chunk_pre P k t (S ck) with
          | [] => PPChunk t (S ck) PCWait
          | a :: r => PPChunk t (S ck) (PCPre (a :: r))
          end
        else if S t <? T then
          match cldp_prod_tile_pre P k (S t) with
          | [] =>
              match cldp_prod_chunk_pre P k (S t) 0 with
              | [] => PPChunk (S t) 0 PCWait
              | a :: r => PPChunk (S t) 0 (PCPre (a :: r))
              end
          | a :: r => PPChunk (S t) 0 (PCTilePre (a :: r))
          end
        else PPCSyncEnd
    end.

  Definition norm_ptma (k t ck : nat) (ts : prod_tma_sub) : prod_pc :=
    let s := (t * C + ck) mod R in
    match ts with
    | PTmaLocal done [] =>
        match cld_mc_slots cp k s with
        | [] => norm_pchunk_post k t ck (cldp_prod_chunk_post P k t ck)
        | x :: xs => PPChunk t ck (PCTma (PTmaMc [] None (x :: xs)))
        end
    | PTmaMc done None [] => norm_pchunk_post k t ck (cldp_prod_chunk_post P k t ck)
    | _ => PPChunk t ck (PCTma ts)
    end.

  Definition norm_ppc (k : nat) (pc : prod_pc) : prod_pc :=
    match pc with
    | PPPre [] =>
        if 0 <? T then
          match cldp_prod_tile_pre P k 0 with
          | [] =>
              match cldp_prod_chunk_pre P k 0 0 with
              | [] => PPChunk 0 0 PCWait
              | a :: r => PPChunk 0 0 (PCPre (a :: r))
              end
          | a :: r => PPChunk 0 0 (PCTilePre (a :: r))
          end
        else PPCSyncEnd
    | PPChunk t ck (PCTilePre []) =>
        match cldp_prod_chunk_pre P k t ck with
        | [] => PPChunk t ck PCWait
        | a :: r => PPChunk t ck (PCPre (a :: r))
        end
    | PPChunk t ck (PCPre []) => PPChunk t ck PCWait
    | PPChunk t ck (PCMid []) => PPChunk t ck PCExp
    | PPChunk t ck (PCTma ts) => norm_ptma k t ck ts
    | PPChunk t ck (PCPost rem) => norm_pchunk_post k t ck rem
    | _ => pc
    end.

  Lemma norm_pchunk_post_acts : forall k t ck rem,
    t < T -> ck < C ->
    prod_pc_acts cp P k (norm_pchunk_post k t ck rem) =
    prod_pc_acts cp P k (PPChunk t ck (PCPost rem)).
  Proof.
    intros k t ck rem Ht Hck.
    destruct rem as [|a r]; [|reflexivity].
    unfold norm_pchunk_post. cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T.
    destruct (Nat.ltb_spec (S ck) C) as [Hck' | Hck'].
    - replace (C - S ck) with (S (C - S (S ck))) by lia.
      cbn [seq flat_map]. unfold cld_prod_chunk_acts at 1.
      destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a1 r1] eqn:Ep;
        cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T; rewrite ?Ep; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
    - replace (C - S ck) with 0 by lia. cbn [seq flat_map app].
      destruct (Nat.ltb_spec (S t) T) as [Ht' | Ht'].
      + replace (T - S t) with (S (T - S (S t))) by lia.
        cbn [seq flat_map].
        destruct cld_pos_p as (_ & _ & _ & _ & _ & HC & _).
        replace C with (S (C - 1)) at 1 by lia. cbn [seq flat_map].
        replace (C - 1) with (C - S 0) by lia.
        unfold cld_prod_chunk_acts at 1.
        destruct (cldp_prod_tile_pre P k (S t)) as [|at1 rt1] eqn:Et.
        * destruct (cldp_prod_chunk_pre P k (S t) 0) as [|ac1 rc1] eqn:Ec;
            cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T; rewrite ?Et, ?Ec; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
        * cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T.
          replace C with (S (C - 1)) at 1 by lia; cbn [seq flat_map].
          replace (C - 1) with (C - S 0) by lia.
          unfold cld_prod_chunk_acts at 1. repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
      + replace (T - S t) with 0 by lia. reflexivity.
  Qed.

  Lemma norm_ppc_acts : forall k pc,
    ppc_wf cp P k pc ->
    prod_pc_acts cp P k (norm_ppc k pc) = prod_pc_acts cp P k pc.
  Proof.
    intros k pc Hpcwf.
    destruct pc as [rem|idx is_e| | | |rem|t ck sub| |]; try reflexivity.
    - (* PPPre *)
      destruct rem as [|a r]; [|reflexivity].
      unfold norm_ppc. destruct (Nat.ltb_spec 0 T) as [HT | HT].
      + destruct cld_pos_p as (_ & _ & _ & _ & _ & HC & _).
        cbn [prod_pc_acts app]; fold C T.
        replace T with (S (T - 1)) at 1 by lia; cbn [seq flat_map].
        replace (T - 1) with (T - S 0) by lia.
        destruct (cldp_prod_tile_pre P k 0) as [|at1 rt1] eqn:Et.
        * replace C with (S (C - 1)) at 1 by lia; cbn [seq flat_map].
          replace (C - 1) with (C - S 0) by lia.
          unfold cld_prod_chunk_acts at 1.
          destruct (cldp_prod_chunk_pre P k 0 0) as [|ac1 rc1] eqn:Ec;
            cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T; rewrite ?Et, ?Ec; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
        * cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
      + assert (HT0 : T = 0) by lia. unfold T in HT0.
        cbn [prod_pc_acts app]; rewrite HT0; reflexivity.
    - (* PPChunk *)
      destruct Hpcwf as (Ht & Hck & Hsub).
      destruct sub as [rem|rem| |rem| |ts|rem]; try reflexivity.
      + (* PCTilePre *)
        destruct rem as [|a r]; [|reflexivity].
        destruct Hsub as [Hck0 _]; subst ck.
        unfold norm_ppc. destruct cld_pos_p as (_ & _ & _ & _ & _ & HC & _).
        cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T.
        replace C with (S (C - 1)) at 1 by lia; cbn [seq flat_map].
        replace (C - 1) with (C - S 0) by lia.
        unfold cld_prod_chunk_acts at 1.
        destruct (cldp_prod_chunk_pre P k t 0) as [|a1 r1] eqn:Ec;
          cbn [prod_pc_acts pchunk_acts app]; unfold pchunk_tail; fold C T; rewrite ?Ec; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity.
      + (* PCPre *)
        destruct rem as [|a r]; reflexivity.
      + (* PCMid *)
        destruct rem as [|a r]; reflexivity.
      + (* PCTma *)
        unfold norm_ppc, norm_ptma.
        destruct ts as [done [|x todo] | done [x|] todo]; try reflexivity.
        * (* PTmaLocal done [] *)
          destruct (cld_mc_slots cp k ((t * C + ck) mod R)) as [|mx mxs] eqn:Emc.
          -- etransitivity; [apply (norm_pchunk_post_acts k t ck (cldp_prod_chunk_post P k t ck) Ht Hck)|].
             cbn [prod_pc_acts pchunk_acts ptma_acts]; fold C R; rewrite Emc; reflexivity.
          -- cbn [prod_pc_acts pchunk_acts ptma_acts]; fold C R; rewrite Emc; reflexivity.
        * (* PTmaMc done None [] *)
          destruct todo as [|mx mxs]; [|reflexivity].
          etransitivity; [apply (norm_pchunk_post_acts k t ck (cldp_prod_chunk_post P k t ck) Ht Hck)|].
          reflexivity.
      + (* PCPost *)
        apply norm_pchunk_post_acts; assumption.
  Qed.

  Lemma norm_pchunk_post_wf : forall k t ck rem,
    k < 2 -> t < T -> ck < C ->
    forallb (is_sc_r (cld_prod cp k)) rem = true ->
    ppc_wf cp P k (norm_pchunk_post k t ck rem).
  Proof.
    intros k t ck rem Hk Ht Hck Hsc.
    destruct cld_pos_p as (_ & _ & _ & _ & _ & HC & _).
    destruct rem as [|a r]; [|repeat split; assumption].
    unfold norm_pchunk_post.
    destruct (Nat.ltb_spec (S ck) C) as [Hck' | Hck'].
    - pose proof (cldp_Hprod_chunk_pre _ _ Hpok k t (S ck) Hk Ht Hck') as Hp_cpre.
      destruct (cldp_prod_chunk_pre P k t (S ck)) as [|a1 r1]; cbn [ppc_wf]; repeat split; try assumption; exact I.
    - destruct (Nat.ltb_spec (S t) T) as [Ht' | Ht']; [|exact I].
      pose proof (cldp_Hprod_tile_pre _ _ Hpok k (S t) Hk Ht') as Hp_tpre.
      pose proof (cldp_Hprod_chunk_pre _ _ Hpok k (S t) 0 Hk Ht' ltac:(lia)) as Hp_cpre.
      destruct (cldp_prod_tile_pre P k (S t)) as [|at1 rt1];
        [destruct (cldp_prod_chunk_pre P k (S t) 0) as [|ac1 rc1]|];
        cbn [ppc_wf]; repeat split; try assumption; try lia; exact I.
  Qed.

  Lemma norm_ppc_wf : forall k pc,
    k < 2 -> ppc_wf cp P k pc -> ppc_wf cp P k (norm_ppc k pc).
  Proof.
    intros k pc Hk Hpcwf.
    destruct cld_pos_p as (_ & _ & _ & _ & _ & HC & _).
    destruct pc as [rem|idx is_e| | | |rem|t ck sub| |]; try exact Hpcwf.
    - destruct rem as [|a r]; [|exact Hpcwf].
      unfold norm_ppc. destruct (Nat.ltb_spec 0 T) as [HT | HT]; [|exact I].
      pose proof (cldp_Hprod_tile_pre _ _ Hpok k 0 Hk HT) as Hp_tpre.
      pose proof (cldp_Hprod_chunk_pre _ _ Hpok k 0 0 Hk HT ltac:(lia)) as Hp_cpre.
      destruct (cldp_prod_tile_pre P k 0) as [|at1 rt1];
        [destruct (cldp_prod_chunk_pre P k 0 0) as [|ac1 rc1]|];
        cbn [ppc_wf]; repeat split; try assumption; try lia; exact I.
    - destruct Hpcwf as (Ht & Hck & Hsub).
      destruct sub as [rem|rem| |rem| |ts|rem]; try (repeat split; assumption).
      + destruct rem as [|a r]; [|destruct Hsub; repeat split; assumption].
        destruct Hsub as [Hck0 _]; subst ck.
        unfold norm_ppc. pose proof (cldp_Hprod_chunk_pre _ _ Hpok k t 0 Hk Ht Hck) as Hp_cpre.
        destruct (cldp_prod_chunk_pre P k t 0); cbn [ppc_wf]; repeat split; try assumption; exact I.
      + destruct rem as [|a r]; [cbn [ppc_wf]; repeat split; try assumption; exact I | repeat split; assumption].
      + destruct rem as [|a r]; [cbn [ppc_wf]; repeat split; try assumption; exact I | repeat split; assumption].
      + unfold norm_ppc, norm_ptma.
        destruct ts as [done [|x todo] | done [x|] todo]; try (repeat split; assumption).
        * destruct (cld_mc_slots cp k ((t * C + ck) mod R)) as [|mx mxs] eqn:Emc.
          -- apply norm_pchunk_post_wf; try assumption; apply (cldp_Hprod_chunk_post _ _ Hpok); assumption.
          -- cbn [ppc_wf]; repeat split; try assumption; fold C R; rewrite Emc; reflexivity.
        * destruct todo as [|mx mxs]; [|repeat split; assumption].
          apply norm_pchunk_post_wf; try assumption; apply (cldp_Hprod_chunk_post _ _ Hpok); assumption.
      + apply norm_pchunk_post_wf; assumption.
  Qed.

  Lemma norm_pchunk_post_counters : forall k t ck rem s x,
    t < T -> ck < C -> s < R ->
    let pc0 := PPChunk t ck (PCPost rem) in
    let pc1 := norm_pchunk_post k t ck rem in
    ppc_in_init pc1 = ppc_in_init pc0 /\
    (pc1 <> PPDone) /\
    p_started cp P pc1 s = p_started cp P pc0 s /\
    p_exp cp P pc1 s = p_exp cp P pc0 s /\
    (In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s) ->
      p_leg_own cp P k pc1 s x = p_leg_own cp P k pc0 s x) /\
    (In x (cld_mc_slots cp k s) ->
      p_leg_peer cp P k pc1 s x = p_leg_peer cp P k pc0 s x) /\
    p_own_legs_total cp P k pc1 s = p_own_legs_total cp P k pc0 s /\
    p_peer_legs_total cp P k pc1 s = p_peer_legs_total cp P k pc0 s.
  Proof.
    intros k t ck rem s x Ht Hck Hs. cbv zeta.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & HC & _).
    destruct rem as [|a r]; [|repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity].
    unfold norm_pchunk_post.
    assert (Hg_next : forall pc1,
      ppc_in_init pc1 = false -> pc1 <> PPDone ->
      ppc_g P pc1 = S (t * C + ck) ->
      ppc_past_wait pc1 = false -> ppc_past_exp pc1 = false ->
      ppc_own_issued cp P k s x pc1 = false -> ppc_peer_issued cp P k s x pc1 = false ->
      ppc_own_legs_cur cp P k s pc1 = 0 -> ppc_peer_legs_cur cp P k s pc1 = 0 ->
      ppc_in_init pc1 = false /\ (pc1 <> PPDone) /\
      p_started cp P pc1 s = p_started cp P (PPChunk t ck (PCPost [])) s /\
      p_exp cp P pc1 s = p_exp cp P (PPChunk t ck (PCPost [])) s /\
      (In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s) ->
        p_leg_own cp P k pc1 s x = p_leg_own cp P k (PPChunk t ck (PCPost [])) s x) /\
      (In x (cld_mc_slots cp k s) ->
        p_leg_peer cp P k pc1 s x = p_leg_peer cp P k (PPChunk t ck (PCPost [])) s x) /\
      p_own_legs_total cp P k pc1 s = p_own_legs_total cp P k (PPChunk t ck (PCPost [])) s /\
      p_peer_legs_total cp P k pc1 s = p_peer_legs_total cp P k (PPChunk t ck (PCPost [])) s).
    { intros pc1 Hni Hnd Hg Hpw Hpe How Hpr Hol Hpl.
      repeat (match goal with |- _ /\ _ => split end); try exact Hni; try exact Hnd.
      - unfold p_started; rewrite Hg, Hpw, andb_false_r; cbn [ppc_g ppc_past_wait]; fold C R; rewrite andb_true_r.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne];
          [rewrite rev_of_S_same by (lia || exact Heq) | rewrite rev_of_S_other by (lia || exact Hne)]; lia.
      - unfold p_exp; rewrite Hg, Hpe, andb_false_r; cbn [ppc_g ppc_past_exp]; fold C R; rewrite andb_true_r.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne];
          [rewrite rev_of_S_same by (lia || exact Heq) | rewrite rev_of_S_other by (lia || exact Hne)]; lia.
      - intros Hin; unfold p_leg_own; rewrite Hg, How; cbn [ppc_g ppc_own_issued]; fold C R.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne].
        + rewrite rev_of_S_same by (lia || exact Heq).
          assert (Horb : (nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)) = true)
            by (destruct Hin as [H1 | H1]; [rewrite (proj2 (nat_in_list_true_iff _ _) H1) | rewrite (proj2 (nat_in_list_true_iff _ _) H1), orb_true_r]; reflexivity).
          rewrite Horb; cbn; lia.
        + rewrite rev_of_S_other by (lia || exact Hne); cbn; lia.
      - intros Hin; unfold p_leg_peer; rewrite Hg, Hpr; cbn [ppc_g ppc_peer_issued]; fold C R.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne].
        + rewrite rev_of_S_same by (lia || exact Heq). rewrite (proj2 (nat_in_list_true_iff _ _) Hin); cbn; lia.
        + rewrite rev_of_S_other by (lia || exact Hne); cbn; lia.
      - unfold p_own_legs_total; rewrite Hg, Hol; cbn [ppc_g ppc_own_legs_cur]; fold C R.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne];
          [rewrite rev_of_S_same by (lia || exact Heq) | rewrite rev_of_S_other by (lia || exact Hne)]; cbn; lia.
      - unfold p_peer_legs_total; rewrite Hg, Hpl; cbn [ppc_g ppc_peer_legs_cur]; fold C R.
        destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne];
          [rewrite rev_of_S_same by (lia || exact Heq) | rewrite rev_of_S_other by (lia || exact Hne)]; cbn; lia. }
    destruct (Nat.ltb_spec (S ck) C) as [Hck' | Hck'].
    - destruct (cldp_prod_chunk_pre P k t (S ck)); apply Hg_next; try reflexivity; try discriminate; cbn [ppc_g]; lia.
    - destruct (Nat.ltb_spec (S t) T) as [Ht' | Ht'].
      + destruct (cldp_prod_tile_pre P k (S t)); [destruct (cldp_prod_chunk_pre P k (S t) 0)|];
          apply Hg_next; try reflexivity; try discriminate; cbn [ppc_g]; fold C; lia.
      + apply Hg_next; try reflexivity; try discriminate; cbn [ppc_g]; fold T C; nia.
  Qed.

  Lemma norm_ppc_counters : forall k pc s x,
    ppc_wf cp P k pc ->
    ppc_in_init pc = false -> pc <> PPDone -> s < R ->
    let pc1 := norm_ppc k pc in
    ppc_in_init pc1 = false /\ (pc1 <> PPDone) /\
    p_started cp P pc1 s = p_started cp P pc s /\
    p_exp cp P pc1 s = p_exp cp P pc s /\
    (In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s) ->
      p_leg_own cp P k pc1 s x = p_leg_own cp P k pc s x) /\
    (In x (cld_mc_slots cp k s) ->
      p_leg_peer cp P k pc1 s x = p_leg_peer cp P k pc s x) /\
    p_own_legs_total cp P k pc1 s = p_own_legs_total cp P k pc s /\
    p_peer_legs_total cp P k pc1 s = p_peer_legs_total cp P k pc s.
  Proof.
    intros k pc s x Hpcwf Hni Hnd Hs. cbv zeta.
    destruct cld_pos_p as (_ & _ & _ & _ & HR & HC & _).
    destruct pc as [rem|idx is_e| | | |rem|t ck sub| |]; try discriminate Hni; try contradiction;
      try (repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity).
    - (* PPPre *)
      destruct rem as [|a r]; [|repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity].
      unfold norm_ppc.
      destruct (Nat.ltb_spec 0 T) as [HT | HT].
      + destruct (cldp_prod_tile_pre P k 0); [destruct (cldp_prod_chunk_pre P k 0 0)|];
          repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate;
          intros; unfold p_started, p_exp, p_leg_own, p_leg_peer, p_own_legs_total, p_peer_legs_total;
          cbn [ppc_g ppc_past_wait ppc_past_exp ppc_own_issued ppc_peer_issued ppc_own_legs_cur ppc_peer_legs_cur];
          rewrite ?Nat.mul_0_l, ?Nat.add_0_r, ?andb_false_r; reflexivity.
      + assert (HT0 : T = 0) by lia.
        repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate;
          intros; unfold p_started, p_exp, p_leg_own, p_leg_peer, p_own_legs_total, p_peer_legs_total;
          cbn [ppc_g ppc_past_wait ppc_past_exp ppc_own_issued ppc_peer_issued ppc_own_legs_cur ppc_peer_legs_cur];
          fold T; rewrite HT0, ?Nat.mul_0_l, ?andb_false_r; reflexivity.
    - (* PPChunk *)
      destruct Hpcwf as (Ht & Hck & Hsub).
      destruct sub as [rem|rem| |rem| |ts|rem];
        try (repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity).
      + destruct rem as [|a r]; [|repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity].
        unfold norm_ppc; destruct (cldp_prod_chunk_pre P k t ck);
          repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity.
      + destruct rem as [|a r];
          repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity.
      + destruct rem as [|a r];
          repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity.
      + unfold norm_ppc, norm_ptma.
        destruct ts as [done [|y todo] | done [y|] todo];
          try (repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity).
        * (* PTmaLocal done [] *)
          rewrite app_nil_r in Hsub.
          destruct (cld_mc_slots cp k ((t * C + ck) mod R)) as [|mx mxs] eqn:Emc.
          -- (* Both local done and mc empty -> same counters as PCPost []! *)
             destruct (norm_pchunk_post_counters k t ck (cldp_prod_chunk_post P k t ck) s x Ht Hck Hs)
               as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
             repeat (match goal with |- _ /\ _ => split end); try exact A1; try exact A2.
             ++ rewrite A3; reflexivity.
             ++ rewrite A4; reflexivity.
             ++ intros Hin; rewrite A5 by exact Hin. unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Hsub, Emc. rewrite Hsub, Emc. cbn [nat_in_list existsb]; rewrite orb_false_r; reflexivity.
             ++ intros Hin; rewrite A6 by exact Hin. unfold p_leg_peer; cbn [ppc_g ppc_peer_issued]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Emc; rewrite Emc in Hin; destruct Hin.
             ++ rewrite A7; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Hsub, Emc; rewrite Hsub, Emc; cbn [length]; lia.
             ++ rewrite A8; unfold p_peer_legs_total; cbn [ppc_g ppc_peer_legs_cur]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Emc; rewrite Emc; reflexivity.
          -- (* Transition to PTmaMc [] None (mx :: mxs) *)
             repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate.
             ++ intros _; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Hsub; rewrite Hsub; cbn [nat_in_list existsb]; destruct (nat_in_list x (cld_local_slots cp k s)); reflexivity.
             ++ intros _; unfold p_leg_peer; cbn [ppc_g ppc_peer_issued nat_in_list existsb]; rewrite andb_false_r; reflexivity.
             ++ unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R in Hsub |- *.
                destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
                rewrite Heq in Hsub; rewrite Hsub; cbn [length]; lia.
             ++ unfold p_peer_legs_total; cbn [ppc_g ppc_peer_legs_cur]; destruct (_ =? s); reflexivity.
        * (* PTmaMc done None todo *)
          destruct todo as [|mx mxs];
            [|repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; intros; reflexivity].
          rewrite app_nil_r in Hsub.
          destruct (norm_pchunk_post_counters k t ck (cldp_prod_chunk_post P k t ck) s x Ht Hck Hs)
            as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
          repeat (match goal with |- _ /\ _ => split end); try exact A1; try exact A2.
          -- rewrite A3; reflexivity.
          -- rewrite A4; reflexivity.
          -- intros Hin; rewrite A5 by exact Hin. unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R in Hsub |- *.
             destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
             rewrite Heq in Hsub; rewrite Hsub; destruct (nat_in_list x (cld_local_slots cp k s)), (nat_in_list x (cld_mc_slots cp k s)); reflexivity.
          -- intros Hin; rewrite A6 by exact Hin. unfold p_leg_peer; cbn [ppc_g ppc_peer_issued]; fold C R in Hsub |- *.
             destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
             rewrite Heq in Hsub; rewrite Hsub; destruct (nat_in_list x (cld_local_slots cp k s)), (nat_in_list x (cld_mc_slots cp k s)); reflexivity.
          -- rewrite A7; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R in Hsub |- *.
             destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
             rewrite Heq in Hsub; rewrite Hsub; lia.
          -- rewrite A8; unfold p_peer_legs_total; cbn [ppc_g ppc_peer_legs_cur]; fold C R in Hsub |- *.
             destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Heq | Hne]; [|reflexivity].
             rewrite Heq in Hsub; rewrite Hsub; destruct (nat_in_list x (cld_local_slots cp k s)), (nat_in_list x (cld_mc_slots cp k s)); reflexivity.
      + (* PCPost *)
        exact (norm_pchunk_post_counters k t ck rem s x Ht Hck Hs).
  Qed.

  Lemma cld_inv_norm_ppc : forall st p ppc cpc wmap k,
    k < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    cld_inv_body cp P st p (fun k0 => if k0 =? k then norm_ppc k (ppc k) else ppc k0) cpc wmap 1.
  Proof.
    intros st p ppc cpc wmap k Hk HI.
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hpcwf.
    destruct (Hp1 k Hk) as [Hni Hnd].
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try apply (ci_progs_cons _ _ _ _ _ _ _ _ HI);
      try apply (ci_progs_oob _ _ _ _ _ _ _ _ HI);
      try apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI);
      try apply (ci_env_wr _ _ _ _ _ _ _ _ HI);
      try lia.
    - intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [-> | Hne].
      + rewrite norm_ppc_acts by exact Hpcwf; apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk).
      + apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [-> | Hne];
        [apply norm_ppc_wf; assumption | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - intros _. repeat (match goal with |- _ /\ _ => split end);
        try exact Hc1; try exact Hmb_oth; try exact Hpq; try exact Hcq; try exact Hbars.
      + intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [|apply Hp1; exact Hk0].
        destruct cld_pos_p as (_ & _ & _ & _ & HR & _).
        destruct (norm_ppc_counters k (ppc k) 0 0 Hpcwf Hni Hnd ltac:(lia)) as (A1 & A2 & _); auto.
      + intros k0 s Hk0 Hs. destruct (Hempt k0 s Hk0 Hs) as (mb & Hemb & Hrest).
        exists mb; split; [exact Hemb|].
        destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [|exact Hrest].
        destruct (norm_ppc_counters k (ppc k) s 0 Hpcwf Hni Hnd Hs) as (_ & _ & Hps & _).
        rewrite Hps; exact Hrest.
      + intros k0 s Hk0 Hs. destruct (Hfull k0 s Hk0 Hs) as (mb & Hfmb & Hrest).
        exists mb; split; [exact Hfmb|].
        destruct Hrest as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16).
        destruct (Nat.eqb_spec k0 k) as [-> | Hne].
        * assert (Hok1 : (1 - k =? k) = false) by (destruct k as [|[|?]]; try lia; reflexivity).
          rewrite Hok1.
          destruct (norm_ppc_counters k (ppc k) s 0 Hpcwf Hni Hnd Hs) as (_ & _ & _ & Hpe & _ & _ & Hol & _).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end);
            try assumption; try (rewrite Hpe; assumption); try (rewrite Hol; assumption).
          -- intros x Hx; destruct (norm_ppc_counters k (ppc k) s x Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & How & _);
               rewrite How by auto; apply F7; exact Hx.
          -- intros x Hx; destruct (norm_ppc_counters k (ppc k) s x Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & How & _);
               rewrite How by auto; apply F8; exact Hx.
        * assert (Hok1 : 1 - k0 = k) by lia. rewrite (proj2 (Nat.eqb_eq _ _) Hok1).
          destruct (norm_ppc_counters k (ppc k) s 0 Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & _ & _ & _ & Hpl).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end);
            try assumption; try (rewrite Hok1, Hpl, <- Hok1; assumption).
          intros x Hx; destruct (norm_ppc_counters k (ppc k) s x Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & _ & Hpr & _);
            rewrite Hok1; rewrite Hpr by (rewrite <- Hok1; exact Hx); rewrite <- Hok1; apply F9; exact Hx.
      + intros k0 s x Hk0 Hs Hx.
        destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb. specialize (S3 mb Hmb).
        destruct (nat_in_list x (cld_local_slots cp k0 s) || nat_in_list x (cld_mc_slots cp k0 s)) eqn:Eown.
        * destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [|exact S3].
          apply orb_prop in Eown as [E1 | E1]; apply nat_in_list_true_iff in E1;
            destruct (norm_ppc_counters k (ppc k) s x Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & How & _);
            rewrite How by auto; exact S3.
        * destruct (Nat.eqb_spec (1 - k0) k) as [Heq | Hne]; [|exact S3].
          assert (Hx_mc : In x (cld_mc_slots cp (1 - k0) s)).
          { apply (cld_stage_slots_in_iff k0 s x Hk0) in Hx as [Hx | [Hx | Hx]];
              try (apply nat_in_list_true_iff in Hx; rewrite Hx in Eown; cbn in Eown; try rewrite orb_true_r in Eown; discriminate);
              exact Hx. }
          rewrite Heq in Hx_mc |- *; rewrite Heq in S3.
          destruct (norm_ppc_counters k (ppc k) s x Hpcwf Hni Hnd Hs) as (_ & _ & _ & _ & _ & Hpr & _).
          rewrite Hpr by exact Hx_mc; exact S3.
  Qed.

  (** ** 3. Generic Producer Scalar Step in Phase 1 *)

  Lemma step_scalar_prod : forall st r a,
    es_n_roles st = 2 * n ->
    es_n_slots st = 2 * S_ ->
    es_role_threads st = cld_threads ->
    rs_wgmma_queue (es_roles st r) = [] ->
    rs_wgmma_pending_regs (es_roles st r) = [] ->
    r < 2 * n ->
    is_sc_r r a = true ->
    exists st', epoch_step st a = Some st' /\
      epoch_step_outcome st a <> StepErr /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
      es_bars st' = es_bars st /\ es_unfenced st' = es_unfenced st /\
      (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
        rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
        rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
        rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q) /\
        rs_bulk_queue (es_roles st' q) = rs_bulk_queue (es_roles st q) /\
        rs_bulk_pending (es_roles st' q) = rs_bulk_pending (es_roles st q)) /\
      (forall q, q <> r -> es_roles st' q = es_roles st q).
  Proof.
    intros st r a Hnr Hns Hnt Hwq Hpr Hr Hsc.
    assert (Hwf_a : act_wf st a = true).
    { destruct a; try discriminate Hsc; cbn [is_sc_r] in Hsc; apply Nat.eqb_eq in Hsc; subst;
        apply (cld_act_wf_simple cp st _ Hwf Hnr Hns Hnt); exact Hr. }
    destruct a; try discriminate Hsc; cbn [is_sc_r] in Hsc; apply Nat.eqb_eq in Hsc; subst.
    - (* ActScalarRegRead *)
      assert (Hnif : reg_in_flight (es_roles st r) reg = false)
        by (unfold reg_in_flight; rewrite Hwq, Hpr; reflexivity).
      exists st; unfold epoch_step, epoch_step_outcome; rewrite Hwf_a; cbn [epoch_step_core]; rewrite Hnif;
        repeat (match goal with |- _ /\ _ => split end); try discriminate; try reflexivity; intros; repeat split; reflexivity.
    - (* ActScalarRegWrite *)
      assert (Hnif : reg_in_flight (es_roles st r) reg = false)
        by (unfold reg_in_flight; rewrite Hwq, Hpr; reflexivity).
      eexists; unfold epoch_step, epoch_step_outcome; rewrite Hwf_a; cbn [epoch_step_core]; rewrite Hnif;
        repeat (match goal with |- _ /\ _ => split end); try discriminate; try reflexivity;
        [intros q; destruct (Nat.eqb_spec q r) as [-> | Hne]; [rewrite upd_role_same | rewrite upd_role_other by exact Hne]; repeat split
        |intros q Hne; rewrite upd_role_other by exact Hne; reflexivity].
  Qed.

  Lemma cld_step_phase1_prod_sc : forall st p ppc cpc wmap k a rest pc',
    k < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    p (cld_prod cp k) = a :: rest ->
    is_sc_r (cld_prod cp k) a = true ->
    prod_pc_acts cp P k pc' = rest ->
    ppc_wf cp P k pc' ->
    ppc_in_init pc' = false -> pc' <> PPDone ->
    (forall s, s < R -> p_started cp P pc' s = p_started cp P (ppc k) s) ->
    (forall s, s < R -> p_exp cp P pc' s = p_exp cp P (ppc k) s) ->
    (forall s x, s < R -> p_leg_own cp P k pc' s x = p_leg_own cp P k (ppc k) s x) ->
    (forall s x, s < R -> p_leg_peer cp P k pc' s x = p_leg_peer cp P k (ppc k) s x) ->
    (forall s, s < R -> p_own_legs_total cp P k pc' s = p_own_legs_total cp P k (ppc k) s) ->
    (forall s, s < R -> p_peer_legs_total cp P k pc' s = p_peer_legs_total cp P k (ppc k) s) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k a rest pc' Hk HI Hpr Hsc Hrest Hwf' Hni' Hnd'
           Hps Hpe How Hpr' Hol Hpl.
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    destruct (Hpq k Hk) as (Hwqk & _ & Hprk & _).
    destruct (step_scalar_prod st (cld_prod cp k) a
                (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI)
                (ci_threads _ _ _ _ _ _ _ _ HI) Hwqk Hprk (cld_prod_lt k Hk) Hsc)
      as (st1 & Hstep & Hne & E1 & E2 & E3 & E4 & E5 & E6 & E7 & Erol & Eoth).
    split; [exact Hne|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
    exists ppc', cpc, wmap, 1.
    constructor;
      try (rewrite ?E1, ?E2, ?E3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
      try lia.
    - intros k0 Hk0; unfold set_prog, ppc'.
      destruct (Nat.eqb_spec k0 k) as [-> | Hnek].
      + rewrite Nat.eqb_refl; symmetry; exact Hrest.
      + rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; try assumption; unfold n, cld_n_roles_cta; lia).
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c Hk0 Hc; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
      apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
    - intros r0 Hr0; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia).
      apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [exact Hwf' | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - exact (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
    - intros s0 e Hw; rewrite E4 in Hw; rewrite (proj1 (Erol _)); exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end).
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [auto | apply Hp1; exact Hk0].
      + exact Hc1.
      + intros m0 Hm0; rewrite E5; apply Hmb_oth; exact Hm0.
      + (* Empty mbarriers *)
        intros k0 s Hk0 Hs; rewrite E5.
        destruct (Hempt k0 s Hk0 Hs) as (mb & Hemb & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r Hr; rewrite (proj1 (Erol r)); apply F6; exact Hr.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hps by exact Hs |]; exact F10.
        * intros c Hc H1 mbf Hmbf Hpf x Hx; rewrite E4; apply (F12 c Hc H1 mbf Hmbf Hpf x Hx).
        * intros c Hc H1 mbf Hmbf Hpf x Hx; rewrite E4; apply (F13 c Hc H1 mbf Hmbf Hpf x Hx).
        * intros p' cvc Hp' Hcv. destruct (F14 p' cvc Hp' Hcv) as (G1 & G2 & G3).
          split; [|split].
          -- intros Hst0 Hpe0 q; rewrite (proj1 (Erol _)); apply G1;
               [unfold ppc' in Hst0; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite <- Hps by exact Hs|]; exact Hst0 | exact Hpe0].
          -- intros c Hc mbf Hmbf Hpf x Hx; rewrite E4; apply (G2 c Hc mbf Hmbf Hpf x Hx).
          -- intros c Hc mbf Hmbf Hpf x Hx; rewrite E4; apply (G3 c Hc mbf Hmbf Hpf x Hx).
      + (* Full mbarriers *)
        intros k0 s Hk0 Hs; rewrite E5.
        destruct (Hfull k0 s Hk0 Hs) as (mb & Hfmb & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16).
        exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r Hr; rewrite (proj1 (Erol r)); apply F3; exact Hr.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe by exact Hs |]; exact F4.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe by exact Hs |]; exact F5.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe by exact Hs |]; exact F6.
        * intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite How by exact Hs |]; apply F7; exact Hx.
        * intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite How by exact Hs |]; apply F8; exact Hx.
        * intros x Hx; unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq; rewrite Hpr' by exact Hs; rewrite <- Heq |]; apply F9; exact Hx.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
            [rewrite Hol by exact Hs; destruct (Nat.eqb_spec (1 - k) k); [lia | exact F10]
            |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq; rewrite Hpl by exact Hs; rewrite <- Heq |]; exact F10].
        * intros H; apply F13; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite <- Hpe by exact Hs|]; exact H.
        * intros H; apply F14; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite <- Hpe by exact Hs|]; exact H.
      + (* Stage slots *)
        intros k0 s x Hk0 Hs Hx. destruct (Hsl k0 s x Hk0 Hs Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite E7; exact S1.
        * unfold slot_store_fenced, role_env; rewrite E1, E4; exact S2.
        * intros mb Hmb; rewrite E5 in Hmb; specialize (S3 mb Hmb).
          rewrite E4.
          assert (Hleg_eq :
            (if nat_in_list x (cld_local_slots cp k0 s) || nat_in_list x (cld_mc_slots cp k0 s)
             then p_leg_own cp P k0 (ppc' k0) s x else p_leg_peer cp P (1 - k0) (ppc' (1 - k0)) s x) =
            (if nat_in_list x (cld_local_slots cp k0 s) || nat_in_list x (cld_mc_slots cp k0 s)
             then p_leg_own cp P k0 (ppc k0) s x else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s x)).
          { unfold ppc'; destruct (_ || _);
              [destruct (Nat.eqb_spec k0 k) as [-> |]; [apply How; exact Hs | reflexivity]
              |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq; apply Hpr'; exact Hs | reflexivity]]. }
          rewrite Hleg_eq. destruct S3 as [S3a S3b]; split; [exact S3a|].
          intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
          intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
            repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- intros r e Hin; destruct (P3 r e Hin) as (c & Hc & -> & Hle); exists c; rewrite (proj1 (Erol _)); auto.
          -- intros c Hc; rewrite Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); apply P4; exact Hc.
      + (* Producer queues *)
        intros k0 Hk0; cbv zeta; destruct (Erol (cld_prod cp k0)) as (_ & Q1 & Q2 & Q3 & Q4 & Q5);
          rewrite Q1, Q2, Q3, Q4, Q5; apply Hpq; exact Hk0.
      + (* Consumer queues & private slots *)
        intros k0 c Hk0 Hc; cbv zeta; rewrite E4, E5, Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
          apply Hcq; assumption.
      + intros b0; rewrite E6; apply Hbars.
  Qed.

  (** ** 4. Producer [PCWait] Step ([ActMbarTryWait] on [empty[k, s]]) *)

  Lemma cld_step_phase1_prod_wait : forall st p ppc cpc wmap k t ck,
    k < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    ppc k = PPChunk t ck PCWait ->
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    let a := ActMbarTryWait (cld_prod cp k) (cld_mempty cp k s) (negb (Nat.odd q)) true in
    let rest := prod_pc_acts cp P k (PPChunk t ck (PCMid (cldp_prod_chunk_mid P k t ck))) in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k t ck Hk HI Epc g s q a rest.
    destruct cld_pos_p as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hpcwf.
    rewrite Epc in Hpcwf; destruct Hpcwf as (Ht & Hck & _).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    destruct (Hempt k s Hk Hs) as (mbe & Hembe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr & Earrlt & Epst & Ecvcs & EdomL & EdomR & Ecomp).
    assert (Hpst_q : p_started cp P (ppc k) s = q).
    { rewrite Epc; unfold p_started; cbn [ppc_g ppc_past_wait]; rewrite andb_false_r, Nat.add_0_r; apply rev_of_mod_eq; [lia | reflexivity]. }
    rewrite Hpst_q in Epst.
    assert (Hwf_a : act_wf st a = true).
    { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      apply cld_prod_lt; exact Hk. }
    assert (Hvis : mbar_visible_to (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k) mbe = true)
      by (apply Evis; apply cld_prod_lt; exact Hk).
    (* Upper bound on mb_phase mbe: pe <= c_arrL (k, 0) <= c_entered (k, 0) <= pf <= p_exp (ppc k) s = q *)
    assert (Hpe_le_q : mb_phase mbe <= q).
    { destruct (Hfull k s Hk Hs) as (mbf & _ & _ & _ & _ & Hpf_le & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcent & _).
      assert (Hpexp_q : p_exp cp P (ppc k) s = q).
      { rewrite Epc; unfold p_exp; cbn [ppc_g ppc_past_exp]; rewrite andb_false_r, Nat.add_0_r; apply rev_of_mod_eq; [lia | reflexivity]. }
      destruct (Earrb 0 ltac:(lia)) as [Hpe_c _].
      pose proof (c_arrL_le_drained (cpc k 0) s) as Hcd.
      pose proof (c_drained_le_entered (cpc k 0) s Hs) as Hce.
      pose proof (Hcent 0 ltac:(lia)) as Hcf. lia. }
    (* So either mb_phase mbe = q, or S (mb_phase mbe) = q *)
    destruct (Nat.eq_dec (mb_phase mbe) q) as [Hpe_eq | Hpe_ne].
    - (* mb_phase mbe = q: parity mismatches negb (Nat.odd q), so TryWait SUCCEEDS! *)
      assert (Hpar_false : Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q)) = false)
        by (rewrite Hpe_eq; destruct (Nat.odd q); reflexivity).
      assert (Hres : exists st1,
        epoch_step st a = Some st1 /\
        epoch_step_outcome st a <> StepErr /\
        es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
        es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
        es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
        es_unfenced st1 = es_unfenced st /\
        (forall r, r <> cld_prod cp k -> es_roles st1 r = es_roles st r) /\
        (forall q0, rs_vc (es_roles st (cld_prod cp k)) q0 <= rs_vc (es_roles st1 (cld_prod cp k)) q0) /\
        (forall p' cvc, S p' = mb_phase mbe -> mb_completed_vcs mbe p' = Some cvc ->
          forall q0, cvc q0 <= rs_vc (es_roles st1 (cld_prod cp k)) q0) /\
        rs_wgmma_queue (es_roles st1 (cld_prod cp k)) = rs_wgmma_queue (es_roles st (cld_prod cp k)) /\
        rs_wgmma_pending_smem (es_roles st1 (cld_prod cp k)) = rs_wgmma_pending_smem (es_roles st (cld_prod cp k)) /\
        rs_wgmma_pending_regs (es_roles st1 (cld_prod cp k)) = rs_wgmma_pending_regs (es_roles st (cld_prod cp k)) /\
        rs_bulk_queue (es_roles st1 (cld_prod cp k)) = rs_bulk_queue (es_roles st (cld_prod cp k)) /\
        rs_bulk_pending (es_roles st1 (cld_prod cp k)) = rs_bulk_pending (es_roles st (cld_prod cp k))).
      { destruct (mb_phase mbe) as [|prev] eqn:Epe.
        - exists st. unfold epoch_step, epoch_step_outcome; rewrite Hwf_a; unfold a; cbn [epoch_step_core];
            rewrite Hembe, Hvis, Epe, Hpar_false.
          repeat (match goal with |- _ /\ _ => split end); try discriminate; try reflexivity; try (intros; lia).
        - destruct (Ecvcs prev ltac:(lia)) as [cvc Hcvc].
          set (rs0 := es_roles st (cld_prod cp k)).
          set (st1 := upd_role st (cld_prod cp k) (set_role_vc rs0 (vc_join (rs_vc rs0) cvc))).
          exists st1. unfold epoch_step, epoch_step_outcome; rewrite Hwf_a; unfold a; cbn [epoch_step_core];
            rewrite Hembe, Hvis, Epe, Hpar_false, Hcvc.
          repeat (match goal with |- _ /\ _ => split end); try discriminate; try reflexivity.
          + intros r Hne; unfold st1; rewrite upd_role_other by exact Hne; reflexivity.
          + intros q0; unfold st1; rewrite upd_role_same; cbn [rs_vc set_role_vc]; apply vc_join_ge_l.
          + intros p' cvc' Hp' Hcvc' q0; injection Hp' as <-; rewrite Hcvc in Hcvc'; injection Hcvc' as <-;
              unfold st1; rewrite upd_role_same; cbn [rs_vc set_role_vc]; apply vc_join_ge_r.
          + unfold st1; rewrite upd_role_same; reflexivity.
          + unfold st1; rewrite upd_role_same; reflexivity.
          + unfold st1; rewrite upd_role_same; reflexivity.
          + unfold st1; rewrite upd_role_same; reflexivity.
          + unfold st1; rewrite upd_role_same; reflexivity. }
      destruct Hres as (st1 & Hstep & Hnoerr & E1 & E2 & E3 & E4 & E5 & E6 & E7 & Eoth & Evc_ge & Evc_cvc & Q1 & Q2 & Q3 & Q4 & Q5).
      split; [exact Hnoerr|].
      intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
      set (pc' := PPChunk t ck (PCMid (cldp_prod_chunk_mid P k t ck))).
      set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
      exists ppc', cpc, wmap, 1.
      assert (Hwf_mid : forallb (is_sc_r (cld_prod cp k)) (cldp_prod_chunk_mid P k t ck) = true)
        by (apply (cldp_Hprod_chunk_mid _ _ Hpok); assumption).
      assert (Evc_all : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
      { intros r q0; destruct (Nat.eqb_spec r (cld_prod cp k)) as [-> | Hne];
          [apply Evc_ge | rewrite Eoth by exact Hne; lia]. }
      constructor;
        try (rewrite ?E1, ?E2, ?E3; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try lia.
      + intros k0 Hk0; unfold set_prog, ppc'.
        destruct (Nat.eqb_spec k0 k) as [-> | Hnek];
          [rewrite Nat.eqb_refl; reflexivity
          |rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
           apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0)].
      + intros k0 c Hk0 Hc; unfold set_prog.
        rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
        apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
      + intros r0 Hr0; unfold set_prog.
        rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia).
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
          [repeat split; assumption | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
      + exact (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
      + intros s0 e Hw; rewrite E4 in Hw; rewrite Eoth by (pose proof (cld_prod_lt k Hk); unfold env_r; lia); exact (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw).
      + intros _. repeat (match goal with |- _ /\ _ => split end).
        * intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [split; [reflexivity | discriminate] | apply Hp1; exact Hk0].
        * exact Hc1.
        * intros m0 Hm0; rewrite E5; apply Hmb_oth; exact Hm0.
        * (* Empty mbarriers *)
          intros k0 s0 Hk0 Hs0; rewrite E5.
          destruct (Hempt k0 s0 Hk0 Hs0) as (mb & Hemb & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r Hr; eapply mbar_visible_to_mono; [apply Evc_all | apply F6; exact Hr].
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [|exact F10].
             unfold p_started, pc'; cbn [ppc_g ppc_past_wait]; fold C R g s.
             destruct (Nat.eqb_spec s s0) as [Hs_eq | Hnes].
             ++ subst s0; rewrite Hembe in Hemb; injection Hemb as <-.
                rewrite rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia.
             ++ rewrite Epc in F10; unfold p_started in F10; cbn [ppc_g ppc_past_wait] in F10;
                  rewrite andb_false_r in F10; exact F10.
          -- intros c Hc H1 mbf Hmbf Hpf x Hx; rewrite E4; apply (F12 c Hc H1 mbf Hmbf Hpf x Hx).
          -- intros c Hc H1 mbf Hmbf Hpf x Hx; rewrite E4; apply (F13 c Hc H1 mbf Hmbf Hpf x Hx).
          -- intros p' cvc Hp' Hcv. destruct (F14 p' cvc Hp' Hcv) as (G1 & G2 & G3).
             split; [|split].
             ++ intros Hst0 Hpe0 q0.
                unfold ppc' in Hst0; destruct (Nat.eqb_spec k0 k) as [-> | Hnek].
                ** destruct (Nat.eqb_spec s s0) as [Hs_eq | Hnes].
                   --- subst s0; rewrite Hembe in Hemb; injection Hemb as <-.
                       apply (Evc_cvc p' cvc Hpe0 Hcv q0).
                   --- eapply Nat.le_trans; [apply G1; [|exact Hpe0] | apply Evc_all].
                       rewrite Epc; unfold p_started, pc' in Hst0 |- *; cbn [ppc_g ppc_past_wait] in Hst0 |- *;
                         fold C R g s in Hst0; rewrite (proj2 (Nat.eqb_neq s s0) Hnes) in Hst0;
                         rewrite andb_false_r; exact Hst0.
                ** eapply Nat.le_trans; [apply G1; assumption | apply Evc_all].
             ++ intros c Hc mbf Hmbf Hpf x Hx; rewrite E4; apply (G2 c Hc mbf Hmbf Hpf x Hx).
             ++ intros c Hc mbf Hmbf Hpf x Hx; rewrite E4; apply (G3 c Hc mbf Hmbf Hpf x Hx).
        * (* Full mbarriers *)
          intros k0 s0 Hk0 Hs0; rewrite E5.
          assert (Hp_same : p_exp cp P pc' s0 = p_exp cp P (ppc k) s0 /\
            (forall x, p_leg_own cp P k pc' s0 x = p_leg_own cp P k (ppc k) s0 x) /\
            (forall x, p_leg_peer cp P k pc' s0 x = p_leg_peer cp P k (ppc k) s0 x) /\
            p_own_legs_total cp P k pc' s0 = p_own_legs_total cp P k (ppc k) s0 /\
            p_peer_legs_total cp P k pc' s0 = p_peer_legs_total cp P k (ppc k) s0)
            by (rewrite Epc; repeat split; reflexivity).
          destruct Hp_same as (Sexp & Sown & Speer & Sol & Spl).
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & Hfmb & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- intros r Hr; eapply mbar_visible_to_mono; [apply Evc_all | apply F3; exact Hr].
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sexp |]; exact F4.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sexp |]; exact F5.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sexp |]; exact F6.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sown |]; apply F7; exact Hx.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sown |]; apply F8; exact Hx.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Speer, <- Heq |]; apply F9; exact Hx.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
               [rewrite Sol; destruct (Nat.eqb_spec (1 - k) k); [lia | exact F10]
               |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Spl, <- Heq |]; exact F10].
          -- intros H; apply F13; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite <- Sexp |]; exact H.
          -- intros H; apply F14; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite <- Sexp |]; exact H.
        * (* Stage slots *)
          intros k0 s0 x Hk0 Hs0 Hx. destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- unfold slot_reads_fenced; rewrite E7; exact S1.
          -- unfold slot_store_fenced, role_env; rewrite E1, E4; exact S2.
          -- intros mb Hmb; rewrite E5 in Hmb; specialize (S3 mb Hmb); rewrite E4.
             assert (Hle : (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                            then p_leg_own cp P k0 (ppc' k0) s0 x else p_leg_peer cp P (1 - k0) (ppc' (1 - k0)) s0 x) =
                           (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                            then p_leg_own cp P k0 (ppc k0) s0 x else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s0 x))
               by (unfold ppc'; destruct (_ || _); [destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Epc |] | destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Epc |]]; reflexivity).
             rewrite Hle; destruct S3 as [S3a S3b]; split; [exact S3a|].
             intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
             intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
               repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r e Hin; destruct (P3 r e Hin) as (c & Hc & -> & Hle'); exists c;
                  rewrite Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); auto.
             ++ intros c Hc; rewrite Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia); apply P4; exact Hc.
        * (* Producer queues *)
          intros k0 Hk0; cbv zeta; destruct (Nat.eqb_spec k0 k) as [-> | Hnek];
            [rewrite Q1, Q2, Q3, Q4, Q5 | rewrite Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia)];
            apply Hpq; exact Hk0.
        * (* Consumer queues & private slots *)
          intros k0 c Hk0 Hc; cbv zeta; rewrite E4, E5, Eoth by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
            apply Hcq; assumption.
        * intros b0; rewrite E6; apply Hbars.
    - (* S (mb_phase mbe) = q: parity matches negb (Nat.odd q), so TryWait returns StepBlocked! *)
      assert (Hpe_prev : S (mb_phase mbe) = q) by lia.
      assert (Hpar_true : Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q)) = true).
      { rewrite <- Hpe_prev, Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd (mb_phase mbe)); reflexivity. }
      split.
      + unfold epoch_step_outcome; rewrite Hwf_a; unfold a; rewrite Hembe, Hvis, Hpar_true; discriminate.
      + intros st' Hs'; unfold epoch_step in Hs'; rewrite Hwf_a in Hs'; unfold a in Hs'; cbn [epoch_step_core] in Hs';
          rewrite Hembe, Hvis, Hpar_true in Hs'; discriminate.
  Qed.

  (** ** 5. Producer [PCExp] Step ([ActMbarExpectTx] on [full[k, s]]) *)

  Lemma cld_step_phase1_prod_exp : forall st p ppc cpc wmap k t ck,
    k < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    ppc k = PPChunk t ck PCExp ->
    let g := t * C + ck in
    let s := g mod R in
    let a := ActMbarExpectTx (cld_prod cp k) (cld_mfull cp k s) (cld_total_legs cp k s) true in
    let rest := prod_pc_acts cp P k (PPChunk t ck (PCTma (PTmaLocal [] (cld_local_slots cp k s)))) in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k t ck Hk HI Epc g s a rest.
    destruct cld_pos_p as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hpcwf.
    rewrite Epc in Hpcwf; destruct Hpcwf as (Ht & Hck & _).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    destruct (Hfull k s Hk Hs) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    set (q := g / R).
    assert (Hpexp_q : p_exp cp P (ppc k) s = q).
    { rewrite Epc; unfold p_exp; cbn [ppc_g ppc_past_exp]; rewrite andb_false_r, Nat.add_0_r; apply rev_of_mod_eq; [lia | reflexivity]. }
    assert (Hpst_sq : p_started cp P (ppc k) s = S q).
    { rewrite Epc; unfold p_started; cbn [ppc_g ppc_past_wait]; fold C R g s; rewrite Nat.eqb_refl, rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia. }
    (* Prove mb_phase mbf = q! *)
    assert (Hpf_eq : mb_phase mbf = q).
    { destruct (Hempt k s Hk Hs) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
      rewrite Hpst_sq in Epst.
      destruct (Earrb 0 ltac:(lia)) as [Hpe_c _].
      pose proof (c_arrL_le_drained (cpc k 0) s) as Hcd.
      pose proof (c_drained_le_entered (cpc k 0) s Hs) as Hce.
      pose proof (Fcent 0 ltac:(lia)) as Hcf. lia. }
    assert (Harr0 : mb_arrived mbf = 0) by lia.
    destruct (Ftx0 ltac:(lia)) as [Htx0 Hcmp0].
    assert (Hlegs_pos : 0 < cld_total_legs cp k s) by (apply cld_total_legs_pos; assumption).
    assert (Hwf_a : act_wf st a = true).
    { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      apply cld_prod_lt; exact Hk. }
    assert (Hvis : mbar_visible_to (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k) mbf = true)
      by (apply Fvis; apply cld_prod_lt; exact Hk).
    set (mb1 := mk_mbar_record
                  (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                  (mb_phase mbf) (mb_arrived mbf + 1) (mb_pending_tx mbf + cld_total_legs cp k s)
                  (mb_issued_tmas mbf) (mb_completed_tmas mbf)
                  (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st (cld_prod cp k))))
                  (mb_phase_slots mbf) (mb_completed_vcs mbf)).
    assert (Hstep : epoch_step st a = Some (upd_mbar st (cld_mfull cp k s) mb1)).
    { unfold epoch_step; rewrite Hwf_a; unfold a; cbn [epoch_step_core]; rewrite Hmbf, Hvis, Fia, Harr0; cbn [negb Nat.eqb Nat.add Nat.leb andb].
      unfold mbar_maybe_complete; cbn [mb_pending_tx]; rewrite Htx0, Nat.add_0_l; rewrite (proj2 (Nat.eqb_neq _ 0)) by lia; rewrite andb_false_r; cbn [andb]; unfold mb1; rewrite Fia, Harr0, Htx0; reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (pc' := PPChunk t ck (PCTma (PTmaLocal [] (cld_local_slots cp k s)))).
    set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
    exists ppc', cpc, wmap, 1.
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try lia.
    - intros k0 Hk0; unfold set_prog, ppc'.
      destruct (Nat.eqb_spec k0 k) as [-> | Hnek];
        [rewrite Nat.eqb_refl; reflexivity
        |rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
         apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - intros k0 c Hk0 Hc; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
      apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
    - intros r0 Hr0; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia).
      apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
        [repeat split; assumption | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - exact (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
    - exact (ci_env_wr _ _ _ _ _ _ _ _ HI).
    - intros _. repeat (match goal with |- _ /\ _ => split end).
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [split; [reflexivity | discriminate] | apply Hp1; exact Hk0].
      + exact Hc1.
      + intros m0 Hm0; rewrite upd_mbar_other by (destruct (Hm0 k s Hk Hs); auto); apply Hmb_oth; exact Hm0.
      + (* Empty mbarriers *)
        intros k0 s0 Hk0 Hs0.
        rewrite upd_mbar_other by (intro Heq; symmetry in Heq; exact (cld_mfull_ne_mempty k s k0 s0 Hs Hs0 Heq)).
        destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & Hembe & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Epc in R10 |]; exact R10.
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; cbn [mb_phase] in Hpf0.
             apply (R12 c Hc H1 mbf Hmbf Hpf0 x Hx).
          -- rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R12 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx).
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
          destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->].
             rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; cbn [mb_phase] in Hpf0.
             rewrite Ek in *; apply (R13 c Hc H1 mbf Hmbf Hpf0 x Hx).
          -- rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R13 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx).
        * intros p' cvc Hp' Hcv; destruct (R14 p' cvc Hp' Hcv) as (G1 & G2 & G3); split; [|split].
          -- intros Hst0; unfold ppc' in Hst0; destruct (Nat.eqb_spec k0 k) as [-> |]; [intros Hpe0 q0; apply G1; [rewrite Epc; exact Hst0 | exact Hpe0] | apply G1; exact Hst0].
          -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
             ++ apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
                rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; cbn [mb_phase] in Hpf0.
                apply (G2 c Hc mbf Hmbf Hpf0 x Hx).
             ++ rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G2 c Hc mbf0 Hmbf0 Hpf0 x Hx).
          -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem].
             ++ apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->].
                rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; cbn [mb_phase] in Hpf0.
                rewrite Ek in *; apply (G3 c Hc mbf Hmbf Hpf0 x Hx).
             ++ rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G3 c Hc mbf0 Hmbf0 Hpf0 x Hx).
      + (* Full mbarriers *)
        intros k0 s0 Hk0 Hs0.
        assert (Hlegs_eq :
          (forall x, p_leg_own cp P k pc' s0 x = p_leg_own cp P k (ppc k) s0 x) /\
          (forall x, p_leg_peer cp P k pc' s0 x = p_leg_peer cp P k (ppc k) s0 x) /\
          p_own_legs_total cp P k pc' s0 = p_own_legs_total cp P k (ppc k) s0 /\
          p_peer_legs_total cp P k pc' s0 = p_peer_legs_total cp P k (ppc k) s0).
        { rewrite Epc; repeat split; intros;
            unfold p_leg_own, p_leg_peer, p_own_legs_total, p_peer_legs_total, pc';
            cbn [ppc_g ppc_own_issued ppc_peer_issued ppc_own_legs_cur ppc_peer_legs_cur nat_in_list existsb length];
            rewrite ?andb_false_r; try reflexivity; destruct (_ =? s0); reflexivity. }
        destruct Hlegs_eq as (Sown & Speer & Sol & Spl).
        destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
        * apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
          rewrite upd_mbar_same. exists mb1.
          assert (Hpexp' : p_exp cp P (ppc' k) s = S q).
          { unfold ppc'; rewrite Nat.eqb_refl; unfold p_exp, pc'; cbn [ppc_g ppc_past_exp]; fold C R g s;
              rewrite Nat.eqb_refl, rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia. }
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); unfold mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; try reflexivity; try assumption.
          -- lia.
          -- lia.
          -- lia.
          -- intros x Hx; unfold ppc'; rewrite Nat.eqb_refl, Sown; apply FownL; exact Hx.
          -- intros x Hx; unfold ppc'; rewrite Nat.eqb_refl, Sown; apply FownM; exact Hx.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec (1 - k) k); [lia | apply FpeerM; exact Hx].
          -- unfold ppc'; rewrite Nat.eqb_refl, Sol; destruct (Nat.eqb_spec (1 - k) k); [lia | exact Fiss].
          -- intro H; lia.
          -- intros _; lia.
        * rewrite upd_mbar_other by exact Hnem.
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & Hmb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16).
          assert (Hpexp_other : p_exp cp P (ppc' k0) s0 = p_exp cp P (ppc k0) s0).
          { unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [|reflexivity].
            assert (Hsne : s0 <> s) by (intro Heq; subst; apply Hnem; reflexivity).
            rewrite Epc; unfold p_exp, pc'; cbn [ppc_g ppc_past_exp]; fold C R g s.
            rewrite (proj2 (Nat.eqb_neq s s0) ltac:(lia)), andb_false_r; reflexivity. }
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end);
            try assumption; try (rewrite Hpexp_other; assumption).
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sown |]; apply R7; exact Hx.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Sown |]; apply R8; exact Hx.
          -- intros x Hx; unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Speer, <- Heq |]; apply R9; exact Hx.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
               [rewrite Sol; destruct (Nat.eqb_spec (1 - k) k); [lia | exact R10]
               |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Spl, <- Heq |]; exact R10].
      + (* Stage slots *)
        intros k0 s0 x Hk0 Hs0 Hx. destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb Hmb.
        assert (Hleg : (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                        then p_leg_own cp P k0 (ppc' k0) s0 x else p_leg_peer cp P (1 - k0) (ppc' (1 - k0)) s0 x) =
                       (if nat_in_list x (cld_local_slots cp k0 s0) || nat_in_list x (cld_mc_slots cp k0 s0)
                        then p_leg_own cp P k0 (ppc k0) s0 x else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s0 x)).
        { unfold ppc'; destruct (_ || _);
            [destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Epc; unfold p_leg_own, pc'; cbn [ppc_g ppc_own_issued nat_in_list existsb]; rewrite andb_false_r; reflexivity | reflexivity]
            |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Epc; reflexivity | reflexivity]]. }
        rewrite Hleg.
        destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
        * apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
          rewrite upd_mbar_same in Hmb; injection Hmb as <-. apply (S3 mbf Hmbf).
        * rewrite upd_mbar_other in Hmb by exact Hnem; apply (S3 mb Hmb).
      + exact Hpq.
      + (* Consumer queues & private slots *)
        intros k0 c Hk0 Hc.
        destruct (Hcq k0 c Hk0 Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros s0 p0 Hs0 Hp0 mb cvc Hmb Hcv;
            destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb; injection Hmb as <-; exact (C4 s p0 Hs Hp0 mbf cvc Hmbf Hcv)
            |rewrite upd_mbar_other in Hmb by exact Hnem; exact (C4 s0 p0 Hs0 Hp0 mb cvc Hmb Hcv)].
        * intros s0 ph Hs0 Hd mb Hmb Hph.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same in Hmb; injection Hmb as <-; apply (C6 s ph Hs Hd mbf Hmbf Hph).
          -- rewrite upd_mbar_other in Hmb by exact Hnem; apply (C6 s0 ph Hs0 Hd mb Hmb Hph).
      + exact Hbars.
  Qed.

  (** ** 6. Producer [PCTma] Step (Unified Own-CTA & Peer-CTA TMA Issue) *)

  Lemma cld_step_phase1_tma_issue : forall st p ppc cpc wmap k tk t ck x pc' rest,
    k < 2 -> tk < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    t < T -> ck < C ->
    let a := ActMbarTmaIssue (cld_prod cp k) (cld_mfull cp tk s) [cld_slot cp tk x] in
    p (cld_prod cp k) = a :: rest ->
    prod_pc_acts cp P k pc' = rest ->
    ppc_wf cp P k pc' ->
    ppc_in_init pc' = false -> pc' <> PPDone ->
    (* Target slot [x] is owned by producer [k]'s TMA at [(tk, s)] *)
    (tk = k -> In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s)) ->
    (tk = 1 - k -> In x (cld_mc_slots cp k s)) ->
    (* Producer [k] has already passed [PCWait] and [PCExp] for chunk [g] *)
    ppc_g P (ppc k) = g ->
    p_started cp P (ppc k) s = S q ->
    (forall s0, s0 < R -> p_started cp P pc' s0 = p_started cp P (ppc k) s0) ->
    (forall s0, s0 < R -> p_exp cp P pc' s0 = p_exp cp P (ppc k) s0) ->
    (* Counter deltas: only [(tk, s, x)] increments by 1 (from [q] to [S q]) *)
    (tk = k ->
      p_leg_own cp P k (ppc k) s x = q /\
      p_leg_own cp P k pc' s x = S q /\
      (forall s0 y, s0 < R -> (s0 <> s \/ y <> x) -> p_leg_own cp P k pc' s0 y = p_leg_own cp P k (ppc k) s0 y) /\
      (forall s0 y, s0 < R -> p_leg_peer cp P k pc' s0 y = p_leg_peer cp P k (ppc k) s0 y) /\
      p_own_legs_total cp P k pc' s = S (p_own_legs_total cp P k (ppc k) s) /\
      (forall s0, s0 < R -> s0 <> s -> p_own_legs_total cp P k pc' s0 = p_own_legs_total cp P k (ppc k) s0) /\
      (forall s0, s0 < R -> p_peer_legs_total cp P k pc' s0 = p_peer_legs_total cp P k (ppc k) s0)) ->
    (tk = 1 - k ->
      p_leg_peer cp P k (ppc k) s x = q /\
      p_leg_peer cp P k pc' s x = S q /\
      (forall s0 y, s0 < R -> (s0 <> s \/ y <> x) -> p_leg_peer cp P k pc' s0 y = p_leg_peer cp P k (ppc k) s0 y) /\
      (forall s0 y, s0 < R -> p_leg_own cp P k pc' s0 y = p_leg_own cp P k (ppc k) s0 y) /\
      p_peer_legs_total cp P k pc' s = S (p_peer_legs_total cp P k (ppc k) s) /\
      (forall s0, s0 < R -> s0 <> s -> p_peer_legs_total cp P k pc' s0 = p_peer_legs_total cp P k (ppc k) s0) /\
      (forall s0, s0 < R -> p_own_legs_total cp P k pc' s0 = p_own_legs_total cp P k (ppc k) s0)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k tk t ck x pc' rest Hk Htk HI g s q Ht Hck a Hpr Hrest Hwf' Hni' Hnd'
           Hown_in Hpeer_in Hpg_eq Hpst_sq Hps_eq Hpe_eq Hdel_own Hdel_peer.
    destruct cld_pos_p as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hx_stg : In x (cld_stage_slots cp tk s)).
    { apply (cld_stage_slots_in_iff tk s x Htk). destruct (Nat.eq_dec tk k) as [-> | Hne].
      - destruct (Hown_in eq_refl) as [H1 | H1]; auto.
      - assert (Htk1 : tk = 1 - k) by lia. right; right; replace (1 - tk) with k by lia; apply Hpeer_in; exact Htk1. }
    assert (Hx_lt : x < S_) by (apply (cld_stage_slot_lt tk s x Htk Hs Hx_stg)).
    (* Target full mbarrier [full[tk, s]] *)
    destruct (Hfull tk s Htk Hs) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    (* Producer [k]'s empty mbarrier [empty[k, s]] *)
    destruct (Hempt k s Hk Hs) as (mbe & Hembe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr & Earrlt & Epst & Ecvcs & EdomL & EdomR & Ecomp).
    (* Show mb_phase mbf = q AND slot [(tk, x)] has leg_cnt = q! *)
    assert (Hown_flag : (nat_in_list x (cld_local_slots cp tk s) || nat_in_list x (cld_mc_slots cp tk s)) = (tk =? k)).
    { destruct (cld_stage_parts_nodup tk s Htk Hs) as (_ & _ & _ & _ & Hdisj_lp & Hdisj_mp).
      destruct (Nat.eqb_spec tk k) as [-> | Hne].
      - destruct (Hown_in eq_refl) as [H1 | H1];
          [rewrite (proj2 (nat_in_list_true_iff _ _) H1) | rewrite (proj2 (nat_in_list_true_iff _ _) H1), orb_true_r]; reflexivity.
      - assert (Htk1 : tk = 1 - k) by lia. specialize (Hpeer_in Htk1).
        assert (H1 : ~ In x (cld_local_slots cp tk s)).
        { intro Hin. eapply (Hdisj_lp x); [exact Hin | replace (1 - tk) with k by lia; exact Hpeer_in]. }
        assert (H2 : ~ In x (cld_mc_slots cp tk s)).
        { intro Hin. eapply (Hdisj_mp x); [exact Hin | replace (1 - tk) with k by lia; exact Hpeer_in]. }
        rewrite (proj2 (nat_in_list_false_iff _ _) H1), (proj2 (nat_in_list_false_iff _ _) H2); reflexivity. }
    assert (Hleg_q : (if nat_in_list x (cld_local_slots cp tk s) || nat_in_list x (cld_mc_slots cp tk s)
                      then p_leg_own cp P tk (ppc tk) s x
                      else p_leg_peer cp P (1 - tk) (ppc (1 - tk)) s x) = q).
    { rewrite Hown_flag; destruct (Nat.eqb_spec tk k) as [-> | Hne].
      - destruct (Hdel_own eq_refl) as [H0 _]; exact H0.
      - assert (Htk1 : tk = 1 - k) by lia. replace (1 - tk) with k by lia.
        destruct (Hdel_peer Htk1) as [H0 _]; exact H0. }
    assert (Hpf_eq : mb_phase mbf = q).
    { assert (Hpf_le_q : mb_phase mbf <= q).
      { destruct (Nat.eq_dec tk k) as [-> | Hne].
        - destruct (Hown_in eq_refl) as [H1 | H1];
            [pose proof (FownL x H1) | pose proof (FownM x H1)];
            destruct (Hdel_own eq_refl) as [H0 _]; lia.
        - assert (Htk1 : tk = 1 - k) by lia.
          specialize (Hpeer_in Htk1).
          replace k with (1 - tk) in Hpeer_in by lia.
          pose proof (FpeerM x Hpeer_in) as Hpm.
          replace (1 - tk) with k in Hpm by lia.
          destruct (Hdel_peer Htk1) as [H0 _]; lia. }
      assert (Hq_le_pf : q <= mb_phase mbf).
      { rewrite Hpst_sq in Epst.
        destruct (Earrb 0 ltac:(lia)) as (HpeL & _ & HpeR & _).
        destruct (Nat.eq_dec tk k) as [-> | Hne].
        - pose proof (c_arrL_le_drained (cpc k 0) s); pose proof (c_drained_le_entered (cpc k 0) s Hs);
            pose proof (Fcent 0 ltac:(lia)); lia.
        - assert (Htk1 : tk = 1 - k) by lia; rewrite Htk1 in Fcent.
          pose proof (c_arrR_le_drained (cpc (1 - k) 0) s); pose proof (c_drained_le_entered (cpc (1 - k) 0) s Hs);
            pose proof (Fcent 0 ltac:(lia)); lia. }
      lia. }
    (* Prove slot_writable_by, slot_reads_fenced, slot_store_fenced on [(tk, x)]! *)
    destruct (Hsl tk s x Htk Hs Hx_stg) as (Hrf & Hsf & Hsl_full).
    specialize (Hsl_full mbf Hmbf).
    destruct Hsl_full as [_ Hsl_idle].
    rewrite Hleg_q, Hpf_eq in Hsl_idle. specialize (Hsl_idle eq_refl).
    assert (Hwritable : slot_writable_by (rs_vc (es_roles st (cld_prod cp k))) (es_slots st (cld_slot cp tk x)) = true).
    { destruct q as [|p'] eqn:Eq.
      - destruct Hsl_idle as [Hsl0 _]; rewrite (Hsl0 eq_refl); reflexivity.
      - destruct Hsl_idle as [_ Hsl1]; destruct (Hsl1 p' eq_refl) as (Hprox & (we & Hwr & Hwe_cvc) & Hrds & _ & Hown).
        (* Producer k passed PCWait for q = S p' -> mb_phase mbe = S p' and prod k dominates cvc_empty[k, s, p']! *)
        assert (Hmbe_pe : mb_phase mbe = S p').
        { rewrite Hpst_sq in Epst.
          destruct (Earrb 0 ltac:(lia)) as (HpeL & _ & HpeR & _).
          destruct (Nat.eq_dec tk k) as [-> | Hne].
          - pose proof (c_arrL_le_drained (cpc k 0) s); pose proof (c_drained_le_entered (cpc k 0) s Hs);
              pose proof (Fcent 0 ltac:(lia)); lia.
          - assert (Htk1 : tk = 1 - k) by lia; rewrite Htk1 in Fcent.
            pose proof (c_arrR_le_drained (cpc (1 - k) 0) s); pose proof (c_drained_le_entered (cpc (1 - k) 0) s Hs);
              pose proof (Fcent 0 ltac:(lia)); lia. }
        destruct (Ecvcs p' ltac:(lia)) as [cvc_e Hcvc_e].
        destruct (Ecomp p' cvc_e ltac:(lia) Hcvc_e) as (Hprod_dom & Hdom_k & Hdom_ok).
        assert (Hprod_cvc : forall q0, cvc_e q0 <= rs_vc (es_roles st (cld_prod cp k)) q0)
          by (apply Hprod_dom; lia).
        (* Owner must be OwnerNone because all consumers of CTA tk have c_drained = c_entered = S p'! *)
        assert (Hown_none : sl_owner (es_slots st (cld_slot cp tk x)) = OwnerNone).
        { destruct (sl_owner (es_slots st (cld_slot cp tk x))) eqn:Eown; try contradiction; try reflexivity.
          destruct Hown as (Hrds_ne & _ & _ & Hrds_fa).
          match type of Hrds_ne with ?rds <> [] => destruct rds as [|[r0 cnt0] rds'] end; [contradiction|].
          inversion Hrds_fa as [|? ? Hhead _]; subst; destruct Hhead as (c0 & Hc0 & -> & Hinf).
          destruct (Earrb c0 Hc0) as (HpeL & _ & HpeR & _).
          assert (Hc_eq : c_drained cp P (cpc tk c0) s = c_entered cp P (cpc tk c0) s).
          { pose proof (c_drained_le_entered (cpc tk c0) s Hs).
            pose proof (Fcent c0 Hc0).
            destruct (Nat.eq_dec tk k) as [-> | Hne];
              [pose proof (c_arrL_le_drained (cpc k c0) s); lia
              |assert (Htk1 : tk = 1 - k) by lia; subst tk; pose proof (c_arrR_le_drained (cpc (1 - k) c0) s); lia]. }
          destruct (c_drained_eq_entered_no_inflight (cpc tk c0) s Hs Hc_eq) as [Hnq Hnp].
          destruct Hinf; contradiction. }
        unfold slot_writable_by; rewrite Hown_none; cbn [slot_owner_is_none andb].
        apply andb_true_intro; split.
        + (* slot_writer_happens_before *)
          unfold slot_writer_happens_before; rewrite Hwr; apply vc_happens_after_iff.
          destruct (Nat.eq_dec tk k) as [-> | Hne].
          * destruct (Hdom_k 0 ltac:(lia) mbf Hmbf Hpf_eq x Hx_stg) as [Hdw _].
            specialize (Hdw we Hwr); specialize (Hprod_cvc env_r); unfold env_r, n in Hprod_cvc; lia.
          * assert (Htk1 : tk = 1 - k) by lia; subst tk.
            destruct (Hdom_ok 0 ltac:(lia) mbf Hmbf Hpf_eq x Hx_stg) as [Hdw _].
            specialize (Hdw we Hwr); specialize (Hprod_cvc env_r); unfold env_r, n in Hprod_cvc; lia.
        + (* slot_readers_happen_before *)
          unfold slot_readers_happen_before; rewrite forallb_forall; intros [r0 e0] Hin.
          destruct (Hrds r0 e0 Hin) as (c0 & Hc0 & -> & _).
          apply vc_happens_after_iff.
          destruct (Nat.eq_dec tk k) as [-> | Hne].
          * destruct (Hdom_k c0 Hc0 mbf Hmbf Hpf_eq x Hx_stg) as [_ Hdr].
            specialize (Hdr e0 Hin); specialize (Hprod_cvc (cld_role cp k c0)); lia.
          * assert (Htk1 : tk = 1 - k) by lia; subst tk.
            destruct (Hdom_ok c0 Hc0 mbf Hmbf Hpf_eq x Hx_stg) as [_ Hdr].
            specialize (Hdr e0 Hin); specialize (Hprod_cvc (cld_role cp (1 - k) c0)); lia. }
    assert (Hwf_a : act_wf st a = true).
    { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      split; [apply cld_prod_lt; exact Hk | constructor; [apply cld_slot_lt; assumption | constructor]]. }
    assert (Hvis : mbar_visible_to (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k) mbf = true)
      by (apply Fvis; apply cld_prod_lt; exact Hk).
    set (mb1 := mk_mbar_record
                  (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                  (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf)
                  (S (mb_issued_tmas mbf)) (mb_completed_tmas mbf)
                  (mb_phase_vc mbf)
                  (nat_list_union (mb_phase_slots mbf) [cld_slot cp tk x])
                  (mb_completed_vcs mbf)).
    set (sl_old := es_slots st (cld_slot cp tk x)).
    set (sl_new := mk_slot_record (sl_writer sl_old) (sl_readers sl_old) VisNone (OwnerTma (cld_mfull cp tk s) (mb_phase mbf))).
    set (st1 := upd_slot (upd_mbar st (cld_mfull cp tk s) mb1) (cld_slot cp tk x) sl_new).
    assert (Hstep : epoch_step st a = Some st1).
    { unfold epoch_step; rewrite Hwf_a; unfold a; cbn [epoch_step_core]; rewrite Hmbf, Hvis; cbn [forallb andb].
      rewrite Hwritable, Hrf, Hsf; cbn [andb fold_left]. reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
    exists ppc', cpc, wmap, 1.
    assert (Hsl_other_dom : forall vc r0 env0 s0,
      slot_vc_dominated vc (es_slots st s0) r0 env0 ->
      slot_vc_dominated vc (es_slots st1 s0) r0 env0).
    { intros vc r0 env0 s0 [Dw Dr].
      destruct (Nat.eqb_spec s0 (cld_slot cp tk x)) as [-> | Hnes];
        [unfold st1; rewrite upd_slot_same; cbn [sl_writer sl_readers]; split; assumption
        |unfold st1; rewrite upd_slot_other by exact Hnes; split; assumption]. }
    constructor;
      try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
      try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
      try apply (ci_threads _ _ _ _ _ _ _ _ HI);
      try lia.
    - intros k0 Hk0; unfold set_prog, ppc'.
      destruct (Nat.eqb_spec k0 k) as [-> | Hnek];
        [rewrite Nat.eqb_refl; symmetry; exact Hrest
        |rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia);
         apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - intros k0 c Hk0 Hc; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (intro Heq; apply cld_role_inj in Heq; unfold n, cld_n_roles_cta; lia).
      apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
    - intros r0 Hr0; unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia).
      apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [exact Hwf' | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - exact (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
    - intros s0 e Hw; unfold st1 in Hw |- *; cbn [es_roles upd_slot upd_mbar] in *;
        destruct (Nat.eqb_spec s0 (cld_slot cp tk x)) as [-> | Hnes];
        [rewrite upd_slot_same in Hw | rewrite upd_slot_other in Hw by exact Hnes];
        exact (ci_env_wr _ _ _ _ _ _ _ _ HI _ _ Hw).
    - intros _. repeat (match goal with |- _ /\ _ => split end).
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [auto | apply Hp1; exact Hk0].
      + exact Hc1.
      + intros m0 Hm0; unfold st1; cbn [es_mbars upd_slot];
          rewrite upd_mbar_other by (destruct (Hm0 tk s Htk Hs); auto); apply Hmb_oth; exact Hm0.
      + (* Empty mbarriers *)
        intros k0 s0 Hk0 Hs0; unfold st1; cbn [es_mbars upd_slot].
        rewrite upd_mbar_other by (intro Heq; symmetry in Heq; exact (cld_mfull_ne_mempty tk s k0 s0 Hs Hs0 Heq)).
        destruct (Hempt k0 s0 Hk0 Hs0) as (mb0 & Hemb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
        exists mb0; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hps_eq by exact Hs0 |]; exact R10.
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 y Hy; apply Hsl_other_dom.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; apply (R12 c Hc H1 mbf Hmbf Hpf0 y Hy)
            |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R12 c Hc H1 mbf0 Hmbf0 Hpf0 y Hy)].
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 y Hy; apply Hsl_other_dom.
          destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->];
             rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; rewrite Ek in *; apply (R13 c Hc H1 mbf Hmbf Hpf0 y Hy)
            |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R13 c Hc H1 mbf0 Hmbf0 Hpf0 y Hy)].
        * intros p' cvc Hp' Hcv; destruct (R14 p' cvc Hp' Hcv) as (G1 & G2 & G3); split; [|split].
          -- intros Hst0; unfold ppc' in Hst0; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hps_eq in Hst0 by exact Hs0|]; apply G1; exact Hst0.
          -- intros c Hc mbf0 Hmbf0 Hpf0 y Hy; apply Hsl_other_dom.
             destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
               [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
                rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; apply (G2 c Hc mbf Hmbf Hpf0 y Hy)
               |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G2 c Hc mbf0 Hmbf0 Hpf0 y Hy)].
          -- intros c Hc mbf0 Hmbf0 Hpf0 y Hy; apply Hsl_other_dom.
             destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
               [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->];
                rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; rewrite Ek in *; apply (G3 c Hc mbf Hmbf Hpf0 y Hy)
               |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G3 c Hc mbf0 Hmbf0 Hpf0 y Hy)].
      + (* Full mbarriers *)
        intros k0 s0 Hk0 Hs0; unfold st1; cbn [es_mbars upd_slot].
        destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem].
        * apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
          rewrite upd_mbar_same; exists mb1.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); unfold mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; try reflexivity; try assumption.
          -- unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> |]; [rewrite Hpe_eq by exact Hs |]; exact Fpf_le.
          -- unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> |]; [rewrite Hpe_eq by exact Hs |]; exact Fpf_hi.
          -- unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> |]; [rewrite Hpe_eq by exact Hs |]; exact Farr.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> | Hne].
             ++ destruct (Hdel_own eq_refl) as (_ & Hsx & Hoth & _).
                destruct (Nat.eq_dec y x) as [-> | Hny]; [lia | rewrite Hoth by auto; apply FownL; exact Hy].
             ++ apply FownL; exact Hy.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> | Hne].
             ++ destruct (Hdel_own eq_refl) as (_ & Hsx & Hoth & _).
                destruct (Nat.eq_dec y x) as [-> | Hny]; [lia | rewrite Hoth by auto; apply FownM; exact Hy].
             ++ apply FownM; exact Hy.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec (1 - tk) k) as [H1 | Hne].
             ++ assert (Htk1 : tk = 1 - k) by lia.
                destruct (Hdel_peer Htk1) as (_ & Hsx & Hoth & _).
                destruct (Nat.eq_dec y x) as [-> | Hny]; [rewrite H1; lia | rewrite H1; rewrite Hoth by auto; rewrite <- H1; apply FpeerM; exact Hy].
             ++ apply FpeerM; exact Hy.
          -- unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> | Hne].
             ++ destruct (Nat.eqb_spec (1 - k) k); [lia|].
                destruct (Hdel_own eq_refl) as (H0 & _ & _ & _ & Htot & _).
                assert (Hrev_q : rev_of R (ppc_g P (ppc k)) s = mb_phase mbf)
                  by (rewrite Hpg_eq, rev_of_mod_eq by (lia || reflexivity); fold q; lia).
                assert (Hge_own : mb_phase mbf * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) <= p_own_legs_total cp P k (ppc k) s)
                  by (unfold p_own_legs_total; fold R; rewrite Hrev_q; lia).
                lia.
             ++ assert (Htk1 : tk = 1 - k) by lia.
                assert (Hk1 : 1 - tk = k) by lia.
                rewrite (proj2 (Nat.eqb_eq (1 - tk) k) Hk1).
                destruct (Hdel_peer Htk1) as (H0 & _ & _ & _ & Htot & _).
                assert (Hrev_q : rev_of R (ppc_g P (ppc k)) s = mb_phase mbf)
                  by (rewrite Hpg_eq, rev_of_mod_eq by (lia || reflexivity); fold q; lia).
                assert (Hge_peer : mb_phase mbf * length (cld_mc_slots cp k s) <= p_peer_legs_total cp P k (ppc k) s)
                  by (unfold p_peer_legs_total; fold R; rewrite Hrev_q; lia).
                rewrite Hk1 in *; lia.
          -- (* Forall ... (nat_list_union (mb_phase_slots mbf) [cld_slot cp tk x]) *)
             apply Forall_nat_list_union; [exact Fpsl | constructor; [exists x; auto | constructor]].
          -- lia.
          -- intros H; apply Ftx0; unfold ppc' in H; destruct (Nat.eqb_spec tk k) as [-> |]; [rewrite Hpe_eq in H by exact Hs|]; exact H.
          -- intros H; apply Ftx1; unfold ppc' in H; destruct (Nat.eqb_spec tk k) as [-> |]; [rewrite Hpe_eq in H by exact Hs|]; exact H.
        * (* Other full mbarrier [(k0, s0) <> (tk, s)] *)
          rewrite upd_mbar_other by exact Hnem.
          assert (Htk_ne : tk <> k -> tk = 1 - k) by (clear - Hk Htk; lia).
          assert (Hown_eq : forall y, k0 = k -> p_leg_own cp P k pc' s0 y = p_leg_own cp P k (ppc k) s0 y).
          { intros y ->; destruct (Nat.eq_dec tk k) as [-> | Hne].
            - assert (Hsne : s0 <> s) by (intro; subst; apply Hnem; reflexivity).
              destruct (Hdel_own eq_refl) as (_ & _ & Hoth & _); apply Hoth; auto.
            - destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & _ & Hoth & _); apply Hoth; exact Hs0. }
          assert (Hpeer_eq : forall y, 1 - k0 = k -> p_leg_peer cp P k pc' s0 y = p_leg_peer cp P k (ppc k) s0 y).
          { intros y H1; destruct (Nat.eq_dec tk k) as [-> | Hne].
            - destruct (Hdel_own eq_refl) as (_ & _ & _ & Hoth & _); apply Hoth; exact Hs0.
            - assert (Hsne : s0 <> s) by (intro Es0; subst s0; apply Hnem; f_equal; clear - Hk Hk0 Htk Hne H1; lia).
              destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & Hoth & _); apply Hoth; auto. }
          assert (Htot_own_eq : k0 = k -> p_own_legs_total cp P k pc' s0 = p_own_legs_total cp P k (ppc k) s0).
          { intros ->; destruct (Nat.eq_dec tk k) as [-> | Hne].
            - assert (Hsne : s0 <> s) by (intro; subst; apply Hnem; reflexivity).
              destruct (Hdel_own eq_refl) as (_ & _ & _ & _ & _ & Hoth & _); apply Hoth; assumption.
            - destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & _ & _ & _ & _ & Hoth); apply Hoth; exact Hs0. }
          assert (Htot_peer_eq : 1 - k0 = k -> p_peer_legs_total cp P k pc' s0 = p_peer_legs_total cp P k (ppc k) s0).
          { intros H1; destruct (Nat.eq_dec tk k) as [-> | Hne].
            - destruct (Hdel_own eq_refl) as (_ & _ & _ & _ & _ & _ & Hoth); apply Hoth; exact Hs0.
            - assert (Hsne : s0 <> s) by (intro Es0; subst s0; apply Hnem; f_equal; clear - Hk Hk0 Htk Hne H1; lia).
              destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & _ & _ & _ & Hoth & _); apply Hoth; assumption. }
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & Hmb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe_eq by exact Hs0 |]; exact R4.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe_eq by exact Hs0 |]; exact R5.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe_eq by exact Hs0 |]; exact R6.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hown_eq by reflexivity |]; apply R7; exact Hy.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hown_eq by reflexivity |]; apply R8; exact Hy.
          -- intros y Hy; unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Hpeer_eq by exact Heq; rewrite <- Heq |]; apply R9; exact Hy.
          -- unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |];
               [rewrite Htot_own_eq by reflexivity; destruct (Nat.eqb_spec (1 - k) k); [clear - Hk e; lia | exact R10]
               |destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [rewrite Heq, Htot_peer_eq by exact Heq; rewrite <- Heq |]; exact R10].
          -- intros H; apply R13; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe_eq in H by exact Hs0|]; exact H.
          -- intros H; apply R14; unfold ppc' in H; destruct (Nat.eqb_spec k0 k) as [-> |]; [rewrite Hpe_eq in H by exact Hs0|]; exact H.
      + (* Stage slots *)
        intros k0 s0 y Hk0 Hs0 Hy.
        assert (Htk_ne : tk <> k -> tk = 1 - k) by (clear - Hk Htk; lia).
        destruct (Hsl k0 s0 y Hk0 Hs0 Hy) as (S1 & S2 & S3).
        assert (Hy_lt : y < S_) by (apply (cld_stage_slot_lt k0 s0 y Hk0 Hs0 Hy)).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * exact S1.
        * unfold slot_store_fenced, st1; destruct (Nat.eqb_spec (cld_slot cp k0 y) (cld_slot cp tk x)) as [-> | Hne];
            [rewrite upd_slot_same; destruct (sl_writer sl_new) as [[? ?]|]; reflexivity
            |rewrite upd_slot_other by exact Hne; exact S2].
        * intros mb Hmb; unfold st1 in Hmb |- *; cbn [es_mbars upd_slot] in Hmb.
          destruct (Nat.eqb_spec (cld_slot cp k0 y) (cld_slot cp tk x)) as [Heqs | Hnes].
          -- (* This is the issued slot [(tk, x)]! *)
             apply cld_slot_inj in Heqs; try assumption; destruct Heqs as [-> ->].
             (* Also [s0 = s] since stage slots for different stages are disjoint! *)
             assert (Hs0_eq : s0 = s).
             { destruct (Nat.eq_dec s0 s) as [-> | Hsne]; [reflexivity | exfalso].
               exact (cld_Hstage_disj _ Hwf tk s0 s x Htk Hs0 Hs Hsne Hy Hx_stg). }
             subst s0. rewrite upd_mbar_same in Hmb; injection Hmb as <-.
             rewrite upd_slot_same, Hown_flag.
             assert (Hleg_new : (if tk =? k then p_leg_own cp P tk (ppc' tk) s x else p_leg_peer cp P (1 - tk) (ppc' (1 - tk)) s x) = S q).
             { unfold ppc'; destruct (Nat.eqb_spec tk k) as [-> | Hne];
                 [destruct (Hdel_own eq_refl) as (_ & H1 & _); exact H1
                 |assert (H1tk : 1 - tk = k) by (clear - Hk Htk Hne; lia);
                  rewrite (proj2 (Nat.eqb_eq (1 - tk) k) H1tk), H1tk;
                  destruct (Hdel_peer (Htk_ne Hne)) as (_ & H1 & _); exact H1]. }
             rewrite Hleg_new; unfold mb1, sl_new; cbn [mb_phase sl_owner mb_phase_slots]; rewrite Hpf_eq.
             split; [|intro H; clear - H; lia].
             intros _; split; [reflexivity|].
             apply in_nat_list_union_iff; right; left; reflexivity.
          -- (* Any other slot [(k0, y) <> (tk, x)] *)
             rewrite upd_slot_other by exact Hnes.
             assert (Hother_pair : k0 <> tk \/ s0 <> s \/ y <> x)
               by (destruct (Nat.eq_dec k0 tk); [destruct (Nat.eq_dec y x); [subst; exfalso; apply Hnes; reflexivity | right; right; assumption] | left; assumption]).
             assert (Hleg_unch :
               (if nat_in_list y (cld_local_slots cp k0 s0) || nat_in_list y (cld_mc_slots cp k0 s0)
                then p_leg_own cp P k0 (ppc' k0) s0 y else p_leg_peer cp P (1 - k0) (ppc' (1 - k0)) s0 y) =
               (if nat_in_list y (cld_local_slots cp k0 s0) || nat_in_list y (cld_mc_slots cp k0 s0)
                then p_leg_own cp P k0 (ppc k0) s0 y else p_leg_peer cp P (1 - k0) (ppc (1 - k0)) s0 y)).
             { unfold ppc'; destruct (nat_in_list y (cld_local_slots cp k0 s0) || nat_in_list y (cld_mc_slots cp k0 s0)).
               - destruct (Nat.eqb_spec k0 k) as [-> |]; [|reflexivity].
                 destruct (Nat.eq_dec tk k) as [-> | Hne].
                 + destruct Hother_pair as [H | H]; [contradiction|].
                   destruct (Hdel_own eq_refl) as (_ & _ & Hoth & _); apply Hoth; assumption.
                 + destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & _ & Hoth & _); apply Hoth; exact Hs0.
               - destruct (Nat.eqb_spec (1 - k0) k) as [Heq |]; [|reflexivity].
                 rewrite Heq.
                 destruct (Nat.eq_dec tk k) as [-> | Hne].
                 + destruct (Hdel_own eq_refl) as (_ & _ & _ & Hoth & _); apply Hoth; exact Hs0.
                 + destruct Hother_pair as [H | H]; [exfalso; clear - Hk Hk0 Htk Heq Hne H; lia|].
                   destruct (Hdel_peer (Htk_ne Hne)) as (_ & _ & Hoth & _); apply Hoth; assumption. }
             rewrite Hleg_unch.
             destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem].
             ++ apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
                rewrite upd_mbar_same in Hmb; injection Hmb as <-.
                destruct (S3 mbf Hmbf) as [S3a S3b]; split; [|exact S3b].
                intros H1; destruct (S3a H1) as [O1 I1]; split; [exact O1|].
                unfold mb1; cbn [mb_phase_slots]; apply in_nat_list_union_iff; left; exact I1.
             ++ rewrite upd_mbar_other in Hmb by exact Hnem; apply (S3 mb Hmb).
      + exact Hpq.
      + (* Consumer queues & private slots *)
        intros k0 c Hk0 Hc.
        destruct (Hcq k0 c Hk0 Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        (* Note: [(tk, x)] is a stage slot, hence disjoint from all bulk & carry slots! *)
        assert (Hne_bulk : forall y, In y (cld_bulk_slots cp c) -> cld_slot cp k0 y <> cld_slot cp tk x)
          by (intros y Hy; exact (cld_bulk_slot_ne_stage k0 c tk s y x Htk Hs Hc Hy Hx_stg)).
        assert (Hne_carry : forall y, In y (cld_carry_slots cp c) -> cld_slot cp k0 y <> cld_slot cp tk x)
          by (intros y Hy; exact (cld_carry_slot_ne_stage k0 c tk s y x Htk Hs Hc Hy Hx_stg)).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros s0 p0 Hs0 Hp0 mb cvc Hmb Hcv; unfold st1 in Hmb; cbn [es_mbars upd_slot] in Hmb;
            destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb; injection Hmb as <-; exact (C4 s p0 Hs Hp0 mbf cvc Hmbf Hcv)
            |rewrite upd_mbar_other in Hmb by exact Hnem; exact (C4 s0 p0 Hs0 Hp0 mb cvc Hmb Hcv)].
        * intros s0 ph Hs0 Hd mb Hmb Hph y Hy; apply Hsl_other_dom; unfold st1 in Hmb; cbn [es_mbars upd_slot] in Hmb.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp tk s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb; injection Hmb as <-; apply (C6 s ph Hs Hd mbf Hmbf Hph y Hy)
            |rewrite upd_mbar_other in Hmb by exact Hnem; apply (C6 s0 ph Hs0 Hd mb Hmb Hph y Hy)].
        * destruct (cons_bulk_phase (cpc k0 c)) as [[ws stg]|];
            [destruct C7 as (B1 & B2 & B3 & B4 & B5); repeat (match goal with |- _ /\ _ => split end); try assumption;
             intros y Hy; unfold st1; rewrite upd_slot_other by (apply Hne_bulk; exact Hy); apply B5; exact Hy
            |destruct C7 as (B1 & B2 & B3); repeat (match goal with |- _ /\ _ => split end); try assumption;
             intros y Hy; unfold st1; rewrite upd_slot_other by (apply Hne_bulk; exact Hy); apply B3; exact Hy].
        * intros y Hy; unfold st1; rewrite upd_slot_other by (apply Hne_carry; exact Hy); apply C8; exact Hy.
      + exact Hbars.
  Qed.

  (** ** 7. Combined Phase 1 Producer Step *)

  Local Definition ppc_nonempty_head (pc : prod_pc) : Prop :=
    match pc with
    | PPPre [] => False
    | PPChunk _ _ (PCTilePre []) => False
    | PPChunk _ _ (PCPre []) => False
    | PPChunk _ _ (PCMid []) => False
    | PPChunk _ _ (PCTma (PTmaLocal _ [])) => False
    | PPChunk _ _ (PCTma (PTmaMc _ None [])) => False
    | PPChunk _ _ (PCPost []) => False
    | _ => True
    end.

  Local Lemma norm_pchunk_post_ne : forall k t ck rem,
    ppc_nonempty_head (norm_pchunk_post k t ck rem).
  Proof.
    intros k t ck [|a r]; cbn [norm_pchunk_post]; [|exact I].
    destruct (S ck <? C);
      [destruct (cldp_prod_chunk_pre P k t (S ck)); exact I
      |destruct (S t <? T);
        [destruct (cldp_prod_tile_pre P k (S t)); [destruct (cldp_prod_chunk_pre P k (S t) 0)|]; exact I
        |exact I]].
  Qed.

  Local Lemma norm_ppc_nonempty_head : forall k pc,
    ppc_nonempty_head (norm_ppc k pc).
  Proof.
    intros k pc. destruct pc as [| | | | |rem|t ck sub| |]; cbn [norm_ppc]; try exact I.
    - destruct rem; [|exact I].
      destruct (0 <? T); [destruct (cldp_prod_tile_pre P k 0); [destruct (cldp_prod_chunk_pre P k 0 0)|]|]; exact I.
    - destruct sub as [rem|rem| |rem| |ts|rem].
      + destruct rem; [destruct (cldp_prod_chunk_pre P k t ck)|]; exact I.
      + destruct rem; exact I.
      + exact I.
      + destruct rem; exact I.
      + exact I.
      + unfold norm_ptma; destruct ts as [d [|x r]|d [x|] [|y r]]; try exact I.
        * destruct (cld_mc_slots cp k ((t * C + ck) mod R)); [apply norm_pchunk_post_ne | exact I].
        * apply norm_pchunk_post_ne.
      + apply norm_pchunk_post_ne.
  Qed.

  Lemma cld_step_phase1_prod : forall st p ppc cpc wmap k a rest,
    k < 2 ->
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    p (cld_prod cp k) = a :: rest ->
    act_role a = Some (cld_prod cp k) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k a rest Hk HI0 Hpr Har.
    pose proof (cld_inv_norm_ppc st p ppc cpc wmap k Hk HI0) as HI.
    set (ppcN := fun k0 => if k0 =? k then norm_ppc k (ppc k) else ppc k0) in HI.
    clear HI0.
    pose proof (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) as Hpk.
    pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hpcwf.
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & _).
    destruct (Hp1 k Hk) as [Hni Hnd].
    rewrite Hpr in Hpk.
    assert (Hnorm_ne : ppc_nonempty_head (ppcN k)) by (unfold ppcN; rewrite Nat.eqb_refl; apply norm_ppc_nonempty_head).
    destruct (ppcN k) as [rem|idx is_e| | | |rem|t ck sub| |] eqn:Epc;
      try discriminate Hni; try contradiction.
    - (* PPPre *)
      destruct rem as [|a1 r1]; [exact (False_ind _ Hnorm_ne)|].
      cbn [prod_pc_acts app] in Hpk; injection Hpk as -> ->.
      cbn [ppc_wf] in Hpcwf; apply andb_prop in Hpcwf as [Ha1 Hr1].
      eapply cld_step_phase1_prod_sc with (pc' := PPPre r1); eauto;
        try reflexivity; try discriminate; intros; rewrite Epc; reflexivity.
    - (* PPChunk t ck sub *)
      destruct Hpcwf as (Ht & Hck & Hsub).
      destruct sub as [rem|rem| |rem| |ts|rem].
      + (* PCTilePre *)
        destruct rem as [|a1 r1]; [exact (False_ind _ Hnorm_ne)|].
        cbn [prod_pc_acts pchunk_acts app] in Hpk; injection Hpk as -> ->.
        destruct Hsub as [Hck0 Hsc]; cbn in Hsc; apply andb_prop in Hsc as [Ha1 Hr1].
        eapply cld_step_phase1_prod_sc with (pc' := PPChunk t ck (PCTilePre r1)); eauto;
          try (repeat split; assumption); try reflexivity; try discriminate; intros; rewrite Epc; reflexivity.
      + (* PCPre *)
        destruct rem as [|a1 r1]; [exact (False_ind _ Hnorm_ne)|].
        cbn [prod_pc_acts pchunk_acts app] in Hpk; injection Hpk as -> ->.
        cbn in Hsub; apply andb_prop in Hsub as [Ha1 Hr1].
        eapply cld_step_phase1_prod_sc with (pc' := PPChunk t ck (PCPre r1)); eauto;
          try (repeat split; assumption); try reflexivity; try discriminate; intros; rewrite Epc; reflexivity.
      + (* PCWait *)
        cbn [prod_pc_acts pchunk_acts] in Hpk; injection Hpk as -> ->.
        exact (cld_step_phase1_prod_wait st p ppcN cpc wmap k t ck Hk HI Epc).
      + (* PCMid *)
        destruct rem as [|a1 r1]; [exact (False_ind _ Hnorm_ne)|].
        cbn [prod_pc_acts pchunk_acts app] in Hpk; injection Hpk as -> ->.
        cbn in Hsub; apply andb_prop in Hsub as [Ha1 Hr1].
        eapply cld_step_phase1_prod_sc with (pc' := PPChunk t ck (PCMid r1)); eauto;
          try (repeat split; assumption); try reflexivity; try discriminate; intros; rewrite Epc; reflexivity.
      + (* PCExp *)
        cbn [prod_pc_acts pchunk_acts] in Hpk; injection Hpk as -> ->.
        exact (cld_step_phase1_prod_exp st p ppcN cpc wmap k t ck Hk HI Epc).
      + (* PCTma *)
        destruct cld_pos_p as (_ & _ & _ & _ & HR & HC & _).
        set (g := t * C + ck). set (s := g mod R). set (q := g / R).
        assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
        fold C R g s in Hsub.
        destruct ts as [done [|x todo] | done [x|] todo].
        * (* PTmaLocal done []: impossible after norm_ppc *)
          exact (False_ind _ Hnorm_ne).
        * (* PTmaLocal done (x :: todo): own-CTA local TMA issue! *)
          cbn [prod_pc_acts pchunk_acts ptma_acts map app] in Hpk; injection Hpk as -> ->.
          assert (Hx_loc : In x (cld_local_slots cp k s)) by (rewrite <- Hsub; apply in_app_iff; right; left; reflexivity).
          assert (Hx_nd : ~ In x done).
          { destruct (cld_stage_parts_nodup k s Hk Hs) as (Hndl & _).
            rewrite <- Hsub in Hndl. clear - Hndl.
            induction done as [|d ds IH]; cbn in *; [auto|].
            inversion Hndl as [|? ? Hnin Hnd']; subst.
            intros [-> | Hin]; [apply Hnin; apply in_app_iff; right; left; reflexivity | exact (IH Hnd' Hin)]. }
          eapply (cld_step_phase1_tma_issue st p ppcN cpc wmap k k t ck x
            (PPChunk t ck (PCTma (PTmaLocal (done ++ [x]) todo))));
            try assumption; try reflexivity; try discriminate.
          -- cbn [ppc_wf]; repeat split; try assumption; rewrite <- app_assoc; exact Hsub.
          -- intros _; left; exact Hx_loc.
          -- intros H; lia.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; unfold p_started; cbn [ppc_g ppc_past_wait]; fold C R g s;
               rewrite Nat.eqb_refl, rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia.
          -- intros s0 _; rewrite Epc; reflexivity.
          -- intros s0 _; rewrite Epc; reflexivity.
          -- intros _; repeat (match goal with |- _ /\ _ => split end).
             ++ rewrite Epc; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s;
                  rewrite Nat.eqb_refl, (proj2 (nat_in_list_false_iff _ _) Hx_nd), rev_of_mod_eq by (lia || reflexivity); cbn [andb]; lia.
             ++ unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s;
                  rewrite Nat.eqb_refl, (proj2 (nat_in_list_true_iff x (done ++ [x])) ltac:(apply in_app_iff; right; left; reflexivity)),
                          rev_of_mod_eq by (lia || reflexivity); cbn [andb]; lia.
             ++ intros s0 y Hs0 Hne; rewrite Epc; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s.
                fold C R g s in Hne.
                destruct (Nat.eqb_spec s s0) as [-> | Hnes]; [|reflexivity].
                destruct Hne as [H | Hny]; [exfalso; apply H; reflexivity|].
                f_equal. destruct (nat_in_list y (done ++ [x])) eqn:E1; destruct (nat_in_list y done) eqn:E2; try reflexivity.
                ** apply nat_in_list_true_iff in E1; apply in_app_iff in E1 as [E1 | [-> | []]];
                     [apply nat_in_list_true_iff in E1; congruence | contradiction].
                ** apply nat_in_list_true_iff in E2; exfalso;
                     assert (Hin : In y (done ++ [x])) by (apply in_app_iff; left; exact E2);
                     apply nat_in_list_true_iff in Hin; congruence.
             ++ intros s0 y _; rewrite Epc; reflexivity.
             ++ rewrite Epc; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R g s;
                  rewrite Nat.eqb_refl, length_app; cbn [length]; lia.
             ++ intros s0 Hs0 Hnes; rewrite Epc; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R g s in Hnes |- *;
                  rewrite (proj2 (Nat.eqb_neq s s0) ltac:(lia)); reflexivity.
             ++ intros s0 _; rewrite Epc; reflexivity.
          -- intros H; lia.
        * (* PTmaMc done (Some x) todo: peer-CTA multicast TMA issue! *)
          cbn [prod_pc_acts pchunk_acts ptma_acts app] in Hpk; injection Hpk as -> ->.
          assert (Hx_mc : In x (cld_mc_slots cp k s)) by (rewrite <- Hsub; apply in_app_iff; right; left; reflexivity).
          assert (Hx_nd : ~ In x done).
          { destruct (cld_stage_parts_nodup k s Hk Hs) as (_ & Hndm & _).
            rewrite <- Hsub in Hndm. clear - Hndm.
            induction done as [|d ds IH]; cbn in *; [auto|].
            inversion Hndm as [|? ? Hnin Hnd']; subst.
            intros [-> | Hin]; [apply Hnin; apply in_app_iff; right; left; reflexivity | exact (IH Hnd' Hin)]. }
          eapply (cld_step_phase1_tma_issue st p ppcN cpc wmap k (1 - k) t ck x
            (PPChunk t ck (PCTma (PTmaMc (done ++ [x]) None todo))));
            try assumption; try reflexivity; try discriminate.
          -- clear - Hk; lia.
          -- cbn [ppc_wf]; repeat split; try assumption; rewrite <- app_assoc; exact Hsub.
          -- intros H; lia.
          -- intros _; exact Hx_mc.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; unfold p_started; cbn [ppc_g ppc_past_wait]; fold C R g s;
               rewrite Nat.eqb_refl, rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia.
          -- intros s0 _; rewrite Epc; reflexivity.
          -- intros s0 _; rewrite Epc; reflexivity.
          -- intros H; lia.
          -- intros _; repeat (match goal with |- _ /\ _ => split end).
             ++ rewrite Epc; unfold p_leg_peer; cbn [ppc_g ppc_peer_issued]; fold C R g s;
                  rewrite Nat.eqb_refl, (proj2 (nat_in_list_false_iff _ _) Hx_nd), rev_of_mod_eq by (lia || reflexivity); cbn [andb]; lia.
             ++ unfold p_leg_peer; cbn [ppc_g ppc_peer_issued]; fold C R g s;
                  rewrite Nat.eqb_refl, (proj2 (nat_in_list_true_iff x (done ++ [x])) ltac:(apply in_app_iff; right; left; reflexivity)),
                          rev_of_mod_eq by (lia || reflexivity); cbn [andb]; lia.
             ++ intros s0 y Hs0 Hne; rewrite Epc; unfold p_leg_peer; cbn [ppc_g ppc_peer_issued]; fold C R g s.
                fold C R g s in Hne.
                destruct (Nat.eqb_spec s s0) as [-> | Hnes]; [|reflexivity].
                destruct Hne as [H | Hny]; [exfalso; apply H; reflexivity|].
                f_equal. destruct (nat_in_list y (done ++ [x])) eqn:E1; destruct (nat_in_list y done) eqn:E2; try reflexivity.
                ** apply nat_in_list_true_iff in E1; apply in_app_iff in E1 as [E1 | [-> | []]];
                     [apply nat_in_list_true_iff in E1; congruence | contradiction].
                ** apply nat_in_list_true_iff in E2; exfalso;
                     assert (Hin : In y (done ++ [x])) by (apply in_app_iff; left; exact E2);
                     apply nat_in_list_true_iff in Hin; congruence.
             ++ intros s0 y Hs0; rewrite Epc; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s.
                destruct (Nat.eqb_spec s s0) as [-> | Hnes]; [|reflexivity].
                f_equal. rewrite orb_false_r, <- orb_assoc. f_equal. f_equal.
                destruct (nat_in_list y (done ++ [x])) eqn:E1; destruct (nat_in_list y done || (y =? x)) eqn:E2; try reflexivity.
                ** apply nat_in_list_true_iff in E1; apply in_app_iff in E1 as [E1 | [-> | []]];
                     [apply nat_in_list_true_iff in E1; rewrite E1 in E2; discriminate | rewrite Nat.eqb_refl, orb_true_r in E2; discriminate].
                ** apply orb_prop in E2 as [E2 | E2];
                     [apply nat_in_list_true_iff in E2; assert (Hin : In y (done ++ [x])) by (apply in_app_iff; left; exact E2);
                      apply nat_in_list_true_iff in Hin; congruence
                     |apply Nat.eqb_eq in E2; subst y; assert (Hin : In x (done ++ [x])) by (apply in_app_iff; right; left; reflexivity);
                      apply nat_in_list_true_iff in Hin; congruence].
             ++ rewrite Epc; unfold p_peer_legs_total; cbn [ppc_g ppc_peer_legs_cur]; fold C R g s;
                  rewrite Nat.eqb_refl, length_app; cbn [length]; lia.
             ++ intros s0 Hs0 Hnes; rewrite Epc; unfold p_peer_legs_total; cbn [ppc_g ppc_peer_legs_cur]; fold C R g s in Hnes |- *;
                  rewrite (proj2 (Nat.eqb_neq s s0) ltac:(lia)); reflexivity.
             ++ intros s0 Hs0; rewrite Epc; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R g s.
                destruct (Nat.eqb_spec s s0) as [-> |]; [rewrite length_app; cbn [length]; lia | reflexivity].
        * (* PTmaMc done None todo *)
          destruct todo as [|x todo']; [exact (False_ind _ Hnorm_ne)|].
          (* PTmaMc done None (x :: todo'): own-CTA multicast TMA issue! *)
             cbn [prod_pc_acts pchunk_acts ptma_acts flat_map app] in Hpk; injection Hpk as -> ->.
             assert (Hx_mc : In x (cld_mc_slots cp k s)) by (rewrite <- Hsub; apply in_app_iff; right; left; reflexivity).
             assert (Hx_nd_loc : ~ In x (cld_local_slots cp k s))
               by (destruct (cld_stage_parts_nodup k s Hk Hs) as (_ & _ & _ & Hdlm & _); intro Hin; exact (Hdlm x Hin Hx_mc)).
             assert (Hx_nd : ~ In x done).
             { destruct (cld_stage_parts_nodup k s Hk Hs) as (_ & Hndm & _).
               rewrite <- Hsub in Hndm. clear - Hndm.
               induction done as [|d ds IH]; cbn in *; [auto|].
               inversion Hndm as [|? ? Hnin Hnd']; subst.
               intros [-> | Hin]; [apply Hnin; apply in_app_iff; right; left; reflexivity | exact (IH Hnd' Hin)]. }
             eapply (cld_step_phase1_tma_issue st p ppcN cpc wmap k k t ck x
               (PPChunk t ck (PCTma (PTmaMc done (Some x) todo'))));
               try assumption; try reflexivity; try discriminate.
             -- cbn [ppc_wf]; repeat split; assumption.
             -- intros _; right; exact Hx_mc.
             -- intros H; lia.
             -- rewrite Epc; reflexivity.
             -- rewrite Epc; unfold p_started; cbn [ppc_g ppc_past_wait]; fold C R g s;
                  rewrite Nat.eqb_refl, rev_of_mod_eq by (lia || reflexivity); fold q; cbn; lia.
             -- intros s0 _; rewrite Epc; reflexivity.
             -- intros s0 _; rewrite Epc; reflexivity.
             -- intros _; repeat (match goal with |- _ /\ _ => split end).
                ++ rewrite Epc; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s;
                     rewrite Nat.eqb_refl, (proj2 (nat_in_list_false_iff _ _) Hx_nd_loc),
                             (proj2 (nat_in_list_false_iff _ _) Hx_nd), rev_of_mod_eq by (lia || reflexivity); cbn [andb orb]; lia.
                ++ unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s;
                     rewrite Nat.eqb_refl, Nat.eqb_refl, !orb_true_r, rev_of_mod_eq by (lia || reflexivity); cbn [andb orb]; lia.
                ++ intros s0 y Hs0 Hne; rewrite Epc; unfold p_leg_own; cbn [ppc_g ppc_own_issued]; fold C R g s.
                   fold C R g s in Hne.
                   destruct (Nat.eqb_spec s s0) as [-> | Hnes]; [|reflexivity].
                   destruct Hne as [H | Hny]; [exfalso; apply H; reflexivity|].
                   rewrite (proj2 (Nat.eqb_neq y x) Hny), orb_false_r; reflexivity.
                ++ intros s0 y _; rewrite Epc; reflexivity.
                ++ rewrite Epc; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R g s;
                     rewrite Nat.eqb_refl; lia.
                ++ intros s0 Hs0 Hnes; rewrite Epc; unfold p_own_legs_total; cbn [ppc_g ppc_own_legs_cur]; fold C R g s in Hnes |- *;
                     rewrite (proj2 (Nat.eqb_neq s s0) ltac:(lia)); reflexivity.
                ++ intros s0 _; rewrite Epc; reflexivity.
             -- intros H; lia.
      + (* PCPost *)
        destruct rem as [|a1 r1]; [exact (False_ind _ Hnorm_ne)|]. cbn [prod_pc_acts pchunk_acts app] in Hpk; injection Hpk as -> ->.
          cbn in Hsub; apply andb_prop in Hsub as [Ha1 Hr1].
          eapply cld_step_phase1_prod_sc with (pc' := PPChunk t ck (PCPost r1)); eauto;
            try (repeat split; assumption); try reflexivity; try discriminate; intros; rewrite Epc; reflexivity.
    - (* PPCSyncEnd *)
      cbn [prod_pc_acts] in Hpk; injection Hpk as -> _; cbn in Har; discriminate.
  Qed.

  (** ** 8. Phase 1 TMA Completion Step ([CReadyTma] on [full[k, s]]) *)

  Lemma p_own_legs_total_saturate : forall k pc s pf,
    k < 2 -> s < R -> ppc_wf cp P k pc ->
    (forall x, In x (cld_local_slots cp k s) -> pf <= p_leg_own cp P k pc s x /\ p_leg_own cp P k pc s x <= S pf) ->
    (forall x, In x (cld_mc_slots cp k s) -> pf <= p_leg_own cp P k pc s x /\ p_leg_own cp P k pc s x <= S pf) ->
    p_own_legs_total cp P k pc s - pf * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) <=
      length (cld_local_slots cp k s) + length (cld_mc_slots cp k s) /\
    (p_own_legs_total cp P k pc s - pf * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) =
       length (cld_local_slots cp k s) + length (cld_mc_slots cp k s) ->
     (forall x, In x (cld_local_slots cp k s) -> p_leg_own cp P k pc s x = S pf) /\
     (forall x, In x (cld_mc_slots cp k s) -> p_leg_own cp P k pc s x = S pf)).
  Proof.
    intros k pc s pf Hk Hs Hpcwf Hloc Hmc.
    set (Lloc := length (cld_local_slots cp k s)).
    set (Lmc := length (cld_mc_slots cp k s)).
    destruct (Nat.eq_dec (Lloc + Lmc) 0) as [Hz | Hnz].
    - assert (Hl0 : cld_local_slots cp k s = []) by (destruct (cld_local_slots cp k s); [reflexivity | cbn in Hz; lia]).
      assert (Hm0 : cld_mc_slots cp k s = []) by (destruct (cld_mc_slots cp k s); [reflexivity | cbn in Hz; lia]).
      split; [unfold p_own_legs_total; fold Lloc Lmc; rewrite Hz; destruct pc as [| | | | | |t ck [| | | | |ts|]| |];
              try (cbn [ppc_own_legs_cur]; fold C R Lloc Lmc; try destruct ((t * C + ck) mod R =? s); lia);
              destruct Hpcwf as (_ & _ & Hsub);
              destruct ts as [d td|d [x|] td]; cbn [ppc_own_legs_cur]; fold C R Lloc Lmc in Hsub |- *;
              destruct ((t * C + ck) mod R =? s) eqn:Em; try lia; apply Nat.eqb_eq in Em; rewrite Em in Hsub;
              [rewrite Hl0 in Hsub; destruct d; [cbn; lia | discriminate]
              |rewrite Hm0 in Hsub; destruct d; discriminate
              |rewrite Hm0 in Hsub; destruct d; [cbn; lia | discriminate]]
             |intros _; split; intros x Hx; [rewrite Hl0 in Hx | rewrite Hm0 in Hx]; destruct Hx].
    - (* At least one own slot exists *)
      assert (Hcur_le : ppc_own_legs_cur cp P k s pc <= Lloc + Lmc /\
        (ppc_own_legs_cur cp P k s pc = Lloc + Lmc ->
          forall x, In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s) -> ppc_own_issued cp P k s x pc = true) /\
        (0 < ppc_own_legs_cur cp P k s pc -> exists x, (In x (cld_local_slots cp k s) \/ In x (cld_mc_slots cp k s)) /\ ppc_own_issued cp P k s x pc = true)).
      { destruct pc as [| | | | | |t ck sub| |];
          try (cbn [ppc_own_legs_cur ppc_own_issued]; repeat split; intros; lia).
        destruct Hpcwf as (_ & _ & Hsub).
        destruct sub as [| | | | |ts|]; cbn [ppc_own_legs_cur ppc_own_issued];
          try (repeat split; intros; lia).
        - destruct ts as [d td | d [x0|] td]; fold C R in Hsub |- *;
            destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Em | Hne];
            try (repeat split; intros; lia).
          + rewrite Em in Hsub. pose proof (f_equal (@length _) Hsub) as Hlen; rewrite length_app in Hlen; fold Lloc in Hlen.
            repeat split; [lia| |].
            * intros Heq x [Hx | Hx].
              -- assert (Htd : td = []) by (destruct td; [reflexivity | cbn in Hlen; lia]).
                 subst td; rewrite app_nil_r in Hsub; rewrite Hsub; apply nat_in_list_true_iff; exact Hx.
              -- assert (Hm0 : Lmc = 0) by lia; destruct (cld_mc_slots cp k s); [destruct Hx | cbn in Hm0; lia].
            * intros Hpos; destruct d as [|d0 ds]; [cbn in Hpos; lia|].
              exists d0; split; [left; rewrite <- Hsub; left; reflexivity | apply nat_in_list_true_iff; left; reflexivity].
          + rewrite Em in Hsub. pose proof (f_equal (@length _) Hsub) as Hlen; rewrite length_app in Hlen; cbn [length] in Hlen; fold Lmc in Hlen.
            repeat split; [lia| |].
            * intros Heq x [Hx | Hx].
              -- rewrite (proj2 (nat_in_list_true_iff _ _) Hx); reflexivity.
              -- assert (Htd : td = []) by (destruct td; [reflexivity | cbn in Hlen; lia]).
                 subst td; rewrite <- Hsub in Hx; apply in_app_iff in Hx as [Hx | [-> | []]];
                   [rewrite (proj2 (nat_in_list_true_iff _ _) Hx), orb_true_r | rewrite Nat.eqb_refl, !orb_true_r]; reflexivity.
            * intros _; exists x0; split; [right; rewrite <- Hsub; apply in_app_iff; right; left; reflexivity | rewrite Nat.eqb_refl, !orb_true_r; reflexivity].
          + rewrite Em in Hsub. pose proof (f_equal (@length _) Hsub) as Hlen; rewrite length_app in Hlen; fold Lmc in Hlen.
            repeat split; [lia| |].
            * intros Heq x [Hx | Hx].
              -- rewrite (proj2 (nat_in_list_true_iff _ _) Hx); reflexivity.
              -- assert (Htd : td = []) by (destruct td; [reflexivity | cbn in Hlen; lia]).
                 subst td; rewrite app_nil_r in Hsub; rewrite Hsub, (proj2 (nat_in_list_true_iff _ _) Hx), orb_true_r; reflexivity.
            * intros Hpos; destruct (cld_local_slots cp k s) as [|l0 ls] eqn:El.
              -- destruct d as [|d0 ds]; [cbn in Hpos; lia|].
                 exists d0; split; [right; rewrite <- Hsub; left; reflexivity | rewrite (proj2 (nat_in_list_true_iff d0 (d0 :: ds)) ltac:(left; reflexivity)), orb_true_r; reflexivity].
              -- exists l0; split; [left; left; reflexivity | cbn [nat_in_list existsb]; rewrite Nat.eqb_refl; reflexivity].
        - fold C R; destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Em | Hne]; [|repeat split; intros; lia].
          repeat split; [lia| |].
          + intros _ x [Hx | Hx]; [rewrite (proj2 (nat_in_list_true_iff _ _) Hx) | rewrite (proj2 (nat_in_list_true_iff _ _) Hx), orb_true_r]; reflexivity.
          + intros _; destruct (cld_local_slots cp k s) as [|l0 ls] eqn:El;
              [destruct (cld_mc_slots cp k s) as [|m0 ms] eqn:Emc; [unfold Lloc, Lmc in Hnz; cbn in Hnz; lia
               |exists m0; split; [right; left; reflexivity | cbn [nat_in_list existsb]; rewrite Nat.eqb_refl, orb_true_r; reflexivity]]
              |exists l0; split; [left; left; reflexivity | cbn [nat_in_list existsb]; rewrite Nat.eqb_refl; reflexivity]]. }
      destruct Hcur_le as (Hcle & Hcfull & Hcpos).
      assert (Hex : exists x0, In x0 (cld_local_slots cp k s) \/ In x0 (cld_mc_slots cp k s)).
      { destruct (cld_local_slots cp k s) as [|x0 ?] eqn:El;
          [destruct (cld_mc_slots cp k s) as [|x0 ?] eqn:Emc; [unfold Lloc, Lmc in Hnz; cbn in Hnz; lia
           |exists x0; right; left; reflexivity]
          |exists x0; left; left; reflexivity]. }
      destruct Hex as [x0 Hx0].
      assert (Hrev_le : rev_of R (ppc_g P pc) s <= S pf).
      { destruct Hx0 as [H1 | H1]; [specialize (Hloc x0 H1) | specialize (Hmc x0 H1)];
          unfold p_leg_own in *; fold R in Hloc, Hmc; destruct (ppc_own_issued cp P k s x0 pc); lia. }
      destruct (Nat.eq_dec (rev_of R (ppc_g P pc) s) (S pf)) as [Hrev_eq | Hrev_lt].
      + (* rev_of = S pf -> cur MUST be 0 (otherwise some slot has p_leg_own = S (S pf)) *)
        assert (Hcur0 : ppc_own_legs_cur cp P k s pc = 0).
        { destruct (Nat.eq_dec (ppc_own_legs_cur cp P k s pc) 0) as [H0 | Hpos]; [exact H0 | exfalso].
          destruct (Hcpos ltac:(lia)) as (x1 & [H1 | H1] & Hi1);
            [specialize (Hloc x1 H1) | specialize (Hmc x1 H1)];
            unfold p_leg_own in *; fold R in Hloc, Hmc; rewrite Hrev_eq, Hi1 in *; lia. }
        unfold p_own_legs_total; fold R Lloc Lmc; rewrite Hrev_eq, Hcur0.
        split; [clear; nia|].
        intros _; split; intros x Hx;
          [specialize (Hloc x Hx) | specialize (Hmc x Hx)];
          unfold p_leg_own in *; fold R in Hloc, Hmc |- *; rewrite Hrev_eq in *; destruct (ppc_own_issued cp P k s x pc); lia.
      + (* rev_of <= pf *)
        unfold p_own_legs_total; fold R Lloc Lmc.
        split; [clear - Hrev_le Hrev_lt Hcle; nia|].
        intros Heq.
        assert (Hrev_pf : rev_of R (ppc_g P pc) s = pf) by (clear - Hnz Hrev_le Hrev_lt Hcle Heq; nia).
        assert (Hcur_full : ppc_own_legs_cur cp P k s pc = Lloc + Lmc) by (clear - Hnz Hrev_pf Hcle Heq; nia).
        split; intros x Hx; unfold p_leg_own; fold R; rewrite Hrev_pf, (Hcfull Hcur_full x ltac:(auto)); lia.
  Qed.

  Lemma p_peer_legs_total_saturate : forall k pc s pf,
    k < 2 -> s < R -> ppc_wf cp P k pc ->
    (forall x, In x (cld_mc_slots cp k s) -> pf <= p_leg_peer cp P k pc s x /\ p_leg_peer cp P k pc s x <= S pf) ->
    p_peer_legs_total cp P k pc s - pf * length (cld_mc_slots cp k s) <= length (cld_mc_slots cp k s) /\
    (p_peer_legs_total cp P k pc s - pf * length (cld_mc_slots cp k s) = length (cld_mc_slots cp k s) ->
     forall x, In x (cld_mc_slots cp k s) -> p_leg_peer cp P k pc s x = S pf).
  Proof.
    intros k pc s pf Hk Hs Hpcwf Hmc.
    set (Lmc := length (cld_mc_slots cp k s)).
    destruct (Nat.eq_dec Lmc 0) as [Hz | Hnz].
    - assert (Hm0 : cld_mc_slots cp k s = []) by (destruct (cld_mc_slots cp k s); [reflexivity | cbn in Hz; lia]).
      split; [unfold p_peer_legs_total; fold Lmc; rewrite Hz; destruct pc as [| | | | | |t ck [| | | | |ts|]| |];
              try (cbn [ppc_peer_legs_cur]; fold C R Lmc; try destruct ((t * C + ck) mod R =? s); lia);
              destruct Hpcwf as (_ & _ & Hsub);
              destruct ts as [d td|d [x|] td]; cbn [ppc_peer_legs_cur]; fold C R Lmc in Hsub |- *;
              destruct ((t * C + ck) mod R =? s) eqn:Em; try lia; apply Nat.eqb_eq in Em; rewrite Em in Hsub;
              rewrite Hm0 in Hsub; destruct d; try discriminate; cbn; lia
             |intros _ x Hx; rewrite Hm0 in Hx; destruct Hx].
    - assert (Hcur_le : ppc_peer_legs_cur cp P k s pc <= Lmc /\
        (ppc_peer_legs_cur cp P k s pc = Lmc -> forall x, In x (cld_mc_slots cp k s) -> ppc_peer_issued cp P k s x pc = true) /\
        (0 < ppc_peer_legs_cur cp P k s pc -> exists x, In x (cld_mc_slots cp k s) /\ ppc_peer_issued cp P k s x pc = true)).
      { destruct pc as [| | | | | |t ck sub| |];
          try (cbn [ppc_peer_legs_cur ppc_peer_issued]; repeat split; intros; lia).
        destruct Hpcwf as (_ & _ & Hsub).
        destruct sub as [| | | | |ts|]; cbn [ppc_peer_legs_cur ppc_peer_issued];
          try (repeat split; intros; lia).
        - destruct ts as [d td | d [x0|] td]; fold C R in Hsub |- *;
            destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Em | Hne];
            try (repeat split; intros; lia).
          + rewrite Em in Hsub. pose proof (f_equal (@length _) Hsub) as Hlen; rewrite length_app in Hlen; cbn [length] in Hlen; fold Lmc in Hlen.
            repeat split; [lia | intros; lia |].
            intros Hpos; destruct d as [|d0 ds]; [cbn in Hpos; lia|].
            exists d0; split; [rewrite <- Hsub; left; reflexivity | apply nat_in_list_true_iff; left; reflexivity].
          + rewrite Em in Hsub. pose proof (f_equal (@length _) Hsub) as Hlen; rewrite length_app in Hlen; fold Lmc in Hlen.
            repeat split; [lia| |].
            * intros Heq x Hx; assert (Htd : td = []) by (destruct td; [reflexivity | cbn in Hlen; lia]);
                subst td; rewrite app_nil_r in Hsub; rewrite Hsub; apply nat_in_list_true_iff; exact Hx.
            * intros Hpos; destruct d as [|d0 ds]; [cbn in Hpos; lia|].
              exists d0; split; [rewrite <- Hsub; left; reflexivity | apply nat_in_list_true_iff; left; reflexivity].
        - fold C R; destruct (Nat.eqb_spec ((t * C + ck) mod R) s) as [Em | Hne]; [|repeat split; intros; lia].
          repeat split; [lia | intros _ x Hx; apply nat_in_list_true_iff; exact Hx|].
          intros _; destruct (cld_mc_slots cp k s) as [|m0 ms] eqn:Emc;
            [unfold Lmc in Hnz; cbn in Hnz; lia
            |exists m0; split; [left; reflexivity | cbn [nat_in_list existsb]; rewrite Nat.eqb_refl; reflexivity]]. }
      destruct Hcur_le as (Hcle & Hcfull & Hcpos).
      assert (Hex : exists x0, In x0 (cld_mc_slots cp k s)).
      { destruct (cld_mc_slots cp k s) as [|x0 ?] eqn:Emc; [unfold Lmc in Hnz; cbn in Hnz; lia | exists x0; left; reflexivity]. }
      destruct Hex as [x0 Hx0].
      assert (Hrev_le : rev_of R (ppc_g P pc) s <= S pf).
      { specialize (Hmc x0 Hx0); unfold p_leg_peer in Hmc; fold R in Hmc; destruct (ppc_peer_issued cp P k s x0 pc); lia. }
      destruct (Nat.eq_dec (rev_of R (ppc_g P pc) s) (S pf)) as [Hrev_eq | Hrev_lt].
      + assert (Hcur0 : ppc_peer_legs_cur cp P k s pc = 0).
        { destruct (Nat.eq_dec (ppc_peer_legs_cur cp P k s pc) 0) as [H0 | Hpos]; [exact H0 | exfalso].
          destruct (Hcpos ltac:(lia)) as (x1 & H1 & Hi1);
            specialize (Hmc x1 H1); unfold p_leg_peer in Hmc; fold R in Hmc; rewrite Hrev_eq, Hi1 in Hmc; lia. }
        unfold p_peer_legs_total; fold R Lmc; rewrite Hrev_eq, Hcur0.
        split; [clear; nia|].
        intros _ x Hx; specialize (Hmc x Hx); unfold p_leg_peer in Hmc |- *; fold R in Hmc |- *; rewrite Hrev_eq in *;
          destruct (ppc_peer_issued cp P k s x pc); lia.
      + unfold p_peer_legs_total; fold R Lmc.
        split; [clear - Hrev_le Hrev_lt Hcle; nia|].
        intros Heq.
        assert (Hrev_pf : rev_of R (ppc_g P pc) s = pf) by (clear - Hnz Hrev_le Hrev_lt Hcle Heq; nia).
        assert (Hcur_full : ppc_peer_legs_cur cp P k s pc = Lmc) by (clear - Hnz Hrev_pf Hcle Heq; nia).
        intros x Hx; unfold p_leg_peer; fold R; rewrite Hrev_pf, (Hcfull Hcur_full x Hx); lia.
  Qed.

  Lemma fold_tma_complete_slots : forall sls st m p env_e s0,
    let st' := fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         match sl_owner sl with
         | OwnerTma m' p' =>
             if Nat.eqb m' m && Nat.eqb p' p
             then upd_slot acc s (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
             else acc
         | _ => acc
         end) sls st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    es_slots st' s0 =
      if nat_in_list s0 sls &&
         match sl_owner (es_slots st s0) with
         | OwnerTma m' p' => Nat.eqb m' m && Nat.eqb p' p
         | _ => false
         end
      then mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone
      else es_slots st s0.
  Proof.
    induction sls as [|x sls IH]; intros st m p env_e s0; [repeat split; reflexivity|].
    cbv zeta; cbn [fold_left]; unfold nat_in_list; cbn [existsb]; fold (nat_in_list s0 sls); cbv zeta.
    destruct (sl_owner (es_slots st x)) as [| |m' p'| | |] eqn:Eown.
    1,2,4,5,6: destruct (IH st m p env_e s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
           cbv zeta in A8;
           repeat split; try assumption; rewrite A8;
           destruct (Nat.eqb_spec s0 x) as [-> | Hne];
             [rewrite Eown; cbn; rewrite !andb_false_r; reflexivity | cbn [orb]; reflexivity].
    destruct ((m' =? m) && (p' =? p)) eqn:Em;
      [|destruct (IH st m p env_e s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
        cbv zeta in A8;
        repeat split; try assumption; rewrite A8;
        destruct (Nat.eqb_spec s0 x) as [-> | Hne];
          [rewrite Eown; cbn; rewrite Em, !andb_false_r; reflexivity | cbn [orb]; reflexivity]].
    set (st1 := upd_slot st x (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)).
    destruct (IH st1 m p env_e s0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    cbv zeta in A8; repeat split; try assumption; rewrite A8.
    destruct (Nat.eqb_spec s0 x) as [-> | Hne].
    - unfold st1; rewrite upd_slot_same; cbn [sl_owner]; rewrite andb_false_r, Eown; cbn [orb andb]; rewrite Em; reflexivity.
    - unfold st1; rewrite upd_slot_other by exact Hne; cbn [orb]; reflexivity.
  Qed.

  Lemma cld_step_phase1_tma_complete : forall st p ppc cpc wmap m mb,
    cld_inv_body cp P st p ppc cpc wmap 1 ->
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    0 < mb_pending_tx mb ->
    epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
    (forall st', epoch_step st (ActMbarTmaComplete m) = Some st' -> cld_inv cp P st' p).
  Proof.
    intros st p ppc cpc wmap m mb HI Hm Hlt Htx.
    destruct cld_pos_p as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase1 _ _ _ _ _ _ _ _ HI eq_refl) as (Hp1 & Hc1 & Hmb_oth & Hempt & Hfull & Hsl & Hpq & Hcq & Hbars).
    (* Identify m = cld_mfull cp k s *)
    assert (Hm_full : exists k s, k < 2 /\ s < R /\ m = cld_mfull cp k s).
    { destruct (Nat.lt_ge_cases m (2 * M_)) as [Hltm | Hgem].
      - set (km := m / M_). set (lm := m mod M_).
        assert (Hkm : km < 2) by (unfold km; apply Nat.Div0.div_lt_upper_bound; lia).
        assert (Hlm : lm < M_) by (unfold lm; apply Nat.mod_upper_bound; lia).
        assert (Heqm : m = km * M_ + lm) by (unfold km, lm; pose proof (Nat.div_mod m M_ ltac:(lia)); lia).
        destruct (Nat.lt_ge_cases lm R) as [Hlr | Hgr].
        + exists km, lm; repeat split; try assumption; unfold cld_mfull; fold M_; lia.
        + exfalso. destruct (Hempt km (lm - R) Hkm ltac:(unfold M_, R, cld_n_mbars_cta in *; lia)) as (mbe & Hembe & _ & _ & Etx & _).
          replace (cld_mempty cp km (lm - R)) with m in Hembe by (unfold cld_mempty; fold M_ R; lia).
          rewrite Hembe in Hm; injection Hm as <-; lia.
      - exfalso; rewrite Hmb_oth in Hm; [discriminate|].
        intros k0 s0 Hk0 Hs0; destruct k0 as [|[|?]]; try lia; split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia. }
    destruct Hm_full as (k & s & Hk & Hs & ->).
    destruct (Hfull k s Hk Hs) as (mbf & Hmbf & Fia & Ffi & Fvis & Fpf_le & Fpf_hi & Farr & FownL & FownM & FpeerM & Fiss & Fpsl & Fcmp & Ftx0 & Ftx1 & Fcent & Fcvcs).
    rewrite Hmbf in Hm; injection Hm as <-.
    assert (Hpexp_S : p_exp cp P (ppc k) s = S (mb_phase mbf)).
    { destruct (Nat.eq_dec (p_exp cp P (ppc k) s) (mb_phase mbf)) as [Heq | Hne]; [destruct (Ftx0 Heq); lia | lia]. }
    specialize (Ftx1 Hpexp_S).
    assert (Harr1 : mb_arrived mbf = 1) by lia.
    assert (Hwf_a : act_wf st (ActMbarTmaComplete (cld_mfull cp k s)) = true)
      by (apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)); exact I).
    destruct (mb_pending_tx mbf) as [|tx'] eqn:Etx; [lia|].
    set (mb1 := mk_mbar_record
                  (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                  (mb_phase mbf) (mb_arrived mbf) tx'
                  (mb_issued_tmas mbf) (S (mb_completed_tmas mbf))
                  (mb_phase_vc mbf) (mb_phase_slots mbf) (mb_completed_vcs mbf)).
    assert (Hstep : epoch_step st (ActMbarTmaComplete (cld_mfull cp k s)) = Some (mbar_maybe_complete st (cld_mfull cp k s) mb1)).
    { unfold epoch_step; rewrite Hwf_a; cbn [epoch_step_core]; rewrite Hmbf, Etx, (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    (* Split on whether this completion finishes the phase (tx' = 0) or not (tx' > 0) *)
    destruct tx' as [|tx''].
    - (* Phase completes! *)
      destruct (p_own_legs_total_saturate k (ppc k) s (mb_phase mbf) Hk Hs (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) FownL FownM)
        as [Hown_le Hown_sat].
      destruct (p_peer_legs_total_saturate (1 - k) (ppc (1 - k)) s (mb_phase mbf) ltac:(lia) Hs (ci_ppc_wf _ _ _ _ _ _ _ _ HI (1 - k) ltac:(lia)) FpeerM)
        as [Hpeer_le Hpeer_sat].
      assert (Htot_eq : cld_total_legs cp k s =
        (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) + length (cld_mc_slots cp (1 - k) s))
        by (unfold cld_total_legs; destruct k as [|[|?]]; try lia; cbn [Nat.sub]; lia).
      rewrite Htot_eq in Ftx1.
      assert (Hiss_eq : mb_issued_tmas mbf = S (mb_completed_tmas mbf)) by (clear - Hlt Etx Ftx1 Fiss Hown_le Hpeer_le; lia).
      assert (Hown_eq : p_own_legs_total cp P k (ppc k) s - mb_phase mbf * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) =
                        length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) by (clear - Hlt Etx Ftx1 Fiss Hown_le Hpeer_le; lia).
      assert (Hpeer_eq : p_peer_legs_total cp P (1 - k) (ppc (1 - k)) s - mb_phase mbf * length (cld_mc_slots cp (1 - k) s) =
                         length (cld_mc_slots cp (1 - k) s)) by (clear - Hlt Etx Ftx1 Fiss Hown_le Hpeer_le; lia).
      destruct (Hown_sat Hown_eq) as [HownL_S HownM_S].
      specialize (Hpeer_sat Hpeer_eq).
      (* Unfold mbar_maybe_complete into its [then] branch *)
      assert (Hcond : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) && (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (cbn; rewrite Fia, Harr1, Hiss_eq, !Nat.eqb_refl; reflexivity).
      set (pf := mb_phase mbf).
      set (env_e := S (rs_vc (es_roles st env_r) env_r)).
      set (env_rs' := set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r)))).
      set (cvc_new := vc_set env_r env_e (mb_phase_vc mbf)).
      set (cvcs' := fun p' => if p' =? pf then Some cvc_new else mb_completed_vcs mbf p').
      set (mb_next := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                        (S pf) 0 0 0 0 vc_empty [] cvcs').
      set (st_pre := upd_mbar (upd_role st env_r env_rs') (cld_mfull cp k s) mb_next).
      set (st_fin :=
        fold_left
          (fun acc s0 =>
             let sl := es_slots acc s0 in
             match sl_owner sl with
             | OwnerTma m' p' =>
                 if Nat.eqb m' (cld_mfull cp k s) && Nat.eqb p' pf
                 then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
                 else acc
             | _ => acc
             end)
          (mb_phase_slots mbf) st_pre).
      assert (Hmmc : mbar_maybe_complete st (cld_mfull cp k s) mb1 = st_fin).
      { unfold mbar_maybe_complete, st_fin; rewrite Hcond.
        unfold role_env; rewrite (ci_n_roles _ _ _ _ _ _ _ _ HI). reflexivity. }
      rewrite Hmmc.
      pose proof (fold_tma_complete_slots (mb_phase_slots mbf) st_pre (cld_mfull cp k s) pf env_e) as Hfold.
      fold st_fin in Hfold.
      assert (Henv_wr : forall s0 e, sl_writer (es_slots st_fin s0) = Some (env_r, e) -> e <= rs_vc (es_roles st_fin env_r) env_r).
      { intros s0 e Hw.
        destruct (Hfold s0) as (_ & _ & _ & A4 & _ & _ & _ & Asl).
        rewrite A4; unfold st_pre; cbn [es_roles upd_mbar]; rewrite upd_role_same; unfold env_rs'; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl.
        rewrite Asl in Hw; unfold st_pre in Hw; cbn [es_slots upd_mbar upd_role] in Hw.
        destruct (nat_in_list s0 (mb_phase_slots mbf) &&
                  match sl_owner (es_slots st s0) with
                  | OwnerTma m' p' => (m' =? cld_mfull cp k s) && (p' =? pf)
                  | _ => false
                  end) in Hw;
          [cbn [sl_writer] in Hw; injection Hw as <-; unfold env_e; lia
          |pose proof (ci_env_wr _ _ _ _ _ _ _ _ HI s0 e Hw); unfold env_e, env_r, n in *; lia]. }
      exists ppc, cpc, wmap, 1.
      constructor;
        try (destruct (Hfold 0) as (A1 & A2 & A3 & _); rewrite ?A1, ?A2, ?A3;
             first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try apply (ci_progs_prod _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_cons _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_oob _ _ _ _ _ _ _ _ HI);
        try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI);
        try apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI);
        try exact Henv_wr;
        try lia.
      intros _.
      assert (Hroles_user : forall r, r < 2 * n -> es_roles st_fin r = es_roles st r).
      { intros r Hr; destruct (Hfold 0) as (_ & _ & _ & A4 & _); rewrite A4; unfold st_pre; cbn [es_roles upd_mbar];
          rewrite upd_role_other by (unfold env_r; lia); reflexivity. }
      assert (Hmbars_eq : es_mbars st_fin = es_mbars st_pre)
        by (destruct (Hfold 0) as (_ & _ & _ & _ & A5 & _); exact A5).
      assert (Hbars_eq : es_bars st_fin = es_bars st)
        by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & A6 & _); exact A6).
      assert (Hunf_eq : es_unfenced st_fin = es_unfenced st)
        by (destruct (Hfold 0) as (_ & _ & _ & _ & _ & _ & A7 & _); exact A7).
      repeat (match goal with |- _ /\ _ => split end); try exact Hp1; try exact Hc1.
      + intros m0 Hm0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role];
          rewrite upd_mbar_other by (destruct (Hm0 k s Hk Hs); auto); apply Hmb_oth; exact Hm0.
      + (* Empty mbarriers: full[k, s] moved to S pf > pf >= c_entered >= c_arrL/c_arrR >= pe! *)
        intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role].
        rewrite upd_mbar_other by (intro Heq; symmetry in Heq; exact (cld_mfull_ne_mempty k s k0 s0 Hs Hs0 Heq)).
        destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & Hembe & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros r Hr; rewrite Hroles_user by exact Hr; apply R6; exact Hr.
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; unfold mb_next in Hpf0; cbn [mb_phase] in Hpf0.
             pose proof (c_arrL_le_drained (cpc k c) s); pose proof (c_drained_le_entered (cpc k c) s Hs);
               pose proof (Fcent c Hc); lia.
           -- rewrite upd_mbar_other in Hmbf0 by exact Hnem.
              destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
              rewrite (cld_stage_slot_not_in_psl k0 s0 k s x (mb_phase_slots mbf) Hk0 Hs0 Hk Hs Hnem Hx Fpsl).
              apply (R12 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx).
         * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
           destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem].
           -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->].
              rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; unfold mb_next in Hpf0; cbn [mb_phase] in Hpf0.
              rewrite Ek in *.
              pose proof (c_arrR_le_drained (cpc k c) s); pose proof (c_drained_le_entered (cpc k c) s Hs);
                pose proof (Fcent c Hc); lia.
           -- rewrite upd_mbar_other in Hmbf0 by exact Hnem.
              destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
              rewrite (cld_stage_slot_not_in_psl (1 - k0) s0 k s x (mb_phase_slots mbf) ltac:(lia) Hs0 Hk Hs Hnem Hx Fpsl).
              apply (R13 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx).
         * intros p' cvc Hp' Hcv; destruct (R14 p' cvc Hp' Hcv) as (G1 & G2 & G3); split; [|split].
           -- intros Hst0 Hpe0 q0; rewrite Hroles_user by (apply cld_prod_lt; exact Hk0); apply G1; assumption.
           -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
              destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
              ++ apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
                 rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; unfold mb_next in Hpf0; cbn [mb_phase] in Hpf0.
                 destruct (R7 c Hc) as [HpeL _]; pose proof (c_arrL_le_drained (cpc k c) s);
                   pose proof (c_drained_le_entered (cpc k c) s Hs); pose proof (Fcent c Hc); lia.
              ++ rewrite upd_mbar_other in Hmbf0 by exact Hnem.
                 destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
                 rewrite (cld_stage_slot_not_in_psl k0 s0 k s x (mb_phase_slots mbf) Hk0 Hs0 Hk Hs Hnem Hx Fpsl).
                 apply (G2 c Hc mbf0 Hmbf0 Hpf0 x Hx).
           -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
              destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem].
              ++ apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->].
                 rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; unfold mb_next in Hpf0; cbn [mb_phase] in Hpf0.
                 destruct (R7 c Hc) as (_ & _ & HpeR & _); rewrite Ek in *.
                 pose proof (c_arrR_le_drained (cpc k c) s); pose proof (c_drained_le_entered (cpc k c) s Hs);
                   pose proof (Fcent c Hc); lia.
              ++ rewrite upd_mbar_other in Hmbf0 by exact Hnem.
                 destruct (Hfold (cld_slot cp (1 - k0) x)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
                 rewrite (cld_stage_slot_not_in_psl (1 - k0) s0 k s x (mb_phase_slots mbf) ltac:(lia) Hs0 Hk Hs Hnem Hx Fpsl).
                 apply (G3 c Hc mbf0 Hmbf0 Hpf0 x Hx).
      + (* Full mbarriers *)
        intros k0 s0 Hk0 Hs0; rewrite Hmbars_eq; unfold st_pre; cbn [es_mbars upd_role].
        destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
        * apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
          rewrite upd_mbar_same; exists mb_next.
          repeat (cbv zeta; match goal with |- _ /\ _ => split end); unfold mb_next; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; try reflexivity; try assumption.
          -- intros r Hr; rewrite Hroles_user by exact Hr; unfold mbar_visible_to; cbn; apply Fvis; exact Hr.
          -- lia.
          -- lia.
          -- lia.
          -- intros x Hx; specialize (HownL_S x Hx); lia.
          -- intros x Hx; specialize (HownM_S x Hx); lia.
          -- intros x Hx; specialize (Hpeer_sat x Hx); lia.
          -- cbn [Nat.mul]; clear - Hown_eq Hpeer_eq; lia.
          -- constructor.
          -- intros _; split; reflexivity.
          -- intro H; lia.
          -- intros c Hc; specialize (Fcent c Hc); lia.
          -- intros p' Hp'; unfold cvcs'; destruct (Nat.eqb_spec p' pf) as [-> | Hne];
               [exists cvc_new; reflexivity | apply Fcvcs; lia].
        * rewrite upd_mbar_other by exact Hnem.
          destruct (Hfull k0 s0 Hk0 Hs0) as (mb & Hmb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16).
          exists mb; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
          intros r Hr; rewrite Hroles_user by exact Hr; apply R3; exact Hr.
      + (* Stage slots *)
        intros k0 s0 x Hk0 Hs0 Hx.
        destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        destruct (Hfold (cld_slot cp k0 x)) as (_ & _ & _ & _ & _ & _ & _ & Asl).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end).
        * unfold slot_reads_fenced; rewrite Hunf_eq; exact S1.
        * unfold slot_store_fenced, role_env; destruct (Hfold 0) as (A1 & _); rewrite A1, Asl; unfold st_pre; cbn [es_n_roles es_slots upd_mbar upd_role];
            destruct (nat_in_list (cld_slot cp k0 x) (mb_phase_slots mbf) &&
                      match sl_owner (es_slots st (cld_slot cp k0 x)) with
                      | OwnerTma m' p' => (m' =? cld_mfull cp k s) && (p' =? pf)
                      | _ => false
                      end); [reflexivity | exact S2].
        * intros mb Hmb; rewrite Hmbars_eq in Hmb; unfold st_pre in Hmb; cbn [es_mbars upd_role] in Hmb.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- (* Stage (k, s) slots: ALL transition from OwnerTma to VisBoth / OwnerNone / writer (env_r, env_e)! *)
             apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same in Hmb; injection Hmb as <-.
             assert (Hleg_S : (if nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)
                               then p_leg_own cp P k (ppc k) s x else p_leg_peer cp P (1 - k) (ppc (1 - k)) s x) = S pf).
             { destruct (nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)) eqn:Ef.
               - apply orb_prop in Ef as [E1 | E1]; apply nat_in_list_true_iff in E1; [apply HownL_S | apply HownM_S]; exact E1.
               - apply Hpeer_sat. apply (cld_stage_slots_in_iff k s x Hk) in Hx as [Hx | [Hx | Hx]];
                   try (apply nat_in_list_true_iff in Hx; rewrite Hx in Ef; cbn in Ef; try rewrite orb_true_r in Ef; discriminate); exact Hx. }
             destruct (S3 mbf Hmbf) as [S3a _].
             rewrite Hleg_S in S3a; specialize (S3a eq_refl) as [Hown_tma Hin_psl].
             rewrite Asl; unfold st_pre; cbn [es_slots upd_mbar upd_role].
             rewrite Hown_tma, (proj2 (nat_in_list_true_iff _ _) Hin_psl), !Nat.eqb_refl; cbn [andb].
             rewrite Hleg_S; unfold mb_next; cbn [mb_phase].
             split; [intro H; lia|].
             intros _; split; [intro H; discriminate|].
             intros p' Hp'; injection Hp' as <-.
             split; [reflexivity | split; [| split; [intros r e [] | split; [|exact I]]]].
             ++ exists env_e; split; [reflexivity|].
                intros cvc Hcv; unfold mb_next in Hcv; cbn [mb_completed_vcs] in Hcv; unfold cvcs' in Hcv; rewrite Nat.eqb_refl in Hcv;
                  injection Hcv as <-; unfold cvc_new, vc_set; rewrite Nat.eqb_refl; lia.
             ++ intros c Hc; rewrite Hroles_user by (apply cld_role_lt; [exact Hk | unfold n, cld_n_roles_cta; lia]).
                cbn [wgmma_owner_count]; symmetry; apply count_occ_not_In; intro Hin.
                (* No consumer of CTA k can have stage s in flight: p_started >= p_exp = S pf -> pe >= pf >= c_entered! *)
                destruct (Hempt k s Hk Hs) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Epst & _).
                assert (Hpexp_le_st : p_exp cp P (ppc k) s <= p_started cp P (ppc k) s).
                { unfold p_exp, p_started; destruct (ppc k) as [| | | | | |t0 ck0 [| | | | | |]| |];
                    cbn [ppc_g ppc_past_exp ppc_past_wait andb];
                    try destruct ((t0 * cldp_C P + ck0) mod cld_R cp =? s); cbn [andb]; lia. }
                destruct (Earrb c Hc) as (HpeL & _).
                pose proof (c_arrL_le_drained (cpc k c) s). pose proof (c_drained_le_entered (cpc k c) s Hs).
                pose proof (Fcent c Hc).
                assert (Hno_inf : ~ In s (cons_queued_stages cp P (cpc k c)) /\ cons_pending_stage cp P (cpc k c) <> Some s)
                  by (apply c_drained_eq_entered_no_inflight; [exact Hs | lia]).
                destruct Hno_inf as [Hnq Hnp].
                destruct (Hcq k c Hk Hc) as (_ & Hfa2 & Hpend & _).
                unfold role_wgmma_smem in Hin; apply in_app_iff in Hin as [Hin | Hin].
                ** destruct (cons_pending_stage cp P (cpc k c)) as [sp|] eqn:Esp; [|destruct Hpend as [Hp0 _]; rewrite Hp0 in Hin; exact Hin].
                   assert (Hsp_lt : sp < R)
                     by (destruct (cpc k c) as [| | | |t0 ck0 [| | | | | | | | | | | |]| | |]; cbn [cons_pending_stage] in Esp; try discriminate;
                         injection Esp as <-; apply Nat.mod_upper_bound; lia).
                   destruct Hpend as [Hpfa _]; rewrite Forall_forall in Hpfa; destruct (Hpfa _ Hin) as (x' & Ex' & Hx').
                   apply cld_slot_inj in Ex';
                     [|apply (cld_stage_slot_lt k s x Hk Hs Hx)|apply (cld_stage_slot_lt k sp x' Hk Hsp_lt Hx')].
                   destruct Ex' as [_ <-].
                   exact (cld_Hstage_disj _ Hwf k sp s x Hk Hsp_lt Hs ltac:(intro; subst; apply Hnp; reflexivity) Hx' Hx).
                ** apply in_concat in Hin as (sls & Hsls & Hins). apply in_map_iff in Hsls as (grp & <- & Hgrp).
                   clear - Hfa2 Hgrp Hins Hnq Hwf Hpok Hk Hs Hx HR HC Hn HS.
                   assert (Hex_stg : exists stg, In stg (cons_queued_stages cp P (cpc k c)) /\
                     Forall (fun s0 => exists y, s0 = cld_slot cp k y /\ In y (cld_stage_slots cp k stg)) (wg_smem_slots grp)).
                   { clear - Hfa2 Hgrp; revert Hgrp; induction Hfa2 as [|g0 stg0 gs stgs [Hg0 _] _ IH]; intros Hgrp; [destruct Hgrp|].
                     destruct Hgrp as [-> | Hgrp]; [exists stg0; split; [left; reflexivity | exact Hg0]
                       |destruct (IH Hgrp) as (stg1 & Hin1 & Hfa1); exists stg1; split; [right; exact Hin1 | exact Hfa1]]. }
                   destruct Hex_stg as (stg & Hstg & Hfa_g).
                   rewrite Forall_forall in Hfa_g; destruct (Hfa_g _ Hins) as (y & Ey & Hy).
                   assert (Hstg_lt : stg < R).
                   { destruct (cpc k c) as [| | | |t0 ck0 [| | | | | | | | | | | |]| | |]; cbn [cons_queued_stages] in Hstg; try contradiction;
                       try (destruct (ck0 =? 0) in Hstg);
                       repeat (destruct Hstg as [<- | Hstg]; [apply Nat.mod_upper_bound; lia|]); contradiction. }
                   apply cld_slot_inj in Ey; [|apply (cld_stage_slot_lt k s x Hk Hs Hx)|apply (cld_stage_slot_lt k stg y Hk Hstg_lt Hy)].
                   destruct Ey as [_ <-].
                   exact (cld_Hstage_disj _ Hwf k stg s x Hk Hstg_lt Hs ltac:(intro; subst; exact (Hnq Hstg)) Hy Hx).
           -- (* Other stage slots: NOT in mb_phase_slots mbf -> unchanged! *)
              rewrite upd_mbar_other in Hmb by exact Hnem.
              rewrite Asl, (cld_stage_slot_not_in_psl k0 s0 k s x (mb_phase_slots mbf) Hk0 Hs0 Hk Hs Hnem Hx Fpsl);
                cbn [andb]; unfold st_pre; cbn [es_slots upd_mbar upd_role].
              destruct (S3 mb Hmb) as [S3a S3b]; split; [exact S3a|].
              intros H0; destruct (S3b H0) as [S3b0 S3b1]; split; [exact S3b0|].
              intros p' Hp'; destruct (S3b1 p' Hp') as (P1 & P2 & P3 & P4 & P5);
                repeat (match goal with |- _ /\ _ => split end); try assumption.
              ++ intros r e Hin; destruct (P3 r e Hin) as (c & Hc & -> & Hle); exists c;
                   rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]); auto.
              ++ intros c Hc; rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]); apply P4; exact Hc.
       + (* Producer queues *)
         intros k0 Hk0; cbv zeta; rewrite Hroles_user by (apply cld_prod_lt; exact Hk0); apply Hpq; exact Hk0.
       + (* Consumer queues & private slots *)
         intros k0 c Hk0 Hc.
         destruct (Hcq k0 c Hk0 Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
         assert (Hnin_bulk : forall y, In y (cld_bulk_slots cp c) -> nat_in_list (cld_slot cp k0 y) (mb_phase_slots mbf) = false)
           by (intros y Hy; exact (cld_bulk_slot_not_in_psl k0 c k s y (mb_phase_slots mbf) Hk Hs Hc Hy Fpsl)).
         assert (Hnin_carry : forall y, In y (cld_carry_slots cp c) -> nat_in_list (cld_slot cp k0 y) (mb_phase_slots mbf) = false)
           by (intros y Hy; exact (cld_carry_slot_not_in_psl k0 c k s y (mb_phase_slots mbf) Hk Hs Hc Hy Fpsl)).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end);
          try (rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]); assumption).
        * (* Entered stage clock domination *)
          intros s0 p0 Hs0 Hp0 mb0 cvc Hmb0 Hcv;
            rewrite Hmbars_eq in Hmb0; unfold st_pre in Hmb0; cbn [es_mbars upd_role] in Hmb0;
            rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]);
            destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb0; injection Hmb0 as <-;
             unfold mb_next in Hcv; cbn [mb_completed_vcs] in Hcv; unfold cvcs' in Hcv;
             pose proof (Fcent c Hc) as Hce;
             rewrite (proj2 (Nat.eqb_neq p0 pf) ltac:(clear - Hp0 Hce; unfold pf; lia)) in Hcv;
             exact (C4 s p0 Hs Hp0 mbf cvc Hmbf Hcv)
            |rewrite upd_mbar_other in Hmb0 by exact Hnem; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc Hmb0 Hcv)].
        * (* Drained stage slot domination *)
          intros s0 ph Hs0 Hd mb0 Hmb0 Hph y Hy.
          rewrite Hmbars_eq in Hmb0; unfold st_pre in Hmb0; cbn [es_mbars upd_role] in Hmb0.
          rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]).
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
          -- apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
             rewrite upd_mbar_same in Hmb0; injection Hmb0 as <-; unfold mb_next in Hph; cbn [mb_phase] in Hph.
             pose proof (c_drained_le_entered (cpc k c) s Hs); pose proof (Fcent c Hc); lia.
          -- rewrite upd_mbar_other in Hmb0 by exact Hnem.
             destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & Asl); rewrite Asl.
             rewrite (cld_stage_slot_not_in_psl k0 s0 k s y (mb_phase_slots mbf) Hk0 Hs0 Hk Hs Hnem Hy Fpsl);
               cbn [andb]; unfold st_pre; cbn [es_slots upd_mbar upd_role].
             apply (C6 s0 ph Hs0 Hd mb0 Hmb0 Hph y Hy).
        * destruct (cons_bulk_phase (cpc k0 c)) as [[ws stg]|];
            [destruct C7 as (B1 & B2 & B3 & B4 & B5);
             repeat (match goal with |- _ /\ _ => split end);
             try (rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]); assumption);
             intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & Asl);
             cbv zeta; rewrite Asl, (Hnin_bulk y Hy), Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]);
             cbn [andb]; unfold st_pre; cbn [es_slots upd_mbar upd_role]; apply B5; exact Hy
            |destruct C7 as (B1 & B2 & B3);
             repeat (match goal with |- _ /\ _ => split end);
             try (rewrite Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]); assumption);
             intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & Asl);
             cbv zeta; rewrite Asl, (Hnin_bulk y Hy), Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]);
             cbn [andb]; unfold st_pre; cbn [es_slots upd_mbar upd_role]; apply B3; exact Hy].
        * intros y Hy; destruct (Hfold (cld_slot cp k0 y)) as (_ & _ & _ & _ & _ & _ & _ & Asl);
            cbv zeta; rewrite Asl, (Hnin_carry y Hy), Hroles_user by (apply cld_role_lt; [exact Hk0 | unfold n, cld_n_roles_cta; lia]);
            cbn [andb]; unfold st_pre; cbn [es_slots upd_mbar upd_role]; apply C8; exact Hy.
      + intros b0; rewrite Hbars_eq; apply Hbars.
    - (* Partial completion: tx' = S tx'' > 0 -> mbar_maybe_complete takes [else] branch! *)
      assert (Hmmc : mbar_maybe_complete st (cld_mfull cp k s) mb1 = upd_mbar st (cld_mfull cp k s) mb1)
        by (unfold mbar_maybe_complete; cbn [mb_pending_tx]; rewrite andb_false_r; reflexivity).
      rewrite Hmmc.
      exists ppc, cpc, wmap, 1.
      constructor;
        try apply (ci_n_roles _ _ _ _ _ _ _ _ HI);
        try apply (ci_n_slots _ _ _ _ _ _ _ _ HI);
        try apply (ci_threads _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_prod _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_cons _ _ _ _ _ _ _ _ HI);
        try apply (ci_progs_oob _ _ _ _ _ _ _ _ HI);
        try apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI);
        try apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI);
        try apply (ci_env_wr _ _ _ _ _ _ _ _ HI);
        try lia.
      intros _. repeat (match goal with |- _ /\ _ => split end);
        try exact Hp1; try exact Hc1; try exact Hpq; try exact Hbars.
      + intros m0 Hm0; rewrite upd_mbar_other by (destruct (Hm0 k s Hk Hs); auto); apply Hmb_oth; exact Hm0.
      + intros k0 s0 Hk0 Hs0.
        rewrite upd_mbar_other by (intro Heq; symmetry in Heq; exact (cld_mfull_ne_mempty k s k0 s0 Hs Hs0 Heq)).
        destruct (Hempt k0 s0 Hk0 Hs0) as (mbe & Hembe & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
        exists mbe; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
          destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; apply (R12 c Hc H1 mbf Hmbf Hpf0 x Hx)
            |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R12 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx)].
        * intros c Hc H1 mbf0 Hmbf0 Hpf0 x Hx.
          destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->];
             rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; rewrite Ek in *; apply (R13 c Hc H1 mbf Hmbf Hpf0 x Hx)
            |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (R13 c Hc H1 mbf0 Hmbf0 Hpf0 x Hx)].
        * intros p' cvc Hp' Hcv; destruct (R14 p' cvc Hp' Hcv) as (G1 & G2 & G3); split; [exact G1 | split].
          -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
               [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
                rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; apply (G2 c Hc mbf Hmbf Hpf0 x Hx)
               |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G2 c Hc mbf0 Hmbf0 Hpf0 x Hx)].
          -- intros c Hc mbf0 Hmbf0 Hpf0 x Hx.
             destruct (Nat.eqb_spec (cld_mfull cp (1 - k0) s0) (cld_mfull cp k s)) as [Heqm | Hnem];
               [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [Ek ->];
                rewrite Ek in Hmbf0; rewrite upd_mbar_same in Hmbf0; injection Hmbf0 as <-; rewrite Ek in *; apply (G3 c Hc mbf Hmbf Hpf0 x Hx)
               |rewrite upd_mbar_other in Hmbf0 by exact Hnem; apply (G3 c Hc mbf0 Hmbf0 Hpf0 x Hx)].
      + intros k0 s0 Hk0 Hs0.
        destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem].
        * apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->].
          rewrite upd_mbar_same; exists mb1; repeat (cbv zeta; match goal with |- _ /\ _ => split end); unfold mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; try reflexivity; try assumption.
          -- intro H; lia.
          -- intros _; lia.
        * rewrite upd_mbar_other by exact Hnem; apply Hfull; assumption.
      + intros k0 s0 x Hk0 Hs0 Hx; destruct (Hsl k0 s0 x Hk0 Hs0 Hx) as (S1 & S2 & S3).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact S1; try exact S2.
        intros mb0 Hmb0; destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
          [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
           rewrite upd_mbar_same in Hmb0; injection Hmb0 as <-; apply (S3 mbf Hmbf)
          |rewrite upd_mbar_other in Hmb0 by exact Hnem; apply (S3 mb0 Hmb0)].
      + intros k0 c Hk0 Hc; destruct (Hcq k0 c Hk0 Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        repeat (cbv zeta; match goal with |- _ /\ _ => split end); try assumption.
        * intros s0 p0 Hs0 Hp0 mb0 cvc Hmb0 Hcv;
            destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb0; injection Hmb0 as <-; exact (C4 s p0 Hs Hp0 mbf cvc Hmbf Hcv)
            |rewrite upd_mbar_other in Hmb0 by exact Hnem; exact (C4 s0 p0 Hs0 Hp0 mb0 cvc Hmb0 Hcv)].
        * intros s0 ph Hs0 Hd mb0 Hmb0 Hph;
            destruct (Nat.eqb_spec (cld_mfull cp k0 s0) (cld_mfull cp k s)) as [Heqm | Hnem];
            [apply cld_mfull_inj in Heqm; try assumption; destruct Heqm as [-> ->];
             rewrite upd_mbar_same in Hmb0; injection Hmb0 as <-; apply (C6 s ph Hs Hd mbf Hmbf Hph)
            |rewrite upd_mbar_other in Hmb0 by exact Hnem; apply (C6 s0 ph Hs0 Hd mb0 Hmb0 Hph)].
  Qed.
End CldSafeProd.

(** * Main-phase safety transitions for producer, TMA, and barriers (KCert #1706 Wave 3)

    Proves [main_inv] preservation and non-error for producer steps (including converter
    mode [PConv]), TMA completion ([m_full] / [m_raw]), absence of cluster barriers, and
    barriers (full-CTA trailing barrier, converter private barrier, consumer private
    epilogue barriers). Combined with [PhasedSafeCons.v] to yield [pc_program_safe]. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import PhasedRingDef PhasedSafe.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.mul _ _ : simpl never.

Section SafeSteps.
  Variable rp : pc_ring_params.
  Variable P : pc_program.
  Hypothesis Hwf : pc_ring_wf rp.
  Hypothesis Hpok : pc_program_ok rp P.

  Let HR := pcr_HR rp Hwf.
  Let Hcons := pcr_Hcons rp Hwf.

  Lemma mbar_vis_of_bounds : forall st r mb,
    mb_init_role mb = pcr_init_role rp ->
    mb_fenced_init mb = true ->
    mb_init_vc mb (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp) ->
    mbar_visible_to (rs_vc (es_roles st r)) r mb = true.
  Proof.
    intros st r mb Hr Hf Hle. unfold mbar_visible_to.
    rewrite Hr, Hf. destruct (r =? pcr_init_role rp); [reflexivity|].
    cbn [andb]. apply vc_happens_after_iff; exact Hle.
  Qed.

  Lemma tma_slots_props : forall s,
    s < pcr_R rp ->
    tma_slots rp s <> [] /\ NoDup (tma_slots rp s) /\
    Forall (fun x => In x (pcr_stage_slots rp s)) (tma_slots rp s) /\
    Forall (fun x => x < pcr_n_slots rp) (tma_slots rp s).
  Proof.
    intros s Hs. destruct (pcr_Hslots_ok rp Hwf s Hs) as (Hne & Hnd & Hlt).
    unfold tma_slots. destruct (pcr_conv_mode rp) eqn:Ecm.
    - destruct (pcr_Hconv_ok rp Hwf Ecm) as [_ Hc]; destruct (Hc s Hs) as (Rne & Rnd & Rin).
      split; [exact Rne|split; [exact Rnd|split; [exact Rin|]]].
      rewrite Forall_forall in Rin, Hlt |- *; intros x Hx; apply Hlt, Rin; exact Hx.
    - split; [exact Hne|split; [exact Hnd|split; [apply Forall_forall; auto|exact Hlt]]].
  Qed.

  Lemma prod_post_pc_props : forall g rem,
    g < pcp_total P ->
    forallb (is_sc_r (prod_role rp)) rem = true ->
    prod_pc_prog rp P (prod_post_pc rp P g rem) =
      rem ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp) /\
    prod_pc_wf rp P (prod_post_pc rp P g rem) /\
    (forall s, p_start_of rp P (prod_post_pc rp P g rem) s = rev_of (pcr_R rp) (S g) s /\
               p_exp_of rp P (prod_post_pc rp P g rem) s = rev_of (pcr_R rp) (S g) s /\
               p_raw_pass_of rp P (prod_post_pc rp P g rem) s = rev_of (pcr_R rp) (S g) s /\
               p_full_of rp P (prod_post_pc rp P g rem) s = rev_of (pcr_R rp) (S g) s) /\
    prod_is_tail_post rp (prod_post_pc rp P g rem) = false /\
    match prod_post_pc rp P g rem with PTma _ _ _ _ _ => False | _ => True end /\
    match prod_post_pc rp P g rem with PConv _ _ => False | _ => True end.
  Proof.
    intros g rem Hg Hsc. destruct rem as [|a rem]; cbn [prod_post_pc].
    - rewrite (prod_chunk_start_prog rp P (S g) ltac:(lia)).
      split; [reflexivity|split; [apply (prod_chunk_start_wf rp P Hpok); lia|]].
      split; [intros s; destruct (prod_chunk_start_counters rp P (S g) s ltac:(lia)) as (A & B & C & D & _); repeat split; assumption|].
      split; [destruct (prod_chunk_start_counters rp P (S g) 0 ltac:(lia)) as (_ & _ & _ & _ & E); exact E|].
      unfold prod_chunk_start, prod_tail_start; destruct (S g <? pcp_total P); [split; exact I|destruct (pcr_trailing_bar rp); split; exact I].
    - split; [reflexivity|split; [split; [exact Hg|split; [discriminate|exact Hsc]]|]].
      split; [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split|split; [reflexivity|split; exact I]].
  Qed.

  Fixpoint prod_conv_steps_pc (g : nat) (vis dr dw wr : list slot_id) (steps : list pc_conv_step) : prod_pc :=
    match steps with
    | [] => PConv g PCFence
    | ConvSc [] :: rest => prod_conv_steps_pc g vis dr dw wr rest
    | ConvSc (a :: rem) :: rest => PConv g (PCConv vis dr dw wr (a :: rem) rest)
    | _ => PConv g (PCConv vis dr dw wr [] steps)
    end.

  Lemma prod_conv_steps_pc_props : forall g vis dr dw wr steps,
    g < pcp_total P -> pcr_conv_mode rp = true ->
    conv_steps_ok rp (g mod pcr_R rp) vis dr dw wr steps ->
    Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) vis ->
    Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) dr ->
    Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) dw ->
    Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) wr ->
    Forall (fun x => In x wr) dw ->
    prod_pc_prog rp P (prod_conv_steps_pc g vis dr dw wr steps) =
      flat_map (conv_step_acts rp) steps ++
      [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full (g mod pcr_R rp)) 1 false] ++
      ppc_post (pcp_prod P g) ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp) /\
    prod_pc_wf rp P (prod_conv_steps_pc g vis dr dw wr steps) /\
    prod_is_tail_post rp (prod_conv_steps_pc g vis dr dw wr steps) = false /\
    (forall s, p_start_of rp P (prod_conv_steps_pc g vis dr dw wr steps) s = rev_of (pcr_R rp) (S g) s /\
               p_exp_of rp P (prod_conv_steps_pc g vis dr dw wr steps) s = rev_of (pcr_R rp) (S g) s /\
               p_raw_pass_of rp P (prod_conv_steps_pc g vis dr dw wr steps) s = rev_of (pcr_R rp) (S g) s /\
               p_full_of rp P (prod_conv_steps_pc g vis dr dw wr steps) s = rev_of (pcr_R rp) g s) /\
    (exists cpc', prod_conv_steps_pc g vis dr dw wr steps = PConv g cpc' /\
       ((cpc' = PCFence /\ forall x, In x (pcr_stage_slots rp (g mod pcr_R rp)) -> In x wr) \/
        exists rsc stps, cpc' = PCConv vis dr dw wr rsc stps)).
  Proof.
    intros g vis dr dw wr steps Hg Hcm.
    induction steps as [|[acts|x|x|] rest IH]; intros Hok Hvis Hdr Hdw Hwr Hdw_wr; cbn [prod_conv_steps_pc].
    - cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map app].
      split; [reflexivity|split; [repeat split; assumption|split; [reflexivity|split; [intros s; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists PCFence; split; [reflexivity|left; split; [reflexivity|exact Hok]]]]]].
    - destruct acts as [|a rem].
      + destruct Hok as [_ Hrest]. cbn [flat_map conv_step_acts app]. exact (IH Hrest Hvis Hdr Hdw Hwr Hdw_wr).
      + destruct Hok as [Hsc Hrest].
        cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map conv_step_acts app].
        split; [rewrite <- !app_assoc; reflexivity|split; [repeat split; try assumption; discriminate|split; [reflexivity|split; [intros s; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists (PCConv vis dr dw wr (a :: rem) rest); split; [reflexivity|right; eexists _, _; reflexivity]]]]].
    - cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map conv_step_acts app].
      split; [rewrite <- !app_assoc; reflexivity|split; [split; [exact Hg|split; [exact Hcm|split; [reflexivity|split; [intros _; exact I|split; [exact Hok|repeat split; assumption]]]]]|split; [reflexivity|split; [intros s; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists (PCConv vis dr dw wr [] (ConvRead x :: rest)); split; [reflexivity|right; eexists _, _; reflexivity]]]]].
    - cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map conv_step_acts app].
      split; [rewrite <- !app_assoc; reflexivity|split; [split; [exact Hg|split; [exact Hcm|split; [reflexivity|split; [intros _; exact I|split; [exact Hok|repeat split; assumption]]]]]|split; [reflexivity|split; [intros s; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists (PCConv vis dr dw wr [] (ConvWrite x :: rest)); split; [reflexivity|right; eexists _, _; reflexivity]]]]].
    - cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map conv_step_acts app].
      split; [rewrite <- !app_assoc; reflexivity|split; [split; [exact Hg|split; [exact Hcm|split; [reflexivity|split; [intros _; exact I|split; [exact Hok|repeat split; assumption]]]]]|split; [reflexivity|split; [intros s; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists (PCConv vis dr dw wr [] (ConvBar :: rest)); split; [reflexivity|right; eexists _, _; reflexivity]]]]].
  Qed.

  Lemma cons_after_prev_props : forall c g,
    c < pcr_n_cons rp -> g < pcp_total P ->
    cons_pc_prog rp P c (cons_after_prev rp P c g) =
      (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
      cons_chunks_from rp P c (S g) ++ role_tail_full rp P c /\
    cons_pc_wf rp P c (cons_after_prev rp P c g) /\
    (forall s, c_pass_of rp P (cons_after_prev rp P c g) s = rev_of (pcr_R rp) (S g) s /\
               c_arr_of rp P (cons_after_prev rp P c g) s = rev_of (pcr_R rp) g s) /\
    cons_is_tail_post rp (cons_after_prev rp P c g) = false /\
    g <= c_vote_next_g P (cons_after_prev rp P c g).
  Proof.
    intros c g Hc Hg. unfold cons_after_prev.
    destruct (pcp_drain P g) eqn:Edr.
    - cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post c_vote_next_g app].
      rewrite app_assoc. split; [reflexivity|split; [split; assumption|split; [intros s; split; reflexivity|split; [reflexivity|lia]]]].
    - assert (Hsg : S g < pcp_total P).
      { destruct Hpok as [Hlast _].
        destruct (Nat.eq_dec g (pcp_total P - 1)) as [Eg|Hne]; [subst; rewrite Hlast in Edr by lia; discriminate|lia]. }
      rewrite (cons_chunk_start_prog rp P c (S g) Hc ltac:(lia)).
      cbn [app]. split; [reflexivity|split; [apply (cons_chunk_start_wf rp P Hpok); lia|]].
      destruct (cons_chunk_start_counters rp P c (S g) 0 ltac:(lia)) as (_ & _ & Htp).
      split.
      + intros s; destruct (cons_chunk_start_counters rp P c (S g) s ltac:(lia)) as (Hcp & Hca & _).
        split; [exact Hcp|].
        rewrite Hca, (proj2 (Nat.ltb_lt (S g) (pcp_total P)) Hsg).
        unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Edr; reflexivity.
      + split; [exact Htp|unfold cons_chunk_start; rewrite (proj2 (Nat.ltb_lt _ _) Hsg); cbn; lia].
  Qed.

  Lemma cons_after_mid_props : forall c g,
    c < pcr_n_cons rp -> g < pcp_total P ->
    cons_pc_prog rp P c (cons_after_mid rp P c g) =
      (if has_prev_of (pcp_drain P) g then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
      (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
      cons_chunks_from rp P c (S g) ++ role_tail_full rp P c /\
    cons_pc_wf rp P c (cons_after_mid rp P c g) /\
    (forall s, c_pass_of rp P (cons_after_mid rp P c g) s = rev_of (pcr_R rp) (S g) s /\
               c_arr_of rp P (cons_after_mid rp P c g) s =
                 (if has_prev_of (pcp_drain P) g then rev_of (pcr_R rp) (g - 1) s else rev_of (pcr_R rp) g s)) /\
    cons_is_tail_post rp (cons_after_mid rp P c g) = false /\
    g <= c_vote_next_g P (cons_after_mid rp P c g).
  Proof.
    intros c g Hc Hg. unfold cons_after_mid.
    destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
    - cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post c_vote_next_g app].
      split; [reflexivity|split; [split; assumption|split; [intros s; split; reflexivity|split; [reflexivity|lia]]]].
    - apply cons_after_prev_props; assumption.
  Qed.

  Lemma cons_mid_pc_props : forall c g rem,
    c < pcr_n_cons rp -> g < pcp_total P ->
    forallb (is_scx_r (pcr_AR rp) c) rem = true ->
    cons_pc_prog rp P c (cons_mid_pc rp P c g rem) =
      rem ++
      (if has_prev_of (pcp_drain P) g then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
      (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
      cons_chunks_from rp P c (S g) ++ role_tail_full rp P c /\
    cons_pc_wf rp P c (cons_mid_pc rp P c g rem) /\
    (forall s, c_pass_of rp P (cons_mid_pc rp P c g rem) s = rev_of (pcr_R rp) (S g) s /\
               c_arr_of rp P (cons_mid_pc rp P c g rem) s =
                 (if has_prev_of (pcp_drain P) g then rev_of (pcr_R rp) (g - 1) s else rev_of (pcr_R rp) g s)) /\
    cons_is_tail_post rp (cons_mid_pc rp P c g rem) = false /\
    g <= c_vote_next_g P (cons_mid_pc rp P c g rem).
  Proof.
    intros c g rem Hc Hg Hsc. destruct rem as [|a rem]; cbn [cons_mid_pc].
    - apply cons_after_mid_props; assumption.
    - split; [reflexivity|split; [split; [exact Hg|split; [discriminate|exact Hsc]]|]].
      split; [intros s; split; reflexivity|split; [reflexivity|cbn; lia]].
  Qed.

  Lemma cons_vote_idle_mono : forall st c vs ng1 ng2,
    ng1 <= ng2 -> cons_vote_idle P st c vs ng1 -> cons_vote_idle P st c vs ng2.
  Proof.
    intros st c vs ng1 ng2 Hle (W & R & Px & Ow).
    split; [exact W|split; [exact R|split; [exact Px|]]].
    destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try exact Ow.
    destruct Ow as (Fr & Fg & Frd); repeat split; try assumption.
    intros g' gen' Hg' Hlt Hin; apply Fg with (g' := g'); [lia|exact Hlt|exact Hin].
  Qed.

  Lemma cons_epi_items_pc_props : forall c g items,
    c < pcr_n_cons rp -> g < pcp_total P -> pcp_drain P g = true ->
    Forall (epi_item_ok rp c) items ->
    epi_vote_count items <= 1 ->
    (forall vs gen, In (EpiVote vs gen) items -> In (EpiVote vs gen) (pcc_epi (pcp_cons P c g))) ->
    cons_pc_prog rp P c (cons_epi_items_pc rp P c g items) =
      flat_map (epi_item_acts c) items ++ cons_chunks_from rp P c (S g) ++ role_tail_full rp P c /\
    cons_pc_wf rp P c (cons_epi_items_pc rp P c g items) /\
    (forall s, c_pass_of rp P (cons_epi_items_pc rp P c g items) s = rev_of (pcr_R rp) (S g) s /\
               c_arr_of rp P (cons_epi_items_pc rp P c g items) s = rev_of (pcr_R rp) (S g) s) /\
    cons_is_tail_post rp (cons_epi_items_pc rp P c g items) = false /\
    (forall st,
      rs_wgmma_pending_smem (es_roles st c) = [] ->
      rs_wgmma_pending_regs (es_roles st c) = [] ->
      rs_wgmma_queue (es_roles st c) = [] ->
      cons_queue_ok rp P st c (cons_epi_items_pc rp P c g items)) /\
    (forall st,
      (forall x, ~ In (c, x) (es_unfenced st)) ->
      cons_unfenced_ok rp st c (cons_epi_items_pc rp P c g items)) /\
    (forall st ng,
      ng <= (if existsb epi_has_vote_item items then g else S g) ->
      (forall vs, pcr_vote_slot rp c = Some vs -> cons_vote_idle P st c vs ng) ->
      rs_bulk_queue (es_roles st c) = [] ->
      rs_bulk_pending (es_roles st c) = [] ->
      (forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_idle st c x) ->
      ((pcr_vote_slot rp c <> None \/ pcr_bulk_slots rp c <> []) ->
       es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128)) ->
      cons_priv_ok rp P st c (cons_epi_items_pc rp P c g items)).
  Proof.
    intros c g items Hc Hg Hdr.
    induction items as [|it rest IH]; intros Hok Hvc Hvin; cbn [cons_epi_items_pc flat_map].
    - rewrite (cons_chunk_start_prog rp P c (S g) Hc ltac:(lia)).
      split; [reflexivity|split; [apply (cons_chunk_start_wf rp P Hpok); lia|]].
      destruct (cons_chunk_start_counters rp P c (S g) 0 ltac:(lia)) as (_ & _ & Htp).
      split.
      { intros s; destruct (cons_chunk_start_counters rp P c (S g) s ltac:(lia)) as (Hcp & Hca & _).
        split; [exact Hcp|]. rewrite Hca.
        unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Hdr, andb_false_r; reflexivity. }
      split; [exact Htp|].
      assert (Hcs_c : cons_chunk_start rp P c (S g) = CPre (S g) (pcc_pre (pcp_cons P c (S g))) \/
                      cons_chunk_start rp P c (S g) = CTailPre (pcp_tail_pre P c) \/
                      cons_chunk_start rp P c (S g) = CTailPost (pcp_tail_pre P c ++ pcp_tail_post P c)).
      { unfold cons_chunk_start, cons_tail_start; destruct (S g <? pcp_total P); [left; reflexivity|destruct (pcr_trailing_bar rp); [right; left|right; right]; reflexivity]. }
      split.
      { intros st Q1 Q2 Q3. destruct Hcs_c as [->|[->| ->]]; cbn [cons_queue_ok]; repeat split; try assumption.
        unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Hdr; exact Q3. }
      split.
      { intros st Hnu x Hin; exfalso; exact (Hnu x Hin). }
      intros st ng Hng Hv Hq1 Hq2 Hbi Hbr; split; [|split; [|exact Hbr]].
      + unfold cons_vote_ok; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I].
        cbn [existsb] in Hng.
        destruct Hcs_c as [->|[->| ->]]; cbn [c_vote_next_g]; eapply cons_vote_idle_mono; [|apply Hv; exact Ev| |apply Hv; exact Ev| |apply Hv; exact Ev]; lia.
      + unfold cons_bulk_ok; destruct Hcs_c as [->|[->| ->]]; split; [exact Hq1|split; [exact Hq2|exact Hbi]|exact Hq1|split; [exact Hq2|exact Hbi]|exact Hq1|split; [exact Hq2|exact Hbi]].
    - inversion Hok as [|? ? Hit Hrest]; subst.
      destruct it as [acts|vs gen|writes post_sc|s pre_sc rds mid_sc post_sc]; cbn [epi_item_ok epi_item_acts] in Hit |- *.
      + destruct acts as [|a rem].
        * apply IH; [exact Hrest|exact Hvc|intros vs0 gen0 Hin; apply Hvin; right; exact Hin].
        * cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post epi_pc_acts epi_pc_wf epi_pc_has_vote].
          split; [rewrite <- !app_assoc; reflexivity|split].
          { repeat split; try assumption; [discriminate|intros vs0 gen0 H; discriminate|intros vs0 gen0 Hin; apply Hvin; right; exact Hin]. }
          split; [intros; split; reflexivity|split; [reflexivity|]].
          split; [intros st Q1 Q2 Q3; repeat split; assumption|].
          split; [intros st Hnu x Hin; exfalso; exact (Hnu x Hin)|].
          intros st ng Hng Hv Hq1 Hq2 Hbi Hbr; split; [|split; [|exact Hbr]].
          -- unfold cons_vote_ok; case_eq (pcr_vote_slot rp c); [intros vs0 Ev|intros _; exact I].
             cbn [c_vote_next_g existsb epi_has_vote_item] in *. eapply cons_vote_idle_mono; [exact Hng|apply Hv; exact Ev].
          -- unfold cons_bulk_ok; split; [exact Hq1|split; [exact Hq2|exact Hbi]].
      + unfold epi_vote_count in Hvc; cbn [filter length] in Hvc.
        cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post epi_pc_acts epi_pc_wf epi_pc_has_vote].
        split; [reflexivity|split].
        { repeat split; try assumption; [lia|unfold epi_vote_count; lia|intros vs0 gen0 H; injection H as <- <-; apply Hvin; left; reflexivity|intros vs0 gen0 Hin; apply Hvin; right; exact Hin]. }
        split; [intros; split; reflexivity|split; [reflexivity|]].
        split; [intros st Q1 Q2 Q3; repeat split; assumption|].
        split; [intros st Hnu x Hin; exfalso; exact (Hnu x Hin)|].
        intros st ng Hng Hv Hq1 Hq2 Hbi Hbr; split; [|split; [|exact Hbr]].
        * unfold cons_vote_ok; case_eq (pcr_vote_slot rp c); [intros vs0 Ev|intros _; exact I].
          cbn [c_vote_next_g existsb epi_has_vote_item] in *. eapply cons_vote_idle_mono; [exact Hng|apply Hv; exact Ev].
        * unfold cons_bulk_ok; split; [exact Hq1|split; [exact Hq2|intros x Hx; cbn [nat_in_list]; exact (Hbi x Hx)]].
      + destruct writes as [|[sc0 s0] rem_w]; [destruct Hit as [Hne _]; congruence|].
        destruct Hit as (_ & Hnd & Hfall & Hpost). inversion Hfall as [|? ? [Hsc0 Hs0] Hrw]; subst.
        cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post epi_pc_acts epi_pc_wf epi_pc_has_vote map flat_map fst snd].
        split; [rewrite <- !app_assoc; reflexivity|split].
        { repeat split; try assumption.
          - constructor; [exact Hs0|rewrite Forall_forall in Hrw |- *; intros x Hx; apply in_map_iff in Hx as ([sc1 s1] & <- & Hin); exact (proj2 (Hrw (sc1, s1) Hin))].
          - rewrite Forall_forall in Hrw |- *; intros [sc1 s1] Hin; exact (proj1 (Hrw (sc1, s1) Hin)).
          - intros vs0 gen0 H; discriminate.
          - intros vs0 gen0 Hin; apply Hvin; right; exact Hin. }
        split; [intros; split; reflexivity|split; [reflexivity|]].
        split; [intros st Q1 Q2 Q3; repeat split; assumption|].
        split; [intros st Hnu x Hin; exfalso; exact (Hnu x Hin)|].
        intros st ng Hng Hv Hq1 Hq2 Hbi Hbr; split; [|split; [|exact Hbr]].
        * unfold cons_vote_ok; case_eq (pcr_vote_slot rp c); [intros vs0 Ev|intros _; exact I].
          cbn [c_vote_next_g existsb epi_has_vote_item] in *. eapply cons_vote_idle_mono; [exact Hng|apply Hv; exact Ev].
        * unfold cons_bulk_ok; split; [exact Hq1|split; [exact Hq2|intros x Hx; cbn [nat_in_list]; exact (Hbi x Hx)]].
      + destruct Hit as (Hs_in & Hpre & Hrds & Hmid & Hpost).
        cbn [cons_pc_prog cons_pc_wf c_pass_of c_arr_of cons_is_tail_post epi_pc_acts epi_pc_wf epi_pc_has_vote].
        split; [rewrite <- !app_assoc; reflexivity|split].
        { repeat split; try assumption; [intros vs0 gen0 H; discriminate|intros vs0 gen0 Hin; apply Hvin; right; exact Hin]. }
        split; [intros; split; reflexivity|split; [reflexivity|]].
        split; [intros st Q1 Q2 Q3; repeat split; assumption|].
        split; [intros st Hnu x Hin; exfalso; exact (Hnu x Hin)|].
        intros st ng Hng Hv Hq1 Hq2 Hbi Hbr; split; [|split; [|exact Hbr]].
        * unfold cons_vote_ok; case_eq (pcr_vote_slot rp c); [intros vs0 Ev|intros _; exact I].
          cbn [c_vote_next_g existsb epi_has_vote_item] in *. eapply cons_vote_idle_mono; [exact Hng|apply Hv; exact Ev].
        * unfold cons_bulk_ok; split; [exact Hq1|split; [exact Hq2|exact Hbi]].
  Qed.

  (** ** Scalar-step frame for [main_inv] *)

  Lemma main_inv_step_sc_prod : forall st p ppc cpcs ppc' a rest,
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_bars st 0 = Some (all_roles rp, total_threads rp) ->
    prod_bar_ok rp st ->
    (forall r, n_roles rp <= r -> p r = []) ->
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) ->
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) ->
    stage_no_generic rp st ppc' ->
    (forall r x, In (r, x) (es_unfenced st) ->
      r < pcr_n_cons rp \/
      (pcr_conv_mode rp = true /\ r = prod_role rp /\
       match ppc' with
       | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => In x (pcr_stage_slots rp (g mod pcr_R rp))
       | _ => False
       end)) ->
    prod_pc_wf rp P ppc ->
    (forall c, c < pcr_n_cons rp -> p c = cons_pc_prog rp P c (cpcs c) /\ cons_pc_wf rp P c (cpcs c) /\
                                    cons_queue_ok rp P st c (cpcs c) /\ cons_unfenced_ok rp st c (cpcs c) /\
                                    cons_priv_ok rp P st c (cpcs c)) ->
    (forall c, c < pcr_n_cons rp -> cons_is_tail_post rp (cpcs c) = prod_is_tail_post rp ppc) ->
    (forall s, s < pcr_R rp -> stage_inv rp P st ppc cpcs s) ->
    is_sc_r (prod_role rp) a = true ->
    rest = prod_pc_prog rp P ppc' ->
    prod_pc_wf rp P ppc' ->
    prod_is_tail_post rp ppc' = prod_is_tail_post rp ppc ->
    (forall s, p_start_of rp P ppc' s = p_start_of rp P ppc s /\
               p_exp_of rp P ppc' s = p_exp_of rp P ppc s /\
               p_raw_pass_of rp P ppc' s = p_raw_pass_of rp P ppc s /\
               p_full_of rp P ppc' s = p_full_of rp P ppc s) ->
    (forall s, (match ppc with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end ->
                match ppc' with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end) /\
               (forall g ds rsc cs rst, ppc = PTma g ds rsc cs rst -> g mod pcr_R rp = s ->
                exists rsc' cs' rst', ppc' = PTma g ds rsc' cs' rst') /\
               (match ppc with PConv g cpc => g mod pcr_R rp = s -> ppc' = PConv g cpc | _ => True end)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> main_inv rp P st' (set_prog p (prod_role rp) rest)).
  Proof.
    intros st p ppc cpcs ppc' a rest Hnr Hns Hth Hbr Hpbr Hhi Hpq Hmn Hng' Huf' Hpwf Hcs Htp Hst Ha Erest Hpwf' Htp' Hcnt Hpt.
    assert (Hpr : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
    destruct (sc_step_ok rp Hwf st (prod_role rp) a Hnr Hth Hpr Ha)
      as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & _).
    { intros rg _; destruct Hpq as (Q1 & _ & Q3 & _); apply reg_in_flight_nil; assumption. }
    split.
    { unfold epoch_step_outcome; rewrite Hawf; rewrite epoch_step_unfold_wf in Hst1 by exact Hawf;
      destruct a; try discriminate; cbn in *; rewrite Hst1; discriminate. }
    intros st' Hst'; rewrite Hst1 in Hst'; injection Hst' as <-.
    unfold main_inv.
    split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
    split; [intro Hcm; rewrite E6; exact (Hpbr Hcm)|].
    split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
    split; [destruct (E9 (prod_role rp)) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; exact Hpq|].
    split; [intros m Hm; rewrite E5; apply Hmn; exact Hm|].
    exists ppc', cpcs.
    split; [intros s x Hs Hx Hpx; rewrite E4 in Hpx; exact (Hng' s x Hs Hx Hpx)|].
    split; [intros r x Hin; rewrite E8 in Hin; exact (Huf' r x Hin)|].
    split; [unfold set_prog; rewrite Nat.eqb_refl; exact Erest|].
    split; [exact Hpwf'|].
    split.
    - intros c Hc. destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
      split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
      split; [exact Hcwf|].
      assert (Hrc : es_roles st1 c = es_roles st c) by (apply E10; unfold prod_role; lia).
      split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|].
      split; [intros x Hin; rewrite E8 in Hin; exact (Hcuf x Hin)|].
      eapply cons_priv_ok_frame with (st1 := st); try eassumption;
        try (intros; rewrite E4; reflexivity); try (rewrite E6; reflexivity);
        try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; exact E7.
    - split; [intros c Hc; rewrite Htp'; apply Htp; exact Hc|].
      intros s Hs. destruct (Hcnt s) as (Hps & Hpe & Hprp & Hpf); destruct (Hpt s) as (Hpt1 & Hpt2 & Hpcv).
      eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs; try exact Hpwf; try exact (Hst s Hs);
        try exact Hps; try exact Hpe; try exact Hprp; try exact Hpf; try exact Hpt1; try exact Hpt2; try exact Hpcv;
        try (intros; rewrite E5; reflexivity); try (intros x _; rewrite E4; reflexivity).
      + intros c x Hc _; rewrite E10 by (unfold prod_role; lia); reflexivity.
      + intros r q _; destruct (E9 r) as [Ev _]; rewrite Ev; lia.
      + intros c _; reflexivity.
      + intros c _; reflexivity.
  Qed.

  Lemma main_inv_step_sc_cons : forall st p ppc cpcs c cpc' a rest,
    c < pcr_n_cons rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_bars st 0 = Some (all_roles rp, total_threads rp) ->
    prod_bar_ok rp st ->
    (forall r, n_roles rp <= r -> p r = []) ->
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) ->
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) ->
    stage_no_generic rp st ppc ->
    (forall r x, In (r, x) (es_unfenced st) ->
      r < pcr_n_cons rp \/
      (pcr_conv_mode rp = true /\ r = prod_role rp /\
       match ppc with
       | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => In x (pcr_stage_slots rp (g mod pcr_R rp))
       | _ => False
       end)) ->
    p (prod_role rp) = prod_pc_prog rp P ppc ->
    prod_pc_wf rp P ppc ->
    (forall c0, c0 < pcr_n_cons rp -> p c0 = cons_pc_prog rp P c0 (cpcs c0) /\ cons_pc_wf rp P c0 (cpcs c0) /\
                                      cons_queue_ok rp P st c0 (cpcs c0) /\ cons_unfenced_ok rp st c0 (cpcs c0) /\
                                      cons_priv_ok rp P st c0 (cpcs c0)) ->
    (forall c0, c0 < pcr_n_cons rp -> cons_is_tail_post rp (cpcs c0) = prod_is_tail_post rp ppc) ->
    (forall s, s < pcr_R rp -> stage_inv rp P st ppc cpcs s) ->
    is_sc_r c a = true ->
    (forall rg, a = ActScalarRegRead c rg \/ a = ActScalarRegWrite c rg -> reg_in_flight (es_roles st c) rg = false) ->
    rest = cons_pc_prog rp P c cpc' ->
    cons_pc_wf rp P c cpc' ->
    cons_is_tail_post rp cpc' = cons_is_tail_post rp (cpcs c) ->
    (forall s, c_pass_of rp P cpc' s = c_pass_of rp P (cpcs c) s /\ c_arr_of rp P cpc' s = c_arr_of rp P (cpcs c) s) ->
    (forall st',
      es_slots st' = es_slots st ->
      es_bars st' = es_bars st ->
      es_syncs st' = es_syncs st ->
      es_unfenced st' = es_unfenced st ->
      rs_vc (es_roles st' c) = rs_vc (es_roles st c) ->
      rs_wgmma_queue (es_roles st' c) = rs_wgmma_queue (es_roles st c) ->
      rs_wgmma_pending_smem (es_roles st' c) = rs_wgmma_pending_smem (es_roles st c) ->
      rs_wgmma_pending_regs (es_roles st' c) = rs_wgmma_pending_regs (es_roles st c) ->
      rs_bulk_queue (es_roles st' c) = rs_bulk_queue (es_roles st c) ->
      rs_bulk_pending (es_roles st' c) = rs_bulk_pending (es_roles st c) ->
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st' c)) ->
        In rg (rs_wgmma_touched_regs (es_roles st c)) \/ a = ActScalarRegWrite c rg) ->
      cons_queue_ok rp P st' c cpc' /\ cons_unfenced_ok rp st' c cpc' /\ cons_priv_ok rp P st' c cpc') ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> main_inv rp P st' (set_prog p c rest)).
  Proof.
    intros st p ppc cpcs c cpc' a rest Hc Hnr Hns Hth Hbr Hpbr Hhi Hpq Hmn Hng Huf Hpp Hpwf Hcs Htp Hst Ha Hnif Erest Hcwf' Htp' Hcnt Hquf.
    assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
    destruct (sc_step_ok rp Hwf st c a Hnr Hth Hcr Ha Hnif)
      as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    split.
    { unfold epoch_step_outcome; rewrite Hawf; rewrite epoch_step_unfold_wf in Hst1 by exact Hawf;
      destruct a; try discriminate; cbn in *; rewrite Hst1; discriminate. }
    intros st' Hst'; rewrite Hst1 in Hst'; injection Hst' as <-.
    unfold main_inv.
    split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
    split; [intro Hcm; rewrite E6; exact (Hpbr Hcm)|].
    split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
    split; [destruct (E9 (prod_role rp)) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; exact Hpq|].
    split; [intros m Hm; rewrite E5; apply Hmn; exact Hm|].
    set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
    exists ppc, cpcs'.
    split; [intros s x Hs Hx Hpx; rewrite E4 in Hpx; exact (Hng s x Hs Hx Hpx)|].
    split; [intros r x Hin; rewrite E8 in Hin; exact (Huf r x Hin)|].
    split; [unfold set_prog; destruct (Nat.eqb_spec (prod_role rp) c); [unfold prod_role in *; lia|exact Hpp]|].
    split; [exact Hpwf|].
    split.
    - intros c0 Hc0. unfold set_prog, cpcs'. destruct (Nat.eqb_spec c0 c) as [->|Hne].
      + destruct (E9 c) as (Evc & Q1 & Q2 & Q3 & Q4 & Q5).
        destruct (Hquf st1 E4 E6 E7 E8 Evc Q1 Q2 Q3 Q4 Q5 E11) as (Hq' & Huf' & Hpr').
        split; [exact Erest|split; [exact Hcwf'|split; [exact Hq'|split; [exact Huf'|exact Hpr']]]].
      + destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
        split; [exact Hp0|split; [exact Hwf0|]].
        assert (Hrc : es_roles st1 c0 = es_roles st c0) by (apply E10; exact Hne).
        split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hq0|].
        split; [intros x Hin; rewrite E8 in Hin; exact (Huf0 x Hin)|].
        eapply cons_priv_ok_frame with (st1 := st); try eassumption;
          try (intros; rewrite E4; reflexivity); try (rewrite E6; reflexivity);
          try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; exact E7.
    - split.
      { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne]; [rewrite Htp'|]; apply Htp; exact Hc0. }
      intros s Hs.
      eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs; try exact Hpwf; try exact (Hst s Hs); try reflexivity;
        try (intros; rewrite E5; reflexivity); try (intros x _; rewrite E4; reflexivity).
      + intros c0 x _ _; destruct (E9 c0) as (_ & Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2; reflexivity.
      + intros r q _; destruct (E9 r) as [Ev _]; rewrite Ev; lia.
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj1 (Hcnt s))|reflexivity].
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj2 (Hcnt s))|reflexivity].
      + intros H; exact H.
      + intros g ds rsc cs rst -> _; exists rsc, cs, rst; reflexivity.
      + destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
  Qed.

  (** ** Helper for [ActFenceProxyAsync (prod_role rp) false] in converter mode *)

  Lemma prod_step_conv_fence : forall st p ppc cpcs g,
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_bars st 0 = Some (all_roles rp, total_threads rp) ->
    prod_bar_ok rp st ->
    (forall r, n_roles rp <= r -> p r = []) ->
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) ->
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) ->
    stage_no_generic rp st ppc ->
    (forall r x, In (r, x) (es_unfenced st) ->
      r < pcr_n_cons rp \/
      (pcr_conv_mode rp = true /\ r = prod_role rp /\
       match ppc with
       | PConv g0 (PCConv _ _ _ _ _ _) | PConv g0 PCFence => In x (pcr_stage_slots rp (g0 mod pcr_R rp))
       | _ => False
       end)) ->
    prod_pc_wf rp P ppc ->
    (forall c, c < pcr_n_cons rp -> p c = cons_pc_prog rp P c (cpcs c) /\ cons_pc_wf rp P c (cpcs c) /\
                                    cons_queue_ok rp P st c (cpcs c) /\ cons_unfenced_ok rp st c (cpcs c) /\
                                    cons_priv_ok rp P st c (cpcs c)) ->
    (forall c, c < pcr_n_cons rp -> cons_is_tail_post rp (cpcs c) = false) ->
    (forall s, s < pcr_R rp -> stage_inv rp P st ppc cpcs s) ->
    g < pcp_total P -> pcr_conv_mode rp = true ->
    (forall s, p_start_of rp P ppc s = rev_of (pcr_R rp) (S g) s /\
               p_exp_of rp P ppc s = rev_of (pcr_R rp) (S g) s /\
               p_raw_pass_of rp P ppc s = rev_of (pcr_R rp) (S g) s /\
               p_full_of rp P ppc s = rev_of (pcr_R rp) g s) ->
    (match ppc with PTma _ _ _ _ _ => False | _ => True end) ->
    (match ppc with PConv g0 (PCConv _ _ _ _ _ _) | PConv g0 PCFence => g0 = g | _ => False end) ->
    (forall x, In x (pcr_stage_slots rp (g mod pcr_R rp)) ->
      sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) = VisGeneric /\
      sl_readers (es_slots st x) = [] /\
      exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st (prod_role rp)) (prod_role rp)) ->
    epoch_step_outcome st (ActFenceProxyAsync (prod_role rp) false) <> StepErr /\
    (forall st', epoch_step st (ActFenceProxyAsync (prod_role rp) false) = Some st' ->
      main_inv rp P st' (set_prog p (prod_role rp) (prod_pc_prog rp P (PConv g PCArrFull)))).
  Proof.
    intros st p ppc cpcs g Hnr Hns Hth Hbr Hpbr Hhi Hpq Hmn Hng Huf Hpwf Hcs Htp Hst Hg Hcm Hcnt Hntma Hpcg Hslots.
    set (s := g mod pcr_R rp) in *. set (q := g / pcr_R rp).
    assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
    assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
    assert (Hawf : act_wf st (ActFenceProxyAsync (prod_role rp) false) = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt. }
    split; [unfold epoch_step_outcome; rewrite Hawf; cbn; discriminate|].
    intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
    cbn [epoch_step_core] in Hst'. injection Hst' as <-.
    set (f_st := fold_left (fun acc s0 =>
      let sl := es_slots acc s0 in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if (wr =? prod_role rp) && vc_happens_after (rs_vc (es_roles st (prod_role rp))) wr we
          then upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end) (seq 0 (es_n_slots st)) st).
    destruct (fold_fence_proxy_meta_gen (prod_role rp) (rs_vc (es_roles st (prod_role rp))) (seq 0 (es_n_slots st)) st)
      as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9).
    fold f_st in M1, M2, M3, M4, M5, M6, M7, M8, M9.
    assert (Hsl_eq : forall x,
      es_slots (set_unfenced f_st (unfenced_clear (prod_role rp) (es_unfenced st))) x =
      if nat_in_list x (seq 0 (es_n_slots st)) then
        let sl := es_slots st x in
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if (wr =? prod_role rp) && vc_happens_after (rs_vc (es_roles st (prod_role rp))) wr we
            then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
            else sl
        | _, _ => sl
        end
      else es_slots st x).
    { intros x; cbn [es_slots set_unfenced]; apply fold_fence_proxy_slot_gen; apply seq_NoDup. }
    assert (Hsl_s : forall x, In x (pcr_stage_slots rp s) ->
      es_slots (set_unfenced f_st (unfenced_clear (prod_role rp) (es_unfenced st))) x =
      mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x)) VisBoth (sl_owner (es_slots st x))).
    { intros x Hx. rewrite Hsl_eq.
      destruct (pcr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hlt).
      rewrite Forall_forall in Hlt; specialize (Hlt x Hx).
      rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (es_n_slots st) 0 x) ltac:(lia))).
      destruct (Hslots x Hx) as (_ & Hpx & _ & we & Hw & Hle).
      cbv zeta; rewrite Hpx, Hw, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hle); reflexivity. }
    assert (Hsl_other_stage : forall s0 x, s0 < pcr_R rp -> s0 <> s -> In x (pcr_stage_slots rp s0) ->
      es_slots (set_unfenced f_st (unfenced_clear (prod_role rp) (es_unfenced st))) x = es_slots st x).
    { intros s0 x Hs0 Hne Hx. rewrite Hsl_eq.
      destruct (nat_in_list x (seq 0 (es_n_slots st))); [cbv zeta|reflexivity].
      destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity.
      exfalso; destruct (Hng s0 x Hs0 Hx Epx) as [_ Hm].
      destruct ppc as [| | |g0 [| | |]| | |]; try contradiction; subst g0; exact (Hne (eq_sym Hm)). }
    assert (Hsl_not_prod : forall x,
      (forall we, sl_writer (es_slots st x) <> Some (prod_role rp, we)) ->
      es_slots (set_unfenced f_st (unfenced_clear (prod_role rp) (es_unfenced st))) x = es_slots st x).
    { intros x Hnw. rewrite Hsl_eq.
      destruct (nat_in_list x (seq 0 (es_n_slots st))); [cbv zeta|reflexivity].
      destruct (sl_proxy (es_slots st x)); try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|] eqn:Ew; [|reflexivity].
      destruct (Nat.eqb_spec wr (prod_role rp)) as [->|]; [exfalso; exact (Hnw we eq_refl)|reflexivity]. }
    unfold main_inv.
    cbn [es_n_roles es_n_slots es_role_threads es_bars es_roles es_mbars es_unfenced set_unfenced].
    rewrite M1, M2, M3, M4, M5, M7.
    split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
    split; [unfold prod_bar_ok; cbn; rewrite M7; exact Hpbr|].
    split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
    split; [exact Hpq|split; [exact Hmn|]].
    exists (PConv g PCArrFull), cpcs.
    split.
    { intros s0 x Hs0 Hx Hpx. exfalso.
      destruct (Nat.eq_dec s0 s) as [->|Hne].
      - rewrite Hsl_s in Hpx by exact Hx; discriminate.
      - rewrite (Hsl_other_stage s0 x Hs0 Hne Hx) in Hpx.
        destruct (Hng s0 x Hs0 Hx Hpx) as [_ Hm].
        destruct ppc as [| | |g0 [| | |]| | |]; try contradiction; subst g0; exact (Hne (eq_sym Hm)). }
    split.
    { intros r x Hin. apply unfenced_clear_in in Hin as [Hin Hne].
      destruct (Huf r x Hin) as [Hlt|(_ & -> & _)]; [left; exact Hlt|congruence]. }
    split; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity|].
    split; [cbn [prod_pc_wf]; repeat split; assumption|].
    split.
    - intros c Hc. destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
      split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
      split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok es_roles set_unfenced] in *; rewrite M4; exact Hcq|]].
      split; [intros x Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Hcuf x Hin)|].
      eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (cbn; rewrite M4; reflexivity); try (cbn; rewrite M4; lia);
        try (cbn; rewrite M7; reflexivity); [| |left; cbn; exact M8].
      + intros vs Ev; apply Hsl_not_prod; intros we Ew.
        destruct Hcpr as (Hv & _); unfold cons_vote_ok in Hv; rewrite Ev in Hv.
        destruct (cpcs c) as [| | | | | | | | | |g0 [|vs0 gen0 [|[|[|[|]]]]| | | | | | |]| |];
          try (destruct Hv as [Hw _]; congruence);
          destruct Hv as (_ & Hw & _); congruence.
      + intros x Hx; apply Hsl_not_prod; intros we Ew.
        destruct Hcpr as (_ & Hb & _); unfold cons_bulk_ok in Hb.
        assert (Hne_cp : c <> prod_role rp) by (unfold prod_role; lia).
        assert (Hbi_n : bulk_slot_idle st c x -> False) by (intros (_ & _ & Hw & _); rewrite Ew in Hw; destruct Hw; congruence).
        assert (Hbw_n : forall px ow, bulk_slot_written st c x px ow -> False) by (intros px ow (_ & _ & [we0 [Hw _]] & _); rewrite Ew in Hw; injection Hw as E1 _; congruence).
        assert (Hsr_n : bulk_slot_scratch_rd st c x -> False) by (intros (_ & _ & [we0 [Hw _]] & _); rewrite Ew in Hw; injection Hw as E1 _; congruence).
        destruct (cpcs c) as [| | | | | | | | | |g0 [| |ds rsc cs rw psc|sls stg psc|sb rsc rds msc psc|sb rds msc psc|sb csc rrds msc psc|sb rsc psc|sb psc]| |];
          try (destruct Hb as (_ & _ & Hx0); exact (Hbi_n (Hx0 x Hx))).
        * destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (nat_in_list x ds); [eapply Hbw_n; exact Hx0|exact (Hbi_n Hx0)].
        * destruct stg as [|[|[|[|[|stg']]]]]; destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx);
            try (destruct (nat_in_list x sls); [eapply Hbw_n; exact Hx0|exact (Hbi_n Hx0)]); exact (Hbi_n Hx0).
        * destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [eapply Hbw_n; exact Hx0|exact (Hbi_n Hx0)].
        * destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [exact (Hsr_n Hx0)|exact (Hbi_n Hx0)].
        * destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [exact (Hsr_n Hx0)|exact (Hbi_n Hx0)].
    - split; [intros c Hc; cbn; exact (Htp c Hc)|].
      intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
      + pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        rewrite Hcm in Hmode.
        destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & Rpt & Req & Rlt).
        exists mbf, mbe. cbn [es_mbars set_unfenced]; rewrite M5.
        split; [exact Emf|split; [exact Eme|]].
        split; [exact If1|split; [exact If2|split; [exact If3|]]].
        split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
        split; [cbn [es_roles set_unfenced]; rewrite M4; exact Hvis|].
        destruct (Hcnt s) as (Cps & Cpe & Cprp & Cpf).
        split; [intros c Hc; specialize (Hch c Hc); unfold p_raw_pass_of, p_full_of in *; cbn [p_start_of p_exp_of] in *; rewrite Hcm in *; rewrite Cps, Cpe, Cprp, Cpf in Hch; exact Hch|].
        split; [exact Hcvf|split; [cbn [es_roles set_unfenced]; rewrite M4; exact Henvf|split; [exact Hcve|]]].
        split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
        split.
        * rewrite Hcm. unfold p_raw_pass_of, p_full_of in *; cbn [p_start_of p_exp_of] in *; rewrite Hcm in *.
          split; [rewrite <- Cpf; exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
          exists mbr. split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
          split; [cbn [es_roles set_unfenced]; rewrite M4; exact Rvis|].
          split; [rewrite <- Cprp; exact Rle1|split; [rewrite <- Cpe; exact Rle2|]].
          split; [exact Rcv|split; [cbn [es_roles set_unfenced]; rewrite M4; exact Renv|]].
          split; [cbn [es_roles set_unfenced]; rewrite M4; rewrite <- Cprp; exact Rvc|].
          split; [exact I|split].
          -- intros Heq; rewrite <- Cpe in Heq; destruct (Req Heq) as (B1 & B2 & B3 & B4 & B5 & Bcl & Bcv).
             split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
             split.
             ++ intros Hfe; rewrite Efp, Cpf, Heq, Cpe in Hfe.
                rewrite rev_of_succ, Nat.eqb_refl in Hfe by assumption; lia.
             ++ intros _; split; [reflexivity|].
                intros x Hx; rewrite Hsl_s by exact Hx; destruct (Hslots x Hx) as (O & _ & R & we & W & Hwe).
                cbn [sl_owner sl_proxy sl_readers sl_writer es_roles set_unfenced]; rewrite M4.
                repeat split; try assumption; exists we; split; assumption.
          -- intros Hlt'; rewrite <- Cpe in Hlt'; lia.
        * unfold p_raw_pass_of, p_full_of in *; cbn [es_roles set_unfenced p_start_of] in *; rewrite M4, Hcm in *.
          split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [rewrite <- Cps; exact Hvc4|]]]].
          intros Hfr; rewrite rev_of_succ, Nat.eqb_refl in Hfr by assumption; lia.
      + eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
          try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
          try (intros; cbn [es_mbars set_unfenced]; rewrite M5; reflexivity);
          try (intros c x Hc _; cbn [es_roles set_unfenced]; rewrite M4; reflexivity);
          try (intros r q0 _; cbn [es_roles set_unfenced]; rewrite M4; lia);
          try (intros c _; reflexivity); try (intros _; exact I);
          try (intros g0 ds0 rsc0 cs0 rst0 Ep; subst ppc; contradiction).
        * intros x Hx; exact (Hsl_other_stage s0 x Hs0 Hne_s Hx).
        * cbn [p_start_of]; exact (eq_sym (proj1 (Hcnt s0))).
        * cbn [p_exp_of]; exact (eq_sym (proj1 (proj2 (Hcnt s0)))).
        * rewrite (proj1 (proj2 (proj2 (Hcnt s0)))); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
        * rewrite (proj2 (proj2 (proj2 (Hcnt s0)))); unfold p_full_of; rewrite Hcm; reflexivity.
        * destruct ppc as [| | |g0 cpc0| | |]; try exact I; intros Es0.
          destruct cpc0; try contradiction; subst g0; exact (False_rect _ (Hne_s (eq_sym Es0))).
  Qed.

  (** ** Producer transitions in [main_inv] *)

  Lemma main_inv_step_prod : forall st p a rest,
    main_inv rp P st p ->
    p (prod_role rp) = a :: rest ->
    act_role a = Some (prod_role rp) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> main_inv rp P st' (set_prog p (prod_role rp) rest)).
  Proof.
    intros st p a rest Hinv Hpr Har.
    destruct Hinv as (Hnr & Hns & Hth & Hbr & Hpbr & Hhi & Hpq & Hmn & ppc & cpcs & Hng & Huf & Hpp & Hpwf & Hcs & Htp & Hst).
    rewrite Hpp in Hpr.
    assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
    pose proof Hpwf as Hpwf0.
    destruct ppc as [g rem|g rem|g ds rem_sc cs rst|g cpc|g rem|rem|rem]; cbn [prod_pc_prog prod_pc_wf] in Hpr, Hpwf.
    - (* PPre *)
      destruct rem as [|a1 rem]; cbn [app] in Hpr.
      + (* ActMbarTryWait (m_empty s) *)
        destruct Hpwf as [Hg _]. injection Hpr as Erest Ea; subst a rest.
        set (s := g mod pcr_R rp). set (q := g / pcr_R rp).
        assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        assert (Hawf : act_wf st (ActMbarTryWait (prod_role rp) (m_empty rp s) (negb (Nat.odd q)) true) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt. }
        assert (Hvis_e : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbe = true)
          by (apply mbar_vis_of_bounds; [exact Ie2|exact Ie3|exact (proj2 (Hvis (prod_role rp) Hpr_lt))]).
        assert (Hps_q : p_start_of rp P (PPre g []) s = q) by (cbn; unfold s, q; apply rev_of_at; exact HR).
        destruct (Hch 0 ltac:(lia)) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        rewrite Hps_q in C8.
        assert (Hph_cases : mb_phase mbe = q \/ (0 < q /\ mb_phase mbe = q - 1)) by lia.
        split.
        * unfold epoch_step_outcome; rewrite Hawf; cbn [negb].
          rewrite Eme, Hvis_e.
          destruct (Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q))) eqn:Epar; [discriminate|].
          destruct (mb_phase mbe) as [|prev] eqn:Eph; [discriminate|].
          destruct (Hcve prev ltac:(lia)) as (cvce & ->); discriminate.
        * intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Eme, Hvis_e in Hst'.
          destruct (Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q))) eqn:Epar; [discriminate|].
          assert (Hph_eq : mb_phase mbe = q).
          { destruct Hph_cases as [Heq|[Hqpos Heq]]; [exact Heq|].
            exfalso. replace q with (S (q - 1)) in Epar by lia.
            rewrite Heq, odd_succ_negb, negb_involutive, Bool.eqb_reflx in Epar; discriminate. }
          assert (Hst'_eq :
            es_n_roles st' = n_roles rp /\ es_n_slots st' = pcr_n_slots rp /\ es_role_threads st' = pc_threads rp /\
            es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_slots st' = es_slots st /\
            es_mbars st' = es_mbars st /\ es_unfenced st' = es_unfenced st /\
            (forall r, r <> prod_role rp -> es_roles st' r = es_roles st r) /\
            (forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st' r) q0) /\
            rs_wgmma_queue (es_roles st' (prod_role rp)) = [] /\
            rs_wgmma_pending_smem (es_roles st' (prod_role rp)) = [] /\
            rs_wgmma_pending_regs (es_roles st' (prod_role rp)) = [] /\
            rs_bulk_queue (es_roles st' (prod_role rp)) = [] /\
            rs_bulk_pending (es_roles st' (prod_role rp)) = [] /\
            (forall prev cvce, mb_phase mbe = S prev -> mb_completed_vcs mbe prev = Some cvce ->
              forall q0, cvce q0 <= rs_vc (es_roles st' (prod_role rp)) q0)).
          { destruct (mb_phase mbe) as [|prev] eqn:Eph.
            - injection Hst' as <-. destruct Hpq as (Q1 & Q2 & Q3 & Q4 & Q5).
              repeat split; try assumption; try reflexivity; try lia; intros; discriminate.
            - destruct (mb_completed_vcs mbe prev) as [cvce|] eqn:Ecv; [|discriminate].
              injection Hst' as <-. destruct Hpq as (Q1 & Q2 & Q3 & Q4 & Q5).
              split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]]].
              split; [intros r Hne; cbn; rewrite (proj2 (Nat.eqb_neq r (prod_role rp)) Hne); reflexivity|].
              split; [intros r q0; cbn; destruct (Nat.eqb_spec r (prod_role rp)) as [->|]; [apply vc_join_ge_l|lia]|].
              split; [cbn; rewrite Nat.eqb_refl; exact Q1|split; [cbn; rewrite Nat.eqb_refl; exact Q2|split; [cbn; rewrite Nat.eqb_refl; exact Q3|split; [cbn; rewrite Nat.eqb_refl; exact Q4|split; [cbn; rewrite Nat.eqb_refl; exact Q5|]]]]].
              intros prev0 cvce0 Heq Ecv0 q0; injection Heq as <-; rewrite Ecv in Ecv0; injection Ecv0 as <-.
              cbn; rewrite Nat.eqb_refl; apply vc_join_ge_r. }
          destruct Hst'_eq as (E1 & E2 & E3 & Ebar & Esy & Esl & Emb & Euf & Eoth & Evcm & Q1 & Q2 & Q3 & Q4 & Q5 & Ecv_le).
          destruct Hpok as (_ & _ & Hpr_ok & _). destruct (Hpr_ok g Hg) as (_ & Hmid_sc & _).
          unfold main_inv.
          split; [exact E1|split; [exact E2|split; [exact E3|split; [rewrite Ebar; exact Hbr|]]]].
          split; [intro Hcm; rewrite Ebar; exact (Hpbr Hcm)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [repeat split; assumption|split; [intros m Hm; rewrite Emb; apply Hmn; exact Hm|]].
          exists (PMid g (ppc_mid (pcp_prod P g))), cpcs.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Esl in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [intros r x Hin; rewrite Euf in Hin; exact (Huf r x Hin)|].
          split; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity|].
          split; [split; assumption|].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            split; [exact Hcwf|].
            assert (Hrc : es_roles st' c = es_roles st c) by (apply Eoth; unfold prod_role; lia).
            split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|].
            split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|].
            eapply cons_priv_ok_frame with (st1 := st); try eassumption;
              try (intros; rewrite Esl; reflexivity); try (rewrite Ebar; reflexivity);
              try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; exact Esy. }
          split; [exact Htp|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- (* Stage s: p_start increases from q to S q = S (mb_phase mbe) *)
             exists mbf, mbe. rewrite Emb, Emf, Eme.
             assert (Hps' : p_start_of rp P (PMid g (ppc_mid (pcp_prod P g))) s = S q).
             { cbn [p_start_of]. rewrite rev_of_succ by assumption. unfold s; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity. }
             assert (Hpe_eq : p_exp_of rp P (PMid g (ppc_mid (pcp_prod P g))) s = p_exp_of rp P (PPre g []) s) by reflexivity.
             assert (Hprp_eq : p_raw_pass_of rp P (PMid g (ppc_mid (pcp_prod P g))) s = p_raw_pass_of rp P (PPre g []) s) by (unfold p_raw_pass_of; destruct (pcr_conv_mode rp); reflexivity).
             assert (Hpf_eq : p_full_of rp P (PMid g (ppc_mid (pcp_prod P g))) s = p_full_of rp P (PPre g []) s) by (unfold p_full_of; destruct (pcr_conv_mode rp); reflexivity).
             split; [reflexivity|split; [reflexivity|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split. { intros r Hr; destruct (Hvis r Hr) as [H1 H2]; pose proof (Evcm r (pcr_init_role rp)); lia. }
             split. { intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
                      rewrite Hpe_eq, Hprp_eq, Hpf_eq, Hps', Hps_q in *; lia. }
             split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Evcm]|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             { destruct (pcr_conv_mode rp) eqn:Ecm.
               - destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & Rlt).
                 rewrite Hpf_eq; split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                 exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
                 split; [intros r Hr; pose proof (Rvis r Hr); pose proof (Evcm r (pcr_init_role rp)); lia|].
                 split; [rewrite Hprp_eq; exact Rle1|split; [rewrite Hpe_eq; exact Rle2|]].
                 split; [exact Rcv|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Renv ph cvc Hcv)|apply Evcm]|]].
                 split; [intros ph cvc Hlt Hcv q0; rewrite Hprp_eq in Hlt; eapply Nat.le_trans; [exact (Rvc ph cvc Hlt Hcv q0)|apply Evcm]|].
                 split; [exact I|split].
                 + intros Heq; rewrite Hpe_eq in Heq; destruct (Req Heq) as (B1 & B2 & B3 & B4 & B5 & Bcl & Bcv).
                   split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
                   split.
                   * intros Hfe x Hx; rewrite Esl; destruct (Bcl Hfe x Hx) as (Ao & Az & As).
                     split; [eapply owner_eq_wgmma_ext; [intros c Hc; rewrite Eoth by (unfold prod_role; lia); reflexivity|exact Ao]|split; assumption].
                   * intros Hfl; exfalso; exact (Bcv Hfl).
                 + intros Hlt; rewrite Hpe_eq in Hlt; destruct (Rlt Hlt) as (Ho & Hnr0).
                   split; [eapply stage_tma_open_frame with (ppc1 := PPre g []); [exact Hwf|split; [exact Hg|reflexivity]|exact Ho|intros x _; exact (f_equal (fun f => f x) Esl)|intros; exact I|intros; discriminate|exact Hs]|intros x Hx Hni; rewrite Esl; exact (Hnr0 x Hx Hni)].
               - destruct Hmode as (_ & Hfeq & Hflt).
                 split; [exact I|split].
                 + intros Heq; rewrite Hpe_eq in Heq; destruct (Hfeq Heq) as (A1 & A2 & A3 & A4 & Asl).
                   split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
                   intros x Hx; rewrite Esl; destruct (Asl x Hx) as (Ao & Az & As).
                   split; [eapply owner_eq_wgmma_ext; [intros c Hc; rewrite Eoth by (unfold prod_role; lia); reflexivity|exact Ao]|split; assumption].
                 + intros Hlt; rewrite Hpe_eq in Hlt; eapply stage_tma_open_frame with (ppc1 := PPre g []); [exact Hwf|split; [exact Hg|reflexivity]|exact (Hflt Hlt)|intros x _; exact (f_equal (fun f => f x) Esl)|intros; exact I|intros; discriminate|exact Hs]. }
             split. { intros c ph cvc Hc Hlt Hcv q0; rewrite Eoth by (unfold prod_role; lia); exact (Hvc1 c ph cvc Hc Hlt Hcv q0). }
             split; [exact Hvc2|split; [exact Hvc3|split]].
             { intros ph cvce Hlt Hcv q0. rewrite Hps' in Hlt.
               destruct (Nat.eq_dec (S ph) q) as [Esq|Hne_q].
               - eapply Ecv_le; [rewrite Hph_eq; symmetry; exact Esq|exact Hcv].
               - eapply Nat.le_trans; [exact (Hvc4 ph cvce ltac:(rewrite Hps_q; lia) Hcv q0)|apply Evcm]. }
             intros Hfr x rr re Hx Hin; rewrite Esl in Hin; rewrite Hpf_eq, Hprp_eq in Hfr.
             destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
             split; [exact Hrr|split; [rewrite Eoth by (unfold prod_role; lia); exact Hre|exact Hid]].
          -- (* Other stage s0 <> s: p_start unchanged *)
             eapply stage_inv_frame with (st1 := st) (ppc1 := PPre g []) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (split; [exact Hg|reflexivity]); try exact (Hst s0 Hs0);
               try (intros; rewrite Emb; reflexivity); try (intros x _; rewrite Esl; reflexivity);
               try (intros c x Hc _; rewrite Eoth by (unfold prod_role; lia); reflexivity);
               try (intros r q0 _; apply Evcm); try (intros c _; reflexivity); try (cbn; intros; exact I); try (intros; discriminate).
             ++ cbn [p_start_of]. rewrite rev_of_succ by assumption.
                destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ reflexivity.
             ++ unfold p_raw_pass_of; destruct (pcr_conv_mode rp); reflexivity.
             ++ unfold p_full_of; destruct (pcr_conv_mode rp); reflexivity.
      + (* Scalar step in PPre *)
        destruct Hpwf as [Hg Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Erest Ea; subst a1 rest.
        eapply main_inv_step_sc_prod with (ppc := PPre g (a :: rem)) (ppc' := PPre g rem); try eassumption;
          try reflexivity; try (split; assumption);
          try (solve [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]);
          intros s; repeat split; try (intros; exact I); intros; discriminate.
    - (* PMid *)
      destruct rem as [|a1 rem]; cbn [app] in Hpr.
      + (* ActMbarExpectTx (m_tma s) *)
        destruct Hpwf as [Hg _]. injection Hpr as Erest Ea; subst a rest.
        set (s := g mod pcr_R rp). set (q := g / pcr_R rp).
        assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        assert (Hawf : act_wf st (ActMbarExpectTx (prod_role rp) (m_tma rp s) (length (tma_slots rp s)) true) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt. }
        destruct (tma_slots_props s Hs) as (Htsl_ne & Htsl_nd & Htsl_in & Htsl_lt).
        assert (Hlen_pos : 0 < length (tma_slots rp s)) by (destruct (tma_slots rp s); [congruence|cbn; lia]).
        assert (Hpe_q : p_exp_of rp P (PMid g []) s = q) by (cbn; unfold s, q; apply rev_of_at; exact HR).
        assert (Hps_sq : p_start_of rp P (PMid g []) s = S q)
          by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        destruct (Hch 0 ltac:(lia)) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hprp_q : p_raw_pass_of rp P (PMid g []) s = q)
          by (unfold p_raw_pass_of; destruct (pcr_conv_mode rp); cbn; unfold s, q; apply rev_of_at; exact HR).
        assert (Hpf_q : p_full_of rp P (PMid g []) s = q)
          by (unfold p_full_of; destruct (pcr_conv_mode rp); cbn; unfold s, q; apply rev_of_at; exact HR).
        rewrite Hpe_q, Hps_sq, Hprp_q, Hpf_q in *.
        assert (Hphf_q : mb_phase mbf = q) by lia.
        assert (Hphe_q : mb_phase mbe = q) by lia.
        destruct Hpok as (_ & _ & Hpr_ok & _). destruct (Hpr_ok g Hg) as (_ & _ & Htma_map & Htma_sc & _).
        fold s in Htma_map. change (if pcr_conv_mode rp then pcr_raw_slots rp s else pcr_stage_slots rp s) with (tma_slots rp s) in Htma_map.
        destruct (ppc_tma (pcp_prod P g)) as [|[sc0 sl0] rest_tma] eqn:Etma.
        { cbn in Htma_map; symmetry in Htma_map; contradiction. }
        cbn [map fst snd] in Htma_map; inversion Htma_sc as [|? ? Hsc0 Hrest_sc]; subst.
        (* Split on pcr_conv_mode to identify m_tma s *)
        destruct (pcr_conv_mode rp) eqn:Ecm.
        * (* conv_mode = true: m_tma s = m_raw rp s *)
          destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
          assert (Hphr_q : mb_phase mbr = q) by lia.
          destruct (Req Hphr_q) as (Ra & Rtx & Ri & Rc & Rsl & Bcl & _).
          assert (Hvis_r : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbr = true)
            by (apply mbar_vis_of_bounds; [exact R2|exact R3|exact (Rvis (prod_role rp) Hpr_lt)]).
          assert (Harr_le : (mb_arrived mbr + 1 <=? mb_init_arrivals mbr) = true) by (apply Nat.leb_le; lia).
          assert (Emt : es_mbars st (m_tma rp s) = Some mbr) by (unfold m_tma; rewrite Ecm; exact Emr).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt, Hvis_r, Harr_le; discriminate. }
          intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emt, Hvis_r, Harr_le in Hst'; cbn [andb] in Hst'.
          unfold mbar_maybe_complete in Hst'; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas] in Hst'.
          rewrite Rtx, Nat.add_0_l in Hst'.
          rewrite (proj2 (Nat.eqb_neq (length (tma_slots rp s)) 0) ltac:(lia)), andb_false_r in Hst'; cbn [andb] in Hst'.
          injection Hst' as <-.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|].
          split. { intros m Hm; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m (m_raw rp s)) as [->|]; [destruct (Hm s Hs) as (_ & _ & Hnr0); exfalso; exact (Hnr0 Ecm eq_refl)|apply Hmn; exact Hm]. }
          exists (PTma g [] sc0 sl0 rest_tma), cpcs.
          split; [exact Hng|split; [rewrite Ecm; exact Huf|]].
          split; [unfold set_prog; rewrite Nat.eqb_refl; cbn [prod_pc_prog flat_map fst snd]; rewrite !app_assoc; reflexivity|].
          split; [cbn [prod_pc_wf]; repeat split; try assumption; exact Htma_map|].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            repeat split; try assumption; [exact (proj1 Hcpr)|exact (proj1 (proj2 Hcpr))|exact (proj2 (proj2 Hcpr))]. }
          split; [exact Htp|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe. cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm.
             rewrite (proj2 (Nat.eqb_neq (m_full s) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)),
                     (proj2 (Nat.eqb_neq (m_empty rp s) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)), Emf, Eme.
             assert (Hpe' : p_exp_of rp P (PTma g [] sc0 sl0 rest_tma) s = S q)
               by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             split; [reflexivity|split; [reflexivity|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [exact Hvis|].
             assert (E1' : p_raw_pass_of rp P (PTma g [] sc0 sl0 rest_tma) s = q) by (unfold p_raw_pass_of; rewrite Ecm; cbn; unfold s, q; apply rev_of_at; exact HR).
             assert (E2' : p_full_of rp P (PTma g [] sc0 sl0 rest_tma) s = q) by (unfold p_full_of; rewrite Ecm; cbn; unfold s, q; apply rev_of_at; exact HR).
             split. { intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
                      change (p_start_of rp P (PTma g [] sc0 sl0 rest_tma) s) with (p_start_of rp P (PMid g []) s).
                      rewrite Hpe', Hps_sq, E1', E2' in *; lia. }
             split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ rewrite E1', E2', Hpe'.
                split; [exact Hphf_q|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                eexists _. rewrite Nat.eqb_refl; split; [reflexivity|].
                cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
                split; [exact R1|split; [exact R2|split; [exact R3|split; [exact Rvis|]]]].
                split; [lia|split; [lia|split; [exact Rcv|split; [exact Renv|]]]].
                split; [exact Rvc|].
                split; [intros _; lia|split; [intros Heq; lia|intros _]].
                assert (Hclosed : stage_closed_slots rp st mbf s) by (apply Bcl; lia).
                assert (Hown0 : forall x, In x (pcr_stage_slots rp s) -> sl_owner (es_slots st x) = OwnerNone).
                { intros x Hx; destruct (Hclosed x Hx) as [Ao _]; eapply owner_wgmma_none_of_zero; [exact Ao|].
                  intros c Hc; destruct (Hcs c Hc) as (_ & Hcwf & Hcq & _); destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); eapply cons_wgq_in_active_stage; try eassumption; lia. }
                split.
                ** unfold stage_tma_open_inv; cbn [mb_arrived mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots].
                   unfold stage_tma_open_inv; cbn [mb_arrived mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots].
                split; [lia|split; [lia|split; [lia|split; [lia|]]]].
                   fold s; rewrite Nat.eqb_refl; cbn [length].
                   split; [exact Ri|split; [intros x []|]].
                   intros x Hx _. rewrite Forall_forall in Htsl_in; specialize (Htsl_in x Hx).
                   destruct (Hclosed x Htsl_in) as (_ & Az & As).
                   split; [apply Hown0; exact Htsl_in|split].
                   { intros ph0 Eph0; destruct (As ph0 ltac:(lia)) as [_ W]; exact W. }
                   { intros Ez; exact (proj1 (Az ltac:(lia))). }
                ** intros x Hx _; destruct (Hclosed x Hx) as (_ & Az & As).
                   split; [apply Hown0; exact Hx|split; [exact Az|]].
                   intros ph0 Eph0; destruct (As ph0 Eph0) as [Hpx W]; unfold full_writer in W; rewrite Ecm in W; split; [exact Hpx|exact W].
             ++ split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [change (p_start_of rp P (PTma g [] sc0 sl0 rest_tma) s) with (p_start_of rp P (PMid g []) s); rewrite Hps_sq; exact Hvc4|intros _; exact (Hrd eq_refl)]]]].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PMid g []) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (split; [exact Hg|reflexivity]); try exact (Hst s0 Hs0);
               try (intros; reflexivity); try (intros; lia).
             ++ cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_full s0) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)); reflexivity.
             ++ cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_empty rp s0) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)); reflexivity.
             ++ intros _; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_raw rp s0) (m_raw rp s)); [unfold m_raw in *; lia|reflexivity].
             ++ cbn [p_exp_of]; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ unfold p_raw_pass_of; rewrite Ecm; reflexivity.
             ++ unfold p_full_of; rewrite Ecm; reflexivity.
             ++ intros; discriminate.
        * (* conv_mode = false: m_tma s = m_full s *)
          destruct Hmode as (_ & Hfeq & _).
          destruct (Hfeq Hphf_q) as (F_arr & F_tx & F_iss & F_cmp & F_sl).
          assert (Hvis_f : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbf = true)
            by (apply mbar_vis_of_bounds; [exact If2|exact If3|exact (proj1 (Hvis (prod_role rp) Hpr_lt))]).
          assert (Harr_le : (mb_arrived mbf + 1 <=? mb_init_arrivals mbf) = true) by (unfold m_full_arrivals in If1; rewrite Ecm in If1; apply Nat.leb_le; lia).
          assert (Emt : es_mbars st (m_tma rp s) = Some mbf) by (unfold m_tma; rewrite Ecm; exact Emf).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt, Hvis_f, Harr_le; discriminate. }
          intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emt, Hvis_f, Harr_le in Hst'; cbn [andb] in Hst'.
          unfold mbar_maybe_complete in Hst'; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas] in Hst'.
          rewrite F_tx, Nat.add_0_l in Hst'.
          rewrite (proj2 (Nat.eqb_neq (length (tma_slots rp s)) 0) ltac:(lia)), andb_false_r in Hst'; cbn [andb] in Hst'.
          injection Hst' as <-.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|].
          split. { intros m Hm; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m (m_full s)) as [->|]; [destruct (Hm s Hs); congruence|apply Hmn; exact Hm]. }
          exists (PTma g [] sc0 sl0 rest_tma), cpcs.
          split; [exact Hng|split; [rewrite Ecm; exact Huf|]].
          split; [unfold set_prog; rewrite Nat.eqb_refl; cbn [prod_pc_prog flat_map fst snd]; rewrite !app_assoc; reflexivity|].
          split; [cbn [prod_pc_wf]; repeat split; try assumption; exact Htma_map|].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            repeat split; try assumption; [exact (proj1 Hcpr)|exact (proj1 (proj2 Hcpr))|exact (proj2 (proj2 Hcpr))]. }
          split; [exact Htp|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- eexists _, mbe. cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm, Nat.eqb_refl.
             rewrite (proj2 (Nat.eqb_neq (m_empty rp s) (m_full s)) ltac:(unfold m_full, m_empty; lia)), Eme.
             assert (Hpe' : p_exp_of rp P (PTma g [] sc0 sl0 rest_tma) s = S q)
               by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             split; [reflexivity|split; [reflexivity|]].
             cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [exact Hvis|].
             split. { intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
                      change (p_start_of rp P (PTma g [] sc0 sl0 rest_tma) s) with (p_start_of rp P (PMid g []) s).
                      unfold p_raw_pass_of, p_full_of in *; rewrite Ecm in *; rewrite Hpe', Hps_sq in *; lia. }
             split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ split; [intros _; rewrite Hpe'; lia|split; [intros Heq; rewrite Hpe' in Heq; lia|intros _]].
                unfold stage_tma_open_inv; cbn [mb_arrived mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots].
                split; [lia|split; [lia|split; [lia|split; [lia|]]]].
                fold s; rewrite Nat.eqb_refl; cbn [length].
                split; [exact F_iss|split; [intros x []|]].
                intros x Hx _. unfold tma_slots in Hx; rewrite Ecm in Hx.
                destruct (F_sl x Hx) as (Ao & Az & As).
                assert (Hown0 : sl_owner (es_slots st x) = OwnerNone).
                { eapply owner_wgmma_none_of_zero; [exact Ao|].
                  intros c Hc; destruct (Hcs c Hc) as (_ & Hcwf & Hcq & _); destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); eapply cons_wgq_in_active_stage; try eassumption; lia. }
                split; [exact Hown0|split; [intros ph0 Eph0; destruct (As ph0 Eph0) as [_ W]; exact W|intros Ez; exact (proj1 (Az Ez))]].
             ++ split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [change (p_start_of rp P (PTma g [] sc0 sl0 rest_tma) s) with (p_start_of rp P (PMid g []) s); rewrite Hps_sq; exact Hvc4|intros _; exact (Hrd eq_refl)]]]].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PMid g []) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (split; [exact Hg|reflexivity]); try exact (Hst s0 Hs0);
               try (intros; reflexivity); try (intros; lia).
             ++ cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_full s0) (m_full s)); [unfold m_full in *; lia|reflexivity].
             ++ cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_empty rp s0) (m_full s)); [unfold m_full, m_empty in *; lia|reflexivity].
             ++ intros Ec; rewrite Ecm in Ec; discriminate.
             ++ cbn [p_exp_of]; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ unfold p_raw_pass_of; rewrite Ecm; cbn [p_exp_of]; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ unfold p_full_of; rewrite Ecm; cbn [p_exp_of]; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ intros; discriminate.
      + (* Scalar step in PMid *)
        destruct Hpwf as [Hg Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Erest Ea; subst a1 rest.
        eapply main_inv_step_sc_prod with (ppc := PMid g (a :: rem)) (ppc' := PMid g rem); try eassumption;
          try reflexivity; try (split; assumption);
          try (solve [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]);
          intros s; repeat split; try (intros; exact I); intros; discriminate.
    - (* PTma *)
      destruct rem_sc as [|a1 rem_sc]; cbn [app] in Hpr.
      + (* ActMbarTmaIssue (m_tma s) [cs] *)
        destruct Hpwf as (Hg & _ & Hrst_sc & Hds_eq).
        injection Hpr as Erest Ea; subst a.
        set (s := g mod pcr_R rp) in *. set (q := g / pcr_R rp) in *.
        assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        destruct (tma_slots_props s Hs) as (Htsl_ne & Htsl_nd & Htsl_in & Htsl_lt).
        assert (Hcs_in_tma : In cs (tma_slots rp s)) by (rewrite <- Hds_eq; apply in_or_app; right; left; reflexivity).
        assert (Hcs_in : In cs (pcr_stage_slots rp s)) by (rewrite Forall_forall in Htsl_in; exact (Htsl_in cs Hcs_in_tma)).
        assert (Hcs_nd : ~ In cs ds).
        { rewrite <- Hds_eq in Htsl_nd. apply NoDup_remove_2 in Htsl_nd. intro H; apply Htsl_nd; apply in_or_app; left; exact H. }
        assert (Hcs_lt : cs < pcr_n_slots rp) by (rewrite Forall_forall in Htsl_lt; exact (Htsl_lt cs Hcs_in_tma)).
        assert (Hawf : act_wf st (ActMbarTmaIssue (prod_role rp) (m_tma rp s) [cs]) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
          cbn [forallb andb]; rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hcs_lt); reflexivity. }
        assert (Hpe_sq : p_exp_of rp P (PTma g ds [] cs rst) s = S q)
          by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hps_sq : p_start_of rp P (PTma g ds [] cs rst) s = S q) by exact Hpe_sq.
        destruct (Hch 0 ltac:(lia)) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hmbf_le_q : mb_phase mbf <= q).
        { destruct (pcr_conv_mode rp) eqn:Ecm0.
          - assert (Epf0 : p_full_of rp P (PTma g ds [] cs rst) s = q)
              by (unfold p_full_of; rewrite Ecm0; cbn; unfold s, q; apply rev_of_at; exact HR). lia.
          - destruct Hmode as [Hptlt0 _]; pose proof (Hptlt0 eq_refl); lia. }
        assert (Hcs_sf : slot_store_fenced st cs = true).
        { apply slot_store_fenced_no_generic. intro Hpx; destruct (Hng s cs Hs Hcs_in Hpx) as [_ Hf]; destruct Hf. }
        assert (Hcs_rf : slot_reads_fenced st cs = true).
        { unfold slot_reads_fenced; apply forallb_forall; intros [r0 s0] Hin.
          apply negb_true_iff, Nat.eqb_neq; intro Es0; subst s0.
          destruct (Huf r0 cs Hin) as [Hr0|(_ & _ & Hf)]; [|destruct Hf].
          destruct (Hcs r0 Hr0) as (_ & _ & _ & Huf0 & _).
          destruct (Hch r0 Hr0) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
          exact (cons_not_unfenced_when_idle rp P Hwf st r0 (cpcs r0) s cs Huf0 Hs Hcs_in ltac:(lia) Hin). }
        (* Common helper to prove slot_writable_by once we have mbt = mbf/mbr *)
        assert (Hmk_wr : forall mbt,
          mb_phase mbt = q -> mb_phase mbe = q -> p_full_of rp P (PTma g ds [] cs rst) s = p_raw_pass_of rp P (PTma g ds [] cs rst) s ->
          sl_owner (es_slots st cs) = OwnerNone ->
          (forall ph0, mb_phase mbt = S ph0 -> exists we cvc, sl_writer (es_slots st cs) = Some (full_writer rp, we) /\ mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc (full_writer rp)) ->
          (mb_phase mbt = 0 -> sl_writer (es_slots st cs) = None) ->
          slot_writable_by (rs_vc (es_roles st (prod_role rp))) (es_slots st cs) = true).
        { intros mbt Hq_t Hq_e Hfr Hown Hws Hw0.
          unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
          rewrite Hown; cbn [andb]. apply andb_true_intro; split.
          - destruct q as [|q0].
            + rewrite (Hw0 Hq_t); reflexivity.
            + destruct (Hws q0 Hq_t) as (we & cvcf & -> & Ecvf & Hwe).
              destruct (Hvc2 q0 cvcf ltac:(lia) Ecvf) as (cvce & Ecve & Hfe).
              apply vc_happens_after_iff.
              eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [exact (Hfe (full_writer rp))|exact (Hvc4 q0 cvce ltac:(rewrite Hps_sq; lia) Ecve (full_writer rp))]].
          - apply forallb_forall; intros [rr re] Hin.
            destruct (Hrd Hfr cs rr re Hcs_in Hin) as (Hrr & _ & Hid).
            destruct (Hch rr Hrr) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
            destruct (Hid ltac:(lia)) as (Hpos & _ & Hce).
            destruct (Hce ltac:(lia)) as (cvce & Ecve & Hre).
            apply vc_happens_after_iff.
            eapply Nat.le_trans; [exact Hre|apply (Hvc4 (mb_phase mbe - 1) cvce ltac:(rewrite Hps_sq; lia) Ecve rr)]. }
        (* Next producer PC *)
        set (ppc' := match rst with
                     | (sc1, sl1) :: rst' => PTma g (ds ++ [cs]) sc1 sl1 rst'
                     | [] => prod_after_tma rp P g
                     end).
        assert (Hppc'_props :
          rest = prod_pc_prog rp P ppc' /\
          prod_pc_wf rp P ppc' /\
          prod_is_tail_post rp ppc' = false /\
          (forall s0, p_start_of rp P ppc' s0 = p_start_of rp P (PTma g ds [] cs rst) s0 /\
                      p_exp_of rp P ppc' s0 = p_exp_of rp P (PTma g ds [] cs rst) s0 /\
                      p_raw_pass_of rp P ppc' s0 = p_raw_pass_of rp P (PTma g ds [] cs rst) s0 /\
                      p_full_of rp P ppc' s0 = p_full_of rp P (PTma g ds [] cs rst) s0)).
        { unfold ppc'; destruct rst as [|[sc1 sl1] rst'].
          - unfold prod_after_tma; destruct (pcr_conv_mode rp) eqn:Ecm.
            + unfold prod_conv_tail in *; rewrite Ecm in *; cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of flat_map app] in *.
              split; [rewrite <- Ea, <- !app_assoc; reflexivity|split; [repeat split; assumption|split; [reflexivity|intros s0; unfold p_raw_pass_of, p_full_of; rewrite Ecm; repeat split]]].
            + destruct Hpok as (_ & _ & Hpr_ok & _). destruct (Hpr_ok g Hg) as (_ & _ & _ & _ & _ & Hpost_sc).
              destruct (prod_post_pc_props g (ppc_post (pcp_prod P g)) Hg Hpost_sc) as (P1 & P2 & P3 & P4 & _ & _).
              unfold prod_conv_tail in *; rewrite Ecm in *; cbn [flat_map app] in *.
              split; [rewrite <- Ea; symmetry; exact P1|split; [exact P2|split; [exact P4|]]].
              intros s0; destruct (P3 s0) as (A1 & A2 & A3 & A4); unfold p_raw_pass_of, p_full_of; rewrite Ecm; cbn; repeat split; assumption.
          - inversion Hrst_sc as [|? ? Hsc1 Hrst'_sc]; subst.
            cbn [flat_map fst snd prod_pc_prog prod_pc_wf p_start_of p_exp_of prod_is_tail_post] in *.
            split; [rewrite <- !app_assoc; reflexivity|split; [|split; [reflexivity|intros s0; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]]].
            repeat split; try assumption. rewrite <- app_assoc; exact Hds_eq. }
        destruct Hppc'_props as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt).
        (* Split on pcr_conv_mode *)
        destruct (pcr_conv_mode rp) eqn:Ecm.
        * (* conv_mode = true: m_tma s = m_raw rp s *)
          destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & Rpt & Req & Rlt).
          assert (Hlt_pe : mb_phase mbr < S q) by (rewrite <- Hpe_sq; apply Rpt; reflexivity).
          destruct (Rlt ltac:(rewrite Hpe_sq; exact Hlt_pe)) as [(F_arr & F_tx & F_le1 & F_le2 & F_tma) Hnr_sl].
          rewrite Nat.eqb_refl in F_tma; destruct F_tma as (F_iss & F_done & F_todo).
          assert (Hprp_q : p_raw_pass_of rp P (PTma g ds [] cs rst) s = q) by (unfold p_raw_pass_of; rewrite Ecm; cbn; unfold s, q; apply rev_of_at; exact HR).
          assert (Hpf_q : p_full_of rp P (PTma g ds [] cs rst) s = q) by (unfold p_full_of; rewrite Ecm; cbn; unfold s, q; apply rev_of_at; exact HR).
          rewrite Hpe_sq, Hprp_q, Hpf_q in *.
          assert (Hphr_q : mb_phase mbr = q) by lia.
          assert (Hphe_q : mb_phase mbe = q) by lia.
          destruct (F_todo cs Hcs_in_tma Hcs_nd) as (Hcs_own & Hcs_ws & Hcs_w0).
          assert (Hcs_wr : slot_writable_by (rs_vc (es_roles st (prod_role rp))) (es_slots st cs) = true)
            by (eapply Hmk_wr with (mbt := mbr); try eassumption; reflexivity).
          assert (Hvis_r : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbr = true)
            by (apply mbar_vis_of_bounds; [exact R2|exact R3|exact (Rvis (prod_role rp) Hpr_lt)]).
          assert (Emt : es_mbars st (m_tma rp s) = Some mbr) by (unfold m_tma; rewrite Ecm; exact Emr).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt; cbn [forallb andb]; rewrite Hvis_r, Hcs_wr, Hcs_rf, Hcs_sf; discriminate. }
          intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emt, Hvis_r in Hst'; cbn [forallb andb] in Hst'.
          rewrite Hcs_wr, Hcs_rf, Hcs_sf in Hst'; cbn [andb fold_left] in Hst'.
          injection Hst' as <-.
          set (mb1 := mk_mbar_record (mb_init_arrivals mbr) (mb_init_role mbr) (mb_init_vc mbr) (mb_fenced_init mbr)
                        (mb_phase mbr) (mb_arrived mbr) (mb_pending_tx mbr) (S (mb_issued_tmas mbr))
                        (mb_completed_tmas mbr) (mb_phase_vc mbr) (nat_list_union (mb_phase_slots mbr) [cs])
                        (mb_completed_vcs mbr)).
          set (st1 := upd_slot (upd_mbar st (m_tma rp s) mb1) cs
                        (mk_slot_record (sl_writer (es_slots st cs)) (sl_readers (es_slots st cs)) VisNone (OwnerTma (m_tma rp s) (mb_phase mbr)))).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|].
          split. { intros m Hm; unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m (m_raw rp s)) as [->|]; [destruct (Hm s Hs) as (_ & _ & Hnr0); exfalso; exact (Hnr0 Ecm eq_refl)|apply Hmn; exact Hm]. }
          exists ppc', cpcs.
          split. { intros s0 x Hs0 Hx Hpx; unfold st1 in Hpx; cbn [es_slots upd_slot upd_mbar] in Hpx; destruct (Nat.eqb_spec x cs) as [->|]; [discriminate|destruct (Hng s0 x Hs0 Hx Hpx) as [_ Hf]; destruct Hf]. }
          split. { intros r x Hin; destruct (Huf r x Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|destruct Hf]. }
          split; [unfold set_prog; rewrite Nat.eqb_refl; exact Hp'_prog|split; [exact Hp'_wf|]].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            split; [exact Hcwf|split; [exact Hcq|split; [exact Hcuf|]]].
            eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try lia; [| |left; reflexivity].
            - intros vs Ev; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec vs cs) as [->|]; [exfalso; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c cs Hc Ev)) s Hs Hcs_in)|reflexivity].
            - intros x Hx; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [exfalso; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) cs Hx) s Hs Hcs_in)|reflexivity]. }
          split; [intros c Hc; rewrite Hp'_tp; apply Htp; exact Hc|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe. unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm.
             rewrite (proj2 (Nat.eqb_neq (m_full s) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)),
                     (proj2 (Nat.eqb_neq (m_empty rp s) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)), Emf, Eme.
             split; [reflexivity|split; [reflexivity|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [exact Hvis|].
             destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
             split; [intros c Hc; rewrite Cps, Cpe, Cprp, Cpf, Hpe_sq, Hprp_q, Hpf_q; exact (Hch c Hc)|].
             split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ rewrite Cpf, Cprp, Cpe, Hpe_sq, Hprp_q, Hpf_q.
                split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                exists mb1; rewrite Nat.eqb_refl; split; [reflexivity|].
                unfold mb1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
                split; [exact R1|split; [exact R2|split; [exact R3|split; [exact Rvis|]]]].
                split; [exact Rle1|split; [exact Rle2|split; [exact Rcv|split; [exact Renv|split; [exact Rvc|]]]]].
                split. { unfold ppc'; destruct rst as [|[sc1 sl1] rst']; [unfold prod_after_tma; rewrite Ecm; exact I|intros _; exact Hlt_pe]. }
                split; [intros Heq; lia|intros _].
                split.
                ** assert (Hlen_ds : length ds + 1 <= length (tma_slots rp s)) by (rewrite <- Hds_eq, length_app; cbn [length]; lia).
                   unfold stage_tma_open_inv; cbn [mb_arrived mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots].
                   split; [exact F_arr|split; [exact F_tx|split; [lia|split; [lia|]]]].
                   unfold ppc'; destruct rst as [|[sc1 sl1] rst'].
                   --- unfold prod_after_tma; rewrite Ecm.
                       assert (Hlen_all : S (length ds) = length (tma_slots rp s)) by (rewrite <- Hds_eq, length_app; cbn [length map]; lia).
                       split; [lia|intros x Hx; rewrite <- Hds_eq in Hx; cbn [map] in Hx; apply in_app_or in Hx as [Hxd|[->|[]]]].
                       +++ destruct (F_done x Hxd) as [Hm1 Ho1]; split; [apply nat_list_union_in; left; exact Hm1|cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [contradiction|exact Ho1]].
                       +++ split; [apply nat_list_union_in; right; left; reflexivity|cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; unfold m_tma; rewrite Ecm; reflexivity].
                   --- fold s; rewrite Nat.eqb_refl, length_app; cbn [length].
                       split; [lia|split].
                       +++ intros x Hx; apply in_app_or in Hx as [Hxd|[->|[]]].
                           *** destruct (F_done x Hxd) as [Hm1 Ho1]; split; [apply nat_list_union_in; left; exact Hm1|cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [contradiction|exact Ho1]].
                           *** split; [apply nat_list_union_in; right; left; reflexivity|cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; unfold m_tma; rewrite Ecm; reflexivity].
                       +++ intros x Hx Hnd. assert (Hne_x : x <> cs) by (intro E; subst; apply Hnd; apply in_or_app; right; left; reflexivity).
                           assert (Hnd0 : ~ In x ds) by (intro H; apply Hnd; apply in_or_app; left; exact H).
                           cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq x cs) Hne_x); exact (F_todo x Hx Hnd0).
                ** intros x Hx Hni; cbn [es_slots upd_slot upd_mbar].
                   destruct (Nat.eqb_spec x cs) as [->|]; [exfalso; unfold tma_slots in Hcs_in_tma; rewrite Ecm in Hcs_in_tma; exact (Hni Hcs_in_tma)|exact (Hnr_sl x Hx Hni)].
             ++ split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [rewrite Cps; exact Hvc4|]]]].
                intros Hfr x rr re Hx Hin. cbn [es_slots upd_slot upd_mbar] in Hin.
                destruct (Nat.eqb_spec x cs) as [->|]; [cbn [sl_readers] in Hin; exact (Hrd ltac:(lia) cs rr re Hx Hin)|exact (Hrd ltac:(lia) x rr re Hx Hin)].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PTma g ds [] cs rst) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
               try (intros; reflexivity); try (intros; lia).
             ++ unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_full s0) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)); reflexivity.
             ++ unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_empty rp s0) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)); reflexivity.
             ++ intros _; unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_raw rp s0) (m_raw rp s)); [unfold m_raw in *; lia|reflexivity].
             ++ intros x Hx; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [exfalso; exact (Hne_s (stage_slot_unique rp Hwf s0 s cs Hs0 Hs Hx Hcs_in))|reflexivity].
             ++ exact (proj1 (Hp'_cnt s0)).
             ++ exact (proj1 (proj2 (Hp'_cnt s0))).
             ++ exact (proj1 (proj2 (proj2 (Hp'_cnt s0)))).
             ++ exact (proj2 (proj2 (proj2 (Hp'_cnt s0)))).
             ++ intros _; unfold ppc'; destruct rst as [|[sc1 sl1] rst']; [unfold prod_after_tma; rewrite Ecm; exact I|unfold s in *; congruence].
             ++ intros g0 ds0 rsc0 cs0 rst0 Heq Es0; injection Heq as <- _ _ _ _; unfold s in *; congruence.
        * (* conv_mode = false: m_tma s = m_full s *)
          destruct Hmode as (Hptlt & Hfeq & Hflt).
          assert (Hlt_pe : mb_phase mbf < S q) by (rewrite <- Hpe_sq; apply Hptlt; reflexivity).
          destruct (Hflt ltac:(rewrite Hpe_sq; exact Hlt_pe)) as (F_arr & F_tx & F_le1 & F_le2 & F_tma).
          rewrite Nat.eqb_refl in F_tma; destruct F_tma as (F_iss & F_done & F_todo).
          unfold p_raw_pass_of, p_full_of in *; rewrite Ecm in *; rewrite Hpe_sq in *.
          assert (Hphf_q : mb_phase mbf = q) by lia.
          assert (Hphe_q : mb_phase mbe = q) by lia.
          destruct (F_todo cs Hcs_in_tma Hcs_nd) as (Hcs_own & Hcs_ws & Hcs_w0).
          assert (Hcs_wr : slot_writable_by (rs_vc (es_roles st (prod_role rp))) (es_slots st cs) = true)
            by (eapply Hmk_wr with (mbt := mbf); try eassumption; reflexivity).
          assert (Hvis_f : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbf = true)
            by (apply mbar_vis_of_bounds; [exact If2|exact If3|exact (proj1 (Hvis (prod_role rp) Hpr_lt))]).
          assert (Emt : es_mbars st (m_tma rp s) = Some mbf) by (unfold m_tma; rewrite Ecm; exact Emf).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt; cbn [forallb andb]; rewrite Hvis_f, Hcs_wr, Hcs_rf, Hcs_sf; discriminate. }
          intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emt, Hvis_f in Hst'; cbn [forallb andb] in Hst'.
          rewrite Hcs_wr, Hcs_rf, Hcs_sf in Hst'; cbn [andb fold_left] in Hst'.
          injection Hst' as <-.
          set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                        (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf) (S (mb_issued_tmas mbf))
                        (mb_completed_tmas mbf) (mb_phase_vc mbf) (nat_list_union (mb_phase_slots mbf) [cs])
                        (mb_completed_vcs mbf)).
          set (st1 := upd_slot (upd_mbar st (m_tma rp s) mb1) cs
                        (mk_slot_record (sl_writer (es_slots st cs)) (sl_readers (es_slots st cs)) VisNone (OwnerTma (m_tma rp s) (mb_phase mbf)))).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|].
          split. { intros m Hm; unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m (m_full s)) as [->|]; [destruct (Hm s Hs); congruence|apply Hmn; exact Hm]. }
          exists ppc', cpcs.
          split. { intros s0 x Hs0 Hx Hpx; unfold st1 in Hpx; cbn [es_slots upd_slot upd_mbar] in Hpx; destruct (Nat.eqb_spec x cs) as [->|]; [discriminate|destruct (Hng s0 x Hs0 Hx Hpx) as [_ Hf]; destruct Hf]. }
          split. { intros r x Hin; destruct (Huf r x Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|destruct Hf]. }
          split; [unfold set_prog; rewrite Nat.eqb_refl; exact Hp'_prog|split; [exact Hp'_wf|]].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            split; [exact Hcwf|split; [exact Hcq|split; [exact Hcuf|]]].
            eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try lia; [| |left; reflexivity].
            - intros vs Ev; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec vs cs) as [->|]; [exfalso; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c cs Hc Ev)) s Hs Hcs_in)|reflexivity].
            - intros x Hx; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [exfalso; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) cs Hx) s Hs Hcs_in)|reflexivity]. }
          split; [intros c Hc; rewrite Hp'_tp; apply Htp; exact Hc|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mb1, mbe. unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm, Nat.eqb_refl.
             rewrite (proj2 (Nat.eqb_neq (m_empty rp s) (m_full s)) ltac:(unfold m_full, m_empty; lia)), Eme.
             split; [reflexivity|split; [reflexivity|]].
             unfold mb1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [exact Hvis|].
             destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
             split; [intros c Hc; unfold p_raw_pass_of, p_full_of; rewrite Ecm, Cps, Cpe, Hpe_sq; exact (Hch c Hc)|].
             split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ assert (Hnt_post : match prod_post_pc rp P g (ppc_post (pcp_prod P g)) with PTma _ _ _ _ _ => False | _ => True end).
                { destruct Hpok as (_ & _ & Hpr_ok & _); destruct (Hpr_ok g Hg) as (_ & _ & _ & _ & _ & Hpost_sc);
                  exact (proj1 (proj2 (proj2 (proj2 (proj2 (prod_post_pc_props g _ Hg Hpost_sc)))))). }
                split. { rewrite Cpe, Hpe_sq; unfold ppc'; destruct rst as [|[sc1 sl1] rst']; [unfold prod_after_tma; rewrite Ecm; destruct (prod_post_pc rp P g _); try contradiction; exact I|intros _; exact Hlt_pe]. }
                split; [intros Heq; rewrite Cpe, Hpe_sq in Heq; lia|intros _].
                assert (Hlen_ds : length ds + 1 <= length (tma_slots rp s)) by (rewrite <- Hds_eq, length_app; cbn [length]; lia).
                unfold stage_tma_open_inv; cbn [mb_arrived mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots].
                split; [exact F_arr|split; [exact F_tx|split; [lia|split; [lia|]]]].
                unfold ppc'; destruct rst as [|[sc1 sl1] rst'].
                ** unfold prod_after_tma; rewrite Ecm.
                   assert (Hlen_all : S (length ds) = length (tma_slots rp s)) by (rewrite <- Hds_eq, length_app; cbn [length map]; lia).
                   assert (Hall_done : S (mb_issued_tmas mbf) = length (tma_slots rp s) /\
                     (forall x, In x (tma_slots rp s) ->
                       In x (nat_list_union (mb_phase_slots mbf) [cs]) /\
                       sl_owner (es_slots st1 x) = OwnerTma (m_tma rp s) (mb_phase mbf))).
                   { split; [lia|intros x Hx; rewrite <- Hds_eq in Hx; cbn [map] in Hx; apply in_app_or in Hx as [Hxd|[->|[]]]].
                     - destruct (F_done x Hxd) as [Hm1 Ho1]; split; [apply nat_list_union_in; left; exact Hm1|unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [contradiction|exact Ho1]].
                     - split; [apply nat_list_union_in; right; left; reflexivity|unfold st1; cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; reflexivity]. }
                   unfold st1, mb1 in Hall_done; unfold m_tma in Hall_done; rewrite Ecm in Hall_done.
                   destruct (prod_post_pc rp P g (ppc_post (pcp_prod P g))); try contradiction; unfold m_tma; rewrite Ecm; exact Hall_done.
                ** fold s; rewrite Nat.eqb_refl, length_app; cbn [length].
                   split; [lia|split].
                   --- intros x Hx; apply in_app_or in Hx as [Hxd|[->|[]]].
                       +++ destruct (F_done x Hxd) as [Hm1 Ho1]; split; [apply nat_list_union_in; left; exact Hm1|cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [contradiction|exact Ho1]].
                       +++ split; [apply nat_list_union_in; right; left; reflexivity|cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; unfold m_tma; rewrite Ecm; reflexivity].
                   --- intros x Hx Hnd. assert (Hne_x : x <> cs) by (intro E; subst; apply Hnd; apply in_or_app; right; left; reflexivity).
                       assert (Hnd0 : ~ In x ds) by (intro H; apply Hnd; apply in_or_app; left; exact H).
                       cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq x cs) Hne_x); exact (F_todo x Hx Hnd0).
             ++ split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [rewrite Cps; exact Hvc4|]]]].
                intros _ x rr re Hx Hin. cbn [es_slots upd_slot upd_mbar] in Hin.
                destruct (Nat.eqb_spec x cs) as [->|]; [cbn [sl_readers] in Hin; exact (Hrd eq_refl cs rr re Hx Hin)|exact (Hrd eq_refl x rr re Hx Hin)].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PTma g ds [] cs rst) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
               try (intros; reflexivity); try (intros; lia).
             ++ unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_full s0) (m_full s)); [unfold m_full in *; lia|reflexivity].
             ++ unfold st1; cbn [es_mbars upd_slot upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_empty rp s0) (m_full s)); [unfold m_full, m_empty in *; lia|reflexivity].
             ++ intros Ec; rewrite Ecm in Ec; discriminate.
             ++ intros x Hx; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x cs) as [->|]; [exfalso; exact (Hne_s (stage_slot_unique rp Hwf s0 s cs Hs0 Hs Hx Hcs_in))|reflexivity].
             ++ exact (proj1 (Hp'_cnt s0)).
             ++ exact (proj1 (proj2 (Hp'_cnt s0))).
             ++ unfold p_raw_pass_of; rewrite Ecm; exact (proj1 (proj2 (Hp'_cnt s0))).
             ++ unfold p_full_of; rewrite Ecm; exact (proj1 (proj2 (Hp'_cnt s0))).
             ++ intros _; unfold ppc'; destruct rst as [|[sc1 sl1] rst']; [|unfold s in *; congruence].
                unfold prod_after_tma; rewrite Ecm; destruct Hpok as (_ & _ & Hpr_ok & _); destruct (Hpr_ok g Hg) as (_ & _ & _ & _ & _ & Hpost_sc);
                pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (prod_post_pc_props g _ Hg Hpost_sc)))))) as Hnt;
                destruct (prod_post_pc rp P g _); try contradiction; exact I.
             ++ intros g0 ds0 rsc0 cs0 rst0 Heq Es0; injection Heq as <- _ _ _ _; unfold s in *; congruence.
      + (* Scalar step in PTma *)
        destruct Hpwf as (Hg & Hsc & Hrst_sc & Hds_eq); cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Erest Ea; subst a1 rest.
        eapply main_inv_step_sc_prod with (ppc := PTma g ds (a :: rem_sc) cs rst) (ppc' := PTma g ds rem_sc cs rst); try eassumption;
          try reflexivity; try (repeat split; assumption);
          try (solve [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]);
          intros s; split; [intros H; exact H|split; [intros g0 ds0 rsc0 cs0 rst0 Heq _; injection Heq as <- <- _ <- <-; eexists _, _, _; reflexivity|exact I]].
    - (* PConv *)
      destruct Hpwf as (Hg & Hcm & Hcpc).
      set (s := g mod pcr_R rp) in *. set (q := g / pcr_R rp) in *.
      assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
      destruct cpc as [|vis dr dw wr rem_sc steps| |]; cbn [app] in Hpr.
      + (* PCWaitRaw: ActMbarTryWait prod (m_raw rp s) (Nat.odd q) false *)
        injection Hpr as Erest Ea; subst a rest.
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        rewrite Hcm in Hmode.
        destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
        assert (Hps_sq : p_start_of rp P (PConv g PCWaitRaw) s = S q)
          by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hpe_sq : p_exp_of rp P (PConv g PCWaitRaw) s = S q) by exact Hps_sq.
        assert (Hprp_q : p_raw_pass_of rp P (PConv g PCWaitRaw) s = q)
          by (unfold p_raw_pass_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
        assert (Hpf_q : p_full_of rp P (PConv g PCWaitRaw) s = q)
          by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
        rewrite Hpe_sq, Hprp_q, Hpf_q in *.
        assert (Hawf : act_wf st (ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt. }
        assert (Hvis_r : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbr = true)
          by (apply mbar_vis_of_bounds; [exact R2|exact R3|exact (Rvis (prod_role rp) Hpr_lt)]).
        assert (Hphr_cases : mb_phase mbr = q \/ mb_phase mbr = S q) by lia.
        split.
        * unfold epoch_step_outcome; rewrite Hawf; cbn [negb].
          rewrite Emr, Hvis_r.
          destruct (Bool.eqb (Nat.odd (mb_phase mbr)) (Nat.odd q)) eqn:Epar; [discriminate|].
          destruct Hphr_cases as [Heq|Heq]; [rewrite Heq, Bool.eqb_reflx in Epar; discriminate|].
          rewrite Heq; destruct (Rcv q ltac:(lia)) as (cvcr & ->); discriminate.
        * intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emr, Hvis_r in Hst'.
          destruct (Bool.eqb (Nat.odd (mb_phase mbr)) (Nat.odd q)) eqn:Epar; [discriminate|].
          assert (Hphr_sq : mb_phase mbr = S q)
            by (destruct Hphr_cases as [Heq|Heq]; [rewrite Heq, Bool.eqb_reflx in Epar; discriminate|exact Heq]).
          rewrite Hphr_sq in Hst'.
          destruct (mb_completed_vcs mbr q) as [cvcr|] eqn:Ecvr; [|discriminate].
          injection Hst' as <-.
          destruct Hpok as (_ & _ & Hpr_ok & _). destruct (Hpr_ok g Hg) as (_ & _ & _ & _ & Hconv_ok & _).
          rewrite Hcm in Hconv_ok.
          destruct (pcr_Hconv_ok rp Hwf Hcm) as (_ & Hraw_ok); destruct (Hraw_ok s Hs) as (_ & _ & Hraw_in).
          destruct (prod_conv_steps_pc_props g (pcr_raw_slots rp s) [] [] [] (ppc_conv (pcp_prod P g))
                      Hg Hcm Hconv_ok Hraw_in (Forall_nil _) (Forall_nil _) (Forall_nil _) (Forall_nil _))
            as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt & (cpc' & Eppc' & Hcpc'_cases)).
          set (ppc' := prod_conv_steps_pc g (pcr_raw_slots rp s) [] [] [] (ppc_conv (pcp_prod P g))) in *.
          destruct Hcpc'_cases as [(-> & Hall_nil)|(rsc' & stps' & ->)].
          { exfalso; destruct (pcr_Hslots_ok rp Hwf s Hs) as [Hne _]; fold s in Hall_nil; destruct (pcr_stage_slots rp s) as [|x0 l0]; [congruence|exact (Hall_nil x0 (or_introl eq_refl))]. }
          assert (Hvc_r : forall q0, cvcr q0 <= rs_vc (es_roles (upd_role st (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) (vc_join (rs_vc (es_roles st (prod_role rp))) cvcr))) (prod_role rp)) q0)
            by (intros q0; cbn; rewrite Nat.eqb_refl; apply vc_join_ge_r).
          assert (Hvc_l : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles (upd_role st (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) (vc_join (rs_vc (es_roles st (prod_role rp))) cvcr))) r) q0)
            by (intros r q0; cbn; destruct (Nat.eqb_spec r (prod_role rp)) as [->|]; [apply vc_join_ge_l|lia]).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [cbn; rewrite Nat.eqb_refl; exact Hpq|split; [exact Hmn|]].
          exists ppc', cpcs.
          split. { intros s0 x Hs0 Hx Hpx; destruct (Hng s0 x Hs0 Hx Hpx) as [_ Hf]; destruct Hf. }
          split. { intros r x Hin; destruct (Huf r x Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|destruct Hf]. }
          split; [unfold set_prog; rewrite Nat.eqb_refl; rewrite <- app_assoc; symmetry; exact Hp'_prog|split; [exact Hp'_wf|]].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            assert (Hrc : es_roles (upd_role st (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) (vc_join (rs_vc (es_roles st (prod_role rp))) cvcr))) c = es_roles st c)
              by (cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|split; [exact Hcuf|]]].
            eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; reflexivity. }
          split; [intros c Hc; rewrite Hp'_tp; exact (Htp c Hc)|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe. split; [exact Emf|split; [exact Eme|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [intros r Hr; destruct (Hvis r Hr) as [H1 H2]; pose proof (Hvc_l r (pcr_init_role rp)); lia|].
             destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
             assert (Hrev_sq : rev_of (pcr_R rp) (S g) s = S q) by (rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hrev_q : rev_of (pcr_R rp) g s = q) by (unfold s, q; apply rev_of_at; exact HR).
             rewrite Hrev_sq in Cps, Cpe, Cprp; rewrite Hrev_q in Cpf.
             split; [intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite Cps, Cpe, Cprp, Cpf; lia|].
             split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_l]|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ rewrite Hcm, Cpf, Cprp, Cpe.
                split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
                split; [intros r Hr; pose proof (Rvis r Hr); pose proof (Hvc_l r (pcr_init_role rp)); lia|].
                split; [lia|split; [lia|split; [exact Rcv|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Renv ph cvc Hcv)|apply Hvc_l]|]]]].
                split.
                { intros ph cvc Hlt Hcv q0; destruct (Nat.eq_dec ph q) as [->|Hne_q].
                  - rewrite Ecvr in Hcv; injection Hcv as <-; apply Hvc_r.
                  - eapply Nat.le_trans; [exact (Rvc ph cvc ltac:(lia) Hcv q0)|apply Hvc_l]. }
                split; [rewrite Eppc'; exact I|split; [|intros Hlt; lia]].
                intros _. destruct (Req Hphr_sq) as (B1 & B2 & B3 & B4 & B5 & _ & Bcv).
                split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
                split; [intros Hfe; lia|intros _].
                destruct (Bcv ltac:(lia)) as [_ Hwraw].
                rewrite Eppc'; split; [reflexivity|].
                intros x Hx. destruct (Hwraw x Hx) as [Hown Hwcase].
                cbn [es_slots upd_role].
                split; [exact Hown|split; [|split; [|split]]].
                ** destruct (nat_in_list x (pcr_raw_slots rp s)) eqn:Ein.
                   --- apply nat_in_list_true_iff in Ein.
                       destruct Hwcase as (Hpx & we & cvc0 & -> & Ecv0 & Hwe).
                       rewrite Efp, Ecvr in Ecv0; injection Ecv0 as <-.
                       left; repeat split; try assumption; [intro H; exact H|eapply Nat.le_trans; [exact Hwe|apply Hvc_r]].
                   --- destruct (mb_phase mbf) as [|ph0] eqn:Epf0.
                       +++ destruct Hwcase as [Hz _]; destruct (Hz eq_refl) as [-> _]; split; [intro Hin; apply nat_in_list_true_iff in Hin; congruence|intro H; exact H].
                       +++ destruct Hwcase as [_ Hs1]; destruct (Hs1 ph0 eq_refl) as (Hpx & we & cvcf & -> & Ecvf & Hwe).
                           destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
                           destruct (Hvc2 ph0 cvcf ltac:(lia) Ecvf) as (cvce & Ecve & Hfe).
                           right; split; [reflexivity|split; [|right; exact Hpx]].
                           eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [exact (Hfe (prod_role rp))|eapply Nat.le_trans; [exact (Hvc4 ph0 cvce ltac:(rewrite Hps_sq; lia) Ecve (prod_role rp))|apply Hvc_l]]].
                ** intros Hin; rewrite (proj2 (nat_in_list_true_iff x (pcr_raw_slots rp s)) Hin) in Hwcase.
                   destruct Hwcase as (Hpx & we & cvc0 & -> & _); split; [discriminate|rewrite Hpx; discriminate].
                ** intros [].
                ** intros rr re Hin. destruct (Hrd eq_refl x rr re Hx Hin) as (Hrr & _ & Hid).
                   destruct (Hch rr Hrr) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
                   destruct (Hid ltac:(lia)) as (Hpos & _ & Hce).
                   destruct (Hce ltac:(lia)) as (cvce & Ecve & Hre).
                   left; split; [exact Hrr|eapply Nat.le_trans; [exact Hre|eapply Nat.le_trans; [exact (Hvc4 (mb_phase mbe - 1) cvce ltac:(rewrite Hps_sq; lia) Ecve rr)|apply Hvc_l]]].
             ++ split. { intros c ph cvc Hc Hlt Hcv q0; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); exact (Hvc1 c ph cvc Hc Hlt Hcv q0). }
                split; [exact Hvc2|split; [exact Hvc3|split]].
                { intros ph cvce Hlt Hcv q0; rewrite Cps in Hlt; eapply Nat.le_trans; [exact (Hvc4 ph cvce ltac:(rewrite Hps_sq; lia) Hcv q0)|apply Hvc_l]. }
                intros Hfr; rewrite Cpf, Cprp in Hfr; lia.
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PConv g PCWaitRaw) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
               try (intros; reflexivity); try (intros c _; reflexivity);
               try (intros c x Hc _; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity);
               try (intros r q0 _; apply Hvc_l); try (intros _; rewrite Eppc'; exact I); try (intros; discriminate).
             ++ destruct (Hp'_cnt s0) as [-> _]; reflexivity.
             ++ destruct (Hp'_cnt s0) as (_ & -> & _); reflexivity.
             ++ destruct (Hp'_cnt s0) as (_ & _ & -> & _); unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ destruct (Hp'_cnt s0) as (_ & _ & _ & ->); unfold p_full_of; rewrite Hcm; reflexivity.
             ++ intros Es0; unfold s in *; congruence.
      + (* PCConv vis dr dw wr rem_sc steps *)
        destruct Hcpc as (Hsc & Hnorm & Hsteps & Hvis_in & Hdr_in & Hdw_in & Hwr_in & Hdw_wr).
        destruct rem_sc as [|a1 rem_sc].
        * (* rem_sc = []: dispatch on steps *)
          destruct steps as [|[acts|x|x|] steps']; cbn [flat_map conv_step_acts app] in Hpr.
          -- (* steps = []: ActFenceProxyAsync *)
             injection Hpr as Erest Ea; subst a rest.
             pose proof (Hst s Hs) as Hsis.
             destruct Hsis as (mbf & mbe & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hch & _ & _ & _ & _ & _ & _ & _ & _ & Hmode & _).
             rewrite Hcm in Hmode; destruct Hmode as (Efp & _ & _ & _ & _ & _ & mbr & _ & _ & _ & _ & _ & Rle1 & Rle2 & _ & _ & _ & _ & Req & _).
             assert (Hprp_sq : p_raw_pass_of rp P (PConv g (PCConv vis dr dw wr [] [])) s = S q)
               by (unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpe_sq : p_exp_of rp P (PConv g (PCConv vis dr dw wr [] [])) s = S q)
               by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpf_q : p_full_of rp P (PConv g (PCConv vis dr dw wr [] [])) s = q)
               by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
             destruct (Req ltac:(lia)) as (_ & _ & _ & _ & _ & _ & Bcv).
             destruct (Bcv ltac:(lia)) as [_ Hcv].
             eapply prod_step_conv_fence with (ppc := PConv g (PCConv vis dr dw wr [] [])) (g := g); try eassumption; try exact I; try reflexivity.
             ++ intros s0; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split.
             ++ intros x Hx; destruct (Hcv x Hx) as (O & _ & _ & Wr & _); destruct (Wr (Hsteps x Hx)) as (Px & Rd & W); repeat split; assumption.
          -- (* ConvSc: impossible by Hnorm *)
             exfalso; exact (Hnorm eq_refl).
          -- (* ConvRead x: ActGenericRead (prod_role rp) x *)
             injection Hpr as Erest Ea; subst a.
             destruct Hsteps as (Hx_in & Hx_vis & Hx_ndw & Hsteps').
             pose proof (Hst s Hs) as Hsis.
             destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                               Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                               Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
             rewrite Hcm in Hmode; destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
             assert (Hprp_sq : p_raw_pass_of rp P (PConv g (PCConv vis dr dw wr [] (ConvRead x :: steps'))) s = S q)
               by (unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpe_sq : p_exp_of rp P (PConv g (PCConv vis dr dw wr [] (ConvRead x :: steps'))) s = S q)
               by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpf_q : p_full_of rp P (PConv g (PCConv vis dr dw wr [] (ConvRead x :: steps'))) s = q)
               by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
             rewrite Hpe_sq, Hprp_sq, Hpf_q in *.
             destruct (Req ltac:(lia)) as (B1 & B2 & B3 & B4 & B5 & _ & Bcv).
             destruct (Bcv ltac:(lia)) as [_ Hcv].
             destruct (pcr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hsl_lt).
             assert (Hx_lt : x < pcr_n_slots rp) by (rewrite Forall_forall in Hsl_lt; exact (Hsl_lt x Hx_in)).
             assert (Hawf : act_wf st (ActGenericRead (prod_role rp) x) = true).
             { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
               rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity. }
             destruct (Hcv x Hx_in) as (Hx_own & Hx_w & Hx_v & _ & _).
             destruct (Hx_v Hx_vis) as (Hx_wn & Hx_pxn).
             assert (Hpx_ok : proxy_generic_ok (sl_proxy (es_slots st x)) = true).
             { destruct (sl_writer (es_slots st x)) as [[wq we]|]; [|contradiction].
               destruct Hx_w as [(_ & _ & _ & -> & _)|(_ & _ & Hpx')]; [reflexivity|].
               destruct (nat_in_list x wr); [rewrite (proj1 Hpx'); reflexivity|destruct Hpx' as [->| ->]; reflexivity]. }
             assert (Hw_vis : slot_has_visible_writer (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true).
             { unfold slot_has_visible_writer; destruct (sl_writer (es_slots st x)) as [[wq we]|]; [|contradiction].
               destruct Hx_w as [(-> & _ & _ & _ & Hle)|(-> & Hle & _)]; apply vc_happens_after_iff; exact Hle. }
             split.
             { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hpx_ok, Hx_own, Hw_vis; discriminate. }
             intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
             cbn [epoch_step_core] in Hst'. rewrite Hpx_ok, Hx_own, Hw_vis in Hst'; cbn [andb] in Hst'.
             injection Hst' as <-.
             set (vc' := vc_inc (prod_role rp) (rs_vc (es_roles st (prod_role rp)))).
             set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add (prod_role rp) x (es_unfenced st))) (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) vc')) x
                           (mk_slot_record (sl_writer (es_slots st x)) (epoch_pair_add (prod_role rp) (vc' (prod_role rp)) (sl_readers (es_slots st x))) (sl_proxy (es_slots st x)) OwnerNone)).
             assert (Hwr'_in : Forall (fun y => In y (pcr_stage_slots rp s)) (remove Nat.eq_dec x wr))
               by (rewrite Forall_forall in Hwr_in |- *; intros y Hy; apply in_remove in Hy as [Hy _]; exact (Hwr_in y Hy)).
             assert (Hdw_wr' : Forall (fun y => In y (remove Nat.eq_dec x wr)) dw)
               by (rewrite Forall_forall in Hdw_wr |- *; intros y Hy; apply in_in_remove; [intro E; subst y; exact (Hx_ndw Hy)|exact (Hdw_wr y Hy)]).
             destruct (prod_conv_steps_pc_props g vis (x :: dr) dw (remove Nat.eq_dec x wr) steps'
                         Hg Hcm Hsteps' Hvis_in ltac:(constructor; assumption) Hdw_in Hwr'_in Hdw_wr')
               as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt & (cpc' & Eppc' & Hcpc'_cases)).
             set (ppc' := prod_conv_steps_pc g vis (x :: dr) dw (remove Nat.eq_dec x wr) steps') in *.
             assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
             { intros r q0; unfold st1; cbn; destruct (Nat.eqb_spec r (prod_role rp)) as [->|]; [apply vc_inc_ge|lia]. }
             change (main_inv rp P st1 (set_prog p (prod_role rp) rest)).
             unfold main_inv.
             split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
             split; [exact Hpbr|].
             split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
             split; [unfold st1; cbn; rewrite Nat.eqb_refl; exact Hpq|split; [exact Hmn|]].
             exists ppc', cpcs.
             split.
             { intros s0 y Hs0 Hy Hpx; unfold st1 in Hpx; cbn [es_slots upd_slot upd_role set_unfenced] in Hpx.
               assert (Hpx0 : sl_proxy (es_slots st y) = VisGeneric) by (destruct (Nat.eqb_spec y x) as [->|]; exact Hpx).
               destruct (Hng s0 y Hs0 Hy Hpx0) as [_ Es0].
               split; [exact Hcm|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Es0]. }
             split.
             { intros r y Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin.
               apply unfenced_add_in in Hin as [[-> ->]|Hin].
               - right; split; [exact Hcm|split; [reflexivity|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Hx_in]].
               - destruct (Huf r y Hin) as [Hlt|(E1 & E2 & Hys)]; [left; exact Hlt|right; split; [exact E1|split; [exact E2|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Hys]]]. }
             split; [unfold set_prog; rewrite Nat.eqb_refl; rewrite <- Ea, <- !app_assoc; symmetry; exact Hp'_prog|split; [exact Hp'_wf|]].
             split.
             { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
               assert (Hrc : es_roles st1 c = es_roles st c) by (unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity).
               split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
               split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|]].
               split; [intros y Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; apply unfenced_add_in in Hin as [[Heq _]|Hin]; [unfold prod_role in Heq; lia|exact (Hcuf y Hin)]|].
               eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); [| |left; reflexivity].
               - intros vs Ev; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec vs x) as [->|]; [exfalso; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c x Hc Ev)) s Hs Hx_in)|reflexivity].
               - intros y Hy; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec y x) as [->|]; [exfalso; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) x Hy) s Hs Hx_in)|reflexivity]. }
             split; [intros c Hc; rewrite Hp'_tp; exact (Htp c Hc)|].
             intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
             ++ exists mbf, mbe. split; [exact Emf|split; [exact Eme|]].
                split; [exact If1|split; [exact If2|split; [exact If3|]]].
                split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
                split; [intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
                destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
                assert (Hrev_sq : rev_of (pcr_R rp) (S g) s = S q) by (rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
                assert (Hrev_q : rev_of (pcr_R rp) g s = q) by (unfold s, q; apply rev_of_at; exact HR).
                rewrite Hrev_sq in Cps, Cpe, Cprp; rewrite Hrev_q in Cpf.
                split; [intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite Cps, Cpe, Cprp, Cpf; lia|].
                split; [exact Hcvf|split; [intros ph cvc Hcv0; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv0)|apply Hvc_mono]|split; [exact Hcve|]]].
                split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
                split.
                ** rewrite Hcm, Cpf, Cprp, Cpe.
                   split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                   exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
                   split; [intros r Hr; pose proof (Rvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
                   split; [lia|split; [lia|split; [exact Rcv|split; [intros ph cvc Hcv0; eapply Nat.le_trans; [exact (Renv ph cvc Hcv0)|apply Hvc_mono]|]]]].
                   split; [intros ph cvc Hlt Hcv0 q0; eapply Nat.le_trans; [exact (Rvc ph cvc ltac:(lia) Hcv0 q0)|apply Hvc_mono]|].
                   split; [rewrite Eppc'; exact I|split; [|intros Hlt; lia]].
                   intros _. split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
                   split; [intros Hfe; lia|intros _].
                   assert (Hinv_y : forall y, In y (pcr_stage_slots rp s) ->
                     sl_owner (es_slots st1 y) = OwnerNone /\
                     (match sl_writer (es_slots st1 y) with
                      | None => ~ In y vis /\ ~ In y (remove Nat.eq_dec x wr)
                      | Some (q0, we) =>
                          (q0 = env_role rp /\ In y (pcr_raw_slots rp s) /\ ~ In y (remove Nat.eq_dec x wr) /\ sl_proxy (es_slots st1 y) = VisBoth /\
                           we <= rs_vc (es_roles st1 (prod_role rp)) (env_role rp)) \/
                          (q0 = prod_role rp /\ we <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp) /\
                           (if nat_in_list y (remove Nat.eq_dec x wr) then sl_proxy (es_slots st1 y) = VisGeneric /\ sl_readers (es_slots st1 y) = []
                            else sl_proxy (es_slots st1 y) = VisGeneric \/ sl_proxy (es_slots st1 y) = VisBoth))
                      end) /\
                     (In y vis -> sl_writer (es_slots st1 y) <> None /\ sl_proxy (es_slots st1 y) <> VisNone) /\
                     (In y (remove Nat.eq_dec x wr) -> sl_proxy (es_slots st1 y) = VisGeneric /\ sl_readers (es_slots st1 y) = [] /\
                       exists we, sl_writer (es_slots st1 y) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp)) /\
                     (forall rr re, In (rr, re) (sl_readers (es_slots st1 y)) ->
                       (rr < pcr_n_cons rp /\ re <= rs_vc (es_roles st1 (prod_role rp)) rr) \/
                       (rr = prod_role rp /\ re <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp)))).
                   { intros y Hy. destruct (Hcv y Hy) as (Oy & Wy & Vy & Wry & Rdy).
                     destruct (Nat.eq_dec y x) as [->|Hne_yx].
                     - assert (Hnx_rm : ~ In x (remove Nat.eq_dec x wr)) by (apply remove_In).
                       assert (Hnx_rmb : nat_in_list x (remove Nat.eq_dec x wr) = false)
                         by (destruct (nat_in_list x (remove Nat.eq_dec x wr)) eqn:E; [exfalso; exact (Hnx_rm (proj1 (nat_in_list_true_iff _ _) E))|reflexivity]).
                       unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [sl_owner sl_writer sl_proxy sl_readers].
                       split; [reflexivity|split; [|split; [exact Vy|split; [intros H; contradiction|]]]].
                       + destruct (sl_writer (es_slots st x)) as [[wq we]|]; [|destruct Wy; split; assumption].
                         destruct Wy as [(E1 & E2 & _ & E4 & E5)|(E1 & E2 & E3)].
                         * left; repeat split; try assumption; eapply Nat.le_trans; [exact E5|apply Hvc_mono].
                         * right; rewrite Hnx_rmb; repeat split; [exact E1|eapply Nat.le_trans; [exact E2|apply Hvc_mono]|destruct (nat_in_list x wr); [left; exact (proj1 E3)|exact E3]].
                       + intros rr re Hin; apply epoch_pair_add_in in Hin as [[-> ->]|Hin].
                         * right; split; [reflexivity|unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia].
                         * destruct (Rdy rr re Hin) as [[H1 H2]|[H1 H2]]; [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]|right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]].
                     - assert (Hrm_iff : In y (remove Nat.eq_dec x wr) <-> In y wr) by (split; [intros H; apply in_remove in H as [H _]; exact H|intros H; apply in_in_remove; [exact Hne_yx|exact H]]).
                       assert (Hrm_b : nat_in_list y (remove Nat.eq_dec x wr) = nat_in_list y wr)
                         by (destruct (nat_in_list y wr) eqn:E; [apply nat_in_list_true_iff, Hrm_iff, nat_in_list_true_iff; exact E|destruct (nat_in_list y (remove Nat.eq_dec x wr)) eqn:E2; [exfalso; assert (Ht : nat_in_list y wr = true) by (apply nat_in_list_true_iff, Hrm_iff, nat_in_list_true_iff; exact E2); congruence|reflexivity]]).
                       unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq y x) Hne_yx).
                       split; [exact Oy|split; [|split; [exact Vy|split]]].
                       + destruct (sl_writer (es_slots st y)) as [[wq we]|]; [|destruct Wy as [W1 W2]; split; [exact W1|intro H; exact (W2 (proj1 Hrm_iff H))]].
                         destruct Wy as [(E1 & E2 & E3 & E4 & E5)|(E1 & E2 & E3)].
                         * left; repeat split; try assumption; [intro H; exact (E3 (proj1 Hrm_iff H))|eapply Nat.le_trans; [exact E5|apply Hvc_mono]].
                         * right; rewrite Hrm_b; repeat split; [exact E1|eapply Nat.le_trans; [exact E2|apply Hvc_mono]|exact E3].
                       + intros Hin; apply Hrm_iff in Hin; destruct (Wry Hin) as (P1 & R1' & we & W1 & Hwe); repeat split; try assumption; exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]].
                       + intros rr re Hin; destruct (Rdy rr re Hin) as [[H1 H2]|[H1 H2]]; [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]|right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]]. }
                   rewrite Eppc'; destruct Hcpc'_cases as [(-> & Hall_wr)|(rsc0 & stps0 & ->)].
                   --- split; [reflexivity|intros y Hy; destruct (Hinv_y y Hy) as (Oy & _ & _ & Wry & _); destruct (Wry (Hall_wr y Hy)) as (P1 & R1' & W1); repeat split; assumption].
                   --- split; [reflexivity|exact Hinv_y].
                ** split. { intros c ph cvc Hc Hlt Hcv0 q0; unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); exact (Hvc1 c ph cvc Hc Hlt Hcv0 q0). }
                   split; [exact Hvc2|split; [exact Hvc3|split; [intros ph cvce Hlt Hcv0 q0; eapply Nat.le_trans; [exact (Hvc4 ph cvce ltac:(cbn [p_start_of]; rewrite Hrev_sq; rewrite Cps in Hlt; lia) Hcv0 q0)|apply Hvc_mono]|intros Hfr; rewrite Cpf, Cprp in Hfr; lia]]].
             ++ eapply stage_inv_frame with (st1 := st) (ppc1 := PConv g (PCConv vis dr dw wr [] (ConvRead x :: steps'))) (cpcs1 := cpcs);
                  try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
                  try (intros; reflexivity); try (intros c _; reflexivity);
                  try (intros c y Hc _; unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity);
                  try (intros r q0 _; apply Hvc_mono); try (intros _; rewrite Eppc'; exact I); try (intros; discriminate).
                ** intros y Hy; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec y x) as [->|]; [exfalso; exact (Hne_s (stage_slot_unique rp Hwf s0 s x Hs0 Hs Hy Hx_in))|reflexivity].
                ** destruct (Hp'_cnt s0) as [-> _]; reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & -> & _); reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & _ & -> & _); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & _ & _ & ->); unfold p_full_of; rewrite Hcm; reflexivity.
                ** intros Es0; unfold s in *; congruence.
          -- (* ConvWrite x: ActGenericWrite (prod_role rp) x *)
             injection Hpr as Erest Ea; subst a.
             destruct Hsteps as (Hx_in & Hx_ndr & Hx_ndw & Hsteps').
             pose proof (Hst s Hs) as Hsis.
             destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                               Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                               Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
             rewrite Hcm in Hmode; destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
             assert (Hprp_sq : p_raw_pass_of rp P (PConv g (PCConv vis dr dw wr [] (ConvWrite x :: steps'))) s = S q)
               by (unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpe_sq : p_exp_of rp P (PConv g (PCConv vis dr dw wr [] (ConvWrite x :: steps'))) s = S q)
               by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
             assert (Hpf_q : p_full_of rp P (PConv g (PCConv vis dr dw wr [] (ConvWrite x :: steps'))) s = q)
               by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
             rewrite Hpe_sq, Hprp_sq, Hpf_q in *.
             destruct (Req ltac:(lia)) as (B1 & B2 & B3 & B4 & B5 & _ & Bcv).
             destruct (Bcv ltac:(lia)) as [_ Hcv].
             destruct (pcr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hsl_lt).
             assert (Hx_lt : x < pcr_n_slots rp) by (rewrite Forall_forall in Hsl_lt; exact (Hsl_lt x Hx_in)).
             assert (Hawf : act_wf st (ActGenericWrite (prod_role rp) x) = true).
             { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
               rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity. }
             destruct (Hcv x Hx_in) as (Hx_own & Hx_w & _ & _ & Hx_rd).
             assert (Hx_wr : slot_writable_by (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true).
             { unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
               rewrite Hx_own; cbn [andb]; apply andb_true_intro; split.
               - destruct (sl_writer (es_slots st x)) as [[wq we]|]; [|reflexivity].
                 destruct Hx_w as [(-> & _ & _ & _ & Hle)|(-> & Hle & _)]; apply vc_happens_after_iff; exact Hle.
               - apply forallb_forall; intros [rr re] Hin.
                 destruct (Hx_rd rr re Hin) as [[_ Hle]|[-> Hle]]; apply vc_happens_after_iff; exact Hle. }
             split.
             { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hx_wr; discriminate. }
             intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
             cbn [epoch_step_core] in Hst'. rewrite Hx_wr in Hst'. injection Hst' as <-.
             set (vc' := vc_inc (prod_role rp) (rs_vc (es_roles st (prod_role rp)))).
             set (st1 := upd_slot (upd_role st (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) vc')) x
                           (mk_slot_record (Some (prod_role rp, vc' (prod_role rp))) [] VisGeneric OwnerNone)).
             assert (Hdw_wr' : Forall (fun y => In y (x :: wr)) (x :: dw))
               by (constructor; [left; reflexivity|rewrite Forall_forall in Hdw_wr |- *; intros y Hy; right; exact (Hdw_wr y Hy)]).
             destruct (prod_conv_steps_pc_props g vis dr (x :: dw) (x :: wr) steps'
                         Hg Hcm Hsteps' Hvis_in Hdr_in ltac:(constructor; assumption) ltac:(constructor; assumption) Hdw_wr')
               as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt & (cpc' & Eppc' & Hcpc'_cases)).
             set (ppc' := prod_conv_steps_pc g vis dr (x :: dw) (x :: wr) steps') in *.
             assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0)
               by (intros r q0; unfold st1; cbn; destruct (Nat.eqb_spec r (prod_role rp)) as [->|]; [apply vc_inc_ge|lia]).
             change (main_inv rp P st1 (set_prog p (prod_role rp) rest)).
             unfold main_inv.
             split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
             split; [exact Hpbr|].
             split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
             split; [unfold st1; cbn; rewrite Nat.eqb_refl; exact Hpq|split; [exact Hmn|]].
             exists ppc', cpcs.
             split.
             { intros s0 y Hs0 Hy Hpx; unfold st1 in Hpx; cbn [es_slots upd_slot upd_role] in Hpx.
               destruct (Nat.eqb_spec y x) as [->|Hne_yx].
               - assert (Es0 : s0 = s) by (eapply stage_slot_unique; eassumption); subst s0.
                 split; [exact Hcm|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; reflexivity].
               - destruct (Hng s0 y Hs0 Hy Hpx) as [_ Es0].
                 split; [exact Hcm|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Es0]. }
             split.
             { intros r y Hin; destruct (Huf r y Hin) as [Hlt|(E1 & E2 & Hys)]; [left; exact Hlt|right; split; [exact E1|split; [exact E2|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Hys]]]. }
             split; [unfold set_prog; rewrite Nat.eqb_refl; rewrite <- Ea, <- !app_assoc; symmetry; exact Hp'_prog|split; [exact Hp'_wf|]].
             split.
             { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
               assert (Hrc : es_roles st1 c = es_roles st c) by (unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity).
               split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
               split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|split; [exact Hcuf|]]].
               eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); [| |left; reflexivity].
               - intros vs Ev; unfold st1; cbn [es_slots upd_slot upd_role]; destruct (Nat.eqb_spec vs x) as [->|]; [exfalso; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c x Hc Ev)) s Hs Hx_in)|reflexivity].
               - intros y Hy; unfold st1; cbn [es_slots upd_slot upd_role]; destruct (Nat.eqb_spec y x) as [->|]; [exfalso; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) x Hy) s Hs Hx_in)|reflexivity]. }
             split; [intros c Hc; rewrite Hp'_tp; exact (Htp c Hc)|].
             intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
             ++ exists mbf, mbe. split; [exact Emf|split; [exact Eme|]].
                split; [exact If1|split; [exact If2|split; [exact If3|]]].
                split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
                split; [intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
                destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
                assert (Hrev_sq : rev_of (pcr_R rp) (S g) s = S q) by (rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
                assert (Hrev_q : rev_of (pcr_R rp) g s = q) by (unfold s, q; apply rev_of_at; exact HR).
                rewrite Hrev_sq in Cps, Cpe, Cprp; rewrite Hrev_q in Cpf.
                split; [intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite Cps, Cpe, Cprp, Cpf; lia|].
                split; [exact Hcvf|split; [intros ph cvc Hcv0; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv0)|apply Hvc_mono]|split; [exact Hcve|]]].
                split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
                split.
                ** rewrite Hcm, Cpf, Cprp, Cpe.
                   split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                   exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
                   split; [intros r Hr; pose proof (Rvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
                   split; [lia|split; [lia|split; [exact Rcv|split; [intros ph cvc Hcv0; eapply Nat.le_trans; [exact (Renv ph cvc Hcv0)|apply Hvc_mono]|]]]].
                   split; [intros ph cvc Hlt Hcv0 q0; eapply Nat.le_trans; [exact (Rvc ph cvc ltac:(lia) Hcv0 q0)|apply Hvc_mono]|].
                   split; [rewrite Eppc'; exact I|split; [|intros Hlt; lia]].
                   intros _. split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
                   split; [intros Hfe; lia|intros _].
                   assert (Hinv_y : forall y, In y (pcr_stage_slots rp s) ->
                     sl_owner (es_slots st1 y) = OwnerNone /\
                     (match sl_writer (es_slots st1 y) with
                      | None => ~ In y vis /\ ~ In y (x :: wr)
                      | Some (q0, we) =>
                          (q0 = env_role rp /\ In y (pcr_raw_slots rp s) /\ ~ In y (x :: wr) /\ sl_proxy (es_slots st1 y) = VisBoth /\
                           we <= rs_vc (es_roles st1 (prod_role rp)) (env_role rp)) \/
                          (q0 = prod_role rp /\ we <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp) /\
                           (if nat_in_list y (x :: wr) then sl_proxy (es_slots st1 y) = VisGeneric /\ sl_readers (es_slots st1 y) = []
                            else sl_proxy (es_slots st1 y) = VisGeneric \/ sl_proxy (es_slots st1 y) = VisBoth))
                      end) /\
                     (In y vis -> sl_writer (es_slots st1 y) <> None /\ sl_proxy (es_slots st1 y) <> VisNone) /\
                     (In y (x :: wr) -> sl_proxy (es_slots st1 y) = VisGeneric /\ sl_readers (es_slots st1 y) = [] /\
                       exists we, sl_writer (es_slots st1 y) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp)) /\
                     (forall rr re, In (rr, re) (sl_readers (es_slots st1 y)) ->
                       (rr < pcr_n_cons rp /\ re <= rs_vc (es_roles st1 (prod_role rp)) rr) \/
                       (rr = prod_role rp /\ re <= rs_vc (es_roles st1 (prod_role rp)) (prod_role rp)))).
                   { intros y Hy. destruct (Hcv y Hy) as (Oy & Wy & Vy & Wry & Rdy).
                     destruct (Nat.eq_dec y x) as [->|Hne_yx].
                     - unfold st1; cbn [es_slots upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [sl_owner sl_writer sl_proxy sl_readers].
                       split; [reflexivity|split; [|split; [intros _; split; discriminate|split; [intros _; repeat split; exists (vc' (prod_role rp)); split; [reflexivity|unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia]|intros rr re []]]]].
                       right; rewrite (proj2 (nat_in_list_true_iff x (x :: wr)) (or_introl eq_refl)); split; [reflexivity|split; [unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia|split; reflexivity]].
                     - assert (Hnb : nat_in_list y (x :: wr) = nat_in_list y wr) by (unfold nat_in_list; cbn; rewrite (proj2 (Nat.eqb_neq y x) Hne_yx); reflexivity).
                       unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq y x) Hne_yx).
                       split; [exact Oy|split; [|split; [exact Vy|split]]].
                       + destruct (sl_writer (es_slots st y)) as [[wq we]|]; [|destruct Wy; split; [assumption|intros [|]; congruence]].
                         destruct Wy as [(E1 & E2 & E3 & E4 & E5)|(E1 & E2 & E3)].
                         * left; repeat split; try assumption; [intros [|]; congruence|eapply Nat.le_trans; [exact E5|apply Hvc_mono]].
                         * right; rewrite Hnb; repeat split; [exact E1|eapply Nat.le_trans; [exact E2|apply Hvc_mono]|exact E3].
                       + intros [E|Hin]; [congruence|destruct (Wry Hin) as (P1 & R1' & we & W1 & Hwe); repeat split; try assumption; exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]]].
                       + intros rr re Hin; destruct (Rdy rr re Hin) as [[H1 H2]|[H1 H2]]; [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]|right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]]. }
                   rewrite Eppc'; destruct Hcpc'_cases as [(-> & Hall_wr)|(rsc0 & stps0 & ->)].
                   --- split; [reflexivity|intros y Hy; destruct (Hinv_y y Hy) as (Oy & _ & _ & Wry & _); destruct (Wry (Hall_wr y Hy)) as (P1 & R1' & W1); repeat split; assumption].
                   --- split; [reflexivity|exact Hinv_y].
                ** split. { intros c ph cvc Hc Hlt Hcv0 q0; unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); exact (Hvc1 c ph cvc Hc Hlt Hcv0 q0). }
                   split; [exact Hvc2|split; [exact Hvc3|split; [intros ph cvce Hlt Hcv0 q0; eapply Nat.le_trans; [exact (Hvc4 ph cvce ltac:(cbn [p_start_of]; rewrite Hrev_sq; rewrite Cps in Hlt; lia) Hcv0 q0)|apply Hvc_mono]|intros Hfr; rewrite Cpf, Cprp in Hfr; lia]]].
             ++ eapply stage_inv_frame with (st1 := st) (ppc1 := PConv g (PCConv vis dr dw wr [] (ConvWrite x :: steps'))) (cpcs1 := cpcs);
                  try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
                  try (intros; reflexivity); try (intros c _; reflexivity);
                  try (intros c y Hc _; unfold st1; cbn; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) ltac:(unfold prod_role; lia)); reflexivity);
                  try (intros r q0 _; apply Hvc_mono); try (intros _; rewrite Eppc'; exact I); try (intros; discriminate).
                ** intros y Hy; unfold st1; cbn [es_slots upd_slot upd_role]; destruct (Nat.eqb_spec y x) as [->|]; [exfalso; exact (Hne_s (stage_slot_unique rp Hwf s0 s x Hs0 Hs Hy Hx_in))|reflexivity].
                ** destruct (Hp'_cnt s0) as [-> _]; reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & -> & _); reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & _ & -> & _); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
                ** destruct (Hp'_cnt s0) as (_ & _ & _ & ->); unfold p_full_of; rewrite Hcm; reflexivity.
                ** intros Es0; unfold s in *; congruence.
          -- (* ConvBar: ActBarSync has act_role = None *)
             injection Hpr as Ea _; subst a; discriminate.
        * (* rem_sc = a1 :: rem_sc: scalar step in PCConv *)
          cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem]; injection Hpr as Erest Ea; subst a1.
          destruct (sc_step_ok rp Hwf st (prod_role rp) a Hnr Hth Hpr_lt Ha)
            as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & _).
          { intros rg _; destruct Hpq as (Q1 & _ & Q3 & _); apply reg_in_flight_nil; assumption. }
          split.
          { unfold epoch_step_outcome; rewrite Hawf; rewrite epoch_step_unfold_wf in Hst1 by exact Hawf; destruct a; try discriminate; cbn in *; rewrite Hst1; discriminate. }
          intros st' Hst'; rewrite Hst1 in Hst'; injection Hst' as <-.
          set (ppc' := match rem_sc with
                       | [] => prod_conv_steps_pc g vis dr dw wr steps
                       | _ :: _ => PConv g (PCConv vis dr dw wr rem_sc steps)
                       end).
          assert (Hppc'_eq : rest = prod_pc_prog rp P ppc' /\ prod_pc_wf rp P ppc' /\ prod_is_tail_post rp ppc' = false /\
            (forall s0, p_start_of rp P ppc' s0 = rev_of (pcr_R rp) (S g) s0 /\
                        p_exp_of rp P ppc' s0 = rev_of (pcr_R rp) (S g) s0 /\
                        p_raw_pass_of rp P ppc' s0 = rev_of (pcr_R rp) (S g) s0 /\
                        p_full_of rp P ppc' s0 = rev_of (pcr_R rp) g s0) /\
            (exists cpc', ppc' = PConv g cpc' /\
              ((cpc' = PCFence /\ forall x, In x (pcr_stage_slots rp s) -> In x wr) \/
               exists rsc0 stps0, cpc' = PCConv vis dr dw wr rsc0 stps0))).
          { unfold ppc'; destruct rem_sc as [|b rem_sc'].
            - destruct (prod_conv_steps_pc_props g vis dr dw wr steps Hg Hcm Hsteps Hvis_in Hdr_in Hdw_in Hwr_in Hdw_wr) as (P1 & P2 & P3 & P4 & P5).
              cbn [app] in Ea; split; [rewrite <- Ea, <- !app_assoc; symmetry; exact P1|split; [exact P2|split; [exact P3|split; [exact P4|exact P5]]]].
            - cbn [prod_pc_prog prod_pc_wf prod_is_tail_post p_start_of p_exp_of] in *.
              split; [rewrite <- Ea; reflexivity|split; [split; [exact Hg|split; [exact Hcm|split; [exact Hrem|split; [discriminate|split; [exact Hsteps|repeat split; assumption]]]]]|split; [reflexivity|split; [intros s0; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split|exists (PCConv vis dr dw wr (b :: rem_sc') steps); split; [reflexivity|right; eexists _, _; reflexivity]]]]]. }
          destruct Hppc'_eq as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt & (cpc' & Eppc' & Hcpc'_cases)).
          unfold main_inv.
          split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
          split; [intro Ec; rewrite E6; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
          split; [destruct (E9 (prod_role rp)) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; exact Hpq|].
          split; [intros m Hm; rewrite E5; apply Hmn; exact Hm|].
          exists ppc', cpcs.
          split. { intros s0 y Hs0 Hy Hpx; rewrite E4 in Hpx; destruct (Hng s0 y Hs0 Hy Hpx) as [_ Es0]; split; [exact Hcm|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Es0]. }
          split. { intros r y Hin; rewrite E8 in Hin; destruct (Huf r y Hin) as [Hlt|(Ec & Er & Hy)]; [left; exact Hlt|right; split; [exact Ec|split; [exact Er|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Hy]]]. }
          split; [unfold set_prog; rewrite Nat.eqb_refl; exact Hp'_prog|split; [exact Hp'_wf|]].
          split.
          { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
            assert (Hrc : es_roles st1 c = es_roles st c) by (apply E10; unfold prod_role; lia).
            split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
            split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|split; [intros y Hin; rewrite E8 in Hin; exact (Hcuf y Hin)|]]].
            eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (intros; rewrite E4; reflexivity); try (rewrite E6; reflexivity); try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; exact E7. }
          split; [intros c Hc; rewrite Hp'_tp; exact (Htp c Hc)|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- pose proof (Hst s Hs) as Hsis.
             destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                               Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                               Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
             rewrite Hcm in Hmode; destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
             exists mbf, mbe. rewrite E5. split; [exact Emf|split; [exact Eme|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split; [intros r Hr; destruct (E9 r) as [Ev _]; rewrite Ev; exact (Hvis r Hr)|].
             destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
             split; [intros c Hc; specialize (Hch c Hc); rewrite Cps, Cpe, Cprp, Cpf; unfold p_raw_pass_of, p_full_of in Hch; rewrite Hcm in Hch; exact Hch|].
             split; [exact Hcvf|split; [destruct (E9 (env_role rp)) as [Ev _]; rewrite Ev; exact Henvf|split; [exact Hcve|]]].
             split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
             split.
             ++ rewrite Hcm, Cpf, Cprp, Cpe; unfold p_raw_pass_of, p_full_of in *; rewrite Hcm in *.
                split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
                exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
                split; [intros r Hr; destruct (E9 r) as [Ev _]; rewrite Ev; exact (Rvis r Hr)|].
                split; [exact Rle1|split; [exact Rle2|split; [exact Rcv|split; [destruct (E9 (env_role rp)) as [Ev _]; rewrite Ev; exact Renv|]]]].
                split; [destruct (E9 (prod_role rp)) as [Ev _]; rewrite Ev; exact Rvc|].
                split; [rewrite Eppc'; exact I|split; [|intros Hlt; lia]].
                intros Heq; destruct (Req Heq) as (B1 & B2 & B3 & B4 & B5 & Bcl & Bcv).
                split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
                split; [intros Hfe; rewrite Efp, Heq in Hfe; rewrite rev_of_succ, Nat.eqb_refl in Hfe by assumption; lia|intros Hfl].
                destruct (Bcv Hfl) as [_ Hcv]. rewrite Eppc'; destruct Hcpc'_cases as [(-> & Hall_wr)|(rsc0 & stps0 & ->)].
                ** split; [reflexivity|intros y Hy; rewrite E4; destruct (E9 (prod_role rp)) as [Ev _]; rewrite Ev; destruct (Hcv y Hy) as (Oy & _ & _ & Wry & _); destruct (Wry (Hall_wr y Hy)) as (P1 & R1' & W1); repeat split; assumption].
                ** split; [reflexivity|intros y Hy; rewrite E4; destruct (E9 (prod_role rp)) as [Ev _]; rewrite Ev; exact (Hcv y Hy)].
             ++ split; [intros c ph cvc Hc Hlt Hcv q0; destruct (E9 c) as [Ev _]; rewrite Ev; exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|].
                split; [exact Hvc2|split; [exact Hvc3|split; [intros ph cvce Hlt Hcv q0; destruct (E9 (prod_role rp)) as [Ev _]; rewrite Ev; rewrite Cps in Hlt; exact (Hvc4 ph cvce Hlt Hcv q0)|intros Hfr; rewrite Cpf, Cprp in Hfr; rewrite rev_of_succ, Nat.eqb_refl in Hfr by assumption; lia]]].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := PConv g (PCConv vis dr dw wr (a :: rem_sc) steps)) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try exact Hpwf0; try exact (Hst s0 Hs0);
               try (intros; rewrite E5; reflexivity); try (intros y _; rewrite E4; reflexivity);
               try (intros c y Hc _; rewrite E10 by (unfold prod_role; lia); reflexivity);
               try (intros r q0 _; destruct (E9 r) as [Ev _]; rewrite Ev; lia);
               try (intros c _; reflexivity); try (intros _; rewrite Eppc'; exact I); try (intros; discriminate).
             ++ exact (proj1 (Hp'_cnt s0)).
             ++ exact (proj1 (proj2 (Hp'_cnt s0))).
             ++ rewrite (proj1 (proj2 (proj2 (Hp'_cnt s0)))); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
             ++ rewrite (proj2 (proj2 (proj2 (Hp'_cnt s0)))); unfold p_full_of; rewrite Hcm; reflexivity.
             ++ intros Es0; unfold s in *; congruence.
      + (* PCFence: ActFenceProxyAsync (prod_role rp) false *)
        injection Hpr as Erest Ea; subst a rest.
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmode & _).
        rewrite Hcm in Hmode; destruct Hmode as (Efp & _ & _ & _ & _ & _ & mbr & _ & _ & _ & _ & _ & Rle1 & Rle2 & _ & _ & _ & _ & Req & _).
        assert (Hprp_sq : p_raw_pass_of rp P (PConv g PCFence) s = S q)
          by (unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hpe_sq : p_exp_of rp P (PConv g PCFence) s = S q)
          by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hpf_q : p_full_of rp P (PConv g PCFence) s = q)
          by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
        destruct (Req ltac:(lia)) as (_ & _ & _ & _ & _ & _ & Bcv).
        destruct (Bcv ltac:(lia)) as [_ Hcv].
        eapply prod_step_conv_fence with (ppc := PConv g PCFence) (g := g); try eassumption; try exact I; try reflexivity.
        * intros s0; unfold p_raw_pass_of, p_full_of; rewrite Hcm; repeat split.
      + (* PCArrFull: ActMbarArrive (prod_role rp) (m_full s) 1 false *)
        injection Hpr as Erest Ea; subst a rest.
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        rewrite Hcm in Hmode; destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
        assert (Hprp_sq : p_raw_pass_of rp P (PConv g PCArrFull) s = S q)
          by (unfold p_raw_pass_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hpe_sq : p_exp_of rp P (PConv g PCArrFull) s = S q)
          by (cbn; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
        assert (Hpf_q : p_full_of rp P (PConv g PCArrFull) s = q)
          by (unfold p_full_of; rewrite Hcm; cbn; unfold s, q; apply rev_of_at; exact HR).
        rewrite Hpe_sq, Hprp_sq, Hpf_q in *.
        destruct (Req ltac:(lia)) as (B1 & B2 & B3 & B4 & B5 & _ & Bcv).
        destruct (Bcv ltac:(lia)) as [_ Hcv].
        assert (Hawf : act_wf st (ActMbarArrive (prod_role rp) (m_full s) 1 false) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt. }
        assert (Hvis_f : mbar_visible_to (rs_vc (es_roles st (prod_role rp))) (prod_role rp) mbf = true)
          by (apply mbar_vis_of_bounds; [exact If2|exact If3|exact (proj1 (Hvis (prod_role rp) Hpr_lt))]).
        assert (Hth_p : es_role_threads st (prod_role rp) * 1 = pcr_prod_threads rp)
          by (rewrite Hth; unfold pc_threads, prod_role; rewrite Nat.ltb_irrefl; lia).
        pose proof (pcr_Hprod_pos rp Hwf) as Hpp_pos.
        assert (Harr_eq : mb_init_arrivals mbf = pcr_prod_threads rp) by (rewrite If1; unfold m_full_arrivals; rewrite Hcm; reflexivity).
        assert (Hdel_nz : negb (es_role_threads st (prod_role rp) * 1 =? 0) = true) by (rewrite Hth_p; apply negb_true_iff, Nat.eqb_neq; lia).
        assert (Harr_le : (mb_arrived mbf + es_role_threads st (prod_role rp) * 1 <=? mb_init_arrivals mbf) = true) by (rewrite F1, Hth_p, Harr_eq; apply Nat.leb_le; lia).
        split.
        { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emf, Hdel_nz, Hvis_f, Harr_le; discriminate. }
        intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
        cbn [epoch_step_core] in Hst'. rewrite Emf, Hdel_nz, Hvis_f, Harr_le in Hst'; cbn [andb] in Hst'.
        unfold mbar_maybe_complete in Hst'; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase_slots] in Hst'.
        assert (Hcond : (mb_arrived mbf + es_role_threads st (prod_role rp) * 1 =? mb_init_arrivals mbf) &&
                        (mb_pending_tx mbf =? 0) && (mb_completed_tmas mbf =? mb_issued_tmas mbf) = true)
          by (rewrite F1, F2, F3, F4, Hth_p, Harr_eq, Nat.add_0_l, Nat.eqb_refl; reflexivity).
        rewrite Hcond, F5 in Hst'; cbv iota in Hst'; cbn [fold_left] in Hst'.
        injection Hst' as <-.
        set (env_r := role_env st).
        set (env_e := S (rs_vc (es_roles st env_r) env_r)).
        set (cvc_new := vc_set env_r env_e (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st (prod_role rp))))).
        set (mb' := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (S (mb_phase mbf)) 0 0 0 0 vc_empty []
                      (fun p' => if p' =? mb_phase mbf then Some cvc_new else mb_completed_vcs mbf p')).
        set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (m_full s) mb').
        assert (Henv_eq : env_r = env_role rp) by (unfold env_r, role_env, env_role; exact Hnr).
        assert (Hroles_user : forall r, r < n_roles rp -> es_roles st1 r = es_roles st r).
        { intros r Hr; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r env_r) ltac:(rewrite Henv_eq; unfold env_role; lia)); reflexivity. }
        destruct Hpok as (_ & _ & Hpr_ok & _). destruct (Hpr_ok g Hg) as (_ & _ & _ & _ & _ & Hpost_sc).
        destruct (prod_post_pc_props g (ppc_post (pcp_prod P g)) Hg Hpost_sc) as (P1 & P2 & P3 & P4 & P5 & P6).
        set (ppc' := prod_post_pc rp P g (ppc_post (pcp_prod P g))) in *.
        change (main_inv rp P st1 (set_prog p (prod_role rp) (ppc_post (pcp_prod P g) ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp)))).
        unfold main_inv.
        split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
        split; [exact Hpbr|].
        split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r (prod_role rp)); [unfold prod_role, n_roles in *; lia|apply Hhi; exact Hr]|].
        split; [rewrite Hroles_user by exact Hpr_lt; exact Hpq|].
        split; [intros m Hm; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec m (m_full s)) as [->|]; [destruct (Hm s Hs); congruence|apply Hmn; exact Hm]|].
        exists ppc', cpcs.
        split; [intros s0 y Hs0 Hy Hpx; destruct (Hng s0 y Hs0 Hy Hpx) as [_ Hf]; destruct Hf|].
        split; [intros r y Hin; destruct (Huf r y Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|destruct Hf]|].
        split; [unfold set_prog; rewrite Nat.eqb_refl; symmetry; exact P1|split; [exact P2|]].
        split.
        { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
          assert (Hrc : es_roles st1 c = es_roles st c) by (apply Hroles_user; unfold n_roles; lia).
          split; [unfold set_prog; destruct (Nat.eqb_spec c (prod_role rp)); [unfold prod_role in *; lia|exact Hp]|].
          split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|split; [exact Hcuf|]]].
          eapply cons_priv_ok_frame with (st1 := st); try eassumption; try reflexivity; try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); left; reflexivity. }
        split; [intros c Hc; rewrite P4; exact (Htp c Hc)|].
        intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
        * exists mb', mbe. unfold st1; cbn [es_mbars upd_mbar upd_role].
          rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (m_empty rp s) (m_full s)) ltac:(unfold m_full, m_empty; lia)), Eme.
          split; [reflexivity|split; [reflexivity|]].
          unfold mb'; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [exact If1|split; [exact If2|split; [exact If3|]]].
          split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
          split; [intros r Hr; rewrite Hroles_user by exact Hr; exact (Hvis r Hr)|].
          destruct (P3 s) as (Cps & Cpe & Cprp & Cpf).
          assert (Hrev_sq : rev_of (pcr_R rp) (S g) s = S q) by (rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity).
          rewrite Hrev_sq in Cps, Cpe, Cprp, Cpf.
          split; [intros c Hc; destruct (Hch c Hc); rewrite Cps, Cpe, Cprp, Cpf; lia|].
          split; [intros ph Hph; destruct (Nat.eqb_spec ph (mb_phase mbf)) as [->|]; [eexists; reflexivity|apply Hcvf; lia]|].
          split.
          { intros ph cvc Hcv0; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_set_same.
            destruct (Nat.eqb_spec ph (mb_phase mbf)) as [->|]; [injection Hcv0 as <-; unfold cvc_new; rewrite vc_set_same; lia|pose proof (Henvf ph cvc Hcv0); rewrite <- Henv_eq in *; unfold env_e; lia]. }
          split; [exact Hcve|split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]]].
          split.
          -- rewrite Hcm, Cpf, Cprp, Cpe.
             split; [lia|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
             exists mbr; rewrite (proj2 (Nat.eqb_neq (m_raw rp s) (m_full s)) ltac:(unfold m_raw, m_full; lia)); split; [exact Emr|].
             split; [exact R1|split; [exact R2|split; [exact R3|]]].
             split; [intros r Hr; rewrite Hroles_user by exact Hr; exact (Rvis r Hr)|].
             split; [lia|split; [lia|split; [exact Rcv|]]].
             split.
             { intros ph cvc Hcv0; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_set_same.
               pose proof (Renv ph cvc Hcv0); rewrite <- Henv_eq in *; unfold env_e; lia. }
             split; [intros ph cvc Hlt Hcv0 q0; rewrite Hroles_user by exact Hpr_lt; exact (Rvc ph cvc ltac:(lia) Hcv0 q0)|].
             split; [destruct ppc'; try contradiction; exact I|split; [|intros Hlt; lia]].
             intros _. split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
             split; [|intros Hlt; lia].
             intros _ x Hx; destruct (Hcv x Hx) as (O & Px & Rd & we & W & Hwe).
             cbn [es_slots upd_mbar upd_role].
             split.
             { rewrite O; cbn [owner_eq_wgmma]; intros c Hc; rewrite Hroles_user by (unfold n_roles; lia);
               destruct (Hcs c Hc) as (_ & Hcwf & Hcq & _); destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); eapply cons_wgq_in_active_stage; try eassumption; lia. }
             split; [intros Hz; discriminate|].
             intros ph0 Eph0; injection Eph0 as <-; split; [exact Px|].
             exists we, cvc_new; unfold full_writer, mb'; cbn [mb_completed_vcs]; rewrite Hcm, Nat.eqb_refl; split; [exact W|split; [reflexivity|]].
             unfold cvc_new; rewrite vc_set_other by (rewrite Henv_eq; unfold prod_role, env_role, n_roles; lia); eapply Nat.le_trans; [exact Hwe|apply vc_join_ge_r].
          -- split.
             { intros c ph cvc Hc Hlt Hcv0 q0; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbf)) ltac:(lia)) in Hcv0;
               rewrite Hroles_user by (unfold n_roles; lia); exact (Hvc1 c ph cvc Hc Hlt Hcv0 q0). }
             split. { intros ph cvc Hlt Hcv0; destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbf)) ltac:(lia)) in Hcv0; exact (Hvc2 ph cvc Hlt Hcv0). }
             split. { intros c ph cvc Hc He Hca Hcv0 q0; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); lia. }
             split. { intros ph cvce Hlt Hcv0 q0; rewrite Hroles_user by exact Hpr_lt; rewrite Cps in Hlt; exact (Hvc4 ph cvce ltac:(cbn [p_start_of]; rewrite Hrev_sq; lia) Hcv0 q0). }
             intros _ x rr re Hx Hin; destruct (Hcv x Hx) as (_ & _ & Rd & _); unfold st1 in Hin; cbn [es_slots upd_mbar upd_role] in Hin; rewrite Rd in Hin; destruct Hin.
        * eapply stage_inv_frame with (st1 := st) (ppc1 := PConv g PCArrFull) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try (repeat split; assumption); try exact (Hst s0 Hs0);
            try (intros; reflexivity); try (intros c _; reflexivity); try (intros; discriminate).
          -- unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_full s0) (m_full s)); [unfold m_full in *; lia|reflexivity].
          -- unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_empty rp s0) (m_full s)); [unfold m_full, m_empty in *; lia|reflexivity].
          -- intros _; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_raw rp s0) (m_full s)); [unfold m_raw, m_full in *; lia|reflexivity].
          -- intros c x Hc _; rewrite Hroles_user by (unfold n_roles; lia); reflexivity.
          -- intros r q0 Hr; destruct (Nat.eq_dec r env_r) as [->|Hne].
             ++ unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; destruct (Nat.eqb_spec q0 env_r) as [->|]; [unfold env_e; lia|lia].
             ++ rewrite Hroles_user by (rewrite Henv_eq in Hne; unfold env_role in Hne; lia); lia.
          -- exact (proj1 (P3 s0)).
          -- exact (proj1 (proj2 (P3 s0))).
          -- rewrite (proj1 (proj2 (proj2 (P3 s0)))); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
          -- rewrite (proj2 (proj2 (proj2 (P3 s0)))); unfold p_full_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
          -- intros _; destruct ppc'; try contradiction; exact I.
          -- intros Es0; unfold s in *; congruence.
    - (* PPost *)
      destruct Hpwf as (Hg & Hne & Hsc). destruct rem as [|a1 rem]; [congruence|].
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem]; cbn [app] in Hpr.
      injection Hpr as Erest Ea; subst a1 rest.
      destruct (prod_post_pc_props g rem Hg Hrem) as (P1 & P2 & P3 & P4 & P5 & P6).
      eapply main_inv_step_sc_prod with (ppc := PPost g (a :: rem)) (ppc' := prod_post_pc rp P g rem); try eassumption;
        try (symmetry; exact P1); try exact P4.
      + intros s x Hs Hx Hpx; destruct (Hng s x Hs Hx Hpx) as [_ Hf]; destruct Hf.
      + intros r x Hin; destruct (Huf r x Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|destruct Hf].
      + intros s; destruct (P3 s) as (A1 & A2 & A3 & A4); split; [exact A1|split; [exact A2|split; [rewrite A3; unfold p_raw_pass_of; destruct (pcr_conv_mode rp); reflexivity|rewrite A4; unfold p_full_of; destruct (pcr_conv_mode rp); reflexivity]]].
      + intros s; split; [intros _; destruct (prod_post_pc rp P g rem); try contradiction; exact I|split; [intros; discriminate|exact I]].
    - (* PTailPre *)
      destruct Hpwf as [Htb Hsc]. destruct rem as [|a1 rem]; cbn [app] in Hpr; [injection Hpr as Ea _; subst a; discriminate|].
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
      injection Hpr as Erest Ea; subst a1 rest.
      eapply main_inv_step_sc_prod with (ppc := PTailPre (a :: rem)) (ppc' := PTailPre rem); try eassumption;
        try reflexivity; try (split; assumption);
        try (solve [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]);
        intros s; repeat split; try (intros; exact I); intros; discriminate.
    - (* PTailPost *)
      destruct rem as [|a1 rem]; [discriminate|].
      cbn [forallb] in Hpwf; apply andb_prop in Hpwf as [Ha Hrem].
      injection Hpr as Erest Ea; subst a1 rest.
      eapply main_inv_step_sc_prod with (ppc := PTailPost (a :: rem)) (ppc' := PTailPost rem); try eassumption;
        try reflexivity; try exact Hrem;
        try (solve [intros s; unfold p_raw_pass_of, p_full_of; destruct (pcr_conv_mode rp); repeat split]);
        intros s; repeat split; try (intros; exact I); intros; discriminate.
  Qed.

  (** ** Environment TMA completion in [main_inv] *)

  Lemma mbar_tma_fold_slots : forall st1 m_id ph env_r env_e l,
    (forall x, In x l -> sl_owner (es_slots st1 x) = OwnerTma m_id ph ->
      es_slots (fold_left (fun acc s0 =>
        let sl := es_slots acc s0 in
        match sl_owner sl with
        | OwnerTma m' p' =>
            if (m' =? m_id) && (p' =? ph)
            then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
            else acc
        | _ => acc
        end) l st1) x = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) /\
    (forall x, sl_owner (es_slots st1 x) <> OwnerTma m_id ph ->
      es_slots (fold_left (fun acc s0 =>
        let sl := es_slots acc s0 in
        match sl_owner sl with
        | OwnerTma m' p' =>
            if (m' =? m_id) && (p' =? ph)
            then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
            else acc
        | _ => acc
        end) l st1) x = es_slots st1 x).
  Proof.
    intros st1 m_id ph env_r env_e l.
    set (f := fun (acc : epoch_state) (s0 : slot_id) =>
      let sl := es_slots acc s0 in
      match sl_owner sl with
      | OwnerTma m' p' =>
          if (m' =? m_id) && (p' =? ph)
          then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
          else acc
      | _ => acc
      end).
    assert (Hstep_other : forall acc s0 x, x <> s0 -> es_slots (f acc s0) x = es_slots acc x).
    { intros acc s0 x Hne; unfold f; destruct (sl_owner (es_slots acc s0)) as [|?|m0 p0|?|?|?]; try reflexivity.
      destruct ((m0 =? m_id) && (p0 =? ph)); [cbn; rewrite (proj2 (Nat.eqb_neq x s0) Hne); reflexivity|reflexivity]. }
    assert (Hstep_not : forall acc s0 x, sl_owner (es_slots acc x) <> OwnerTma m_id ph ->
      es_slots (f acc s0) x = es_slots acc x).
    { intros acc s0 x Hno; destruct (Nat.eq_dec x s0) as [->|Hne]; [|apply Hstep_other; exact Hne].
      unfold f; destruct (sl_owner (es_slots acc s0)) as [|?|m0 p0|?|?|?] eqn:Eo; try reflexivity.
      destruct (Nat.eqb_spec m0 m_id) as [->|]; [destruct (Nat.eqb_spec p0 ph) as [->|]; [contradiction|cbn; reflexivity]|cbn; reflexivity]. }
    assert (Hstep_eq : forall acc s0, sl_owner (es_slots acc s0) = OwnerTma m_id ph ->
      es_slots (f acc s0) s0 = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone).
    { intros acc s0 Ho; unfold f; rewrite Ho, !Nat.eqb_refl; cbn; rewrite Nat.eqb_refl; reflexivity. }
    assert (Hfold_not : forall l0 acc x, sl_owner (es_slots acc x) <> OwnerTma m_id ph ->
      es_slots (fold_left f l0 acc) x = es_slots acc x).
    { induction l0 as [|z l0 IH]; intros acc x Hno; [reflexivity|cbn [fold_left]].
      rewrite IH; [apply Hstep_not; exact Hno|rewrite Hstep_not by exact Hno; exact Hno]. }
    assert (Hfold_in : forall l0 acc x, In x l0 -> sl_owner (es_slots acc x) = OwnerTma m_id ph ->
      es_slots (fold_left f l0 acc) x = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone).
    { induction l0 as [|z l0 IH]; intros acc x Hin Ho; [destruct Hin|cbn [fold_left]].
      destruct (Nat.eq_dec x z) as [->|Hne].
      - rewrite Hfold_not; [apply Hstep_eq; exact Ho|rewrite Hstep_eq by exact Ho; cbn; discriminate].
      - destruct Hin as [|Hin]; [congruence|apply IH; [exact Hin|rewrite Hstep_other by exact Hne; exact Ho]]. }
    split; [intros x Hin Ho; apply Hfold_in; assumption|intros x Hno; apply Hfold_not; exact Hno].
  Qed.

  Lemma stage_not_tma_owner_of_other : forall st ppc cpcs s0 s x ph,
    s0 < pcr_R rp -> s < pcr_R rp -> s0 <> s ->
    stage_inv rp P st ppc cpcs s0 ->
    In x (pcr_stage_slots rp s0) ->
    sl_owner (es_slots st x) <> OwnerTma (m_tma rp s) ph.
  Proof.
    intros st ppc cpcs s0 s x ph Hs0 Hs Hne Hsi Hx.
    destruct Hsi as (mbf0 & mbe0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hch0 & _ & _ & _ & _ & _ & _ & _ & _ & Hmode0 & _).
    destruct (pcr_conv_mode rp) eqn:Ecm.
    - destruct Hmode0 as (Efp0 & _ & _ & _ & _ & _ & mbr0 & _ & _ & _ & _ & _ & _ & Rle2 & _ & _ & _ & _ & Req0 & Rlt0).
      destruct (Nat.eq_dec (mb_phase mbr0) (p_exp_of rp P ppc s0)) as [Heq0|Hne0].
      + destruct (Req0 Heq0) as (_ & _ & _ & _ & _ & Bcl0 & Bcv0).
        destruct (Nat.eq_dec (mb_phase mbf0) (mb_phase mbr0)) as [Hfe|Hfl].
        * destruct (Bcl0 Hfe x Hx) as [Ao _]; destruct (sl_owner (es_slots st x)); try discriminate; contradiction.
        * destruct (Hch0 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
          specialize (Bcv0 ltac:(lia)); destruct ppc as [| | |g0 [| | |]| | |]; try contradiction;
          destruct Bcv0 as [_ Hcv0]; destruct (Hcv0 x Hx) as [-> _]; discriminate.
      + destruct (Rlt0 ltac:(lia)) as [(_ & _ & _ & _ & Ftma0) Hnr0].
        destruct (in_dec Nat.eq_dec x (pcr_raw_slots rp s0)) as [Hxr|Hxnr].
        * assert (Hxt : In x (tma_slots rp s0)) by (unfold tma_slots; rewrite Ecm; exact Hxr).
          destruct ppc as [| |g ds rsc cs rst| | | |];
            try (destruct Ftma0 as [_ A0]; destruct (A0 x Hxt) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_raw in Em0; rewrite Ecm in Em0; lia).
          destruct (Nat.eqb_spec (g mod pcr_R rp) s0) as [Eg0|Hneg0].
          -- destruct Ftma0 as (_ & Ad0 & An0). destruct (in_dec Nat.eq_dec x ds) as [Hxd|Hxnd].
             ++ destruct (Ad0 x Hxd) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_raw in Em0; rewrite Ecm in Em0; lia.
             ++ destruct (An0 x Hxt Hxnd) as [-> _]; discriminate.
          -- destruct Ftma0 as [_ A0]; destruct (A0 x Hxt) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_raw in Em0; rewrite Ecm in Em0; lia.
        * destruct (Hnr0 x Hx Hxnr) as [-> _]; discriminate.
    - destruct Hmode0 as (_ & Hfeq0 & Hflt0).
      destruct (Hch0 0 ltac:(lia)) as (_ & _ & _ & Hle0 & _).
      unfold p_full_of in Hle0; rewrite Ecm in Hle0.
      destruct (Nat.eq_dec (mb_phase mbf0) (p_exp_of rp P ppc s0)) as [Heq0|Hne0].
      + destruct (Hfeq0 Heq0) as (_ & _ & _ & _ & Fsl0). destruct (Fsl0 x Hx) as [Ho0 _].
        destruct (sl_owner (es_slots st x)); try discriminate; contradiction.
      + destruct (Hflt0 ltac:(lia)) as (_ & _ & _ & _ & Ftma0).
        assert (Hxt : In x (tma_slots rp s0)) by (unfold tma_slots; rewrite Ecm; exact Hx).
        destruct ppc as [| |g ds rsc cs rst| | | |];
          try (destruct Ftma0 as [_ A0]; destruct (A0 x Hxt) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_full in Em0; rewrite Ecm in Em0; lia).
        destruct (Nat.eqb_spec (g mod pcr_R rp) s0) as [Eg0|Hneg0].
        * destruct Ftma0 as (_ & Ad0 & An0). destruct (in_dec Nat.eq_dec x ds) as [Hxd|Hxnd].
          -- destruct (Ad0 x Hxd) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_full in Em0; rewrite Ecm in Em0; lia.
          -- destruct (An0 x Hxt Hxnd) as [-> _]; discriminate.
        * destruct Ftma0 as [_ A0]; destruct (A0 x Hxt) as [_ ->]; intro E; injection E as Em0 _; unfold m_tma, m_full in Em0; rewrite Ecm in Em0; lia.
  Qed.

  Lemma cons_priv_not_tma_owner : forall st c cpc m_id ph,
    cons_priv_ok rp P st c cpc ->
    (forall vs, pcr_vote_slot rp c = Some vs -> sl_owner (es_slots st vs) <> OwnerTma m_id ph) /\
    (forall x, In x (pcr_bulk_slots rp c) -> sl_owner (es_slots st x) <> OwnerTma m_id ph).
  Proof.
    intros st c cpc m_id ph (Hv & Hb & _). split.
    - intros vs Ev. unfold cons_vote_ok in Hv; rewrite Ev in Hv.
      destruct cpc as [| | | | | | | | | |g [|vs0 gen0 [|[|[|[|]]]]| | | | | | |]| |];
        try (destruct Hv as (_ & _ & _ & Ho); destruct (sl_owner (es_slots st vs)); try discriminate; contradiction);
        destruct Hv as (_ & _ & _ & _ & fb & -> & _); discriminate.
    - intros x Hx. unfold cons_bulk_ok in Hb.
      assert (Hbi : bulk_slot_idle st c x -> sl_owner (es_slots st x) <> OwnerTma m_id ph) by (intros [-> _]; discriminate).
      assert (Hbw : forall px, bulk_slot_written st c x px OwnerNone -> sl_owner (es_slots st x) <> OwnerTma m_id ph) by (intros px [-> _]; discriminate).
      assert (Hbw2 : forall px, bulk_slot_written st c x px (OwnerBulkStore c) -> sl_owner (es_slots st x) <> OwnerTma m_id ph) by (intros px [-> _]; discriminate).
      assert (Hsr : bulk_slot_scratch_rd st c x -> sl_owner (es_slots st x) <> OwnerTma m_id ph) by (intros [-> _]; discriminate).
      destruct cpc as [| | | | | | | | | |g [| |ds rsc cs rw psc|sls stg psc|sb rsc rds msc psc|sb rds msc psc|sb csc rrds msc psc|sb rsc psc|sb psc]| |];
        try (destruct Hb as (_ & _ & Hx0); exact (Hbi (Hx0 x Hx))).
      + destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (nat_in_list x ds); [eapply Hbw; exact Hx0|exact (Hbi Hx0)].
      + destruct stg as [|[|[|[|[|stg']]]]]; destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx);
          try (destruct (nat_in_list x sls); [first [eapply Hbw; exact Hx0 | eapply Hbw2; exact Hx0]|exact (Hbi Hx0)]);
          exact (Hbi Hx0).
      + destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [eapply Hbw; exact Hx0|exact (Hbi Hx0)].
      + destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [exact (Hsr Hx0)|exact (Hbi Hx0)].
      + destruct Hb as (_ & _ & Hx0); specialize (Hx0 x Hx); destruct (x =? sb); [exact (Hsr Hx0)|exact (Hbi Hx0)].
  Qed.

  Lemma main_inv_step_tma : forall st p m mb,
    main_inv rp P st p ->
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
    (forall st', epoch_step st (ActMbarTmaComplete m) = Some st' -> main_inv rp P st' p).
  Proof.
    intros st p m mb Hinv Em Hlt.
    destruct Hinv as (Hnr & Hns & Hth & Hbr & Hpbr & Hhi & Hpq & Hmn & ppc & cpcs & Hng & Huf & Hpp & Hpwf & Hcs & Htp & Hst).
    (* Identify m = m_tma rp s for some s < pcr_R rp *)
    assert (Hs_ex : exists s, s < pcr_R rp /\ m = m_tma rp s).
    { destruct (Nat.lt_ge_cases m (pcr_R rp)) as [Hm1|Hm1].
      - destruct (pcr_conv_mode rp) eqn:Ecm.
        + destruct (Hst m Hm1) as (mbf & mbe & Emf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmode & _).
          rewrite Ecm in Hmode; destruct Hmode as (_ & _ & _ & Hiss & _).
          unfold m_full in Emf; rewrite Emf in Em; injection Em as <-; lia.
        + exists m; split; [exact Hm1|unfold m_tma; rewrite Ecm; reflexivity].
      - destruct (Nat.lt_ge_cases m (pcr_R rp + pcr_R rp)) as [Hm2|Hm2].
        + destruct (Hst (m - pcr_R rp) ltac:(lia)) as (mbf & mbe & _ & Eme & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hei & _).
          unfold m_empty in Eme; replace (pcr_R rp + (m - pcr_R rp)) with m in Eme by lia; rewrite Eme in Em; injection Em as <-; lia.
        + destruct (pcr_conv_mode rp) eqn:Ecm.
          * destruct (Nat.lt_ge_cases m (2 * pcr_R rp + pcr_R rp)) as [Hm3|Hm3].
            -- exists (m - 2 * pcr_R rp); split; [lia|unfold m_tma, m_raw; rewrite Ecm; lia].
            -- exfalso; rewrite Hmn in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia); discriminate.
          * exfalso; rewrite Hmn in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; [lia|lia|intros E; rewrite Ecm in E; discriminate]); discriminate. }
    destruct Hs_ex as (s & Hs & ->).
    pose proof (Hst s Hs) as Hsis.
    destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                      Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                      Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
    assert (Hawf : act_wf st (ActMbarTmaComplete (m_tma rp s)) = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; reflexivity. }
    (* Split on pcr_conv_mode *)
    destruct (pcr_conv_mode rp) eqn:Ecm.
    - (* conv_mode = true: m_tma s = m_raw rp s *)
      destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & Rpt & Req & Rlt).
      assert (Emt : es_mbars st (m_tma rp s) = Some mbr) by (unfold m_tma; rewrite Ecm; exact Emr).
      rewrite Emt in Em; injection Em as <-.
      assert (Hlt_pe : mb_phase mbr < p_exp_of rp P ppc s).
      { destruct (Nat.eq_dec (mb_phase mbr) (p_exp_of rp P ppc s)) as [Heq|]; [|lia].
        destruct (Req Heq) as (_ & _ & Hiss & _); lia. }
      destruct (Rlt Hlt_pe) as [(F_arr & F_tx & F_le1 & F_le2 & F_tma) Hnr_sl].
      destruct (mb_pending_tx mbr) as [|tx'] eqn:Etx; [lia|].
      assert (Hcmp_lt : (mb_completed_tmas mbr <? mb_issued_tmas mbr) = true) by (apply Nat.ltb_lt; exact Hlt).
      split.
      { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt, Etx, Hcmp_lt; discriminate. }
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite Emt, Etx, Hcmp_lt in Hst'. injection Hst' as <-.
      unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas].
      destruct tx' as [|tx''].
      + (* Final TMA completes m_raw rp s! *)
        assert (Hiss_all : mb_issued_tmas mbr = length (tma_slots rp s)) by lia.
        assert (Hcond : (mb_arrived mbr =? mb_init_arrivals mbr) && (0 =? 0) && (S (mb_completed_tmas mbr) =? mb_issued_tmas mbr) = true)
          by (rewrite F_arr, R1, (proj2 (Nat.eqb_eq (S (mb_completed_tmas mbr)) (mb_issued_tmas mbr)) ltac:(lia)); reflexivity).
        rewrite Hcond; cbv iota.
        assert (Hnot_ptma : match ppc with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end).
        { destruct ppc as [| |g ds rsc cs rst| | | |]; try exact I.
          intro Es. rewrite (proj2 (Nat.eqb_eq _ _) Es) in F_tma.
          destruct F_tma as [F_ds _]. cbn [prod_pc_wf] in Hpwf; destruct Hpwf as (_ & _ & _ & Hds_eq).
          rewrite Es in Hds_eq; rewrite <- Hds_eq, length_app in Hiss_all; cbn [length] in Hiss_all; lia. }
        assert (Hall_tma : forall x, In x (tma_slots rp s) ->
          In x (mb_phase_slots mbr) /\ sl_owner (es_slots st x) = OwnerTma (m_tma rp s) (mb_phase mbr)).
        { destruct ppc as [| |g ds rsc cs rst| | | |]; try (exact (proj2 F_tma)).
          rewrite (proj2 (Nat.eqb_neq _ _) Hnot_ptma) in F_tma; exact (proj2 F_tma). }
        (* Note: since mb_phase mbf = p_full_of <= p_raw_pass_of <= mb_phase mbr < p_exp_of <= p_start_of <= S (mb_phase mbe) <= S (mb_phase mbf),
           we have p_raw_pass_of = p_full_of = mb_phase mbf = mb_phase mbr and p_exp_of = S (mb_phase mbr).
           So ppc MUST be PConv g PCWaitRaw with g mod R = s! *)
        assert (Hppc_wraw : exists g, ppc = PConv g PCWaitRaw /\ g mod pcr_R rp = s).
        { destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
          destruct ppc as [g rem|g rem|g ds rsc cs rst|g cpc|g rem|rem|rem];
            try (unfold p_raw_pass_of, p_exp_of in Rle1, Hlt_pe; rewrite Ecm in Rle1; cbn in Rle1, Hlt_pe; lia).
          - exfalso; unfold p_raw_pass_of, p_exp_of in Rle1, Hlt_pe; rewrite Ecm in Rle1; cbn in Rle1, Hlt_pe.
            rewrite rev_of_succ in Hlt_pe by assumption; destruct (Nat.eqb_spec s (g mod pcr_R rp)) as [->|]; [exact (Hnot_ptma eq_refl)|lia].
          - destruct cpc as [| | |]; try (unfold p_raw_pass_of, p_exp_of in Rle1, Hlt_pe; rewrite Ecm in Rle1; cbn in Rle1, Hlt_pe; lia).
            exists g; split; [reflexivity|].
            unfold p_raw_pass_of, p_exp_of in Rle1, Hlt_pe; rewrite Ecm in Rle1; cbn in Rle1, Hlt_pe.
            rewrite rev_of_succ in Hlt_pe by assumption; destruct (Nat.eqb_spec s (g mod pcr_R rp)); [congruence|lia]. }
        destruct Hppc_wraw as (g0 & Eppc0 & Eg0).
        assert (Hp_eq : p_exp_of rp P ppc s = S (mb_phase mbr)).
        { rewrite Eppc0 in Rle1, Hlt_pe |- *; unfold p_raw_pass_of, p_exp_of in *; rewrite Ecm in Rle1; cbn in Rle1, Hlt_pe |- *.
          rewrite rev_of_succ in Hlt_pe |- * by assumption; rewrite (proj2 (Nat.eqb_eq s (g0 mod pcr_R rp)) (eq_sym Eg0)) in *; lia. }
        set (env_r := role_env st).
        set (env_e := S (rs_vc (es_roles st env_r) env_r)).
        set (cvc_new := vc_set env_r env_e (mb_phase_vc mbr)).
        set (mb' := mk_mbar_record (mb_init_arrivals mbr) (mb_init_role mbr) (mb_init_vc mbr) (mb_fenced_init mbr)
                      (S (mb_phase mbr)) 0 0 0 0 vc_empty []
                      (fun p' => if p' =? mb_phase mbr then Some cvc_new else mb_completed_vcs mbr p')).
        set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (m_tma rp s) mb').
        set (st2 := fold_left (fun acc s0 =>
          let sl := es_slots acc s0 in
          match sl_owner sl with
          | OwnerTma m' p' =>
              if (m' =? m_tma rp s) && (p' =? mb_phase mbr)
              then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
              else acc
          | _ => acc
          end) (mb_phase_slots mbr) st1).
        assert (Hfm : es_mbars st2 = es_mbars st1 /\ es_n_roles st2 = es_n_roles st1 /\
                      es_n_slots st2 = es_n_slots st1 /\ es_role_threads st2 = es_role_threads st1 /\
                      es_roles st2 = es_roles st1 /\ es_bars st2 = es_bars st1 /\ es_syncs st2 = es_syncs st1 /\ es_unfenced st2 = es_unfenced st1).
        { assert (Hs_f : forall l0 acc,
            es_mbars (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_mbars acc /\
            es_n_roles (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_n_roles acc /\
            es_n_slots (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_n_slots acc /\
            es_role_threads (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_role_threads acc /\
            es_roles (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_roles acc /\
            es_bars (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_bars acc /\
            es_syncs (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_syncs acc /\
            es_unfenced (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbr) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_unfenced acc).
          { induction l0 as [|z l0 IH]; intros acc; [repeat split|cbn [fold_left]; destruct (sl_owner (es_slots acc z)) as [|?|m0 p0|?|?|?]; try exact (IH acc); destruct ((m0 =? m_tma rp s) && (p0 =? mb_phase mbr)); exact (IH _)]. }
          exact (Hs_f (mb_phase_slots mbr) st1). }
        destruct Hfm as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & Fm6 & Fm7 & Fm8).
        destruct (mbar_tma_fold_slots st1 (m_tma rp s) (mb_phase mbr) env_r env_e (mb_phase_slots mbr)) as (Fsl_in & Fsl_no).
        fold st2 in Fsl_in, Fsl_no.
        assert (Henv_eq : env_r = env_role rp) by (unfold env_r, role_env, env_role; exact Hnr).
        assert (Hroles_user : forall r, r < n_roles rp -> es_roles st2 r = es_roles st r).
        { intros r Hr; rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r env_r) ltac:(rewrite Henv_eq; unfold env_role; lia)); reflexivity. }
        change (main_inv rp P st2 p). unfold main_inv.
        split; [rewrite Fm2; exact Hnr|split; [rewrite Fm3; exact Hns|split; [rewrite Fm4; exact Hth|split; [rewrite Fm6; exact Hbr|]]]].
        split; [intro Ec; rewrite Fm6; exact (Hpbr Ec)|].
        split; [exact Hhi|split; [rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact Hpq|]].
        split. { intros m0 Hm0; rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m0 (m_raw rp s)) as [->|]; [destruct (Hm0 s Hs) as (_ & _ & Hnr0); exfalso; exact (Hnr0 Ecm eq_refl)|apply Hmn; exact Hm0]. }
        exists ppc, cpcs.
        split.
        { intros s0 x Hs0 Hx Hpx; destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          - destruct (in_dec Nat.eq_dec x (pcr_raw_slots rp s)) as [Hxr|Hxnr].
            + destruct (Hall_tma x ltac:(unfold tma_slots; rewrite Ecm; exact Hxr)) as [Hins Ho].
              rewrite (Fsl_in x Hins Ho) in Hpx; discriminate.
            + destruct (Hnr_sl x Hx Hxnr) as (Ho & _); rewrite Fsl_no in Hpx by (unfold st1; cbn; rewrite Ho; discriminate).
              exact (Hng s x Hs Hx Hpx).
          - rewrite Fsl_no in Hpx by (unfold st1; cbn; eapply stage_not_tma_owner_of_other; [exact Hs0|exact Hs|exact Hne_s|exact (Hst s0 Hs0)|exact Hx]).
            exact (Hng s0 x Hs0 Hx Hpx). }
        split; [rewrite Fm8, Ecm; exact Huf|split; [exact Hpp|split; [exact Hpwf|]]].
        split.
        { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
          assert (Hrc : es_roles st2 c = es_roles st c) by (apply Hroles_user; unfold n_roles; lia).
          split; [exact Hp|split; [exact Hcwf|]].
          split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|].
          split; [intros x Hin; rewrite Fm8 in Hin; exact (Hcuf x Hin)|].
          destruct (cons_priv_not_tma_owner st c (cpcs c) (m_tma rp s) (mb_phase mbr) Hcpr) as [Hnv Hnb].
          eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (rewrite Fm6; reflexivity); try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); [| |left; exact Fm7].
          - intros vs Ev; apply Fsl_no; unfold st1; cbn; apply Hnv; exact Ev.
          - intros x Hx; apply Fsl_no; unfold st1; cbn; apply Hnb; exact Hx. }
        split; [exact Htp|].
        intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
        * exists mbf, mbe. rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm.
          rewrite (proj2 (Nat.eqb_neq (m_full s) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)),
                  (proj2 (Nat.eqb_neq (m_empty rp s) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)), Emf, Eme.
          split; [reflexivity|split; [reflexivity|]].
          split; [exact If1|split; [exact If2|split; [exact If3|]]].
          split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
          split; [intros r Hr; rewrite Hroles_user by exact Hr; exact (Hvis r Hr)|].
          split; [exact Hch|split; [exact Hcvf|]].
          split. { intros ph cvc Hcv; rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_set_same; pose proof (Henvf ph cvc Hcv); rewrite <- Henv_eq in *; unfold env_e; lia. }
          split; [exact Hcve|split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]]].
          split.
          -- split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
             exists mb'; rewrite Nat.eqb_refl; split; [reflexivity|].
             unfold mb'; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
             split; [exact R1|split; [exact R2|split; [exact R3|]]].
             split; [intros r Hr; rewrite Hroles_user by exact Hr; exact (Rvis r Hr)|].
             split; [lia|split; [lia|]].
             split; [intros ph Hph; destruct (Nat.eqb_spec ph (mb_phase mbr)) as [->|]; [eexists; reflexivity|apply Rcv; lia]|].
             split. { intros ph cvc Hcv; rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_set_same; destruct (Nat.eqb_spec ph (mb_phase mbr)) as [->|]; [injection Hcv as <-; unfold cvc_new; rewrite vc_set_same; lia|pose proof (Renv ph cvc Hcv); rewrite <- Henv_eq in *; unfold env_e; lia]. }
             split. { intros ph cvc Hlt0 Hcv q0; rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbr)) ltac:(lia)) in Hcv; rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact (Rvc ph cvc Hlt0 Hcv q0). }
             split; [rewrite Eppc0; exact I|split; [|intros Hlt'; lia]].
             intros _. split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
             split; [intros Hfe; destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); lia|intros _].
             rewrite Eppc0; split; [exact Eg0|].
             intros x Hx; destruct (in_dec Nat.eq_dec x (pcr_raw_slots rp s)) as [Hxr|Hxnr].
             ++ rewrite (proj2 (nat_in_list_true_iff x (pcr_raw_slots rp s)) Hxr).
                destruct (Hall_tma x ltac:(unfold tma_slots; rewrite Ecm; exact Hxr)) as [Hins Ho].
                rewrite (Fsl_in x Hins Ho); cbn [sl_owner sl_proxy sl_writer].
                assert (Hmf_mr : mb_phase mbf = mb_phase mbr) by (destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); lia).
                split; [reflexivity|split; [reflexivity|]].
                exists env_e, cvc_new; unfold mb'; cbn [mb_completed_vcs]; rewrite Hmf_mr, Nat.eqb_refl, Henv_eq; split; [reflexivity|split; [reflexivity|unfold cvc_new; rewrite <- Henv_eq, vc_set_same; lia]].
             ++ assert (Hnb : nat_in_list x (pcr_raw_slots rp s) = false) by (destruct (nat_in_list x (pcr_raw_slots rp s)) eqn:E; [exfalso; exact (Hxnr (proj1 (nat_in_list_true_iff _ _) E))|reflexivity]).
                rewrite Hnb; destruct (Hnr_sl x Hx Hxnr) as (Ho & Hz & Hs1).
                rewrite Fsl_no by (unfold st1; cbn; rewrite Ho; discriminate); unfold st1; cbn [es_slots upd_mbar upd_role].
                split; [exact Ho|split; [exact Hz|exact Hs1]].
          -- split. { intros c ph cvc Hc Hlt0 Hcv q0; rewrite Hroles_user by (unfold n_roles; lia); exact (Hvc1 c ph cvc Hc Hlt0 Hcv q0). }
             split; [exact Hvc2|split; [exact Hvc3|split; [intros ph cvce Hlt0 Hcv q0; rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact (Hvc4 ph cvce Hlt0 Hcv q0)|]]].
             intros Hfr x rr re Hx Hin.
             destruct (in_dec Nat.eq_dec x (pcr_raw_slots rp s)) as [Hxr|Hxnr].
             ++ destruct (Hall_tma x ltac:(unfold tma_slots; rewrite Ecm; exact Hxr)) as [Hins Ho].
                rewrite (Fsl_in x Hins Ho) in Hin; destruct Hin.
             ++ destruct (Hnr_sl x Hx Hxnr) as (Ho & _).
                rewrite Fsl_no in Hin by (unfold st1; cbn; rewrite Ho; discriminate).
                destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid); split; [exact Hrr|split; [rewrite Hroles_user by (unfold n_roles; lia); exact Hre|exact Hid]].
        * eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
            try (intros c _; reflexivity); try (intros H; exact H);
            try (intros g1 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_full s0) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)); reflexivity.
          -- rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_empty rp s0) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)); reflexivity.
          -- intros _; rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_raw rp s0) (m_raw rp s)); [unfold m_raw in *; lia|reflexivity].
          -- intros x Hx; apply Fsl_no; unfold st1; cbn; eapply stage_not_tma_owner_of_other; [exact Hs0|exact Hs|exact Hne_s|exact (Hst s0 Hs0)|exact Hx].
          -- intros c x Hc _; rewrite Hroles_user by (unfold n_roles; lia); reflexivity.
          -- intros r q0 Hr; destruct (Nat.eq_dec r env_r) as [->|Hne].
             ++ rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; destruct (Nat.eqb_spec q0 env_r) as [->|]; [unfold env_e; lia|lia].
             ++ rewrite Hroles_user by (rewrite Henv_eq in Hne; unfold env_role in Hne; lia); lia.
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* Intermediate TMA completion on m_raw rp s *)
        assert (Hcond : (mb_arrived mbr =? mb_init_arrivals mbr) && (S tx'' =? 0) && (S (mb_completed_tmas mbr) =? mb_issued_tmas mbr) = false)
          by (cbn [Nat.eqb]; rewrite andb_false_r; reflexivity).
        rewrite Hcond; cbv iota.
        set (mb1 := mk_mbar_record (mb_init_arrivals mbr) (mb_init_role mbr) (mb_init_vc mbr) (mb_fenced_init mbr)
                      (mb_phase mbr) (mb_arrived mbr) (S tx'') (mb_issued_tmas mbr) (S (mb_completed_tmas mbr))
                      (mb_phase_vc mbr) (mb_phase_slots mbr) (mb_completed_vcs mbr)).
        unfold main_inv.
        split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
        split; [exact Hpbr|split; [exact Hhi|split; [exact Hpq|]]].
        split. { intros m0 Hm0; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m0 (m_raw rp s)) as [->|]; [destruct (Hm0 s Hs) as (_ & _ & Hnr0); exfalso; exact (Hnr0 Ecm eq_refl)|apply Hmn; exact Hm0]. }
        exists ppc, cpcs.
        split; [exact Hng|split; [rewrite Ecm; exact Huf|split; [exact Hpp|split; [exact Hpwf|split; [exact Hcs|split; [exact Htp|]]]]]].
        intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
        * exists mbf, mbe. cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm.
          rewrite (proj2 (Nat.eqb_neq (m_full s) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)),
                  (proj2 (Nat.eqb_neq (m_empty rp s) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)), Emf, Eme.
          split; [reflexivity|split; [reflexivity|]].
          split; [exact If1|split; [exact If2|split; [exact If3|]]].
          split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
          split; [exact Hvis|split; [exact Hch|split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]]]].
          split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
          split.
          -- split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
             exists mb1; rewrite Nat.eqb_refl; split; [reflexivity|].
             unfold mb1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
             split; [exact R1|split; [exact R2|split; [exact R3|split; [exact Rvis|]]]].
             split; [exact Rle1|split; [exact Rle2|split; [exact Rcv|split; [exact Renv|split; [exact Rvc|]]]]].
             split; [exact Rpt|split; [intros Heq; lia|intros _]].
             split; [unfold stage_tma_open_inv, mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase mb_phase_slots mb_completed_vcs]; split; [exact F_arr|split; [lia|split; [lia|split; [exact F_le2|exact F_tma]]]]|exact Hnr_sl].
          -- split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [exact Hvc4|exact Hrd]]]].
        * eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity); try (intros; lia).
          -- cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_full s0) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)); reflexivity.
          -- cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; rewrite (proj2 (Nat.eqb_neq (m_empty rp s0) (m_raw rp s)) ltac:(unfold m_empty, m_raw; lia)); reflexivity.
          -- intros _; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_raw rp s0) (m_raw rp s)); [unfold m_raw in *; lia|reflexivity].
          -- intros H; exact H.
          -- intros g1 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity.
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* conv_mode = false: m_tma s = m_full s *)
      destruct Hmode as (Hptlt & Hfeq & Hflt).
      assert (Emt : es_mbars st (m_tma rp s) = Some mbf) by (unfold m_tma; rewrite Ecm; exact Emf).
      rewrite Emt in Em; injection Em as <-.
      assert (Hlt_pe : mb_phase mbf < p_exp_of rp P ppc s).
      { destruct (Hch 0 ltac:(lia)) as (_ & _ & _ & Hle & _); unfold p_full_of in Hle; rewrite Ecm in Hle.
        destruct (Nat.eq_dec (mb_phase mbf) (p_exp_of rp P ppc s)) as [Heq|]; [|lia].
        destruct (Hfeq Heq) as (_ & _ & Hiss & _); lia. }
      destruct (Hflt Hlt_pe) as (F_arr & F_tx & F_le1 & F_le2 & F_tma).
      destruct (mb_pending_tx mbf) as [|tx'] eqn:Etx; [lia|].
      assert (Hcmp_lt : (mb_completed_tmas mbf <? mb_issued_tmas mbf) = true) by (apply Nat.ltb_lt; exact Hlt).
      split.
      { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Emt, Etx, Hcmp_lt; discriminate. }
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite Emt, Etx, Hcmp_lt in Hst'. injection Hst' as <-.
      unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas].
      destruct tx' as [|tx''].
      + (* Final TMA completes m_full s! *)
        assert (Hiss_all : mb_issued_tmas mbf = length (tma_slots rp s)) by lia.
        assert (Hcond : (mb_arrived mbf =? mb_init_arrivals mbf) && (0 =? 0) && (S (mb_completed_tmas mbf) =? mb_issued_tmas mbf) = true)
          by (rewrite F_arr, If1; unfold m_full_arrivals; rewrite Ecm, (proj2 (Nat.eqb_eq (S (mb_completed_tmas mbf)) (mb_issued_tmas mbf)) ltac:(lia)); reflexivity).
        rewrite Hcond; cbv iota.
        assert (Hnot_ptma : match ppc with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end).
        { destruct ppc as [| |g ds rsc cs rst| | | |]; try exact I.
          intro Es. rewrite (proj2 (Nat.eqb_eq _ _) Es) in F_tma.
          destruct F_tma as [F_ds _]. cbn [prod_pc_wf] in Hpwf; destruct Hpwf as (_ & _ & _ & Hds_eq).
          rewrite Es in Hds_eq; rewrite <- Hds_eq, length_app in Hiss_all; cbn [length] in Hiss_all; lia. }
        assert (Hall_tma : forall x, In x (pcr_stage_slots rp s) ->
          In x (mb_phase_slots mbf) /\ sl_owner (es_slots st x) = OwnerTma (m_tma rp s) (mb_phase mbf)).
        { assert (Hts : tma_slots rp s = pcr_stage_slots rp s) by (unfold tma_slots; rewrite Ecm; reflexivity).
          rewrite <- Hts; destruct ppc as [| |g ds rsc cs rst| | | |]; try (exact (proj2 F_tma)).
          rewrite (proj2 (Nat.eqb_neq _ _) Hnot_ptma) in F_tma; exact (proj2 F_tma). }
        set (env_r := role_env st).
        set (env_e := S (rs_vc (es_roles st env_r) env_r)).
        set (cvc_new := vc_set env_r env_e (mb_phase_vc mbf)).
        set (mb' := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (S (mb_phase mbf)) 0 0 0 0 vc_empty []
                      (fun p' => if p' =? mb_phase mbf then Some cvc_new else mb_completed_vcs mbf p')).
        set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (m_tma rp s) mb').
        set (st2 := fold_left (fun acc s0 =>
          let sl := es_slots acc s0 in
          match sl_owner sl with
          | OwnerTma m' p' =>
              if (m' =? m_tma rp s) && (p' =? mb_phase mbf)
              then upd_slot acc s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
              else acc
          | _ => acc
          end) (mb_phase_slots mbf) st1).
        assert (Hfm : es_mbars st2 = es_mbars st1 /\ es_n_roles st2 = es_n_roles st1 /\
                      es_n_slots st2 = es_n_slots st1 /\ es_role_threads st2 = es_role_threads st1 /\
                      es_roles st2 = es_roles st1 /\ es_bars st2 = es_bars st1 /\ es_syncs st2 = es_syncs st1 /\ es_unfenced st2 = es_unfenced st1).
        { assert (Hs_f : forall l0 acc,
            es_mbars (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_mbars acc /\
            es_n_roles (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_n_roles acc /\
            es_n_slots (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_n_slots acc /\
            es_role_threads (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_role_threads acc /\
            es_roles (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_roles acc /\
            es_bars (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_bars acc /\
            es_syncs (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_syncs acc /\
            es_unfenced (fold_left (fun a s0 => let sl := es_slots a s0 in match sl_owner sl with OwnerTma m' p' => if (m' =? m_tma rp s) && (p' =? mb_phase mbf) then upd_slot a s0 (mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone) else a | _ => a end) l0 acc) = es_unfenced acc).
          { induction l0 as [|z l0 IH]; intros acc; [repeat split|cbn [fold_left]; destruct (sl_owner (es_slots acc z)) as [|?|m0 p0|?|?|?]; try exact (IH acc); destruct ((m0 =? m_tma rp s) && (p0 =? mb_phase mbf)); exact (IH _)]. }
          exact (Hs_f (mb_phase_slots mbf) st1). }
        destruct Hfm as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & Fm6 & Fm7 & Fm8).
        destruct (mbar_tma_fold_slots st1 (m_tma rp s) (mb_phase mbf) env_r env_e (mb_phase_slots mbf)) as (Fsl_in & Fsl_no).
        fold st2 in Fsl_in, Fsl_no.
        assert (Henv_eq : env_r = env_role rp) by (unfold env_r, role_env, env_role; exact Hnr).
        assert (Hroles_user : forall r, r < n_roles rp -> es_roles st2 r = es_roles st r).
        { intros r Hr; rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r env_r) ltac:(rewrite Henv_eq; unfold env_role; lia)); reflexivity. }
        change (main_inv rp P st2 p). unfold main_inv.
        split; [rewrite Fm2; exact Hnr|split; [rewrite Fm3; exact Hns|split; [rewrite Fm4; exact Hth|split; [rewrite Fm6; exact Hbr|]]]].
        split; [intro Ec; rewrite Ecm in Ec; discriminate|].
        split; [exact Hhi|split; [rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact Hpq|]].
        split. { intros m0 Hm0; rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m0 (m_full s)) as [->|]; [destruct (Hm0 s Hs); congruence|apply Hmn; exact Hm0]. }
        exists ppc, cpcs.
        split.
        { intros s0 x Hs0 Hx Hpx; destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          - destruct (Hall_tma x Hx) as [Hins Ho]; rewrite (Fsl_in x Hins Ho) in Hpx; discriminate.
          - rewrite Fsl_no in Hpx by (unfold st1; cbn; eapply stage_not_tma_owner_of_other; [exact Hs0|exact Hs|exact Hne_s|exact (Hst s0 Hs0)|exact Hx]).
            exact (Hng s0 x Hs0 Hx Hpx). }
        split; [rewrite Fm8, Ecm; exact Huf|split; [exact Hpp|split; [exact Hpwf|]]].
        split.
        { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
          assert (Hrc : es_roles st2 c = es_roles st c) by (apply Hroles_user; unfold n_roles; lia).
          split; [exact Hp|split; [exact Hcwf|]].
          split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|].
          split; [intros x Hin; rewrite Fm8 in Hin; exact (Hcuf x Hin)|].
          destruct (cons_priv_not_tma_owner st c (cpcs c) (m_tma rp s) (mb_phase mbf) Hcpr) as [Hnv Hnb].
          eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (rewrite Fm6; reflexivity); try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia); [| |left; exact Fm7].
          - intros vs Ev; apply Fsl_no; unfold st1; cbn; apply Hnv; exact Ev.
          - intros x Hx; apply Fsl_no; unfold st1; cbn; apply Hnb; exact Hx. }
        split; [exact Htp|].
        intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
        * exists mb', mbe. rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm, Nat.eqb_refl.
          rewrite (proj2 (Nat.eqb_neq (m_empty rp s) (m_full s)) ltac:(unfold m_full, m_empty; lia)), Eme.
          split; [reflexivity|split; [reflexivity|]].
          unfold mb'; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [exact If1|split; [exact If2|split; [exact If3|]]].
          split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
          split; [intros r Hr; rewrite Hroles_user by exact Hr; exact (Hvis r Hr)|].
          split. { intros c Hc; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); unfold p_full_of, p_raw_pass_of in *; rewrite Ecm in *; lia. }
          split. { intros ph Hph; destruct (Nat.eqb_spec ph (mb_phase mbf)) as [->|]; [eexists; reflexivity|apply Hcvf; lia]. }
          split. { intros ph cvc Hcv; rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_set_same; destruct (Nat.eqb_spec ph (mb_phase mbf)) as [->|]; [injection Hcv as <-; unfold cvc_new; rewrite vc_set_same; lia|pose proof (Henvf ph cvc Hcv); rewrite <- Henv_eq in *; unfold env_e; lia]. }
          split; [exact Hcve|split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]]].
          split.
          -- split. { destruct ppc as [| |g ds rsc cs rst| | | |]; try exact I; intro Es; exfalso; exact (Hnot_ptma Es). }
             split.
             ++ intros _. split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
                intros x Hx. destruct (Hall_tma x Hx) as [Hins Ho].
                assert (Hsl_x : es_slots st2 x = mk_slot_record (Some (env_r, env_e)) [] VisBoth OwnerNone)
                  by (apply Fsl_in; [exact Hins|unfold st1; cbn [es_slots upd_mbar upd_role]; exact Ho]).
                rewrite Hsl_x; cbn [sl_owner sl_writer sl_proxy owner_eq_wgmma].
                split.
                ** intros c Hc; rewrite Hroles_user by (unfold n_roles; lia); destruct (Hcs c Hc) as (_ & Hcwf & Hcq & _); destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); eapply cons_wgq_in_active_stage; try eassumption; lia.
                ** split; [intros Hz; discriminate|intros ph0 Eph0; injection Eph0 as <-; split; [reflexivity|]].
                   exists env_e, cvc_new; unfold full_writer, mb'; cbn [mb_completed_vcs]; rewrite Ecm, Henv_eq, Nat.eqb_refl; split; [reflexivity|split; [reflexivity|unfold cvc_new; rewrite <- Henv_eq, vc_set_same; lia]].
             ++ intros Hlt'; destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); unfold p_full_of in *; rewrite Ecm in *; lia.
          -- split. { intros c ph cvc Hc Hltc Hcv q0; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbf)) ltac:(lia)) in Hcv; rewrite Hroles_user by (unfold n_roles; lia); exact (Hvc1 c ph cvc Hc Hltc Hcv q0). }
             split. { intros ph cvc Hltph Hcv; destruct (Hch 0 ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbf)) ltac:(lia)) in Hcv; exact (Hvc2 ph cvc Hltph Hcv). }
             split. { intros c ph cvc Hc He Hca Hcv q0; destruct (Hch c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8); lia. }
             split. { intros ph cvce Hltp Hcv q0; rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact (Hvc4 ph cvce Hltp Hcv q0). }
             intros _ x rr re Hx Hin; destruct (Hall_tma x Hx) as [Hins Ho]; rewrite (Fsl_in x Hins Ho) in Hin; destruct Hin.
        * eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
            try (intros c _; reflexivity); try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_full s0) (m_full s)); [unfold m_full in *; lia|reflexivity].
          -- rewrite Fm1; unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_empty rp s0) (m_full s)); [unfold m_full, m_empty in *; lia|reflexivity].
          -- intros Ec; rewrite Ecm in Ec; discriminate.
          -- intros x Hx; apply Fsl_no; unfold st1; cbn; eapply stage_not_tma_owner_of_other; [exact Hs0|exact Hs|exact Hne_s|exact (Hst s0 Hs0)|exact Hx].
          -- intros c x Hc _; rewrite Hroles_user by (unfold n_roles; lia); reflexivity.
          -- intros r q0 Hr; destruct (Nat.eq_dec r env_r) as [->|Hne].
             ++ rewrite Fm5; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; destruct (Nat.eqb_spec q0 env_r) as [->|]; [unfold env_e; lia|lia].
             ++ rewrite Hroles_user by (rewrite Henv_eq in Hne; unfold env_role in Hne; lia); lia.
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* Intermediate TMA completion on m_full s *)
        assert (Hcond : (mb_arrived mbf =? mb_init_arrivals mbf) && (S tx'' =? 0) && (S (mb_completed_tmas mbf) =? mb_issued_tmas mbf) = false)
          by (cbn [Nat.eqb]; rewrite andb_false_r; reflexivity).
        rewrite Hcond; cbv iota.
        set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (mb_phase mbf) (mb_arrived mbf) (S tx'') (mb_issued_tmas mbf) (S (mb_completed_tmas mbf))
                      (mb_phase_vc mbf) (mb_phase_slots mbf) (mb_completed_vcs mbf)).
        unfold main_inv.
        split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
        split; [exact Hpbr|split; [exact Hhi|split; [exact Hpq|]]].
        split. { intros m0 Hm0; cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec m0 (m_full s)) as [->|]; [destruct (Hm0 s Hs); congruence|apply Hmn; exact Hm0]. }
        exists ppc, cpcs.
        split; [exact Hng|split; [rewrite Ecm; exact Huf|split; [exact Hpp|split; [exact Hpwf|split; [exact Hcs|split; [exact Htp|]]]]]].
        intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
        * exists mb1, mbe. cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm, Nat.eqb_refl.
          rewrite (proj2 (Nat.eqb_neq (m_empty rp s) (m_full s)) ltac:(unfold m_full, m_empty; lia)), Eme.
          split; [reflexivity|split; [reflexivity|]].
          unfold mb1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [exact If1|split; [exact If2|split; [exact If3|]]].
          split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
          split; [exact Hvis|split; [exact Hch|split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]]]].
          split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
          split.
          -- split; [exact Hptlt|split; [intros Heq; lia|intros _; unfold stage_tma_open_inv, mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase mb_phase_slots mb_completed_vcs]; split; [exact F_arr|split; [lia|split; [lia|split; [exact F_le2|exact F_tma]]]]]].
          -- split; [exact Hvc1|split; [exact Hvc2|split; [exact Hvc3|split; [exact Hvc4|exact Hrd]]]].
        * eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity); try (intros; lia).
          -- cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_full s0) (m_full s)); [unfold m_full in *; lia|reflexivity].
          -- cbn [es_mbars upd_mbar]; unfold m_tma; rewrite Ecm; destruct (Nat.eqb_spec (m_empty rp s0) (m_full s)); [unfold m_full, m_empty in *; lia|reflexivity].
          -- intros Ec; rewrite Ecm in Ec; discriminate.
          -- intros H; exact H.
          -- intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity.
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
  Qed.

  (** ** Absence of cluster barriers in [main_inv] *)

  Lemma main_inv_no_cluster : forall st p r ps n rest,
    main_inv rp P st p -> p r = ActClusterSync ps n :: rest -> False.
  Proof.
    intros st p r ps n rest Hinv Heq.
    destruct Hinv as (_ & _ & _ & _ & _ & Hhi & _ & _ & ppc & cpcs & _ & _ & Hpp & Hpwf & Hcs & _).
    destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hr|Hr]; [|rewrite Hhi in Heq by exact Hr; discriminate].
    destruct (Nat.lt_ge_cases r (pcr_n_cons rp)) as [Hc|Hge].
    - destruct (Hcs r Hc) as (Hpr & Hcwf & _). rewrite Hpr in Heq.
      destruct (cpcs r) as [g rem|g rem|g|g|g rem|g rem|g|g|g|g|g epc erest|rem|rem]; cbn [cons_pc_prog cons_pc_wf] in *; try discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; destruct (has_prev_of (pcp_drain P) g); [apply is_scx_imp_sc in Ha|]; apply act_role_sc in Ha; discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; destruct (pcr_read_mode rp); [unfold is_rd_r in Ha; apply orb_true_iff in Ha as [Ha|Ha]; [apply is_scx_imp_sc, act_role_sc in Ha; discriminate|discriminate]|apply is_scx_imp_sc, act_role_sc in Ha; discriminate].
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; unfold is_iss_r in Ha; apply orb_true_iff in Ha as [Ha|Ha]; [apply is_scx_imp_sc, act_role_sc in Ha; discriminate|discriminate].
      + destruct rem as [|a rem]; [destruct Hcwf as (_ & Hne & _); congruence|]; cbn in Heq, Hcwf; destruct Hcwf as (_ & _ & Hsc); apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply is_scx_imp_sc, act_role_sc in Ha; discriminate.
      + destruct Hcwf as (_ & _ & Hepwf & _).
        destruct epc as [rem|vs gen stg|ds rsc cs rw psc|sls stg psc|s rsc rds msc psc|s rds msc psc|s csc rrds msc psc|s rsc psc|s psc]; cbn [epi_pc_acts epi_pc_wf] in *.
        * destruct rem as [|a rem]; [destruct Hepwf as [Hne _]; congruence|]; destruct Hepwf as [_ Hsc]; cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
        * destruct stg as [|[|[|stg']]]; discriminate.
        * destruct rsc as [|a rsc]; [discriminate|]; destruct Hepwf as (_ & _ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
        * destruct stg as [|[|[|[|[|stg']]]]]; discriminate.
        * destruct rsc as [|a rsc]; [discriminate|]; destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
        * discriminate.
        * destruct csc as [|a csc]; [discriminate|]; destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
        * destruct rsc as [|a rsc]; [discriminate|]; destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
        * discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hcwf; apply andb_prop in Hcwf as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - replace r with (prod_role rp) in Heq by (unfold prod_role, n_roles in *; lia). rewrite Hpp in Heq.
      destruct ppc as [g rem|g rem|g ds rem_sc cs rst|g cpc|g rem|rem|rem]; cbn [prod_pc_prog prod_pc_wf] in *.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rem_sc as [|a rem]; [discriminate|]; cbn in Heq, Hpwf; destruct Hpwf as (_ & Hsc & _); apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct Hpwf as (_ & _ & Hcpc); destruct cpc as [|vis dr dw wr rsc steps| |]; cbn in Heq; try discriminate.
        destruct rsc as [|a rsc]; [|destruct Hcpc as [Hsc _]; cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate].
        destruct Hcpc as (_ & Hnorm & _); destruct steps as [|[acts|x|x|] steps]; cbn in Heq; try discriminate; exact (Hnorm eq_refl).
      + destruct rem as [|a rem]; [destruct Hpwf as (_ & Hne & _); congruence|]; cbn in Heq, Hpwf; destruct Hpwf as (_ & _ & Hsc); apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rem as [|a rem]; [discriminate|]; cbn in Heq, Hpwf; apply andb_prop in Hpwf as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
  Qed.

  (** ** Barriers in [main_inv]: trailing bar0, converter private bar, consumer private bars *)

  Lemma act_wf_single_bar : forall st b r n,
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp ->
    r < n_roles rp -> b < 16 -> pc_threads rp r = n ->
    act_wf st (ActBarSync b [r] n) = true.
  Proof.
    intros st b r n Hnr Hth Hr Hb Hn.
    unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum.
    rewrite Hnr, Hth, layout_ok_pc by exact Hwf.
    cbn [negb forallb nodupb nat_in_list fold_right andb].
    rewrite Nat.add_0_r, Hn, Nat.eqb_refl, (proj2 (Nat.ltb_lt r (n_roles rp)) Hr), (proj2 (Nat.ltb_lt b 16) Hb).
    reflexivity.
  Qed.

  Lemma bar_ok_none_or_same : forall st b ps n,
    (es_bars st b = None \/ es_bars st b = Some (ps, n)) ->
    bar_ok st b ps n = true.
  Proof.
    intros st b ps n [H|H]; [unfold bar_ok; rewrite H; reflexivity|apply bar_ok_bound_same; exact H].
  Qed.

  Lemma main_inv_step_bar : forall st p b ps n,
    main_inv rp P st p ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActBarSync b ps n :: rest) ->
    epoch_step_outcome st (ActBarSync b ps n) <> StepErr /\
    (forall st', epoch_step st (ActBarSync b ps n) = Some st' -> main_inv rp P st' (pass_barrier p ps)).
  Proof.
    intros st p b ps n Hinv Hpsne Hall.
    destruct Hinv as (Hnr & Hns & Hth & Hbr & Hpbr & Hhi & Hpq & Hmn & ppc & cpcs & Hng & Huf & Hpp & Hpwf & Hcs & Htp & Hst).
    destruct ps as [|r0 ps0]; [congruence|].
    destruct (Hall r0 (or_introl eq_refl)) as (rest0 & Hpr0).
    destruct (Nat.lt_ge_cases r0 (n_roles rp)) as [Hr0|Hr0]; [|rewrite Hhi in Hpr0 by exact Hr0; discriminate].
    assert (Hcases :
      (b = 0 /\ r0 :: ps0 = all_roles rp /\ n = total_threads rp /\ pcr_trailing_bar rp = true) \/
      (exists g vis dr dw wr steps,
        ppc = PConv g (PCConv vis dr dw wr [] (ConvBar :: steps)) /\ pcr_conv_mode rp = true /\
        b = prod_bar rp /\ r0 :: ps0 = [prod_role rp] /\ n = pcr_prod_threads rp) \/
      (exists c g epc erest,
        c < pcr_n_cons rp /\ cpcs c = CEpi g epc erest /\
        b = cons_bar c /\ r0 :: ps0 = [c] /\ n = 128 /\
        ((exists vs gen, epc = EpVote vs gen 1) \/
         (exists vs gen, epc = EpVote vs gen 3) \/
         (exists sls psc, epc = EpBulkSync sls 1 psc) \/
         (exists sls psc, epc = EpBulkSync sls 5 psc) \/
         (exists s rds msc psc, epc = EpScrBar1 s rds msc psc) \/
         (exists s psc, epc = EpScrBar2 s psc)))).
    { destruct (Nat.lt_ge_cases r0 (pcr_n_cons rp)) as [Hc0|Hge0].
      - destruct (Hcs r0 Hc0) as (Hp0 & Hwf0 & _); rewrite Hp0 in Hpr0.
        destruct (cons_pc_head_bar rp P r0 (cpcs r0) b (r0 :: ps0) n rest0 Hwf0 Hpr0)
          as [(_ & Htb & -> & -> & -> & _)|(g & epc & erest & Ecpc & -> & Eps & -> & Hbr_c)].
        + left; repeat split; assumption.
        + right; right; exists r0, g, epc, erest; repeat split; try assumption.
          destruct Hbr_c as [(vs & gen & -> & _)|[(vs & gen & -> & _)|[(sls & psc & -> & _)|[(sls & psc & -> & _)|[(s & rds & msc & psc & -> & _)|(s & psc & -> & _)]]]]];
            [left; eexists _, _; reflexivity
            |right; left; eexists _, _; reflexivity
            |right; right; left; eexists _, _; reflexivity
            |right; right; right; left; eexists _, _; reflexivity
            |right; right; right; right; left; eexists _, _, _, _; reflexivity
            |right; right; right; right; right; eexists _, _; reflexivity].
      - assert (Er0 : r0 = prod_role rp) by (unfold prod_role, n_roles in *; lia). subst r0. rewrite Hpp in Hpr0.
        destruct (prod_pc_head_bar rp P ppc b (prod_role rp :: ps0) n rest0 Hpwf Hpr0)
          as [(_ & Htb & -> & -> & -> & _)|(g & vis & dr & dw & wr & steps & Eppc & Hcm & -> & Eps & -> & _)].
        + left; repeat split; assumption.
        + right; left; exists g, vis, dr, dw, wr, steps; repeat split; assumption. }
    destruct Hcases as [(-> & Eps & -> & Htb)|[(g & vis & dr & dw & wr & steps & Eppc & Hcm & -> & Eps & ->)|(c & g & epc & erest & Hc & Ecpc & -> & Eps & -> & Hecases)]].
    - (* Case 1: Full-CTA trailing barrier b = 0 *)
      assert (Hppc_eq : ppc = PTailPre []).
      { assert (Hin : In (prod_role rp) (r0 :: ps0)) by (rewrite Eps; unfold all_roles, prod_role, n_roles; apply in_seq; lia).
        destruct (Hall (prod_role rp) Hin) as (restp & Hprp). rewrite Hpp in Hprp.
        destruct (prod_pc_head_bar rp P ppc 0 (r0 :: ps0) (total_threads rp) restp Hpwf Hprp) as [[-> _]|(_ & _ & _ & _ & _ & _ & _ & _ & Hb0 & _)]; [reflexivity|unfold prod_bar in Hb0; lia]. }
      assert (Hcpcs_eq : forall c, c < pcr_n_cons rp -> cpcs c = CTailPre []).
      { intros c Hc. assert (Hin : In c (r0 :: ps0)) by (rewrite Eps; unfold all_roles, n_roles; apply in_seq; lia).
        destruct (Hall c Hin) as (restc & Hprc). destruct (Hcs c Hc) as (Hpc & Hwfc & _); rewrite Hpc in Hprc.
        destruct (cons_pc_head_bar rp P c (cpcs c) 0 (r0 :: ps0) (total_threads rp) restc Hwfc Hprc) as [[-> _]|(_ & _ & _ & _ & Hb0 & _)]; [reflexivity|unfold cons_bar in Hb0; lia]. }
      assert (Hawf : act_wf st (ActBarSync 0 (r0 :: ps0) (total_threads rp)) = true)
        by (rewrite Eps; apply (act_wf_bar0 rp Hwf st Hnr Hth)).
      assert (Hbok : bar_ok st 0 (r0 :: ps0) (total_threads rp) = true)
        by (rewrite Eps; apply bar_ok_bound_same; exact Hbr).
      split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hbok; discriminate|].
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite Hbok, (bar_bind_bound st 0 _ _ _ Hbr) in Hst'.
      injection Hst' as <-. rewrite Eps in *.
      destruct Hpok as (_ & _ & _ & _ & _ & _ & Htp_ok).
      pose proof (bar_sync_keeps_queues st (all_roles rp)) as Hbk.
      pose proof (bar_sync_keeps_bulk_syncs st (all_roles rp)) as Hbs.
      destruct (Hbk 0) as (_ & _ & _ & Esl & Emb & _ & Ebr & Euf & Enr & Ens & Eth).
      unfold main_inv.
      split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
      split; [intro Hcm; rewrite Ebr; exact (Hpbr Hcm)|].
      split. { intros r Hr; unfold pass_barrier; destruct (nat_in_list r (all_roles rp)) eqn:Ein; [apply nat_in_list_true_iff in Ein; unfold all_roles in Ein; apply in_seq in Ein; lia|apply Hhi; exact Hr]. }
      split; [destruct (Hbk (prod_role rp)) as (Q1 & Q2 & Q3 & _); destruct (Hbs (prod_role rp)) as (Q4 & Q5 & _); rewrite Q1, Q2, Q3, Q4, Q5; exact Hpq|].
      split; [intros m Hm; rewrite Emb; apply Hmn; exact Hm|].
      exists (PTailPost (pcp_tail_post P (prod_role rp))), (fun c => CTailPost (pcp_tail_post P c)).
      split; [intros s0 x Hs0 Hx Hpx; rewrite Esl in Hpx; destruct (Hng s0 x Hs0 Hx Hpx) as [_ Hf]; rewrite Hppc_eq in Hf; destruct Hf|].
      split; [intros r x Hin; rewrite Euf in Hin; destruct (Huf r x Hin) as [Hlt|(_ & _ & Hf)]; [left; exact Hlt|rewrite Hppc_eq in Hf; destruct Hf]|].
      split.
      { unfold pass_barrier, all_roles; rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (n_roles rp) 0 (prod_role rp)) ltac:(unfold prod_role, n_roles; lia))).
        rewrite Hpp, Hppc_eq; reflexivity. }
      split; [cbn [prod_pc_wf]; apply Htp_ok; unfold prod_role, n_roles; lia|].
      split.
      { intros c Hc. destruct (Hcs c Hc) as (Hpc & _ & Hqc & Hufc & Hprc). rewrite (Hcpcs_eq c Hc) in Hpc, Hqc, Hufc, Hprc.
        split.
        - unfold pass_barrier, all_roles; rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (n_roles rp) 0 c) ltac:(unfold n_roles; lia))).
          rewrite Hpc; reflexivity.
        - split; [cbn [cons_pc_wf]; apply Htp_ok; unfold n_roles; lia|].
          split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3; exact Hqc|].
          split; [intros x Hin; rewrite Euf in Hin; exact (Hufc x Hin)|].
          eapply cons_priv_ok_frame with (st1 := st) (cpc := CTailPost (pcp_tail_post P c)); try exact Hc;
            try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity);
            try (exact (proj1 (Hbs c))); try (exact (proj1 (proj2 (Hbs c))));
            try (apply bar_sync_vc_mono; unfold all_roles; apply in_seq; unfold n_roles; lia);
            [exact Hprc|right; eexists; exact (proj2 (proj2 (Hbs c)))]. }
      split; [intros c Hc; cbn; reflexivity|].
      intros s Hs.
      eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs; try exact Hpwf; try exact (Hst s Hs); try (intros; rewrite Emb; reflexivity); try (intros x _; rewrite Esl; reflexivity).
      + intros c x Hc _; destruct (Hbk c) as (Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2; reflexivity.
      + intros r q Hr; destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hlt|Hge].
        * apply bar_sync_vc_mono; unfold all_roles; apply in_seq; lia.
        * unfold bar_sync_apply; cbv zeta.
          assert (Hnr0 : forall (fv : role_state -> role_id -> vclock) l st0, ~ In r l ->
            es_roles (fold_left (fun acc p0 => upd_role acc p0 (set_role_vc (es_roles acc p0) (fv (es_roles acc p0) p0))) l st0) r = es_roles st0 r).
          { intros fv l; induction l as [|y l IH]; intros st0 Hni; [reflexivity|cbn [fold_left]; rewrite IH; [cbn; destruct (Nat.eqb_spec r y); [exfalso; apply Hni; left; congruence|reflexivity]|intro H; apply Hni; right; exact H]]. }
          assert (Hni : ~ In r (all_roles rp)) by (unfold all_roles; rewrite in_seq; lia).
          rewrite (Hnr0 (fun _ _ => _)), (Hnr0 (fun rs p0 => vc_inc p0 (rs_vc rs))) by exact Hni; cbn; lia.
      + rewrite Hppc_eq; reflexivity.
      + rewrite Hppc_eq; reflexivity.
      + rewrite Hppc_eq; unfold p_raw_pass_of; destruct (pcr_conv_mode rp); reflexivity.
      + rewrite Hppc_eq; unfold p_full_of; destruct (pcr_conv_mode rp); reflexivity.
      + intros c Hc; rewrite (Hcpcs_eq c Hc); reflexivity.
      + intros c Hc; rewrite (Hcpcs_eq c Hc); reflexivity.
      + intros _; exact I.
      + intros g ds rsc cs rst Heq; rewrite Hppc_eq in Heq; discriminate.
      + rewrite Hppc_eq; exact I.
    - (* Case 2: Producer converter barrier b = prod_bar rp, ps = [prod_role rp] *)
      rewrite Eps in *.
      assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
      destruct (pcr_Hconv_ok rp Hwf Hcm) as [Hpbar_lt _].
      assert (Hawf : act_wf st (ActBarSync (prod_bar rp) [prod_role rp] (pcr_prod_threads rp)) = true).
      { apply act_wf_single_bar; try assumption; unfold pc_threads, prod_role; rewrite Nat.ltb_irrefl; reflexivity. }
      assert (Hbok : bar_ok st (prod_bar rp) [prod_role rp] (pcr_prod_threads rp) = true)
        by (apply bar_ok_none_or_same; exact (Hpbr Hcm)).
      split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hbok; discriminate|].
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite Hbok in Hst'. injection Hst' as <-.
      set (st0 := bar_bind st (prod_bar rp) [prod_role rp] (pcr_prod_threads rp)).
      assert (Hbind_eq :
        es_n_roles st0 = es_n_roles st /\ es_n_slots st0 = es_n_slots st /\ es_role_threads st0 = es_role_threads st /\
        es_roles st0 = es_roles st /\ es_slots st0 = es_slots st /\ es_mbars st0 = es_mbars st /\
        es_syncs st0 = es_syncs st /\ es_unfenced st0 = es_unfenced st /\
        (forall b', es_bars st0 b' = if b' =? prod_bar rp then Some ([prod_role rp], pcr_prod_threads rp) else es_bars st b')).
      { unfold st0; destruct (Hpbr Hcm) as [Eb|Eb]; [unfold bar_bind; rewrite Eb; repeat split; intros b'; cbn; destruct (Nat.eqb_spec b' (prod_bar rp)); reflexivity|rewrite (bar_bind_bound st _ _ _ _ Eb); repeat split; intros b'; destruct (Nat.eqb_spec b' (prod_bar rp)) as [->|]; [exact Eb|reflexivity]]. }
      destruct Hbind_eq as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      pose proof (bar_sync_keeps_queues st0 [prod_role rp]) as Hbk.
      pose proof (bar_sync_keeps_bulk_syncs st0 [prod_role rp]) as Hbs.
      destruct (Hbk 0) as (_ & _ & _ & Esl & Emb & _ & Ebr & Euf & Enr & Ens & Eth).
      assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) r) q0).
      { intros r q0; destruct (Nat.eq_dec r (prod_role rp)) as [->|Hne].
        - rewrite (proj2 (bar_sync_single_roles st0 (prod_role rp) (prod_role rp)) q0), B4; apply vc_inc_ge.
        - rewrite (proj1 (bar_sync_single_roles st0 (prod_role rp) r) Hne), B4; lia. }
      pose proof Hpwf as Hpwf0.
      rewrite Eppc in Hpwf; cbn [prod_pc_wf] in Hpwf.
      destruct Hpwf as (Hg & _ & _ & _ & Hsteps & Hvis_in & Hdr_in & Hdw_in & Hwr_in & Hdw_wr).
      cbn [conv_steps_ok] in Hsteps.
      set (s := g mod pcr_R rp) in *. set (q := g / pcr_R rp) in *.
      assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
      assert (Hvis'_in : Forall (fun x => In x (pcr_stage_slots rp s)) (dw ++ vis)) by (apply Forall_app; split; assumption).
      destruct (prod_conv_steps_pc_props g (dw ++ vis) [] [] wr steps Hg Hcm Hsteps Hvis'_in (Forall_nil _) (Forall_nil _) Hwr_in (Forall_nil _))
        as (Hp'_prog & Hp'_wf & Hp'_tp & Hp'_cnt & (cpc' & Eppc' & Hcpc'_cases)).
      set (ppc' := prod_conv_steps_pc g (dw ++ vis) [] [] wr steps) in *.
      unfold main_inv.
      split; [congruence|split; [congruence|split; [congruence|]]].
      split; [rewrite Ebr, B9, (proj2 (Nat.eqb_neq 0 (prod_bar rp)) ltac:(unfold prod_bar; lia)); exact Hbr|].
      split; [intros _; right; rewrite Ebr, B9, Nat.eqb_refl; reflexivity|].
      split; [intros r Hr; unfold pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq r (prod_role rp)) ltac:(unfold prod_role, n_roles in *; lia)); cbn [orb]; apply Hhi; exact Hr|].
      split; [destruct (Hbk (prod_role rp)) as (Q1 & Q2 & Q3 & _); destruct (Hbs (prod_role rp)) as (Q4 & Q5 & _); rewrite Q1, Q2, Q3, Q4, Q5, B4; exact Hpq|].
      split; [intros m Hm; rewrite Emb, B6; apply Hmn; exact Hm|].
      exists ppc', cpcs.
      split. { intros s0 y Hs0 Hy Hpx; rewrite Esl, B5 in Hpx; destruct (Hng s0 y Hs0 Hy Hpx) as [_ Es0]; rewrite Eppc in Es0; split; [exact Hcm|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Es0]. }
      split. { intros r y Hin; rewrite Euf, B8 in Hin; destruct (Huf r y Hin) as [Hlt|(Ec & Er & Hy)]; [left; exact Hlt|rewrite Eppc in Hy; right; split; [exact Ec|split; [exact Er|rewrite Eppc'; destruct Hcpc'_cases as [[-> _]|(rsc0 & stps0 & ->)]; exact Hy]]]. }
      split.
      { unfold pass_barrier; cbn [nat_in_list existsb]; rewrite Nat.eqb_refl, Hpp, Eppc; cbn [orb tl prod_pc_prog flat_map conv_step_acts app]; rewrite <- !app_assoc; symmetry; exact Hp'_prog. }
      split; [exact Hp'_wf|].
      split.
      { intros c Hc; destruct (Hcs c Hc) as (Hp & Hcwf & Hcq & Hcuf & Hcpr).
        assert (Hne_cp : c <> prod_role rp) by (unfold prod_role; lia).
        assert (Hrc : es_roles (bar_sync_apply st0 [prod_role rp]) c = es_roles st c)
          by (rewrite (proj1 (bar_sync_single_roles st0 (prod_role rp) c) Hne_cp), B4; reflexivity).
        split; [unfold pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq c (prod_role rp)) Hne_cp); cbn [orb]; exact Hp|].
        split; [exact Hcwf|split; [destruct (cpcs c); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hcq|]].
        split; [intros y Hin; rewrite Euf, B8 in Hin; exact (Hcuf y Hin)|].
        eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (intros; rewrite Esl, B5; reflexivity);
          try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia).
        - rewrite Ebr, B9, (proj2 (Nat.eqb_neq (cons_bar c) (prod_bar rp)) ltac:(unfold cons_bar, prod_bar; lia)); reflexivity.
        - right; exists [prod_role rp]; rewrite (proj2 (proj2 (Hbs c))), B7; reflexivity. }
      split; [intros c Hc; rewrite Hp'_tp; rewrite Eppc in Htp; exact (Htp c Hc)|].
      intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
      + pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        rewrite Hcm in Hmode; destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & _ & Req & _).
        exists mbf, mbe. rewrite Emb, B6; split; [exact Emf|split; [exact Eme|]].
        split; [exact If1|split; [exact If2|split; [exact If3|]]].
        split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
        split; [intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
        destruct (Hp'_cnt s) as (Cps & Cpe & Cprp & Cpf).
        split; [intros c Hc; specialize (Hch c Hc); rewrite Eppc in Hch; rewrite Cps, Cpe, Cprp, Cpf; unfold p_raw_pass_of, p_full_of in Hch; rewrite Hcm in Hch; exact Hch|].
        split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_mono]|split; [exact Hcve|]]].
        split; [exact Hea|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
        split.
        * rewrite Hcm, Cpf, Cprp, Cpe; rewrite Eppc in Efp, Rle1, Rle2, Rvc, Req; unfold p_raw_pass_of, p_full_of in *; rewrite Hcm in *.
          split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
          exists mbr; split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
          split; [intros r Hr; pose proof (Rvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia|].
          split; [exact Rle1|split; [exact Rle2|split; [exact Rcv|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Renv ph cvc Hcv)|apply Hvc_mono]|]]]].
          split; [intros ph cvc Hlt Hcv q0; eapply Nat.le_trans; [exact (Rvc ph cvc Hlt Hcv q0)|apply Hvc_mono]|].
          split; [rewrite Eppc'; exact I|split; [|intros Hlt; lia]].
          intros Heq; destruct (Req Heq) as (A1 & A2 & A3 & A4 & A5 & _ & Bcv).
          split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|]]]]].
          split; [intros Hfe; rewrite Efp, Heq in Hfe; rewrite rev_of_succ, Nat.eqb_refl in Hfe by assumption; lia|intros Hfl].
          destruct (Bcv Hfl) as [_ Hcv].
          assert (Hinv_y : forall y, In y (pcr_stage_slots rp s) ->
            sl_owner (es_slots (bar_sync_apply st0 [prod_role rp]) y) = OwnerNone /\
            (match sl_writer (es_slots (bar_sync_apply st0 [prod_role rp]) y) with
             | None => ~ In y (dw ++ vis) /\ ~ In y wr
             | Some (q0, we) =>
                 (q0 = env_role rp /\ In y (pcr_raw_slots rp s) /\ ~ In y wr /\ sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) = VisBoth /\
                  we <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) (prod_role rp)) (env_role rp)) \/
                 (q0 = prod_role rp /\ we <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) (prod_role rp)) (prod_role rp) /\
                  (if nat_in_list y wr then sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) = VisGeneric /\ sl_readers (es_slots (bar_sync_apply st0 [prod_role rp]) y) = []
                   else sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) = VisGeneric \/ sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) = VisBoth))
             end) /\
            (In y (dw ++ vis) -> sl_writer (es_slots (bar_sync_apply st0 [prod_role rp]) y) <> None /\ sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) <> VisNone) /\
            (In y wr -> sl_proxy (es_slots (bar_sync_apply st0 [prod_role rp]) y) = VisGeneric /\ sl_readers (es_slots (bar_sync_apply st0 [prod_role rp]) y) = [] /\
              exists we, sl_writer (es_slots (bar_sync_apply st0 [prod_role rp]) y) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) (prod_role rp)) (prod_role rp)) /\
            (forall rr re, In (rr, re) (sl_readers (es_slots (bar_sync_apply st0 [prod_role rp]) y)) ->
              (rr < pcr_n_cons rp /\ re <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) (prod_role rp)) rr) \/
              (rr = prod_role rp /\ re <= rs_vc (es_roles (bar_sync_apply st0 [prod_role rp]) (prod_role rp)) (prod_role rp)))).
          { intros y Hy; rewrite Esl, B5; destruct (Hcv y Hy) as (Oy & Wy & Vy & Wry & Rdy).
            split; [exact Oy|split; [|split; [|split]]].
            - destruct (sl_writer (es_slots st y)) as [[wq we]|].
              + destruct Wy as [(E1 & E2 & E3 & E4 & E5)|(E1 & E2 & E3)];
                  [left; repeat split; try assumption; eapply Nat.le_trans; [exact E5|apply Hvc_mono]
                  |right; repeat split; try assumption; eapply Nat.le_trans; [exact E2|apply Hvc_mono]].
              + destruct Wy as [Hnv Hnwr]; split; [|exact Hnwr].
                intro Hin; apply in_app_or in Hin as [Hdw_y|Hvis_y]; [|exact (Hnv Hvis_y)].
                rewrite Forall_forall in Hdw_wr; exact (Hnwr (Hdw_wr y Hdw_y)).
            - intros Hin; apply in_app_or in Hin as [Hdw_y|Hvis_y]; [|exact (Vy Hvis_y)].
              rewrite Forall_forall in Hdw_wr; destruct (Wry (Hdw_wr y Hdw_y)) as (Hpx & _ & we & Hw & _); rewrite Hw, Hpx; split; discriminate.
            - intros Hin; destruct (Wry Hin) as (P1 & R1' & we & W1 & Hwe); repeat split; try assumption; exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]].
            - intros rr re Hin; destruct (Rdy rr re Hin) as [[H1 H2]|[H1 H2]];
                [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]
                |right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]]. }
          rewrite Eppc'; destruct Hcpc'_cases as [(-> & Hall_wr)|(rsc0 & stps0 & ->)].
          -- split; [reflexivity|intros y Hy; destruct (Hinv_y y Hy) as (Oy & _ & _ & Wry & _); destruct (Wry (Hall_wr y Hy)) as (P1 & R1' & W1); repeat split; assumption].
          -- split; [reflexivity|exact Hinv_y].
        * split; [intros c ph cvc Hc Hlt Hcv q0; eapply Nat.le_trans; [exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|apply Hvc_mono]|].
          split; [exact Hvc2|split; [exact Hvc3|split; [intros ph cvce Hlt Hcv q0; rewrite Eppc in Hvc4; rewrite Cps in Hlt; eapply Nat.le_trans; [exact (Hvc4 ph cvce Hlt Hcv q0)|apply Hvc_mono]|intros Hfr; rewrite Cpf, Cprp in Hfr; rewrite rev_of_succ, Nat.eqb_refl in Hfr by assumption; lia]]].
      + eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
          try exact Hwf; try exact Hs0; try exact Hpwf0; try exact (Hst s0 Hs0);
          try (intros; rewrite Emb, B6; reflexivity); try (intros y _; rewrite Esl, B5; reflexivity);
          try (intros c y Hc _; destruct (Hbk c) as (Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2, B4; reflexivity);
          try (intros r q0 _; apply Hvc_mono); try (intros c _; reflexivity); try (intros _; rewrite Eppc'; exact I);
          try (intros g0 ds0 rsc0 cs0 rst0 Heq; rewrite Eppc in Heq; discriminate).
        * rewrite Eppc; exact (proj1 (Hp'_cnt s0)).
        * rewrite Eppc; exact (proj1 (proj2 (Hp'_cnt s0))).
        * rewrite Eppc, (proj1 (proj2 (proj2 (Hp'_cnt s0)))); unfold p_raw_pass_of; rewrite Hcm; reflexivity.
        * rewrite Eppc, (proj2 (proj2 (proj2 (Hp'_cnt s0)))); unfold p_full_of; rewrite Hcm; reflexivity.
        * rewrite Eppc; intros Es0; unfold s in *; congruence.
    - (* Case 3: Consumer private barrier b = cons_bar c, ps = [c], n = 128 *)
      rewrite Eps in *.
      assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
      destruct (Hcs c Hc) as (Hpc & Hcwf & Hcq & Hcuf & Hcpr).
      rewrite Ecpc in Hpc, Hcwf, Hcq, Hcuf, Hcpr.
      destruct Hcwf as (Hg & Hdr & Hepwf & Hrest_ok & Hvc_rest & Hv0_in & Hvr_in).
      assert (Hpriv_nonempty : pcr_vote_slot rp c <> None \/ pcr_bulk_slots rp c <> []).
      { destruct Hecases as [(vs & gen & ->)|[(vs & gen & ->)|[(sls & psc & ->)|[(sls & psc & ->)|[(s & rds & msc & psc & ->)|(s & psc & ->)]]]]];
          cbn [epi_pc_wf] in Hepwf.
        - left; destruct Hepwf as [Ev _]; rewrite Ev; discriminate.
        - left; destruct Hepwf as [Ev _]; rewrite Ev; discriminate.
        - right; destruct Hepwf as (Hne & _ & Hin & _); clear - Hne Hin; destruct sls as [|x0 tl]; [congruence|inversion Hin as [|? ? Hx0 _]; intro E; rewrite E in Hx0; exact Hx0].
        - right; destruct Hepwf as (Hne & _ & Hin & _); clear - Hne Hin; destruct sls as [|x0 tl]; [congruence|inversion Hin as [|? ? Hx0 _]; intro E; rewrite E in Hx0; exact Hx0].
        - right; destruct Hepwf as [Hs_in _]; intro E; rewrite E in Hs_in; exact Hs_in.
        - right; destruct Hepwf as [Hs_in _]; intro E; rewrite E in Hs_in; exact Hs_in. }
      assert (Hcbar_lt : cons_bar c < 16).
      { pose proof (pcr_Hpriv_bars rp Hwf (ex_intro _ c (conj Hc Hpriv_nonempty))) as Hle; unfold cons_bar; lia. }
      assert (Hawf : act_wf st (ActBarSync (cons_bar c) [c] 128) = true).
      { apply act_wf_single_bar; try assumption; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity. }
      assert (Hbok : bar_ok st (cons_bar c) [c] 128 = true)
        by (apply bar_ok_none_or_same; exact (proj2 (proj2 Hcpr) Hpriv_nonempty)).
      split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hbok; discriminate|].
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite Hbok in Hst'. injection Hst' as <-.
      set (st0 := bar_bind st (cons_bar c) [c] 128).
      assert (Hbind_eq :
        es_n_roles st0 = es_n_roles st /\ es_n_slots st0 = es_n_slots st /\ es_role_threads st0 = es_role_threads st /\
        es_roles st0 = es_roles st /\ es_slots st0 = es_slots st /\ es_mbars st0 = es_mbars st /\
        es_syncs st0 = es_syncs st /\ es_unfenced st0 = es_unfenced st /\
        (forall b', es_bars st0 b' = if b' =? cons_bar c then Some ([c], 128) else es_bars st b')).
      { unfold st0; destruct (proj2 (proj2 Hcpr) Hpriv_nonempty) as [Eb|Eb];
          [unfold bar_bind; rewrite Eb; repeat split; intros b'; cbn; destruct (Nat.eqb_spec b' (cons_bar c)); reflexivity
          |rewrite (bar_bind_bound st _ _ _ _ Eb); repeat split; intros b'; destruct (Nat.eqb_spec b' (cons_bar c)) as [->|]; [exact Eb|reflexivity]]. }
      destruct Hbind_eq as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      pose proof (bar_sync_keeps_queues st0 [c]) as Hbk.
      pose proof (bar_sync_keeps_bulk_syncs st0 [c]) as Hbs.
      destruct (Hbk 0) as (_ & _ & _ & Esl & Emb & _ & Ebr & Euf & Enr & Ens & Eth).
      assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles (bar_sync_apply st0 [c]) r) q0).
      { intros r q0; destruct (Nat.eq_dec r c) as [Hrc|Hne].
        - rewrite Hrc, <- B4; apply bar_sync_vc_mono; left; reflexivity.
        - unfold bar_sync_apply, log_sync; cbn [es_roles upd_role fold_left]; rewrite !(proj2 (Nat.eqb_neq r c) Hne), B4; lia. }
      assert (Esy : es_syncs (bar_sync_apply st0 [c]) = [c] :: es_syncs st) by (rewrite (proj2 (proj2 (Hbs c))), B7; reflexivity).
      (* Choose next consumer PC cpc' and prove its 4 properties *)
      assert (Hnext : exists cpc',
        pass_barrier p [c] c = cons_pc_prog rp P c cpc' /\
        cons_pc_wf rp P c cpc' /\
        cons_is_tail_post rp cpc' = false /\
        (forall s, c_pass_of rp P cpc' s = rev_of (pcr_R rp) (S g) s /\ c_arr_of rp P cpc' s = rev_of (pcr_R rp) (S g) s) /\
        cons_queue_ok rp P (bar_sync_apply st0 [c]) c cpc' /\
        cons_unfenced_ok rp (bar_sync_apply st0 [c]) c cpc' /\
        cons_priv_ok rp P (bar_sync_apply st0 [c]) c cpc').
      { assert (Hpb_c : pass_barrier p [c] c = tail (cons_pc_prog rp P c (CEpi g epc erest)))
          by (unfold pass_barrier; cbn [nat_in_list existsb]; rewrite Nat.eqb_refl, Hpc; cbn [orb]; reflexivity).
        assert (Hidle_b : forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_idle st c x -> bulk_slot_idle (bar_sync_apply st0 [c]) c x).
        { intros x Hx (O & Px & W & R); unfold bulk_slot_idle; rewrite Esl, B5; split; [exact O|split; [exact Px|split]].
          - destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W; split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]|exact I].
          - intros rr0 re0 Hin; destruct (R rr0 re0 Hin); split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]. }
        assert (Hwr_b : forall x px own, In x (pcr_bulk_slots rp c) -> bulk_slot_written st c x px own -> bulk_slot_written (bar_sync_apply st0 [c]) c x px own).
        { intros x px own Hx (O & Px & [we [W Hwe]] & R); unfold bulk_slot_written; rewrite Esl, B5; repeat split; try assumption; exists we; split; [exact W|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]]. }
        assert (Hidle_v : forall vs ng, pcr_vote_slot rp c = Some vs -> cons_vote_idle P st c vs ng -> cons_vote_idle P (bar_sync_apply st0 [c]) c vs ng).
        { intros vs ng Ev (W & R & Px & Ow); unfold cons_vote_idle; rewrite Esl, B5, Esy; repeat split; try assumption.
          destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try exact Ow.
          destruct Ow as (Fr & Fg & Frd); repeat split; try assumption.
          rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); cbv beta iota in Frd |- *;
            apply andb_prop in Frd as [H1 H2]; apply andb_prop in H1 as [Hr1 Hk1]; apply Nat.leb_le in Hk1;
            apply andb_true_iff; split; [apply andb_true_iff; split; [exact Hr1|apply Nat.leb_le; cbn [length]; lia]|apply synced_since_cons_mono; assumption]. }
        assert (Hbq_eq : rs_bulk_queue (es_roles (bar_sync_apply st0 [c]) c) = rs_bulk_queue (es_roles st c)) by (rewrite (proj1 (Hbs c)), B4; reflexivity).
        assert (Hbp_eq : rs_bulk_pending (es_roles (bar_sync_apply st0 [c]) c) = rs_bulk_pending (es_roles st c)) by (rewrite (proj1 (proj2 (Hbs c))), B4; reflexivity).
        assert (Hbar_c : es_bars (bar_sync_apply st0 [c]) (cons_bar c) = Some ([c], 128)) by (rewrite Ebr, B9, Nat.eqb_refl; reflexivity).
        destruct Hcpr as (Hv & Hb & _).
        destruct Hecases as [(vs & gen & ->)|[(vs & gen & ->)|[(sls & psc & ->)|[(sls & psc & ->)|[(s & rds & msc & psc & ->)|(s & psc & ->)]]]]].
        - (* EpVote vs gen 1 -> EpVote vs gen 2 *)
          exists (CEpi g (EpVote vs gen 2) erest).
          split; [rewrite Hpb_c; reflexivity|].
          split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; destruct Hepwf as [Ev _]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
          split; [reflexivity|split; [intros; split; reflexivity|]].
          split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
          split; [intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
          split; [|split; [|intros _; right; exact Hbar_c]].
          + unfold cons_vote_ok in *; destruct Hepwf as [Ev _]; rewrite Ev in Hv |- *.
            destruct Hv as (E0 & W & R & Px & fb & Ow & Fr & Fg & Fs & Fnext & Frd).
            rewrite Esl, B5, Esy; repeat split; try assumption.
            exists fb; repeat split; try assumption; [exact (le_S _ _ Fs)|apply synced_since_cons_here; [exact Fs|left; reflexivity|left; reflexivity]|].
            rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); cbv beta iota in Frd |- *; apply andb_prop in Frd as [H1 H2]; apply Nat.leb_le in H2; apply andb_true_iff; split; [exact H1|apply Nat.leb_le; cbn [length]; lia].
          + cbn [cons_bulk_ok] in *; destruct Hb as (Q1 & Q2 & Hbi); rewrite Hbq_eq, Hbp_eq; split; [exact Q1|split; [exact Q2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))]].
        - (* EpVote vs gen 3 -> cons_epi_items_pc c g erest *)
          cbn [epi_pc_has_vote] in Hvc_rest.
          destruct (cons_epi_items_pc_props c g erest Hc Hg Hdr Hrest_ok ltac:(lia) Hvr_in)
            as (Eprog & Ewf & Ecnt & Etp & Eqf & Euff & Eprf).
          exists (cons_epi_items_pc rp P c g erest).
          split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; symmetry; exact Eprog|].
          split; [exact Ewf|split; [exact Etp|split; [exact Ecnt|]]].
          destruct (Hbk c) as (Q1 & Q2 & Q3 & _); destruct Hcq as (Hps & Hpr0' & Hpq0).
          split; [apply Eqf; rewrite ?Q1, ?Q2, ?Q3, B4; assumption|].
          split; [apply Euff; intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
          assert (Hno_vote : existsb epi_has_vote_item erest = false).
          { destruct (existsb epi_has_vote_item erest) eqn:Ex; [|reflexivity].
            apply existsb_exists in Ex as (it & Hin & Hit).
            assert (Hpos : 0 < epi_vote_count erest).
            { unfold epi_vote_count; destruct (filter (fun it0 => match it0 with EpiVote _ _ => true | _ => false end) erest) eqn:Ef; [|cbn; lia].
              assert (Hin' : In it (filter (fun it0 => match it0 with EpiVote _ _ => true | _ => false end) erest))
                by (apply filter_In; split; [exact Hin|destruct it; try discriminate; reflexivity]).
              rewrite Ef in Hin'; destruct Hin'. }
            lia. }
          destruct Hb as (Qb1 & Qb2 & Hbi).
          eapply Eprf with (ng := S g); [rewrite Hno_vote; lia| |rewrite Hbq_eq; exact Qb1|rewrite Hbp_eq; exact Qb2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))|intros _; right; exact Hbar_c].
          intros vs0 Ev; unfold cons_vote_ok in Hv; rewrite Ev in Hv.
          destruct Hv as (E0 & W & R & Px & fb & Ow & Fr & Fg & Fnext & Frd).
          unfold cons_vote_idle; rewrite Esl, B5, Esy; repeat split; try assumption.
          rewrite Ow; repeat split; try assumption.
          + intros g' gen' Hg' Hlt Hin; rewrite Fg; exact (Fnext g' gen' Hg' Hlt Hin).
          + rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); cbv beta iota in Frd |- *; apply andb_prop in Frd as [Hrr Hk]; apply Nat.leb_le in Hk; apply Nat.eqb_eq in Hrr; subst rr.
            apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.eqb_refl|apply Nat.leb_le; cbn [length]; lia]|apply synced_since_cons_here; [exact Hk|left; reflexivity|left; reflexivity]].
        - (* EpBulkSync sls 1 psc -> EpBulkSync sls 2 psc *)
          exists (CEpi g (EpBulkSync sls 2 psc) erest).
          split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; reflexivity|].
          split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; destruct Hepwf as (A1 & A2 & A3 & _ & A5); repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
          split; [reflexivity|split; [intros; split; reflexivity|]].
          split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
          split; [intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
          split; [|split; [|intros _; right; exact Hbar_c]].
          + unfold cons_vote_ok in *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv; apply Hidle_v; assumption.
          + cbn [cons_bulk_ok] in *; destruct Hb as (Q1 & Q2 & Hx); rewrite Hbq_eq, Hbp_eq; split; [exact Q1|split; [exact Q2|intros x Hxin; specialize (Hx x Hxin); destruct (nat_in_list x sls); [exact (Hwr_b x _ _ Hxin Hx)|exact (Hidle_b x Hxin Hx)]]].
        - (* EpBulkSync sls 5 psc -> EpSc psc or cons_epi_items_pc c g erest *)
          destruct Hepwf as (_ & _ & _ & _ & Hpsc).
          destruct Hb as (Qb1 & Qb2 & Hbi).
          destruct psc as [|a1 psc'].
          + cbn [epi_pc_has_vote] in Hvc_rest.
            destruct (cons_epi_items_pc_props c g erest Hc Hg Hdr Hrest_ok Hvc_rest Hvr_in)
              as (Eprog & Ewf & Ecnt & Etp & Eqf & Euff & Eprf).
            exists (cons_epi_items_pc rp P c g erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; symmetry; exact Eprog|].
            split; [exact Ewf|split; [exact Etp|split; [exact Ecnt|]]].
            destruct (Hbk c) as (Q1 & Q2 & Q3 & _); destruct Hcq as (Hps & Hpr0' & Hpq0).
            split; [apply Eqf; rewrite ?Q1, ?Q2, ?Q3, B4; assumption|].
            split; [apply Euff; intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
            eapply Eprf with (ng := if existsb epi_has_vote_item erest then g else S g);
              [lia| |rewrite Hbq_eq; exact Qb1|rewrite Hbp_eq; exact Qb2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))|intros _; right; exact Hbar_c].
            intros vs Ev; unfold cons_vote_ok in Hv; rewrite Ev in Hv; cbn [c_vote_next_g] in Hv; apply Hidle_v; assumption.
          + exists (CEpi g (EpSc (a1 :: psc')) erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; reflexivity|].
            split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; repeat split; try assumption; [discriminate|intros vs0 gen0 H; discriminate]|].
            split; [reflexivity|split; [intros; split; reflexivity|]].
            split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
            split; [intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
            split; [|split; [|intros _; right; exact Hbar_c]].
            * unfold cons_vote_ok in *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv; cbn [c_vote_next_g] in *; apply Hidle_v; assumption.
            * cbn [cons_bulk_ok] in *; rewrite Hbq_eq, Hbp_eq; split; [exact Qb1|split; [exact Qb2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))]].
        - (* EpScrBar1 s rds msc psc -> EpScrRd or EpScrFence *)
          destruct Hepwf as (Hs_in & Hrds & Hmsc & Hpsc).
          destruct Hb as (Qb1 & Qb2 & Hx).
          assert (Hwr_to_sr : forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_written st c x VisGeneric OwnerNone -> bulk_slot_scratch_rd (bar_sync_apply st0 [c]) c x).
          { intros x Hxin Hw; destruct (Hwr_b x VisGeneric OwnerNone Hxin Hw) as (O & Px & W & R); unfold bulk_slot_scratch_rd; split; [exact O|split; [exact Px|split; [exact W|rewrite R; intros ? ? []]]]. }
          destruct rds as [|sc0 rds'].
          + exists (CEpi g (EpScrFence s msc psc) erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts flat_map app tail tl]; rewrite <- ?app_assoc; reflexivity|].
            split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; repeat split; try assumption; intros vs0 gen0 H; discriminate|].
            split; [reflexivity|split; [intros; split; reflexivity|]].
            split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
            split; [intros x Hin; rewrite Euf, B8 in Hin; exfalso; exact (Hcuf x Hin)|].
            split; [|split; [|intros _; right; exact Hbar_c]].
            * unfold cons_vote_ok in *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv; apply Hidle_v; assumption.
            * cbn [cons_bulk_ok] in *; rewrite Hbq_eq, Hbp_eq; split; [exact Qb1|split; [exact Qb2|intros x Hxin; specialize (Hx x Hxin); destruct (x =? s); [exact (Hwr_to_sr x Hxin Hx)|exact (Hidle_b x Hxin Hx)]]].
          + inversion Hrds as [|? ? Hsc0 Hrds']; subst.
            exists (CEpi g (EpScrRd s sc0 rds' msc psc) erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts flat_map app tail tl]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
            split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; repeat split; try assumption; intros vs0 gen0 H; discriminate|].
            split; [reflexivity|split; [intros; split; reflexivity|]].
            split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
            split; [intros x Hin; rewrite Euf, B8 in Hin; exfalso; exact (Hcuf x Hin)|].
            split; [|split; [|intros _; right; exact Hbar_c]].
            * unfold cons_vote_ok in *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv; apply Hidle_v; assumption.
            * cbn [cons_bulk_ok] in *; rewrite Hbq_eq, Hbp_eq; split; [exact Qb1|split; [exact Qb2|intros x Hxin; specialize (Hx x Hxin); destruct (x =? s); [exact (Hwr_to_sr x Hxin Hx)|exact (Hidle_b x Hxin Hx)]]].
        - (* EpScrBar2 s psc -> EpSc psc or cons_epi_items_pc c g erest *)
          destruct Hepwf as (_ & Hpsc).
          destruct Hb as (Qb1 & Qb2 & Hbi).
          destruct psc as [|a1 psc'].
          + cbn [epi_pc_has_vote] in Hvc_rest.
            destruct (cons_epi_items_pc_props c g erest Hc Hg Hdr Hrest_ok Hvc_rest Hvr_in)
              as (Eprog & Ewf & Ecnt & Etp & Eqf & Euff & Eprf).
            exists (cons_epi_items_pc rp P c g erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; symmetry; exact Eprog|].
            split; [exact Ewf|split; [exact Etp|split; [exact Ecnt|]]].
            destruct (Hbk c) as (Q1 & Q2 & Q3 & _); destruct Hcq as (Hps & Hpr0' & Hpq0).
            split; [apply Eqf; rewrite ?Q1, ?Q2, ?Q3, B4; assumption|].
            split; [apply Euff; intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
            eapply Eprf with (ng := if existsb epi_has_vote_item erest then g else S g);
              [lia| |rewrite Hbq_eq; exact Qb1|rewrite Hbp_eq; exact Qb2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))|intros _; right; exact Hbar_c].
            intros vs Ev; unfold cons_vote_ok in Hv; rewrite Ev in Hv; cbn [c_vote_next_g] in Hv; apply Hidle_v; assumption.
          + exists (CEpi g (EpSc (a1 :: psc')) erest).
            split; [rewrite Hpb_c; cbn [cons_pc_prog epi_pc_acts app tail tl]; rewrite <- ?app_assoc; reflexivity|].
            split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote] in *; repeat split; try assumption; [discriminate|intros vs0 gen0 H; discriminate]|].
            split; [reflexivity|split; [intros; split; reflexivity|]].
            split; [destruct (Hbk c) as (Q1 & Q2 & Q3 & _); cbn [cons_queue_ok] in *; rewrite Q1, Q2, Q3, B4; exact Hcq|].
            split; [intros x Hin; rewrite Euf, B8 in Hin; exact (Hcuf x Hin)|].
            split; [|split; [|intros _; right; exact Hbar_c]].
            * unfold cons_vote_ok in *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv; cbn [c_vote_next_g] in *; apply Hidle_v; assumption.
            * cbn [cons_bulk_ok] in *; rewrite Hbq_eq, Hbp_eq; split; [exact Qb1|split; [exact Qb2|intros x Hx; exact (Hidle_b x Hx (Hbi x Hx))]]. }
      destruct Hnext as (cpc' & Hpc' & Hcwf' & Htp' & Hcnt' & Hcq' & Hcuf' & Hcpr').
      set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
      unfold main_inv.
      split; [congruence|split; [congruence|split; [congruence|]]].
      split; [rewrite Ebr, B9, (proj2 (Nat.eqb_neq 0 (cons_bar c)) ltac:(unfold cons_bar; lia)); exact Hbr|].
      split; [intro Hcm; rewrite Ebr, B9, (proj2 (Nat.eqb_neq (prod_bar rp) (cons_bar c)) ltac:(unfold prod_bar, cons_bar; lia)); exact (Hpbr Hcm)|].
      split; [intros r Hr; unfold pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq r c) ltac:(unfold n_roles in *; lia)); cbn [orb]; apply Hhi; exact Hr|].
      split; [destruct (Hbk (prod_role rp)) as (Q1 & Q2 & Q3 & _); destruct (Hbs (prod_role rp)) as (Q4 & Q5 & _); rewrite Q1, Q2, Q3, Q4, Q5, B4; exact Hpq|].
      split; [intros m Hm; rewrite Emb, B6; apply Hmn; exact Hm|].
      exists ppc, cpcs'.
      split; [intros s0 x Hs0 Hx Hpx; rewrite Esl, B5 in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
      split; [intros r x Hin; rewrite Euf, B8 in Hin; exact (Huf r x Hin)|].
      split; [unfold pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); cbn [orb]; exact Hpp|].
      split; [exact Hpwf|].
      split.
      { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
        - split; [exact Hpc'|split; [exact Hcwf'|split; [exact Hcq'|split; [exact Hcuf'|exact Hcpr']]]].
        - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr1).
          assert (Hrc : es_roles (bar_sync_apply st0 [c]) c0 = es_roles st c0)
            by (unfold bar_sync_apply, log_sync; cbn [es_roles upd_role fold_left]; rewrite !(proj2 (Nat.eqb_neq c0 c) Hne), B4; reflexivity).
          split; [unfold pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); cbn [orb]; exact Hp0|].
          split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc; exact Hq0|]].
          split; [intros x Hin; rewrite Euf, B8 in Hin; exact (Huf0 x Hin)|].
          eapply cons_priv_ok_frame with (st1 := st); try eassumption; try (intros; rewrite Esl, B5; reflexivity);
            try (rewrite Hrc; reflexivity); try (rewrite Hrc; lia).
          + rewrite Ebr, B9, (proj2 (Nat.eqb_neq (cons_bar c0) (cons_bar c)) ltac:(unfold cons_bar; lia)); reflexivity.
          + right; exists [c]; exact Esy. }
      split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Htp'; rewrite <- (Htp c Hc), Ecpc; reflexivity|exact (Htp c0 Hc0)]|].
      intros s0 Hs0.
      eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
        try (intros; rewrite Emb, B6; reflexivity); try (intros x _; rewrite Esl, B5; reflexivity);
        try (intros c0 x Hc0 _; destruct (Hbk c0) as (Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2, B4; reflexivity);
        try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
        try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
      + intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; exact (proj1 (Hcnt' s0))|reflexivity].
      + intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; exact (proj2 (Hcnt' s0))|reflexivity].
      + destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
  Qed.

End SafeSteps.

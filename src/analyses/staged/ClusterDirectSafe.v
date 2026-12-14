(** * Safety invariant and producer/TMA step preservation for 2-CTA Cluster Direct-RNE (KCert #1702 Part 2)

    Defines the finite PC representation and global invariant [cld_inv] for any [cld_program]
    (analyses/staged/ClusterDirectDef.v), proves initial-state establishment [cld_inv_init],
    and proves preservation across init-phase steps, producer steps (including early multicast
    peer legs), and [ActMbarTmaComplete] steps.

    Consumer/epilogue/closing-cluster-barrier steps and the final [cld_program_safe] theorem
    are in analyses/staged/ClusterDirectSafeCons.v.

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower ClusterDirectDef.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

(** ** 1. Basic Arithmetic & Epoch-State Helpers *)

Lemma cld_role_threads_sum_repeat : forall (cp : cld_params) (st : epoch_state) rs,
  es_role_threads st = cld_threads ->
  role_threads_sum st rs = length rs * 128.
Proof.
  intros cp st rs Hth. induction rs as [|r rs IH]; cbn; [reflexivity|].
  fold (role_threads_sum st rs). rewrite Hth, IH. unfold cld_threads. lia.
Qed.

Lemma cld_layout_okb : forall cp st,
  es_n_roles st = 2 * cld_n_roles_cta cp ->
  es_role_threads st = cld_threads ->
  roles_layout_ok st = true.
Proof.
  intros cp st Hnr Hth. unfold roles_layout_ok, layout_okb.
  rewrite forallb_forall. intros r _. rewrite Hth. reflexivity.
Qed.

Lemma cld_role_wg_okb : forall (cp : cld_params) st r,
  es_role_threads st = cld_threads ->
  role_wg_okb st r = true.
Proof.
  intros cp st r Hth. unfold role_wg_okb, role_start.
  rewrite (cld_role_threads_sum_repeat cp st _ Hth), length_seq, Hth.
  unfold cld_threads. rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Lemma cld_act_wf_simple : forall (cp : cld_params) st a,
  cld_wf cp ->
  es_n_roles st = 2 * cld_n_roles_cta cp ->
  es_n_slots st = 2 * cld_S cp ->
  es_role_threads st = cld_threads ->
  match a with
  | ActGenericWrite r s | ActGenericRead r s => r < 2 * cld_n_roles_cta cp /\ s < 2 * cld_S cp
  | ActScalarRegRead r _ | ActScalarRegWrite r _
  | ActFenceProxyAsync r _ | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _
  | ActBulkCommit r | ActBulkWait r _
  | ActMbarInit r _ _ | ActFenceMbarInit r
  | ActMbarExpectTx r _ _ _ | ActMbarArrive r _ _ _ | ActMbarTryWait r _ _ _
  | ActMbarArriveWarps r _ => r < 2 * cld_n_roles_cta cp
  | ActWgmmaIssue r ss _ | ActBulkStoreIssue r ss | ActMbarTmaIssue r _ ss =>
      r < 2 * cld_n_roles_cta cp /\ Forall (fun s => s < 2 * cld_S cp) ss
  | ActBarSync b ps th =>
      ps <> [] /\ Forall (fun r => r < 2 * cld_n_roles_cta cp) ps /\
      NoDup ps /\ length ps * 128 = th /\ b < 16
  | ActClusterSync ps th =>
      Forall (fun r => r < 2 * cld_n_roles_cta cp) ps /\ NoDup ps /\
      length ps = 2 * cld_n_roles_cta cp /\ length ps * 128 = th
  | ActMbarTmaComplete _ => True
  | _ => False
  end ->
  act_wf st a = true.
Proof.
  intros cp st a Hwf Hnr Hns Hth Hcond.
  unfold act_wf. rewrite (cld_layout_okb cp st Hnr Hth). cbn [andb].
  destruct a; try contradiction; cbn [act_shape_ok];
    unfold role_ok, slot_ok; rewrite ?Hnr, ?Hns;
    try (rewrite (cld_role_wg_okb cp) by exact Hth);
    repeat rewrite andb_true_iff;
    try solve [apply Nat.ltb_lt; lia];
    try solve [split; [apply Nat.ltb_lt; lia | reflexivity]];
    try solve [destruct Hcond as [Hr Hs]; split; [apply Nat.ltb_lt; exact Hr | apply Nat.ltb_lt; exact Hs]];
    try solve [destruct Hcond as [Hr Hss]; repeat split;
         [apply Nat.ltb_lt; exact Hr |
          rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hss; exact (Hss x Hx)]];
    try reflexivity.
  - destruct Hcond as [Hne [Hps [Hnd [Hlen Hb]]]].
    repeat split.
    + destruct participants; [contradiction | reflexivity].
    + rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hps; exact (Hps x Hx).
    + apply nodupb_of_NoDup; exact Hnd.
    + rewrite (cld_role_threads_sum_repeat cp st _ Hth). apply Nat.eqb_eq; exact Hlen.
    + apply Nat.ltb_lt; exact Hb.
  - destruct Hcond as [Hps [Hnd [Hlen Hth']]].
    repeat split.
    + rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hps; exact (Hps x Hx).
    + apply nodupb_of_NoDup; exact Hnd.
    + apply Nat.eqb_eq; exact Hlen.
    + rewrite (cld_role_threads_sum_repeat cp st _ Hth). apply Nat.eqb_eq; exact Hth'.
Qed.

(** ** 2. Finite Program Counters & Suffix Reconstruction *)

Inductive prod_tma_sub : Type :=
| PTmaLocal (done todo : list slot_id)
| PTmaMc (done : list slot_id) (mid : option slot_id) (todo : list slot_id).

Inductive prod_chunk_sub : Type :=
| PCTilePre (rem : list epoch_action)
| PCPre (rem : list epoch_action)
| PCWait
| PCMid (rem : list epoch_action)
| PCExp
| PCTma (ts : prod_tma_sub)
| PCPost (rem : list epoch_action).

Inductive prod_pc : Type :=
| PPInitSc (rem : list epoch_action)
| PPMbar (idx : nat) (is_empty : bool)
| PPFence
| PPBar0
| PPCSync0
| PPPre (rem : list epoch_action)
| PPChunk (t ck : nat) (sub : prod_chunk_sub)
| PPCSyncEnd
| PPDone.

Inductive epi_item_sub : Type :=
| EISc (rem : list epoch_action)
| EIBulkW (done : list (list epoch_action * slot_id)) (cur_sc : list epoch_action) (cur_s : slot_id)
          (todo : list (list epoch_action * slot_id)) (post_sc : list epoch_action)
| EIBulkTail (writes : list (list epoch_action * slot_id)) (stage : nat) (post_sc : list epoch_action)
| EICarry (s : slot_id) (kind : nat) (rem : list epoch_action) (mid_sc post_sc : list epoch_action)
| EIConsBar.
(* For EICarry:
   kind = 0: pre_sc before GenericWrite s, then post_sc (CldEpiCarryWrite)
   kind = 1: post_sc after GenericWrite/Read
   kind = 2: pre_sc before GenericRead s, then mid_sc, GenericWrite s, post_sc (CldEpiCarryRW)
   kind = 3: mid_sc before GenericWrite s, then post_sc (CldEpiCarryRW after read)
   kind = 4: pre_sc before GenericRead s, then post_sc (CldEpiCarryRead) *)

Inductive cons_chunk_sub : Type :=
| CCTilePre (rem : list epoch_action)
| CCPre (rem : list epoch_action)
| CCWait
| CCFence
| CCIss (rem : list epoch_action)
| CCComm
| CCMid (rem : list epoch_action)
| CCPipeWait
| CCPipeArrL
| CCPipeArrR
| CCDrainWait
| CCDrainArrL
| CCDrainArrR.

Inductive cons_pc : Type :=
| CPInitSc (rem : list epoch_action)
| CPBar0
| CPCSync0
| CPPre (rem : list epoch_action)
| CPChunk (t ck : nat) (sub : cons_chunk_sub)
| CPEpi (t : nat) (sub : option epi_item_sub) (rem_its : list cld_epi_item)
| CPCSyncEnd
| CPDone.

Section CldSafeDef.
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

  (** Suffix reconstruction for producer PC *)
  Definition ptma_acts (k s : nat) (ts : prod_tma_sub) : list epoch_action :=
    let pr := cld_prod cp k in
    match ts with
    | PTmaLocal _ todo =>
        map (fun x => ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x]) todo ++
        flat_map (fun x =>
          [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x];
           ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) (cld_mc_slots cp k s)
    | PTmaMc _ None todo =>
        flat_map (fun x =>
          [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x];
           ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) todo
    | PTmaMc _ (Some x) todo =>
        ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x] ::
        flat_map (fun y =>
          [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k y];
           ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) y]]) todo
    end.

  Definition pchunk_tail (k t ck : nat) : list epoch_action :=
    flat_map (fun ck' => cld_prod_chunk_acts cp P k t ck') (seq (S ck) (C - S ck)) ++
    flat_map (fun t' =>
      cldp_prod_tile_pre P k t' ++
      flat_map (fun ck' => cld_prod_chunk_acts cp P k t' ck') (seq 0 C)) (seq (S t) (T - S t)) ++
    [csync L].

  Definition pchunk_acts (k t ck : nat) (sub : prod_chunk_sub) : list epoch_action :=
    let pr := cld_prod cp k in
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    match sub with
    | PCTilePre rem =>
        rem ++ flat_map (fun ck' => cld_prod_chunk_acts cp P k t ck') (seq 0 C) ++
        flat_map (fun t' =>
          cldp_prod_tile_pre P k t' ++
          flat_map (fun ck' => cld_prod_chunk_acts cp P k t' ck') (seq 0 C)) (seq (S t) (T - S t)) ++
        [csync L]
    | PCPre rem =>
        rem ++
        [ActMbarTryWait pr (cld_mempty cp k s) (negb (Nat.odd q)) true] ++
        cldp_prod_chunk_mid P k t ck ++
        [ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true] ++
        cld_prod_tma_acts cp k s ++
        cldp_prod_chunk_post P k t ck ++ pchunk_tail k t ck
    | PCWait =>
        ActMbarTryWait pr (cld_mempty cp k s) (negb (Nat.odd q)) true ::
        cldp_prod_chunk_mid P k t ck ++
        [ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true] ++
        cld_prod_tma_acts cp k s ++
        cldp_prod_chunk_post P k t ck ++ pchunk_tail k t ck
    | PCMid rem =>
        rem ++
        [ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true] ++
        cld_prod_tma_acts cp k s ++
        cldp_prod_chunk_post P k t ck ++ pchunk_tail k t ck
    | PCExp =>
        ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true ::
        cld_prod_tma_acts cp k s ++
        cldp_prod_chunk_post P k t ck ++ pchunk_tail k t ck
    | PCTma ts =>
        ptma_acts k s ts ++ cldp_prod_chunk_post P k t ck ++ pchunk_tail k t ck
    | PCPost rem =>
        rem ++ pchunk_tail k t ck
    end.

  Definition prod_pc_acts (k : nat) (pc : prod_pc) : list epoch_action :=
    let pr := cld_prod cp k in
    let body_cs := cld_prod_body cp P k ++ [csync L] in
    match pc with
    | PPInitSc rem => rem ++ cld_mbar_init_acts cp k ++ [cld_bar0 cp k; csync L] ++ body_cs
    | PPMbar idx is_empty =>
        (if is_empty then [ActMbarInit pr (cld_mempty cp k idx) (cld_empty_arrivals cp)]
         else [ActMbarInit pr (cld_mfull cp k idx) 1;
               ActMbarInit pr (cld_mempty cp k idx) (cld_empty_arrivals cp)]) ++
        flat_map (fun s =>
          [ActMbarInit pr (cld_mfull cp k s) 1;
           ActMbarInit pr (cld_mempty cp k s) (cld_empty_arrivals cp)]) (seq (S idx) (R - S idx)) ++
        [ActFenceMbarInit pr; cld_bar0 cp k; csync L] ++ body_cs
    | PPFence => ActFenceMbarInit pr :: cld_bar0 cp k :: csync L :: body_cs
    | PPBar0 => cld_bar0 cp k :: csync L :: body_cs
    | PPCSync0 => csync L :: body_cs
    | PPPre rem =>
        rem ++
        flat_map (fun t =>
          cldp_prod_tile_pre P k t ++
          flat_map (fun ck => cld_prod_chunk_acts cp P k t ck) (seq 0 C)) (seq 0 T) ++
        [csync L]
    | PPChunk t ck sub => pchunk_acts k t ck sub
    | PPCSyncEnd => [csync L]
    | PPDone => []
    end.

  (** Suffix reconstruction for consumer PC *)
  Definition epi_bulk_tail_acts (k c : nat) (writes : list (list epoch_action * slot_id)) (stage : nat)
      (post_sc : list epoch_action) : list epoch_action :=
    let r := cld_role cp k c in
    let tail :=
      [ActFenceProxyAsync r false;
       ActBarSync (cld_cons_bar cp k c) [r] 128;
       ActBulkStoreIssue r (map (fun p => cld_slot cp k (snd p)) writes);
       ActBulkCommit r;
       ActBulkWait r 0;
       ActBarSync (cld_cons_bar cp k c) [r] 128] in
    skipn stage tail ++ post_sc.

  Definition epi_sub_acts (k c : nat) (sub : epi_item_sub) : list epoch_action :=
    let r := cld_role cp k c in
    match sub with
    | EISc rem => rem
    | EIBulkW done cur_sc cur_s todo post_sc =>
        cur_sc ++ [ActGenericWrite r (cld_slot cp k cur_s)] ++
        flat_map (fun p => fst p ++ [ActGenericWrite r (cld_slot cp k (snd p))]) todo ++
        epi_bulk_tail_acts k c (done ++ (cur_sc, cur_s) :: todo) 0 post_sc
    | EIBulkTail writes stage post_sc => epi_bulk_tail_acts k c writes stage post_sc
    | EICarry s 0 rem _ post_sc => rem ++ [ActGenericWrite r (cld_slot cp k s)] ++ post_sc
    | EICarry _ 1 rem _ _ => rem
    | EICarry s 2 rem mid_sc post_sc =>
        rem ++ [ActGenericRead r (cld_slot cp k s)] ++ mid_sc ++ [ActGenericWrite r (cld_slot cp k s)] ++ post_sc
    | EICarry s 3 rem _ post_sc => rem ++ [ActGenericWrite r (cld_slot cp k s)] ++ post_sc
    | EICarry s _ rem _ post_sc => rem ++ [ActGenericRead r (cld_slot cp k s)] ++ post_sc
    | EIConsBar => [ActBarSync (cld_cons_bar cp k c) [r] 128]
    end.

  Definition ctile_tail (k c t : nat) : list epoch_action :=
    flat_map (fun t' =>
      cldp_cons_tile_pre P k c t' ++
      flat_map (fun ck' => cld_cons_chunk_acts cp P k c t' ck') (seq 0 C) ++
      flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t')) (seq (S t) (T - S t)) ++
    [csync L].

  Definition cchunk_tail (k c t ck : nat) : list epoch_action :=
    flat_map (fun ck' => cld_cons_chunk_acts cp P k c t ck') (seq (S ck) (C - S ck)) ++
    flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t) ++
    ctile_tail k c t.

  Definition cchunk_acts (k c t ck : nat) (sub : cons_chunk_sub) : list epoch_action :=
    let r := cld_role cp k c in
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    let sp := (g - 1) mod R in
    let pipe := if negb (ck =? 0) then [ActWgmmaWait r 1] ++ cld_cons_release_acts cp k c sp else [] in
    let drain := if ck =? C - 1 then [ActWgmmaWait r 0] ++ cld_cons_release_acts cp k c s else [] in
    match sub with
    | CCTilePre rem =>
        rem ++
        flat_map (fun ck' => cld_cons_chunk_acts cp P k c t ck') (seq 0 C) ++
        flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t) ++
        ctile_tail k c t
    | CCPre rem =>
        rem ++ [ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false; ActWgmmaFence r] ++
        cldp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit r] ++
        cldp_cons_chunk_mid P k c t ck ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCWait =>
        ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false :: ActWgmmaFence r ::
        cldp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit r] ++
        cldp_cons_chunk_mid P k c t ck ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCFence =>
        ActWgmmaFence r ::
        cldp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit r] ++
        cldp_cons_chunk_mid P k c t ck ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCIss rem =>
        rem ++ [ActWgmmaCommit r] ++ cldp_cons_chunk_mid P k c t ck ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCComm =>
        ActWgmmaCommit r :: cldp_cons_chunk_mid P k c t ck ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCMid rem => rem ++ pipe ++ drain ++ cchunk_tail k c t ck
    | CCPipeWait => ActWgmmaWait r 1 :: cld_cons_release_acts cp k c sp ++ drain ++ cchunk_tail k c t ck
    | CCPipeArrL => ActMbarArrive r (cld_mempty cp k sp) 1 false ::
                    ActMbarArriveWarps r (cld_mempty cp (1 - k) sp) :: drain ++ cchunk_tail k c t ck
    | CCPipeArrR => ActMbarArriveWarps r (cld_mempty cp (1 - k) sp) :: drain ++ cchunk_tail k c t ck
    | CCDrainWait => ActWgmmaWait r 0 :: cld_cons_release_acts cp k c s ++ cchunk_tail k c t ck
    | CCDrainArrL => ActMbarArrive r (cld_mempty cp k s) 1 false ::
                     ActMbarArriveWarps r (cld_mempty cp (1 - k) s) :: cchunk_tail k c t ck
    | CCDrainArrR => ActMbarArriveWarps r (cld_mempty cp (1 - k) s) :: cchunk_tail k c t ck
    end.

  Definition cons_pc_acts (k c : nat) (pc : cons_pc) : list epoch_action :=
    let body_cs := cld_cons_body cp P k c ++ [csync L] in
    match pc with
    | CPInitSc rem => rem ++ [cld_bar0 cp k; csync L] ++ body_cs
    | CPBar0 => cld_bar0 cp k :: csync L :: body_cs
    | CPCSync0 => csync L :: body_cs
    | CPPre rem =>
        rem ++
        flat_map (fun t =>
          cldp_cons_tile_pre P k c t ++
          flat_map (fun ck => cld_cons_chunk_acts cp P k c t ck) (seq 0 C) ++
          flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t)) (seq 0 T) ++
        [csync L]
    | CPChunk t ck sub => cchunk_acts k c t ck sub
    | CPEpi t sub rem_its =>
        (match sub with Some sb => epi_sub_acts k c sb | None => [] end) ++
        flat_map (cld_epi_item_acts cp k c) rem_its ++ ctile_tail k c t
    | CPCSyncEnd => [csync L]
    | CPDone => []
    end.

  (** ** 3. Producer & Consumer Progress Counters Extracted from PCs *)

  Definition ppc_in_init (pc : prod_pc) : bool :=
    match pc with PPInitSc _ | PPMbar _ _ | PPFence | PPBar0 | PPCSync0 => true | _ => false end.

  Definition cpc_in_init (pc : cons_pc) : bool :=
    match pc with CPInitSc _ | CPBar0 | CPCSync0 => true | _ => false end.

  Definition ppc_g (pc : prod_pc) : nat :=
    match pc with
    | PPChunk t ck _ => t * C + ck
    | PPCSyncEnd | PPDone => T * C
    | _ => 0
    end.

  Definition ppc_past_wait (pc : prod_pc) : bool :=
    match pc with
    | PPChunk _ _ (PCMid _ | PCExp | PCTma _ | PCPost _) => true
    | _ => false
    end.

  Definition ppc_past_exp (pc : prod_pc) : bool :=
    match pc with
    | PPChunk _ _ (PCTma _ | PCPost _) => true
    | _ => false
    end.

  Definition ppc_own_issued (k s x : nat) (pc : prod_pc) : bool :=
    match pc with
    | PPChunk t ck (PCTma (PTmaLocal done _)) =>
        ((t * C + ck) mod R =? s) && nat_in_list x done
    | PPChunk t ck (PCTma (PTmaMc done mid _)) =>
        ((t * C + ck) mod R =? s) &&
        (nat_in_list x (cld_local_slots cp k s) || nat_in_list x done ||
         match mid with Some y => x =? y | None => false end)
    | PPChunk t ck (PCPost _) =>
        ((t * C + ck) mod R =? s) &&
        (nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s))
    | _ => false
    end.

  Definition ppc_peer_issued (k s x : nat) (pc : prod_pc) : bool :=
    match pc with
    | PPChunk t ck (PCTma (PTmaMc done _ _)) =>
        ((t * C + ck) mod R =? s) && nat_in_list x done
    | PPChunk t ck (PCPost _) =>
        ((t * C + ck) mod R =? s) && nat_in_list x (cld_mc_slots cp k s)
    | _ => false
    end.

  Definition ppc_own_legs_cur (k s : nat) (pc : prod_pc) : nat :=
    match pc with
    | PPChunk t ck (PCTma (PTmaLocal done _)) =>
        if (t * C + ck) mod R =? s then length done else 0
    | PPChunk t ck (PCTma (PTmaMc done mid _)) =>
        if (t * C + ck) mod R =? s then
          length (cld_local_slots cp k s) + length done + (match mid with Some _ => 1 | None => 0 end)
        else 0
    | PPChunk t ck (PCPost _) =>
        if (t * C + ck) mod R =? s then length (cld_local_slots cp k s) + length (cld_mc_slots cp k s) else 0
    | _ => 0
    end.

  Definition ppc_peer_legs_cur (k s : nat) (pc : prod_pc) : nat :=
    match pc with
    | PPChunk t ck (PCTma (PTmaMc done _ _)) =>
        if (t * C + ck) mod R =? s then length done else 0
    | PPChunk t ck (PCPost _) =>
        if (t * C + ck) mod R =? s then length (cld_mc_slots cp k s) else 0
    | _ => 0
    end.

  Definition p_own_legs_total (k : nat) (pc : prod_pc) (s : nat) : nat :=
    rev_of R (ppc_g pc) s * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s)) +
    ppc_own_legs_cur k s pc.

  Definition p_peer_legs_total (k : nat) (pc : prod_pc) (s : nat) : nat :=
    rev_of R (ppc_g pc) s * length (cld_mc_slots cp k s) +
    ppc_peer_legs_cur k s pc.

  Definition p_started (pc : prod_pc) (s : nat) : nat :=
    rev_of R (ppc_g pc) s + (if (ppc_g pc mod R =? s) && ppc_past_wait pc then 1 else 0).

  Definition p_exp (pc : prod_pc) (s : nat) : nat :=
    rev_of R (ppc_g pc) s + (if (ppc_g pc mod R =? s) && ppc_past_exp pc then 1 else 0).

  Definition p_leg_own (k : nat) (pc : prod_pc) (s x : nat) : nat :=
    rev_of R (ppc_g pc) s + (if ppc_own_issued k s x pc then 1 else 0).

  Definition p_leg_peer (k : nat) (pc : prod_pc) (s x : nat) : nat :=
    rev_of R (ppc_g pc) s + (if ppc_peer_issued k s x pc then 1 else 0).

  (** Consumer progress counters *)
  Definition cpc_g (pc : cons_pc) : nat :=
    match pc with
    | CPChunk t ck _ => t * C + ck
    | CPEpi t _ _ => S t * C
    | CPCSyncEnd | CPDone => T * C
    | _ => 0
    end.

  (** Number of chunks on stage [s] where consumer passed [try_wait full[k, s]]. *)
  Definition c_entered (pc : cons_pc) (s : nat) : nat :=
    match pc with
    | CPChunk t ck (CCTilePre _ | CCPre _ | CCWait) => rev_of R (t * C + ck) s
    | CPChunk t ck _ => rev_of R (S (t * C + ck)) s
    | CPEpi t _ _ => rev_of R (S t * C) s
    | CPCSyncEnd | CPDone => rev_of R (T * C) s
    | _ => 0
    end.

  (** Number of chunks on stage [s] where consumer drained WGMMA on [s]. *)
  Definition c_drained (pc : cons_pc) (s : nat) : nat :=
    match pc with
    | CPChunk t ck (CCTilePre _ | CCPre _ | CCWait | CCFence | CCIss _ | CCComm | CCMid _ | CCPipeWait) =>
        rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s
    | CPChunk t ck (CCPipeArrL | CCPipeArrR | CCDrainWait) =>
        rev_of R (t * C + ck) s
    | CPChunk t ck (CCDrainArrL | CCDrainArrR) =>
        rev_of R (S (t * C + ck)) s
    | CPEpi t _ _ => rev_of R (S t * C) s
    | CPCSyncEnd | CPDone => rev_of R (T * C) s
    | _ => 0
    end.

  (** Number of chunks on stage [s] where consumer executed local arrive on [empty[k, s]]. *)
  Definition c_arrL (pc : cons_pc) (s : nat) : nat :=
    match pc with
    | CPChunk t ck (CCTilePre _ | CCPre _ | CCWait | CCFence | CCIss _ | CCComm | CCMid _ | CCPipeWait | CCPipeArrL) =>
        rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s
    | CPChunk t ck (CCPipeArrR | CCDrainWait | CCDrainArrL) =>
        rev_of R (t * C + ck) s
    | CPChunk t ck CCDrainArrR =>
        rev_of R (S (t * C + ck)) s
    | CPEpi t _ _ => rev_of R (S t * C) s
    | CPCSyncEnd | CPDone => rev_of R (T * C) s
    | _ => 0
    end.

  (** Number of chunks on stage [s] where consumer executed remote [ActMbarArriveWarps] on [empty[1-k, s]]. *)
  Definition c_arrR (pc : cons_pc) (s : nat) : nat :=
    match pc with
    | CPChunk t ck (CCTilePre _ | CCPre _ | CCWait | CCFence | CCIss _ | CCComm | CCMid _ | CCPipeWait | CCPipeArrL | CCPipeArrR) =>
        rev_of R (if ck =? 0 then t * C else t * C + ck - 1) s
    | CPChunk t ck (CCDrainWait | CCDrainArrL | CCDrainArrR) =>
        rev_of R (t * C + ck) s
    | CPEpi t _ _ => rev_of R (S t * C) s
    | CPCSyncEnd | CPDone => rev_of R (T * C) s
    | _ => 0
    end.

  (** ** 4. Well-formedness of PCs *)

  Definition ppc_wf (k : nat) (pc : prod_pc) : Prop :=
    let pr := cld_prod cp k in
    match pc with
    | PPInitSc rem => forallb (is_sc_r pr) rem = true
    | PPMbar idx _ => idx < R
    | PPFence | PPBar0 | PPCSync0 | PPCSyncEnd | PPDone => True
    | PPPre rem => forallb (is_sc_r pr) rem = true
    | PPChunk t ck sub =>
        t < T /\ ck < C /\
        match sub with
        | PCTilePre rem => ck = 0 /\ forallb (is_sc_r pr) rem = true
        | PCPre rem | PCMid rem | PCPost rem => forallb (is_sc_r pr) rem = true
        | PCWait | PCExp => True
        | PCTma (PTmaLocal done todo) => done ++ todo = cld_local_slots cp k ((t * C + ck) mod R)
        | PCTma (PTmaMc done None todo) => done ++ todo = cld_mc_slots cp k ((t * C + ck) mod R)
        | PCTma (PTmaMc done (Some x) todo) => done ++ x :: todo = cld_mc_slots cp k ((t * C + ck) mod R)
        end
    end.

  Definition cpc_wf (k c : nat) (pc : cons_pc) (wmap : slot_id -> bool) : Prop :=
    let r := cld_role cp k c in
    match pc with
    | CPInitSc rem => forallb (is_sc_r r) rem = true /\ wmap = (fun _ => false)
    | CPBar0 | CPCSync0 => wmap = (fun _ => false)
    | CPPre rem => forallb (is_sc_r r) rem = true /\ wmap = (fun _ => false)
    | CPChunk t ck sub =>
        t < T /\ ck < C /\
        cld_tiles_epi_ok cp k c wmap (cldp_cons_tile_epi P k c) t (T - t) /\
        match sub with
        | CCTilePre rem => ck = 0 /\ forallb (is_sc_r r) rem = true
        | CCPre rem | CCMid rem => forallb (is_scx_r (cld_AR cp) r) rem = true
        | CCIss rem => forallb (cld_is_iss cp k c ((t * C + ck) mod R)) rem = true
        | CCPipeWait | CCPipeArrL | CCPipeArrR => 0 < ck
        | CCDrainWait | CCDrainArrL | CCDrainArrR => ck = C - 1
        | CCWait | CCFence | CCComm => True
        end
    | CPEpi t sub rem_its =>
        t < T /\
        match sub with
        | None =>
            cld_epi_items_ok cp k c wmap rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written wmap rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        | Some (EISc rem) =>
            forallb (is_sc_r r) rem = true /\
            cld_epi_items_ok cp k c wmap rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written wmap rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        | Some (EIBulkW done cur_sc cur_s todo post_sc) =>
            let ws := done ++ (cur_sc, cur_s) :: todo in
            NoDup (map snd ws) /\
            Forall (fun p => forallb (is_sc_r r) (fst p) = true /\ In (snd p) (cld_bulk_slots cp c)) ws /\
            forallb (is_sc_r r) cur_sc = true /\
            forallb (is_sc_r r) post_sc = true /\
            cld_epi_items_ok cp k c wmap rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written wmap rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        | Some (EIBulkTail ws stage post_sc) =>
            ws <> [] /\ NoDup (map snd ws) /\ stage <= 6 /\
            Forall (fun p => forallb (is_sc_r r) (fst p) = true /\ In (snd p) (cld_bulk_slots cp c)) ws /\
            forallb (is_sc_r r) post_sc = true /\
            cld_epi_items_ok cp k c wmap rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written wmap rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        | Some (EICarry s kind rem mid_sc post_sc) =>
            In s (cld_carry_slots cp c) /\ kind <= 4 /\
            forallb (is_sc_r r) rem = true /\ forallb (is_sc_r r) mid_sc = true /\ forallb (is_sc_r r) post_sc = true /\
            ((kind = 2 \/ kind = 4) -> wmap s = true) /\
            let w_after := if (kind =? 0) || (kind =? 2) || (kind =? 3)
                           then (fun x => if x =? s then true else wmap x) else wmap in
            cld_epi_items_ok cp k c w_after rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written w_after rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        | Some EIConsBar =>
            cld_epi_items_ok cp k c wmap rem_its /\
            cld_tiles_epi_ok cp k c (cld_epi_items_written wmap rem_its) (cldp_cons_tile_epi P k c) (S t) (T - S t)
        end
    | CPCSyncEnd | CPDone => True
    end.

  (** ** 5. The Global Cluster Safety Invariant *)

  Definition sum_cons (f : nat -> nat) : nat :=
    fold_right (fun c acc => f c + acc) 0 (seq 0 (cld_n_cons cp)).

  (** Active WGMMA stages queued in consumer [(k, c)]. *)
  Definition cons_queued_stages (pc : cons_pc) : list nat :=
    match pc with
    | CPChunk t ck (CCTilePre _ | CCPre _ | CCWait | CCFence | CCIss _ | CCComm) =>
        if ck =? 0 then [] else [(t * C + ck - 1) mod R]
    | CPChunk t ck (CCMid _ | CCPipeWait) =>
        if ck =? 0 then [(t * C + ck) mod R]
        else [(t * C + ck - 1) mod R; (t * C + ck) mod R]
    | CPChunk t ck (CCPipeArrL | CCPipeArrR | CCDrainWait) =>
        [(t * C + ck) mod R]
    | _ => []
    end.

  Definition cons_pending_stage (pc : cons_pc) : option nat :=
    match pc with
    | CPChunk t ck (CCIss _ | CCComm) => Some ((t * C + ck) mod R)
    | _ => None
    end.

  Definition prod_init_done (pc : prod_pc) (s : nat) (is_empty : bool) : bool :=
    match pc with
    | PPInitSc _ => false
    | PPMbar idx e => (s <? idx) || ((s =? idx) && negb is_empty && e)
    | _ => true
    end.

  Definition prod_fenced_init (pc : prod_pc) : bool :=
    match pc with PPInitSc _ | PPMbar _ _ | PPFence => false | _ => true end.

  Definition cons_past_bar0 (pc : cons_pc) : bool :=
    match pc with CPInitSc _ | CPBar0 => false | _ => true end.

  Definition prod_past_bar0 (pc : prod_pc) : bool :=
    match pc with PPInitSc _ | PPMbar _ _ | PPFence | PPBar0 => false | _ => true end.

  (** Helper used in [ci_phase1]: a vector clock [vc] dominates both the [env_r] writer
      and consumer [r]'s reader epochs on slot [sl]. *)
  Definition slot_vc_dominated (vc : vclock) (sl : slot_record) (r env_r0 : role_id) : Prop :=
    (forall e, sl_writer sl = Some (env_r0, e) -> e <= vc env_r0) /\
    (forall e, In (r, e) (sl_readers sl) -> e <= vc r).

  (** Helper: consumer [(k, c)]'s current bulk-store phase inside [EIBulkW] / [EIBulkTail]. *)
  Definition cons_bulk_phase (pc : cons_pc) : option (list slot_id * nat) :=
    match pc with
    | CPEpi _ (Some (EIBulkW done _ _ _ _)) _ => Some (map snd done, 0)
    | CPEpi _ (Some (EIBulkTail ws stg _)) _ => Some (map snd ws, stg)
    | _ => None
    end.

  (** Multiplicity of role [r] in a slot's [OwnerWgmma] reader multiset. *)
  Definition wgmma_owner_count (r : role_id) (ow : async_owner) : nat :=
    match ow with
    | OwnerWgmma rds =>
        match find (fun p => Nat.eqb (fst p) r) rds with
        | Some (_, cnt) => cnt
        | None => 0
        end
    | _ => 0
    end.

  (** All SMEM slots currently held by role [rs]'s in-flight WGMMA ops. *)
  Definition role_wgmma_smem (rs : role_state) : list slot_id :=
    rs_wgmma_pending_smem rs ++ concat (map wg_smem_slots (rs_wgmma_queue rs)).

  Record cld_inv_body (st : epoch_state) (p : role_progs)
      (ppc : nat -> prod_pc) (cpc : nat -> nat -> cons_pc) (wmap : nat -> nat -> slot_id -> bool)
      (gphase : nat) : Prop := {
    ci_n_roles : es_n_roles st = 2 * n;
    ci_n_slots : es_n_slots st = 2 * S_;
    ci_threads : es_role_threads st = cld_threads;
    ci_progs_prod : forall k, k < 2 -> p (cld_prod cp k) = prod_pc_acts k (ppc k);
    ci_progs_cons : forall k c, k < 2 -> c < cld_n_cons cp ->
      p (cld_role cp k c) = cons_pc_acts k c (cpc k c);
    ci_progs_oob : forall r, 2 * n <= r -> p r = [];
    ci_ppc_wf : forall k, k < 2 -> ppc_wf k (ppc k);
    ci_cpc_wf : forall k c, k < 2 -> c < cld_n_cons cp -> cpc_wf k c (cpc k c) (wmap k c);
    ci_gphase_bound : gphase <= 2;
    ci_env_wr : forall s0 e, sl_writer (es_slots st s0) = Some (env_r, e) ->
      e <= rs_vc (es_roles st env_r) env_r;

    (* Phase synchronization across all roles *)
    ci_phase0 : gphase = 0 ->
      (forall k, k < 2 -> ppc_in_init (ppc k) = true) /\
      (forall k c, k < 2 -> c < cld_n_cons cp -> cpc_in_init (cpc k c) = true) /\
      (forall s, es_slots st s = mk_slot_record None [] VisNone OwnerNone) /\
      es_unfenced st = [] /\
      (forall r, r < 2 * n ->
        rs_wgmma_queue (es_roles st r) = [] /\
        rs_wgmma_pending_smem (es_roles st r) = [] /\
        rs_wgmma_pending_regs (es_roles st r) = [] /\
        rs_bulk_queue (es_roles st r) = [] /\
        rs_bulk_pending (es_roles st r) = []) /\
      (forall k s, k < 2 -> s < R ->
        (if prod_init_done (ppc k) s false
         then exists vc, es_mbars st (cld_mfull cp k s) =
                Some (mk_mbar_record 1 (cld_prod cp k) vc (prod_fenced_init (ppc k)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                vc (cld_prod cp k) <= rs_vc (es_roles st (cld_prod cp k)) (cld_prod cp k) /\
                (forall c, c < cld_n_cons cp -> cons_past_bar0 (cpc k c) = true ->
                  vc (cld_prod cp k) <= rs_vc (es_roles st (cld_role cp k c)) (cld_prod cp k))
         else es_mbars st (cld_mfull cp k s) = None) /\
        (if prod_init_done (ppc k) s true
         then exists vc, es_mbars st (cld_mempty cp k s) =
                Some (mk_mbar_record (cld_empty_arrivals cp) (cld_prod cp k) vc (prod_fenced_init (ppc k)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                vc (cld_prod cp k) <= rs_vc (es_roles st (cld_prod cp k)) (cld_prod cp k) /\
                (forall c, c < cld_n_cons cp -> cons_past_bar0 (cpc k c) = true ->
                  vc (cld_prod cp k) <= rs_vc (es_roles st (cld_role cp k c)) (cld_prod cp k))
         else es_mbars st (cld_mempty cp k s) = None)) /\
      (forall m, (forall k s, k < 2 -> s < R -> m <> cld_mfull cp k s /\ m <> cld_mempty cp k s) ->
        es_mbars st m = None) /\
      (forall k c, k < 2 -> c < cld_n_cons cp -> cons_past_bar0 (cpc k c) = prod_past_bar0 (ppc k)) /\
      (forall b, es_bars st b = None \/
        exists k, k < 2 /\ b = cld_bar cp k 0 /\ es_bars st b = Some (cld_cta_roles cp k, cld_cta_threads cp));

    (* Phase 1: main cluster ring *)
    ci_phase1 : gphase = 1 ->
      (forall k, k < 2 -> ppc_in_init (ppc k) = false /\ ppc k <> PPDone) /\
      (forall k c, k < 2 -> c < cld_n_cons cp -> cpc_in_init (cpc k c) = false /\ cpc k c <> CPDone) /\
      (* All mbarriers exist, are fenced, and are visible to ALL 2n roles *)
      (forall m, (forall k s, k < 2 -> s < R -> m <> cld_mfull cp k s /\ m <> cld_mempty cp k s) ->
        es_mbars st m = None) /\
      (* Empty mbarriers *)
      (forall k s, k < 2 -> s < R ->
        exists mb, es_mbars st (cld_mempty cp k s) = Some mb /\
          mb_init_arrivals mb = cld_empty_arrivals cp /\
          mb_fenced_init mb = true /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\
          (forall r, r < 2 * n -> mbar_visible_to (rs_vc (es_roles st r)) r mb = true) /\
          let pe := mb_phase mb in
          (* Every consumer in CTA k (local) and CTA 1-k (remote) is in {pe, pe + 1} *)
          (forall c, c < cld_n_cons cp ->
            pe <= c_arrL (cpc k c) s /\ c_arrL (cpc k c) s <= S pe /\
            pe <= c_arrR (cpc (1 - k) c) s /\ c_arrR (cpc (1 - k) c) s <= S pe) /\
          mb_arrived mb =
            sum_cons (fun c => 128 * (c_arrL (cpc k c) s - pe) + 4 * (c_arrR (cpc (1 - k) c) s - pe)) /\
          mb_arrived mb < cld_empty_arrivals cp /\
          (* Producer k's started count is <= S pe *)
          p_started (ppc k) s <= S pe /\
          (* Completed phase VCs exist for all p' < pe *)
          (forall p', p' < pe -> exists cvc, mb_completed_vcs mb p' = Some cvc) /\
          (* Whenever consumer (k,c) has c_arrL = S pe (or (1-k,c) has c_arrR = S pe),
             its clock at drain is in mb_phase_vc; and for completed phases p' < pe, in cvc. *)
          (forall c, c < cld_n_cons cp ->
            c_arrL (cpc k c) s = S pe ->
            forall mbf, es_mbars st (cld_mfull cp k s) = Some mbf -> mb_phase mbf = S pe ->
            forall x, In x (cld_stage_slots cp k s) ->
              slot_vc_dominated (mb_phase_vc mb) (es_slots st (cld_slot cp k x)) (cld_role cp k c) env_r) /\
          (forall c, c < cld_n_cons cp ->
            c_arrR (cpc (1 - k) c) s = S pe ->
            forall mbf, es_mbars st (cld_mfull cp (1 - k) s) = Some mbf -> mb_phase mbf = S pe ->
            forall x, In x (cld_stage_slots cp (1 - k) s) ->
              slot_vc_dominated (mb_phase_vc mb) (es_slots st (cld_slot cp (1 - k) x)) (cld_role cp (1 - k) c) env_r) /\
          (forall p' cvc, p' < pe -> mb_completed_vcs mb p' = Some cvc ->
            (* Producer k dominates cvc once p_started = S pe (for p' = pe - 1) *)
            (p_started (ppc k) s = S pe -> S p' = pe ->
              forall q, cvc q <= rs_vc (es_roles st (cld_prod cp k)) q) /\
            (* cvc dominates all consumers of CTA k and CTA 1-k while full is still at S p' *)
            (forall c, c < cld_n_cons cp ->
              forall mbf, es_mbars st (cld_mfull cp k s) = Some mbf -> mb_phase mbf = S p' ->
              forall x, In x (cld_stage_slots cp k s) ->
                slot_vc_dominated cvc (es_slots st (cld_slot cp k x)) (cld_role cp k c) env_r) /\
            (forall c, c < cld_n_cons cp ->
              forall mbf, es_mbars st (cld_mfull cp (1 - k) s) = Some mbf -> mb_phase mbf = S p' ->
              forall x, In x (cld_stage_slots cp (1 - k) s) ->
                slot_vc_dominated cvc (es_slots st (cld_slot cp (1 - k) x)) (cld_role cp (1 - k) c) env_r))) /\
      (* Full mbarriers *)
      (forall k s, k < 2 -> s < R ->
        exists mb, es_mbars st (cld_mfull cp k s) = Some mb /\
          mb_init_arrivals mb = 1 /\
          mb_fenced_init mb = true /\
          (forall r, r < 2 * n -> mbar_visible_to (rs_vc (es_roles st r)) r mb = true) /\
          let pf := mb_phase mb in
          pf <= p_exp (ppc k) s /\ p_exp (ppc k) s <= S pf /\
          mb_arrived mb = p_exp (ppc k) s - pf /\
          (forall x, In x (cld_local_slots cp k s) ->
            pf <= p_leg_own k (ppc k) s x /\ p_leg_own k (ppc k) s x <= S pf) /\
          (forall x, In x (cld_mc_slots cp k s) ->
            pf <= p_leg_own k (ppc k) s x /\ p_leg_own k (ppc k) s x <= S pf) /\
          (forall x, In x (cld_mc_slots cp (1 - k) s) ->
            pf <= p_leg_peer (1 - k) (ppc (1 - k)) s x /\ p_leg_peer (1 - k) (ppc (1 - k)) s x <= S pf) /\
          mb_issued_tmas mb =
            (p_own_legs_total k (ppc k) s - pf * (length (cld_local_slots cp k s) + length (cld_mc_slots cp k s))) +
            (p_peer_legs_total (1 - k) (ppc (1 - k)) s - pf * length (cld_mc_slots cp (1 - k) s)) /\
          Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k s)) (mb_phase_slots mb) /\
          mb_completed_tmas mb <= mb_issued_tmas mb /\
          (p_exp (ppc k) s = pf -> mb_pending_tx mb = 0 /\ mb_completed_tmas mb = 0) /\
          (p_exp (ppc k) s = S pf -> mb_pending_tx mb + mb_completed_tmas mb = cld_total_legs cp k s) /\
          (forall c, c < cld_n_cons cp -> c_entered (cpc k c) s <= pf) /\
          (forall p', p' < pf -> exists cvc, mb_completed_vcs mb p' = Some cvc)) /\
      (* Stage slots *)
      (forall k s x, k < 2 -> s < R -> In x (cld_stage_slots cp k s) ->
        let sl := es_slots st (cld_slot cp k x) in
        slot_reads_fenced st (cld_slot cp k x) = true /\
        slot_store_fenced st (cld_slot cp k x) = true /\
        forall mb, es_mbars st (cld_mfull cp k s) = Some mb ->
        let pf := mb_phase mb in
        let leg_cnt :=
          if nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)
          then p_leg_own k (ppc k) s x
          else p_leg_peer (1 - k) (ppc (1 - k)) s x in
        (leg_cnt = S pf ->
          sl_owner sl = OwnerTma (cld_mfull cp k s) pf /\
          In (cld_slot cp k x) (mb_phase_slots mb)) /\
        (leg_cnt = pf ->
          (pf = 0 -> sl = mk_slot_record None [] VisNone OwnerNone) /\
          (forall p', pf = S p' ->
            sl_proxy sl = VisBoth /\
            (exists e, sl_writer sl = Some (env_r, e) /\
              forall cvc, mb_completed_vcs mb p' = Some cvc -> e <= cvc env_r) /\
            (forall r e, In (r, e) (sl_readers sl) ->
              exists c, c < cld_n_cons cp /\ r = cld_role cp k c /\ e <= rs_vc (es_roles st r) r) /\
            (forall c, c < cld_n_cons cp ->
              wgmma_owner_count (cld_role cp k c) (sl_owner sl) =
              count_occ Nat.eq_dec (role_wgmma_smem (es_roles st (cld_role cp k c))) (cld_slot cp k x)) /\
            match sl_owner sl with
            | OwnerNone => True
            | OwnerWgmma rds =>
                rds <> [] /\ NoDup (map fst rds) /\
                Forall (fun '(_, cnt) => 0 < cnt) rds /\
                Forall (fun '(r, _) => exists c, c < cld_n_cons cp /\ r = cld_role cp k c /\
                  (In s (cons_queued_stages (cpc k c)) \/ cons_pending_stage (cpc k c) = Some s)) rds
            | _ => False
            end))) /\
      (* Producer queues are always empty *)
      (forall k, k < 2 ->
        let rs := es_roles st (cld_prod cp k) in
        rs_wgmma_queue rs = [] /\ rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\ rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []) /\
      (* Consumer WGMMA queues, pending sets, and clock domination of entered stages *)
      (forall k c, k < 2 -> c < cld_n_cons cp ->
        let r := cld_role cp k c in
        let rs := es_roles st r in
        length (rs_wgmma_queue rs) = length (cons_queued_stages (cpc k c)) /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k stg)) (wg_smem_slots grp) /\
          Forall (fun rg => In rg (cld_AR cp)) (wg_regs grp))
          (rs_wgmma_queue rs) (cons_queued_stages (cpc k c)) /\
        (match cons_pending_stage (cpc k c) with
         | None => rs_wgmma_pending_smem rs = [] /\ rs_wgmma_pending_regs rs = []
         | Some stg =>
             Forall (fun s0 => exists x, s0 = cld_slot cp k x /\ In x (cld_stage_slots cp k stg)) (rs_wgmma_pending_smem rs) /\
             Forall (fun rg => In rg (cld_AR cp)) (rs_wgmma_pending_regs rs)
         end) /\
        (* Entered stages: consumer vc dominates [mb_completed_vcs (full[k, s0]) p0] for all [p0 < c_entered] *)
        (forall s0 p0, s0 < R -> p0 < c_entered (cpc k c) s0 ->
          forall mb cvc, es_mbars st (cld_mfull cp k s0) = Some mb ->
            mb_completed_vcs mb p0 = Some cvc ->
            forall q, cvc q <= rs_vc rs q) /\
        (* In [CCIss], no [cld_AR] register is in [rs_wgmma_touched_regs] *)
        (forall t ck rem, cpc k c = CPChunk t ck (CCIss rem) ->
          Forall (fun rg => ~ In rg (cld_AR cp)) (rs_wgmma_touched_regs rs)) /\
        (* After draining stage [s] at phase [S p'], consumer vc dominates stage [s] slots *)
        (forall s p', s < R -> c_drained (cpc k c) s = S p' ->
          forall mb, es_mbars st (cld_mfull cp k s) = Some mb ->
            mb_phase mb = S p' ->
            forall x, In x (cld_stage_slots cp k s) ->
              slot_vc_dominated (rs_vc rs) (es_slots st (cld_slot cp k x)) r env_r) /\
        (* Consumer bulk & carry private slots *)
        (match cons_bulk_phase (cpc k c) with
         | None =>
             rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [] /\
             forall x, In x (cld_bulk_slots cp c) ->
               let sl := es_slots st (cld_slot cp k x) in
               sl_owner sl = OwnerNone /\
               (forall wr we, sl_writer sl = Some (wr, we) -> wr = r /\ we <= rs_vc rs r) /\
               (forall rr re, In (rr, re) (sl_readers sl) -> rr = r /\ re <= rs_vc rs r)
         | Some (ws, stg) =>
             (stg <= 2 -> rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []) /\
             (stg = 3 -> rs_bulk_queue rs = [] /\ rs_bulk_pending rs = map (cld_slot cp k) ws) /\
             (stg = 4 -> rs_bulk_queue rs = [map (cld_slot cp k) ws] /\ rs_bulk_pending rs = []) /\
             (5 <= stg -> rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []) /\
             (forall x, In x (cld_bulk_slots cp c) ->
               let sl := es_slots st (cld_slot cp k x) in
               (forall wr we, sl_writer sl = Some (wr, we) -> wr = r /\ we <= rs_vc rs r) /\
               (forall rr re, In (rr, re) (sl_readers sl) -> rr = r /\ re <= rs_vc rs r) /\
               (In x ws ->
                 proxy_generic_ok (sl_proxy sl) = true /\
                 (exists we, sl_writer sl = Some (r, we) /\ we <= rs_vc rs r) /\
                 (1 <= stg -> sl_proxy sl = VisBoth) /\
                 ((stg <= 2 \/ 5 <= stg) -> sl_owner sl = OwnerNone) /\
                 ((stg = 3 \/ stg = 4) -> sl_owner sl = OwnerBulkStore r)) /\
               (~ In x ws -> sl_owner sl = OwnerNone))
         end) /\
        (forall x, In x (cld_carry_slots cp c) ->
          let sl := es_slots st (cld_slot cp k x) in
          sl_owner sl = OwnerNone /\
          (wmap k c x = true ->
            proxy_generic_ok (sl_proxy sl) = true /\
            exists we, sl_writer sl = Some (r, we) /\ we <= rs_vc rs r) /\
          (forall wr we, sl_writer sl = Some (wr, we) -> wr = r /\ we <= rs_vc rs r) /\
          (forall rr re, In (rr, re) (sl_readers sl) -> rr = r /\ re <= rs_vc rs r))) /\
      (* Barriers: either unbound or bound to their canonical participant set *)
      (forall b,
        es_bars st b = None \/
        (exists k, k < 2 /\ b = cld_bar cp k 0 /\ es_bars st b = Some (cld_cta_roles cp k, cld_cta_threads cp)) \/
        (exists k c, k < 2 /\ c < cld_n_cons cp /\ b = cld_cons_bar cp k c /\
          es_bars st b = Some ([cld_role cp k c], 128)));

    (* Phase 2: all done *)
    ci_phase2 : gphase = 2 ->
      (forall k, k < 2 -> ppc k = PPDone) /\
      (forall k c, k < 2 -> c < cld_n_cons cp -> cpc k c = CPDone)
  }.

  Definition cld_inv (st : epoch_state) (p : role_progs) : Prop :=
    exists ppc cpc wmap gphase, cld_inv_body st p ppc cpc wmap gphase.

End CldSafeDef.

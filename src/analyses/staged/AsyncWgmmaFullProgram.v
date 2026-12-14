(** * [WgmmaTwoRing]: Whole-Program Concurrent Theorems (Init Included)

    [AsyncWgmmaProgram.v] proves no-error, progress and termination for the
    concurrent projection of the post-init part [wgmma_two_ring_main] of
    [wgmma_two_ring_program], started from the state that the lockstep
    [async_check] of [wgmma_init_stmt R] produces.  This file removes that
    split: the per-role projection [wgmma_full_program_pcs] of the WHOLE
    program (same oracles and roles as [wgmma_program_pcs]) is run with
    [exec_concurrent] / [conc_reach_n] directly from [wgmma_init_state R].

    1. Projection.  [wgmma_full_program_proj]: for [R >= 2] the projection is
       [wgmma_full_conc_pcs R total]: the producer runs its [2 * R]
       [mbarrier.init]s, [fence.mbarrier_init] and the full-CTA barrier
       [wgmma_bar0], then its [wgmma_conc_pcs] trace; each consumer runs
       [wgmma_bar0], then its [wgmma_conc_pcs] trace.

    2. Init phase.  [wgmma_init_phase] lists the reachable init states: the
       producer is part-way through its init (mbarrier pairs [0 .. j-1]
       initialized, optionally [full_mbar j] too, or all fenced) and both
       consumers wait at [wgmma_bar0].  From each such state exactly one
       concurrent step is possible ([wgmma_init_phase_step]): the producer's
       next init action, or, once fenced, the barrier, which lands in a
       [wgmma_init_final] state with the pcs [wgmma_conc_pcs R total], i.e.
       in [wgmma_conc_inv] ([wgmma_init_final_conc_inv]).

    3. Whole program.  [wgmma_full_inv] = init phase or [wgmma_conc_inv];
       with the ranking [wgmma_full_mu] (remaining init actions plus
       [60 * total + 8] in the init phase, [wgmma_mu] afterwards),
       [concurrent_no_err] / [concurrent_complete] give
       [wgmma_two_ring_full_program_no_err] and
       [wgmma_two_ring_full_program_complete], with the exact run-length
       bound [60 * total + 2 * R + 10] ([2 * R + 2] init steps plus the
       [60 * total + 8] of the main phase). *)

From Stdlib Require Import Arith Bool List Lia String ZArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker
  AsyncCpAsyncRing AsyncWgmmaTwoRingBase
  AsyncWgmmaTwoRingCons0 AsyncWgmmaTwoRingCons1 AsyncComposites AsyncProjection
  AsyncWgmmaProgram.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** 1. Projection of the Whole Program *)

Section FullProjection.

  Definition wgmma_bar0 : epoch_action :=
    ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384.

  Definition wgmma_init_pair_acts (R s : nat) : list epoch_action :=
    [ActMbarInit RoleProd s 1; ActMbarInit RoleProd (R + s) 256].

  (** Producer init trace: [2 * R] inits, the fence, the full-CTA barrier. *)
  Definition prod_init_acts (R : nat) : list epoch_action :=
    flat_map (wgmma_init_pair_acts R) (seq 0 R) ++ [ActFenceMbarInit RoleProd; wgmma_bar0].

  (** Per-role programs during init: producer [L], then its main trace;
      consumers [wgmma_bar0], then their main traces. *)
  Definition wgmma_init_pcs (R total : nat) (L : list epoch_action) : role_pcs :=
    [ (RoleProd,  L ++ flat_map (prod_chunk_acts R) (seq 0 total));
      (RoleCons0, wgmma_bar0 :: flat_map (cons0_chunk_acts R) (seq 0 total) ++ cons0_drain_acts);
      (RoleCons1, wgmma_bar0 :: flat_map (cons1_chunk_acts R) (seq 0 total) ++ cons1_drain_acts) ].

  Definition wgmma_full_conc_pcs (R total : nat) : role_pcs :=
    wgmma_init_pcs R total (prod_init_acts R).

  (** Per-role projection of the whole program (same oracles / roles as
      [wgmma_program_pcs]). *)
  Definition wgmma_full_program_pcs (R tma_a0 tma_a1 tma_b total : nat) : role_pcs :=
    stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
      wgmma_roles wgmma_roles false 0 (wgmma_two_ring_program R tma_a0 tma_a1 tma_b).

  (** With constant oracles the trace does not depend on the path. *)
  Lemma stmt_trace_const_path : forall s T b c cfg roles el it p q,
    stmt_trace T (fun _ => b) (fun _ => c) cfg roles el it p s =
    stmt_trace T (fun _ => b) (fun _ => c) cfg roles el it q s.
  Proof.
    intros s. induction s as [pr | op | d ptr slot w | v ptr slot w | site
                           | iv lo hi step iargs body IH
                           | pred active el' tb eo IHt IHe
                           | cond tb eo IHt IHe
                           | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
      intros T b c cfg roles el it p q; cbn [stmt_trace]; try reflexivity.
    - f_equal. apply map_ext. intros i. apply IH.
    - f_equal; [apply IHt|]. destruct eo as [eb|]; [apply IHe | reflexivity].
    - destruct b; [apply IHt|]. destruct eo as [eb|]; [apply IHe | reflexivity].
    - f_equal; [apply IH1 | apply IH2].
    - apply IHl.
    - destruct b; f_equal; [apply IHvt | apply IHve].
  Qed.

  Lemma stmt_straight_async_seq : forall l,
    Forall stmt_straight l -> stmt_straight (async_seq l).
  Proof.
    intros l H. induction H as [|x l Hx Hl IH]; cbn; [exact I | split; assumption].
  Qed.

  Lemma stmt_role_trace_async_seq : forall cfg r roles el it l,
    stmt_role_trace cfg r roles el it (async_seq l) =
    flat_map (stmt_role_trace cfg r roles el it) l.
  Proof.
    intros cfg r roles el it l. induction l as [|x l IH]; cbn; [reflexivity|].
    rewrite <- IH. reflexivity.
  Qed.

  Lemma flat_map_map' : forall A B C (f : B -> list C) (g : A -> B) l,
    flat_map f (map g l) = flat_map (fun x => f (g x)) l.
  Proof. intros. induction l as [|x l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Definition wgmma_init_body (R : nat) : async_mlir_stmt :=
    async_seq (map (wgmma_init_mbar_pair R) (seq 0 R) ++ [AsyncNvvm NvvmFenceMbarInit]).

  Lemma wgmma_init_body_straight : forall R, stmt_straight (wgmma_init_body R).
  Proof.
    intros R. apply stmt_straight_async_seq. apply Forall_app. split.
    - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [s [<- _]].
      cbn. tauto.
    - repeat constructor.
  Qed.

  Lemma wgmma_init_body_trace : forall R r,
    stmt_role_trace (wgmma_ring_cfg R) r [RoleProd] true 0 (wgmma_init_body R) =
    if r =? RoleProd
    then flat_map (wgmma_init_pair_acts R) (seq 0 R) ++ [ActFenceMbarInit RoleProd]
    else [].
  Proof.
    intros R r. unfold wgmma_init_body. rewrite stmt_role_trace_async_seq, flat_map_app, flat_map_map'.
    assert (Hp : forall s, stmt_role_trace (wgmma_ring_cfg R) r [RoleProd] true 0 (wgmma_init_mbar_pair R s) =
                           if r =? RoleProd then wgmma_init_pair_acts R s else []).
    { intros s. unfold wgmma_init_mbar_pair, async_seq.
      cbn [fold_right stmt_role_trace lower_nvvm_op map]. unfold wgmma_ring_cfg.
      cbn [acc_mbar_index mr_id mk_mbar_ref]. rewrite Nat.Div0.mod_0_l, !Nat.add_0_r.
      cbn [filter act_involves]. unfold RoleProd.
      rewrite (Nat.eqb_sym 0 r). destruct (r =? 0); reflexivity. }
    rewrite (flat_map_ext _ _ Hp).
    cbn [flat_map stmt_role_trace lower_nvvm_op map filter act_involves app].
    unfold RoleProd. rewrite (Nat.eqb_sym 0 r).
    destruct (r =? 0).
    - reflexivity.
    - rewrite flat_map_nil_ext by (intros; reflexivity). reflexivity.
  Qed.

  Lemma wgmma_init_proj : forall R total r p,
    proj_role r (stmt_trace wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
                   wgmma_roles false 0 p (wgmma_init_stmt R)) =
    (if r =? RoleProd
     then flat_map (wgmma_init_pair_acts R) (seq 0 R) ++ [ActFenceMbarInit RoleProd]
     else []) ++
    (if nat_in_list r wgmma_roles then [wgmma_bar0] else []).
  Proof.
    intros R total r p. unfold wgmma_init_stmt, async_seq. cbn [fold_right stmt_trace].
    fold (wgmma_init_body R).
    rewrite !proj_role_app, proj_trace_straight by apply wgmma_init_body_straight.
    rewrite wgmma_init_body_trace, !app_nil_r. f_equal.
  Qed.

  Theorem wgmma_full_program_proj : forall R tma_a0 tma_a1 tma_b total,
    R >= 2 ->
    wgmma_full_program_pcs R tma_a0 tma_a1 tma_b total = wgmma_full_conc_pcs R total.
  Proof.
    intros R a0 a1 b total HR.
    unfold wgmma_full_program_pcs, stmt_role_pcs, pcs_of.
    rewrite wgmma_two_ring_program_split. unfold async_seq at 1. cbn [fold_right stmt_trace].
    rewrite (stmt_trace_const_path (wgmma_two_ring_main R a0 a1 b) _ _ _ _ _ _ _ _ []).
    set (tr := stmt_trace wgmma_threads (fun _ : list nat => false) (fun _ : list nat => total)
                 (wgmma_ring_cfg R) wgmma_roles false 0 [] (wgmma_two_ring_main R a0 a1 b)).
    assert (Hlk : forall r, In r wgmma_roles ->
              lookup_pc r (wgmma_conc_pcs R total) = Some (proj_role r tr)).
    { intros r Hr. rewrite <- (wgmma_two_ring_program_proj R a0 a1 b total HR).
      unfold wgmma_program_pcs, stmt_role_pcs. apply lookup_pcs_of. exact Hr. }
    pose proof (Hlk RoleProd ltac:(cbn; tauto)) as H0.
    pose proof (Hlk RoleCons0 ltac:(cbn; tauto)) as H1.
    pose proof (Hlk RoleCons1 ltac:(cbn; tauto)) as H2.
    injection H0 as H0. injection H1 as H1. injection H2 as H2.
    clearbody tr.
    unfold wgmma_roles. cbn [map].
    rewrite !proj_role_app, !wgmma_init_proj, !app_nil_r.
    rewrite <- H0, <- H1, <- H2.
    unfold wgmma_full_conc_pcs, wgmma_init_pcs, prod_init_acts. cbn.
    rewrite <- !app_assoc. reflexivity.
  Qed.

End FullProjection.

(** ** 2. Init-Phase Single Steps *)

Section InitSteps.

  (** Full mbarriers [0 .. a-1] and empty mbarriers [R .. R+b-1] initialized
      ([wgmma_init_pre R k] is [wgmma_init_pre2 R k k]). *)
  Definition wgmma_init_pre2 (R a b : nat) (st : epoch_state) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\ es_role_threads st = wgmma_threads /\
    (forall x, es_slots st x = empty_slot_record) /\
    (forall r, r <> RoleProd -> es_roles st r = empty_role_state) /\
    (forall m, (m < a \/ (R <= m /\ m < R + b)) ->
       exists ivc, es_mbars st m = Some (wgmma_init_mbar R m ivc false)) /\
    (forall m, ~ (m < a \/ (R <= m /\ m < R + b)) -> es_mbars st m = None) /\
    (forall b, es_bars st b = None) /\ wgmma_drain_inv st /\ es_unfenced st = [].

  Lemma wgmma_init_pre2_0 : forall R, wgmma_init_pre2 R 0 0 (wgmma_init_state R).
  Proof. intros R. exact (wgmma_init_pre_0 R). Qed.

  Lemma epoch_step_some_outcome : forall st a st',
    epoch_step st a = Some st' -> epoch_step_outcome st a = StepOk st'.
  Proof.
    intros st a st' H. rewrite epoch_step_outcome_compat in H.
    destruct (epoch_step_outcome st a); congruence.
  Qed.

  Lemma wgmma_init_pre2_step : forall R a b a' b' st m arr,
    wgmma_init_pre2 R a b st ->
    ~ (m < a \/ (R <= m /\ m < R + b)) ->
    (forall m', (m' < a' \/ (R <= m' /\ m' < R + b')) <->
                (m' = m \/ m' < a \/ (R <= m' /\ m' < R + b))) ->
    arr = (if m <? R then 1 else 256) ->
    exists st', epoch_step st (ActMbarInit RoleProd m arr) = Some st' /\
                wgmma_init_pre2 R a' b' st'.
  Proof.
    intros R a b a' b' st m arr (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun) Hnew Hset Harr.
    assert (Hm : es_mbars st m = None) by (apply Hmn; exact Hnew).
    assert (Harr0 : arr <> 0) by (subst arr; destruct (m <? R); discriminate).
    eexists. split; [exact (epoch_step_mbar_init_prod st m arr Hnr Hth Harr0 Hm)|].
    unfold wgmma_init_pre2. split_and; try assumption.
    - intros r Hr. cbn [es_roles upd_mbar upd_role set_unfenced].
      destruct (Nat.eqb_spec r RoleProd); [contradiction|]. apply Hro; exact Hr.
    - intros m' Hm'. cbn [es_mbars upd_mbar upd_role set_unfenced].
      destruct (Nat.eqb_spec m' m) as [->|Hne].
      + eexists. unfold wgmma_init_mbar. subst arr. reflexivity.
      + apply Hmb. apply Hset in Hm'. destruct Hm' as [Heq|Hm']; [contradiction | exact Hm'].
    - intros m' Hm'. cbn [es_mbars upd_mbar upd_role set_unfenced].
      destruct (Nat.eqb_spec m' m) as [->|Hne].
      + exfalso. apply Hm'. apply Hset. left. reflexivity.
      + apply Hmn. intros Hc. apply Hm'. apply Hset. right. exact Hc.
    - wgmma_drain_tac.
  Qed.

  Lemma wgmma_init_fence_epoch : forall R st,
    wgmma_init_pre2 R R R st ->
    exists stf, epoch_step st (ActFenceMbarInit RoleProd) = Some stf /\ wgmma_init_fenced R stf.
  Proof.
    intros R st (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun).
    eexists. split.
    - unfold epoch_step, act_wf, roles_layout_ok, act_shape_ok, role_ok. rewrite Hnr, Hth.
      cbn [Nat.ltb Nat.leb RoleProd].
      unfold epoch_step_core. reflexivity.
    - unfold wgmma_init_fenced. cbn [es_n_roles es_n_slots es_role_threads es_slots es_roles es_mbars].
      split_and; try assumption.
      + intros m Hm. destruct (Hmb m ltac:(lia)) as [ivc Hivc]. rewrite Hivc.
        reflexivity.
      + intros m Hm. rewrite (Hmn m ltac:(lia)). reflexivity.
  Qed.

  Lemma wgmma_init_bar_epoch : forall R st,
    wgmma_init_fenced R st ->
    exists stb, epoch_step st wgmma_bar0 = Some stb /\ wgmma_init_final R stb.
  Proof.
    intros R st (Hnr & Hns & Hth & Hsl & Hro & Hmb & Hmn & Hbr & Hdr & Hun).
    assert (Hts : role_threads_sum st [RoleProd; RoleCons0; RoleCons1] = 384)
      by (unfold role_threads_sum; cbn [fold_right]; rewrite Hth; reflexivity).
    assert (Hwf : act_wf st (ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384) = true).
    { unfold act_wf, roles_layout_ok. rewrite Hnr, Hth. cbn [act_shape_ok].
      unfold role_ok. rewrite Hnr, Hts. reflexivity. }
    eexists. split.
    - exact (epoch_step_bar_fresh _ _ _ _ Hwf (Hbr 0)).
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

  Lemma wgmma_init_pre2_no_tma : forall R a b st,
    wgmma_init_pre2 R a b st ->
    forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb = 0.
  Proof.
    intros R a b st (_ & _ & _ & _ & _ & Hmb & Hmn & _) m mb E.
    destruct (Nat.lt_ge_cases m a) as [H|H].
    - destruct (Hmb m (or_introl H)) as [ivc E']. rewrite E' in E. inversion E; reflexivity.
    - destruct (Nat.le_gt_cases R m) as [H1|H1]; [destruct (Nat.lt_ge_cases m (R + b)) as [H2|H2]|].
      + destruct (Hmb m (or_intror (conj H1 H2))) as [ivc E']. rewrite E' in E. inversion E; reflexivity.
      + rewrite Hmn in E by lia. discriminate.
      + rewrite Hmn in E by lia. discriminate.
  Qed.

  Lemma wgmma_init_fenced_no_tma : forall R st,
    wgmma_init_fenced R st ->
    forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb = 0.
  Proof.
    intros R st (_ & _ & _ & _ & _ & Hmb & Hmn & _) m mb E.
    destruct (Nat.lt_ge_cases m (2 * R)) as [H|H].
    - rewrite Hmb in E by exact H. inversion E; reflexivity.
    - rewrite Hmn in E by exact H. discriminate.
  Qed.

End InitSteps.

(** ** 3. Concurrent Steps of the Init Phase *)

Section InitPhase.

  (** Producer init actions still to run once pairs [0 .. j-1] are done. *)
  Definition prod_init_from (R j : nat) : list epoch_action :=
    flat_map (wgmma_init_pair_acts R) (seq j (R - j)) ++ [ActFenceMbarInit RoleProd; wgmma_bar0].

  Lemma prod_init_from_0 : forall R, prod_init_from R 0 = prod_init_acts R.
  Proof. intros R. unfold prod_init_from, prod_init_acts. rewrite Nat.sub_0_r. reflexivity. Qed.

  Lemma prod_init_from_lt : forall R j, j < R ->
    prod_init_from R j =
    ActMbarInit RoleProd j 1 :: ActMbarInit RoleProd (R + j) 256 :: prod_init_from R (S j).
  Proof.
    intros R j Hj. unfold prod_init_from.
    replace (R - j) with (S (R - S j)) by lia. reflexivity.
  Qed.

  Lemma prod_init_from_R : forall R, prod_init_from R R = [ActFenceMbarInit RoleProd; wgmma_bar0].
  Proof. intros R. unfold prod_init_from. rewrite Nat.sub_diag. reflexivity. Qed.

  (** Reachable init states: pairs [0 .. j-1] done (A), additionally
      [full_mbar j] (B), or everything fenced (C); consumers at [wgmma_bar0]. *)
  Definition wgmma_init_phase (R total : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    (exists j, j <= R /\ wgmma_init_pre2 R j j st /\
               pcs = wgmma_init_pcs R total (prod_init_from R j)) \/
    (exists j, j < R /\ wgmma_init_pre2 R (S j) j st /\
               pcs = wgmma_init_pcs R total
                       (ActMbarInit RoleProd (R + j) 256 :: prod_init_from R (S j))) \/
    (wgmma_init_fenced R st /\ pcs = wgmma_init_pcs R total [wgmma_bar0]).

  Definition wgmma_full_inv (R total : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    wgmma_init_phase R total st pcs \/ wgmma_conc_inv R total st pcs.

  (** Ranking: remaining init actions plus the main-phase bound during init
      (barrier 0 not yet bound), [wgmma_mu] afterwards. *)
  Definition wgmma_full_mu (R total : nat) (st : epoch_state) (pcs : role_pcs) : nat :=
    match es_bars st 0 with
    | None => pcs_len pcs - (30 * total + 6) + (60 * total + 8)
    | Some _ => wgmma_mu R st pcs
    end.

  Lemma pcs_len_init_pcs : forall R total L,
    pcs_len (wgmma_init_pcs R total L) = List.length L + 30 * total + 6.
  Proof.
    intros R total L. unfold pcs_len, wgmma_init_pcs. cbn [fold_right snd List.length].
    rewrite !length_app, (length_flat_map_const _ _ (prod_chunk_acts R) 5),
      (length_flat_map_const _ _ (cons0_chunk_acts R) 13),
      (length_flat_map_const _ _ (cons1_chunk_acts R) 12), length_seq by reflexivity.
    cbn. lia.
  Qed.

  Lemma lookup_init_pcs : forall R total L r act rest,
    lookup_pc r (wgmma_init_pcs R total L) = Some (act :: rest) ->
    (r = RoleProd /\ L ++ flat_map (prod_chunk_acts R) (seq 0 total) = act :: rest) \/
    act = wgmma_bar0.
  Proof.
    intros R total L r act rest H. unfold wgmma_init_pcs in H.
    destruct r as [|[|[|r]]]; cbn [lookup_pc Nat.eqb RoleProd RoleCons0 RoleCons1] in H;
      try discriminate.
    - left. split; [reflexivity|]. congruence.
    - right. congruence.
    - right. congruence.
  Qed.

  Lemma init_pcs_barrier : forall R total L b ps th,
    ps <> [] -> all_at_barrier b ps th (wgmma_init_pcs R total L) ->
    exists t, L ++ flat_map (prod_chunk_acts R) (seq 0 total) = ActBarSync b ps th :: t.
  Proof.
    intros R total L b ps th Hne Hall.
    destruct ps as [|r0 ps']; [contradiction|].
    destruct (Hall r0 (or_introl eq_refl)) as [t Hl].
    destruct (lookup_init_pcs _ _ _ _ _ _ Hl) as [[-> E] | E].
    - exists t. exact E.
    - unfold wgmma_bar0 in E. inversion E; subst. exists t.
      unfold wgmma_init_pcs in Hl. cbn [lookup_pc Nat.eqb RoleProd] in Hl. congruence.
  Qed.

  Lemma init_head_step : forall R total st a rest st',
    is_local_action a = true ->
    (forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb = 0) ->
    epoch_step st a = Some st' ->
    conc_step st (wgmma_init_pcs R total (a :: rest)) (ConcOk st' (wgmma_init_pcs R total rest)) /\
    (forall o, conc_step st (wgmma_init_pcs R total (a :: rest)) o ->
               o = ConcOk st' (wgmma_init_pcs R total rest)).
  Proof.
    intros R total st a rest st' Hla Hno Hs.
    pose proof (epoch_step_some_outcome _ _ _ Hs) as Ho. split.
    - change (wgmma_init_pcs R total rest) with
        (update_pc RoleProd (rest ++ flat_map (prod_chunk_acts R) (seq 0 total))
           (wgmma_init_pcs R total (a :: rest))).
      eapply ConcStepLocalOk; [reflexivity | exact Hla | exact Ho].
    - intros o Hst.
      inversion Hst as [? ? r act rest0 st1 Hlk Hla' Hok
                       | ? ? r act rest0 Hlk Hla' Hok
                       | ? ? r act rest0 Hlk Hla' Hok
                       | ? ? b ps th st1 Hne Hall Hok
                       | ? ? b ps th Hne Hall Hok
                       | ? ? m mb st1 Hmb Hlt Hok
                       | ? ? m mb Hmb Hlt Hok]; subst.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- <-. rewrite Ho in Hok. injection Hok as <-.
        reflexivity.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- <-. congruence.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- <-. congruence.
      + destruct (init_pcs_barrier _ _ _ _ _ _ Hne Hall) as [t E].
        cbn [app] in E. injection E as -> _. discriminate Hla.
      + destruct (init_pcs_barrier _ _ _ _ _ _ Hne Hall) as [t E].
        cbn [app] in E. injection E as -> _. discriminate Hla.
      + rewrite (Hno _ _ Hmb) in Hlt. lia.
      + rewrite (Hno _ _ Hmb) in Hlt. lia.
  Qed.

  Lemma init_bar_step : forall R total st stb,
    (forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb = 0) ->
    epoch_step st wgmma_bar0 = Some stb ->
    conc_step st (wgmma_init_pcs R total [wgmma_bar0]) (ConcOk stb (wgmma_conc_pcs R total)) /\
    (forall o, conc_step st (wgmma_init_pcs R total [wgmma_bar0]) o ->
               o = ConcOk stb (wgmma_conc_pcs R total)).
  Proof.
    intros R total st stb Hno Hs.
    pose proof (epoch_step_some_outcome _ _ _ Hs) as Ho. split.
    - change (wgmma_conc_pcs R total) with
        (advance_barrier_pcs [RoleProd; RoleCons0; RoleCons1] (wgmma_init_pcs R total [wgmma_bar0])).
      eapply ConcStepBarrierOk; [discriminate | | exact Ho].
      intros r Hr. destruct Hr as [<- | [<- | [<- | []]]]; eexists; reflexivity.
    - intros o Hst.
      inversion Hst as [? ? r act rest0 st1 Hlk Hla' Hok
                       | ? ? r act rest0 Hlk Hla' Hok
                       | ? ? r act rest0 Hlk Hla' Hok
                       | ? ? b ps th st1 Hne Hall Hok
                       | ? ? b ps th Hne Hall Hok
                       | ? ? m mb st1 Hmb Hlt Hok
                       | ? ? m mb Hmb Hlt Hok]; subst.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- _. discriminate Hla'.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- _. discriminate Hla'.
      + destruct (lookup_init_pcs _ _ _ _ _ _ Hlk) as [[-> E] | ->]; [|discriminate Hla'].
        cbn [app] in E. injection E as <- _. discriminate Hla'.
      + destruct (init_pcs_barrier _ _ _ _ _ _ Hne Hall) as [t E].
        cbn [app] in E. unfold wgmma_bar0 in E. injection E as <- <- <- _.
        unfold wgmma_bar0 in Ho. rewrite Ho in Hok. injection Hok as <-. reflexivity.
      + destruct (init_pcs_barrier _ _ _ _ _ _ Hne Hall) as [t E].
        cbn [app] in E. unfold wgmma_bar0 in E. injection E as <- <- <- _.
        unfold wgmma_bar0 in Ho. congruence.
      + rewrite (Hno _ _ Hmb) in Hlt. lia.
      + rewrite (Hno _ _ Hmb) in Hlt. lia.
  Qed.

  Lemma wgmma_init_pre2_bars : forall R a b st,
    wgmma_init_pre2 R a b st -> es_bars st 0 = None.
  Proof. intros R a b st (_ & _ & _ & _ & _ & _ & _ & Hbr & _). apply Hbr. Qed.

  Lemma wgmma_init_fenced_bars : forall R st,
    wgmma_init_fenced R st -> es_bars st 0 = None.
  Proof. intros R st (_ & _ & _ & _ & _ & _ & _ & Hbr & _). apply Hbr. Qed.

  Lemma wgmma_init_final_bars : forall R st,
    wgmma_init_final R st -> exists br, es_bars st 0 = Some br.
  Proof. intros R st (_ & _ & _ & _ & _ & _ & _ & [Hb _] & _). eexists. exact Hb. Qed.

  Lemma wgmma_full_mu_init : forall R total st L,
    es_bars st 0 = None ->
    wgmma_full_mu R total st (wgmma_init_pcs R total L) = List.length L + (60 * total + 8).
  Proof.
    intros R total st L Hb. unfold wgmma_full_mu. rewrite Hb, pcs_len_init_pcs. lia.
  Qed.

  (** Every init-phase state has exactly one concurrent step; it is a
      [ConcOk] step into the whole-program invariant and decreases the
      ranking. *)
  Lemma wgmma_init_phase_step : forall R total st pcs,
    R >= 2 -> wgmma_init_phase R total st pcs ->
    exists st' pcs',
      conc_step st pcs (ConcOk st' pcs') /\
      (forall o, conc_step st pcs o -> o = ConcOk st' pcs') /\
      wgmma_full_inv R total st' pcs' /\
      wgmma_full_mu R total st' pcs' < wgmma_full_mu R total st pcs.
  Proof.
    intros R total st pcs HR [(j & Hj & Hp & ->) | [(j & Hj & Hp & ->) | (Hf & ->)]].
    - pose proof (wgmma_init_pre2_no_tma _ _ _ _ Hp) as Hno.
      pose proof (wgmma_init_pre2_bars _ _ _ _ Hp) as Hb.
      destruct (Nat.eq_dec j R) as [->|Hne].
      + rewrite prod_init_from_R.
        destruct (wgmma_init_fence_epoch R st Hp) as [stf [Hs Hf]].
        destruct (init_head_step R total st (ActFenceMbarInit RoleProd) [wgmma_bar0] stf eq_refl Hno Hs) as [H1 H2].
        exists stf, (wgmma_init_pcs R total [wgmma_bar0]). split_and; [exact H1 | exact H2 | |].
        * left. right. right. split; [exact Hf | reflexivity].
        * rewrite (wgmma_full_mu_init R total stf _ (wgmma_init_fenced_bars R stf Hf)),
            (wgmma_full_mu_init R total st _ Hb).
          cbn [List.length]. lia.
      + rewrite prod_init_from_lt by lia.
        destruct (wgmma_init_pre2_step R j j (S j) j st j 1 Hp ltac:(lia)
                    ltac:(intros m'; split; intros; lia)
                    ltac:(rewrite (proj2 (Nat.ltb_lt j R)) by lia; reflexivity)) as [st1 [Hs Hp1]].
        destruct (init_head_step R total st (ActMbarInit RoleProd j 1)
                    (ActMbarInit RoleProd (R + j) 256 :: prod_init_from R (S j)) st1 eq_refl Hno Hs) as [H1 H2].
        eexists _, _. split_and; [exact H1 | exact H2 | |].
        * left. right. left. exists j. split_and; [lia | exact Hp1 | reflexivity].
        * rewrite (wgmma_full_mu_init R total st1 _ (wgmma_init_pre2_bars _ _ _ _ Hp1)),
            (wgmma_full_mu_init R total st _ Hb).
          cbn [List.length]. lia.
    - pose proof (wgmma_init_pre2_no_tma _ _ _ _ Hp) as Hno.
      pose proof (wgmma_init_pre2_bars _ _ _ _ Hp) as Hb.
      destruct (wgmma_init_pre2_step R (S j) j (S j) (S j) st (R + j) 256 Hp ltac:(lia)
                  ltac:(intros m'; split; intros; lia)
                  ltac:(rewrite (proj2 (Nat.ltb_ge (R + j) R)) by lia; reflexivity)) as [st1 [Hs Hp1]].
      destruct (init_head_step R total st (ActMbarInit RoleProd (R + j) 256)
                  (prod_init_from R (S j)) st1 eq_refl Hno Hs) as [H1 H2].
      eexists _, _. split_and; [exact H1 | exact H2 | |].
      + left. left. exists (S j). split_and; [lia | exact Hp1 | reflexivity].
      + rewrite (wgmma_full_mu_init R total st1 _ (wgmma_init_pre2_bars _ _ _ _ Hp1)),
          (wgmma_full_mu_init R total st _ Hb).
        cbn [List.length]. lia.
    - pose proof (wgmma_init_fenced_no_tma _ _ Hf) as Hno.
      pose proof (wgmma_init_fenced_bars _ _ Hf) as Hb.
      destruct (wgmma_init_bar_epoch R st Hf) as [stb [Hs Hfin]].
      destruct (init_bar_step R total st stb Hno Hs) as [H1 H2].
      exists stb, (wgmma_conc_pcs R total). split_and; [exact H1 | exact H2 | |].
      + right. exact (wgmma_init_final_conc_inv R total stb HR Hfin).
      + rewrite wgmma_full_mu_init by exact Hb.
        destruct (wgmma_init_final_bars R stb Hfin) as [br Hbr].
        unfold wgmma_full_mu at 1. rewrite Hbr, (wgmma_init_final_mu R total stb Hfin).
        cbn [List.length]. lia.
  Qed.

End InitPhase.

(** ** 4. Whole-Program Theorems *)

Section FullProgramTheorems.

  Lemma wgmma_full_inv_step : forall R total st pcs,
    R >= 2 -> wgmma_full_inv R total st pcs ->
    (forall st' pcs', conc_step st pcs (ConcOk st' pcs') ->
       wgmma_full_inv R total st' pcs' /\ wgmma_full_mu R total st' pcs' < wgmma_full_mu R total st pcs) /\
    ~ conc_step st pcs ConcErr /\
    (conc_complete st pcs \/ conc_can_progress st pcs).
  Proof.
    intros R total st pcs HR [Hi | Hm].
    - destruct (wgmma_init_phase_step R total st pcs HR Hi) as (st1 & pcs1 & Hs & Hu & Hinv & Hlt).
      split_and.
      + intros st' pcs' Hs'. specialize (Hu _ Hs'). injection Hu as -> ->. split; assumption.
      + intros He. specialize (Hu _ He). discriminate.
      + right. exists st1, pcs1. exact Hs.
    - pose proof (wgmma_conc_inv_step R total HR st pcs Hm) as [Hpres Hne].
      split_and.
      + intros st' pcs' Hs. pose proof (Hpres st' pcs' Hs) as Hm'. split; [right; exact Hm'|].
        pose proof (wgmma_conc_inv_mb_hi _ _ _ _ Hm) as Hhi.
        destruct Hm as [_ [[Hb _] _]]. destruct Hm' as [_ [[Hb' _] _]].
        unfold wgmma_full_mu. rewrite Hb, Hb'.
        exact (wgmma_mu_decreases R st pcs st' pcs' Hhi Hs).
      + exact Hne.
      + exact (wgmma_conc_progress R total st pcs HR Hm).
  Qed.

  Lemma wgmma_full_inv_init : forall R total,
    wgmma_full_inv R total (wgmma_init_state R) (wgmma_full_conc_pcs R total).
  Proof.
    intros R total. left. left. exists 0. split_and; [lia | apply wgmma_init_pre2_0 |].
    unfold wgmma_full_conc_pcs. rewrite prod_init_from_0. reflexivity.
  Qed.

  Lemma wgmma_full_mu_init_state : forall R total,
    wgmma_full_mu R total (wgmma_init_state R) (wgmma_full_conc_pcs R total) = 60 * total + 2 * R + 10.
  Proof.
    intros R total. unfold wgmma_full_conc_pcs.
    rewrite wgmma_full_mu_init by reflexivity.
    unfold prod_init_acts. rewrite length_app, (length_flat_map_const _ _ (wgmma_init_pair_acts R) 2),
      length_seq by reflexivity.
    cbn [List.length]. lia.
  Qed.

  (** For every ring depth [R >= 2] and chunk count [total]: every
      concurrent interleaving of the per-role projection of the WHOLE
      [wgmma_two_ring_program] (init included), started from
      [wgmma_init_state R], is error-free. *)
  Theorem wgmma_two_ring_full_program_no_err : forall R tma_a0 tma_a1 tma_b total o,
    R >= 2 ->
    exec_concurrent (wgmma_init_state R) (wgmma_full_program_pcs R tma_a0 tma_a1 tma_b total) o ->
    o <> ExecErr.
  Proof.
    intros R a0 a1 b total o HR Hexec.
    rewrite wgmma_full_program_proj in Hexec by exact HR.
    refine (proj1 (concurrent_no_err (wgmma_full_inv R total) _ _ (wgmma_full_inv_init R total) _ o Hexec)).
    intros st pcs Hinv. destruct (wgmma_full_inv_step R total st pcs HR Hinv) as (Hp & Hne & _).
    split; [intros st' pcs' Hs; exact (proj1 (Hp st' pcs' Hs)) | exact Hne].
  Qed.

  (** Progress (no reachable deadlock), termination within
      [60 * total + 2 * R + 10] steps ([2 * R + 2] init steps plus the
      [60 * total + 8] of the main phase), and reachability of completion,
      for the same program and initial state. *)
  Theorem wgmma_two_ring_full_program_complete : forall R tma_a0 tma_a1 tma_b total,
    R >= 2 ->
    let st0 := wgmma_init_state R in
    let pcs0 := wgmma_full_program_pcs R tma_a0 tma_a1 tma_b total in
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 2 * R + 10) /\
    (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros R a0 a1 b total HR st0 pcs0. unfold st0, pcs0.
    rewrite wgmma_full_program_proj by exact HR.
    rewrite <- (wgmma_full_mu_init_state R total).
    apply (concurrent_complete (wgmma_full_inv R total) (wgmma_full_mu R total)).
    - apply wgmma_full_inv_init.
    - intros st pcs st' pcs' Hinv Hs. exact (proj1 (wgmma_full_inv_step R total st pcs HR Hinv) st' pcs' Hs).
    - intros st pcs Hinv. exact (proj2 (proj2 (wgmma_full_inv_step R total st pcs HR Hinv))).
  Qed.

  (** [R = 3] instances. *)
  Corollary wgmma_two_ring_full_program_3_no_err : forall tma_a0 tma_a1 tma_b total o,
    exec_concurrent (wgmma_init_state 3) (wgmma_full_program_pcs 3 tma_a0 tma_a1 tma_b total) o ->
    o <> ExecErr.
  Proof.
    intros a0 a1 b total o H. exact (wgmma_two_ring_full_program_no_err 3 a0 a1 b total o ltac:(lia) H).
  Qed.

  Corollary wgmma_two_ring_full_program_3_complete : forall tma_a0 tma_a1 tma_b total,
    let st0 := wgmma_init_state 3 in
    let pcs0 := wgmma_full_program_pcs 3 tma_a0 tma_a1 tma_b total in
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 16) /\
    (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros a0 a1 b total st0 pcs0.
    destruct (wgmma_two_ring_full_program_complete 3 a0 a1 b total ltac:(lia)) as (H1 & H2 & H3).
    split_and; [exact H1 | | exact H3].
    intros n st pcs Hr. specialize (H2 n st pcs Hr). cbv zeta in H2. lia.
  Qed.

End FullProgramTheorems.

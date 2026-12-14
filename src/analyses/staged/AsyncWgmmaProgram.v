(** * [WgmmaTwoRing]: Program-Level Projection, Progress and Termination

    Closes three gaps in the [WgmmaTwoRing] composite of [AsyncComposites.v]:

    1. Program link.  The generic projection [stmt_role_pcs] of
       [AsyncProjection.v] (branch / trip-count oracles, [AsyncRoleIf]
       followed exactly as [exec_stmt] does) is applied to the program;
       [proj_trace_straight] relates it to [stmt_role_trace] on loop-free
       bodies.  [wgmma_two_ring_program_proj]
       shows that the per-role projection of the post-init part of
       [wgmma_two_ring_program] (which is [async_seq [wgmma_init_stmt R;
       wgmma_two_ring_main R ...]], [wgmma_two_ring_program_split]) for
       [total] chunks is exactly [wgmma_conc_pcs R total], and
       [wgmma_two_ring_program_no_err] chains this with the checked init
       ([wgmma_init_conc_inv], every [R >= 2]) and
       [wgmma_two_ring_concurrent_no_err].

    2. Progress and termination.  [wgmma_conc_progress]: every state
       satisfying [wgmma_conc_inv] is complete ([conc_complete]: all traces
       consumed, every issued TMA completed and every role drained) or has an enabled [ConcOk]
       step (no deadlock).  [wgmma_mu_decreases]: the ranking
       [wgmma_mu R st pcs = 2 * pcs_len pcs + pending_tmas st (2 * R)]
       strictly decreases on every [ConcOk] step.  [wgmma_two_ring_complete]
       instantiates [concurrent_complete]; [wgmma_two_ring_program_complete]
       specialises it to the program, with the explicit run-length bound
       [60 * total + 8].

    3. Persistent tiles.  [wgmma_tile_pcs] numbers the chunks of each tile
       from the running offset of the previous tiles; [wgmma_tile_pcs_eq]
       shows it equals [wgmma_conc_pcs R (sum tile_chunks)].  This is a
       re-indexing only: there is still no per-tile drain or epilogue store
       (see the comment before [wgmma_tile_pcs]). *)

From Stdlib Require Import Arith Bool List Lia String ZArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker
  AsyncCpAsyncRing AsyncWgmmaTwoRingBase
  AsyncWgmmaTwoRingCons0 AsyncWgmmaTwoRingCons1 AsyncComposites AsyncProjection.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** 1. Per-Role Projection of Structured Statements

    The program is projected with the generic projection of
    [AsyncProjection.v]: [stmt_role_pcs T bo tc] projects the lockstep trace
    [stmt_trace] onto every role, resolving every [AsyncBranchIf] by the
    explicit decision oracle [bo] and every [AsyncFor] by the trip-count
    oracle [tc] (so a branch is never silently dropped; theorems quantified
    over the oracles cover every control path).  [wgmma_two_ring_main] has
    no [AsyncBranchIf], so [bo] is irrelevant there. *)

Section StmtProjection.

  (** Statements without loops, barriers, primitives or branches. *)
  Fixpoint stmt_straight (s : async_mlir_stmt) : Prop :=
    match s with
    | AsyncNvvm _ | AsyncSmemLoad _ _ _ _ | AsyncSmemStore _ _ _ _ | AsyncSkip => True
    | AsyncSeq s1 s2 => stmt_straight s1 /\ stmt_straight s2
    | AsyncRoleIf _ _ _ tb None => stmt_straight tb
    | AsyncRoleIf _ _ _ tb (Some eb) => stmt_straight tb /\ stmt_straight eb
    | _ => False
    end.

  Lemma act_involves_proj : forall r a, act_involves r a = proj_involves r a.
  Proof. intros r a. destruct a; reflexivity. Qed.

  (** On straight-line statements the projection is [stmt_role_trace]. *)
  Lemma proj_trace_straight : forall T bo tc cfg r s roles el it p,
    stmt_straight s ->
    proj_role r (stmt_trace T bo tc cfg roles el it p s) = stmt_role_trace cfg r roles el it s.
  Proof.
    intros T bo tc cfg r. fix IH 1. intros s roles el it p Hs.
    destruct s as [pr|op|dst ptr slot w|v ptr slot w|site|iv lo hi st ia body
                  |pred active el' tb [eb|]|c tb eo|s1 s2| |lc lb|vc vrs vt ve];
      cbn [stmt_straight] in Hs; try contradiction; cbn [stmt_trace stmt_role_trace];
      unfold proj_role; try (apply filter_ext; intros; symmetry; apply act_involves_proj).
    - destruct Hs as [H1 H2]. rewrite filter_app.
      fold (proj_role r (stmt_trace T bo tc cfg active el' it (p ++ [0]) tb)).
      fold (proj_role r (stmt_trace T bo tc cfg (complement_roles roles active) false it (p ++ [1]) eb)).
      rewrite (IH tb _ _ _ _ H1), (IH eb _ _ _ _ H2). reflexivity.
    - rewrite app_nil_r.
      fold (proj_role r (stmt_trace T bo tc cfg active el' it (p ++ [0]) tb)).
      rewrite (IH tb _ _ _ _ Hs), app_nil_r. reflexivity.
    - destruct Hs as [H1 H2]. rewrite filter_app.
      fold (proj_role r (stmt_trace T bo tc cfg roles el it (p ++ [0]) s1)).
      fold (proj_role r (stmt_trace T bo tc cfg roles el it (p ++ [1]) s2)).
      rewrite (IH s1 _ _ _ _ H1), (IH s2 _ _ _ _ H2). reflexivity.
    - reflexivity.
  Qed.

End StmtProjection.

(** ** 2. [wgmma_two_ring_program] Projects onto [wgmma_conc_pcs] *)

Section WgmmaProgramLink.
  Local Open Scope string_scope.

  (** The post-init part of [wgmma_two_ring_program]: the role split outside
      the loops. *)
  Definition wgmma_two_ring_main (R tma_a0 tma_a1 tma_b : nat) : async_mlir_stmt :=
    AsyncRoleIf "%is_prod_wg" [RoleProd] false
      (AsyncRoleIf "%is_prod" [RoleProd] true
         (AsyncFor "%pg" "%c0" "%total" "%c1" [] (wgmma_prod_chunk_stmt R tma_a0 tma_a1 tma_b))
         None)
      (Some (AsyncSeq
               (AsyncFor "%g" "%c0" "%total" "%c1" [] (wgmma_cons_chunk_stmt R))
               wgmma_cons_drain_stmt)).

  Lemma wgmma_two_ring_program_split : forall R tma_a0 tma_a1 tma_b,
    wgmma_two_ring_program R tma_a0 tma_a1 tma_b =
    async_seq [wgmma_init_stmt R; wgmma_two_ring_main R tma_a0 tma_a1 tma_b].
  Proof. reflexivity. Qed.

  Definition wgmma_roles : list role_id := [RoleProd; RoleCons0; RoleCons1].

  (** Per-role projection of the post-init program, both loops (entered at
      iteration 0) running [total] iterations; the branch oracle is
      irrelevant (no [AsyncBranchIf]). *)
  Definition wgmma_program_pcs (R tma_a0 tma_a1 tma_b total : nat) : role_pcs :=
    stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
      wgmma_roles wgmma_roles false 0 (wgmma_two_ring_main R tma_a0 tma_a1 tma_b).

  Lemma flat_map_nil_ext : forall A B (f : A -> list B) l,
    (forall x, f x = []) -> flat_map f l = [].
  Proof. intros A B f l H. induction l as [|x l IH]; cbn; [reflexivity | rewrite H, IH; reflexivity]. Qed.

  Lemma wgmma_prod_chunk_straight : forall R a0 a1 b,
    stmt_straight (wgmma_prod_chunk_stmt R a0 a1 b).
  Proof. intros. cbn. tauto. Qed.

  Lemma wgmma_cons_chunk_straight : forall R, stmt_straight (wgmma_cons_chunk_stmt R).
  Proof. intros. cbn. tauto. Qed.

  Lemma wgmma_cons_drain_straight : stmt_straight wgmma_cons_drain_stmt.
  Proof. cbn. tauto. Qed.

  Theorem wgmma_two_ring_program_proj : forall R tma_a0 tma_a1 tma_b total,
    R >= 2 ->
    wgmma_program_pcs R tma_a0 tma_a1 tma_b total = wgmma_conc_pcs R total.
  Proof.
    intros R a0 a1 b total HR.
    assert (Hm : forall it,
      stmt_role_trace (wgmma_ring_cfg R) RoleProd [RoleProd] true it
        (wgmma_prod_chunk_stmt R a0 a1 b) = prod_chunk_acts R it /\
      stmt_role_trace (wgmma_ring_cfg R) RoleCons0 [RoleCons0; RoleCons1] false it
        (wgmma_cons_chunk_stmt R) = cons0_chunk_acts R it /\
      stmt_role_trace (wgmma_ring_cfg R) RoleCons1 [RoleCons0; RoleCons1] false it
        (wgmma_cons_chunk_stmt R) = cons1_chunk_acts R it).
    { intros it.
      destruct (wgmma_ring_cfg_slots_match_traces R it a0 a1 b HR)
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & H2 & H3). auto. }
    assert (Hn0 : forall k r, r <> RoleProd ->
      stmt_role_trace (wgmma_ring_cfg R) r [RoleProd] true k (wgmma_prod_chunk_stmt R a0 a1 b) = []).
    { intros k r Hr. destruct r as [|r]; [exfalso; apply Hr; reflexivity|].
      unfold wgmma_prod_chunk_stmt. cbn. reflexivity. }
    assert (Hn1 : forall k,
      stmt_role_trace (wgmma_ring_cfg R) RoleProd [RoleCons0; RoleCons1] false k (wgmma_cons_chunk_stmt R) = [])
      by (intros k; unfold wgmma_cons_chunk_stmt; cbn; reflexivity).
    unfold wgmma_program_pcs, stmt_role_pcs, pcs_of, wgmma_roles, wgmma_two_ring_main, wgmma_conc_pcs.
    cbn [map stmt_trace].
    replace (complement_roles [RoleProd; RoleCons0; RoleCons1] [RoleProd])
      with [RoleCons0; RoleCons1] by reflexivity.
    rewrite Nat.sub_0_r.
    rewrite !proj_role_app, !proj_role_concat, !map_map, <- !flat_map_concat_map.
    rewrite !(proj_trace_straight _ _ _ _ _ wgmma_cons_drain_stmt) by exact wgmma_cons_drain_straight.
    f_equal; [|f_equal; [|f_equal]]; f_equal.
    - rewrite (flat_map_ext _ (prod_chunk_acts R)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_prod_chunk_straight. apply Hm. }
      rewrite (flat_map_nil_ext _ _ (fun k => proj_role RoleProd _)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_cons_chunk_straight. apply Hn1. }
      cbn. rewrite !app_nil_r. reflexivity.
    - rewrite (flat_map_nil_ext _ _ (fun k => proj_role RoleCons0 _)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_prod_chunk_straight.
          apply Hn0. discriminate. }
      rewrite (flat_map_ext _ (cons0_chunk_acts R)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_cons_chunk_straight. apply Hm. }
      reflexivity.
    - rewrite (flat_map_nil_ext _ _ (fun k => proj_role RoleCons1 _)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_prod_chunk_straight.
          apply Hn0. discriminate. }
      rewrite (flat_map_ext _ (cons1_chunk_acts R)).
      2:{ intros k. rewrite proj_trace_straight by apply wgmma_cons_chunk_straight. apply Hm. }
      reflexivity.
  Qed.

End WgmmaProgramLink.

(** ** 3. Ranking Function: Remaining Actions and In-Flight TMAs *)

Section Ranking.

  Definition pcs_len (pcs : role_pcs) : nat :=
    fold_right (fun p acc => List.length (snd p) + acc) 0 pcs.

  Definition mbar_pending (st : epoch_state) (m : mbar_id) : nat :=
    match es_mbars st m with
    | Some mb => mb_issued_tmas mb - mb_completed_tmas mb
    | None => 0
    end.

  Definition pending_tmas (st : epoch_state) (n : nat) : nat :=
    fold_right (fun m acc => mbar_pending st m + acc) 0 (seq 0 n).

  (** Each remaining action costs 2 (a TMA issue adds at most 1 pending
      completion); each issued-but-uncompleted TMA costs 1. *)
  Definition wgmma_mu (R : nat) (st : epoch_state) (pcs : role_pcs) : nat :=
    2 * pcs_len pcs + pending_tmas st (2 * R).

  Lemma pcs_len_update : forall pcs r a rest,
    lookup_pc r pcs = Some (a :: rest) ->
    pcs_len (update_pc r rest pcs) + 1 = pcs_len pcs.
  Proof.
    unfold pcs_len.
    induction pcs as [|[r' old] tl IH]; intros r a rest H; cbn in H |- *; [discriminate|].
    destruct (Nat.eqb r' r).
    - inversion H; subst. cbn. lia.
    - cbn. specialize (IH r a rest H). lia.
  Qed.

  Lemma pcs_len_advance_le : forall ps pcs,
    pcs_len (advance_barrier_pcs ps pcs) <= pcs_len pcs.
  Proof.
    unfold pcs_len.
    intros ps. induction pcs as [|[r acts] tl IH]; cbn; [lia|].
    destruct (nat_in_list r ps); [destruct acts; cbn|]; lia.
  Qed.

  Lemma pcs_len_advance_lt : forall ps pcs r0 x rest,
    nat_in_list r0 ps = true ->
    lookup_pc r0 pcs = Some (x :: rest) ->
    pcs_len (advance_barrier_pcs ps pcs) < pcs_len pcs.
  Proof.
    intros ps pcs. unfold pcs_len. revert pcs.
    induction pcs as [|[r acts] tl IH]; intros r0 x rest Hin Hlk; cbn in Hlk |- *;
      [discriminate|].
    pose proof (pcs_len_advance_le ps tl) as Hle. unfold pcs_len in Hle.
    destruct (Nat.eqb_spec r r0) as [<- | Hne].
    - inversion Hlk; subst. rewrite Hin. cbn. lia.
    - specialize (IH r0 x rest Hin Hlk).
      destruct (nat_in_list r ps); [destruct acts; cbn|]; lia.
  Qed.

  Lemma fold_left_es_mbars : forall A (f : epoch_state -> A -> epoch_state) l st,
    (forall acc x, es_mbars (f acc x) = es_mbars acc) ->
    es_mbars (fold_left f l st) = es_mbars st.
  Proof.
    intros A f l. induction l as [|x l IH]; intros st Hf; cbn; [reflexivity|].
    rewrite IH by exact Hf. apply Hf.
  Qed.

  Lemma mbar_maybe_complete_pending : forall st m mb m',
    mbar_pending (mbar_maybe_complete st m mb) m' <=
    (if m' =? m then mb_issued_tmas mb - mb_completed_tmas mb else mbar_pending st m').
  Proof.
    intros st m mb m'. unfold mbar_maybe_complete.
    destruct (_ && _ && _).
    - unfold mbar_pending. rewrite fold_left_es_mbars.
      + cbn [es_mbars upd_mbar upd_role set_unfenced]. destruct (m' =? m); cbn; lia.
      + intros acc x. destruct (sl_owner (es_slots acc x)); try reflexivity.
        destruct (_ && _); reflexivity.
    - unfold mbar_pending. cbn [es_mbars upd_mbar]. destruct (m' =? m); cbn; lia.
  Qed.

  Ltac mbars_same :=
    repeat (cbn [es_mbars upd_slot upd_role set_unfenced];
      match goal with
      | |- context [es_mbars (fold_left ?f ?l ?s)] =>
          rewrite (fold_left_es_mbars _ f l s) by
            (intros; repeat match goal with
                            | |- context [match ?x with _ => _ end] => destruct x
                            end; reflexivity)
      end).

  Ltac eqb_case x y :=
    let Hne := fresh "Hne" in
    destruct (Nat.eqb_spec x y) as [<-|Hne];
    [ rewrite ?Nat.eqb_refl in *
    | rewrite ?(proj2 (Nat.eqb_neq x y) Hne) in * ].

  Definition act_tma_issue_on (a : epoch_action) (m : mbar_id) : nat :=
    match a with ActMbarTmaIssue _ m0 _ => if m =? m0 then 1 else 0 | _ => 0 end.

  Definition act_tma_complete_on (a : epoch_action) (m : mbar_id) : nat :=
    match a with ActMbarTmaComplete m0 => if m =? m0 then 1 else 0 | _ => 0 end.

  (** A barrier step leaves every mbarrier unchanged. *)
  Lemma bar_step_mbars : forall st b ps n st',
    epoch_step st (ActBarSync b ps n) = Some st' -> es_mbars st' = es_mbars st.
  Proof.
    intros st b ps n st' H. apply epoch_step_bar_inv in H as [_ ->].
    unfold bar_sync_apply. rewrite !fold_left_es_mbars by (intros; reflexivity).
    unfold bar_bind. destruct (es_bars st b); reflexivity.
  Qed.

  (** Per-mbarrier pending-TMA accounting for every successful step. *)
  Lemma epoch_step_pending : forall st a st' m,
    epoch_step st a = Some st' ->
    mbar_pending st' m + act_tma_complete_on a m <= mbar_pending st m + act_tma_issue_on a m.
  Proof.
    intros st a st' m H.
    destruct (match a with ActBarSync _ _ _ => true | _ => false end) eqn:Eb.
    { destruct a; try discriminate. cbn [act_tma_complete_on act_tma_issue_on].
      unfold mbar_pending. rewrite (bar_step_mbars _ _ _ _ _ H). lia. }
    unfold epoch_step in H.
    destruct (act_wf st a); [|discriminate].
    destruct a; try (cbn in Eb; discriminate); cbn [epoch_step_core act_tma_complete_on act_tma_issue_on] in H |- *;
      rewrite ?Nat.add_0_r.
    all: repeat match type of H with
           | context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec
           | context [match ?x with _ => _ end] =>
               lazymatch x with
               | es_mbars _ _ => let E := fresh "E" in destruct x eqn:E
               | _ => destruct x
               end
           end; try discriminate.
    all: inversion H; subst st'; clear H.
    all: try (unfold mbar_pending; mbars_same; cbn [es_mbars upd_slot upd_role set_unfenced]; lia).
    all: try (eapply Nat.le_trans; [apply mbar_maybe_complete_pending|];
              unfold mbar_pending; eqb_case m m0; [rewrite E; cbn [mb_issued_tmas mb_completed_tmas]; lia | lia]).
    - (* ActMbarInit *)
      unfold mbar_pending. cbn [es_mbars upd_mbar upd_role set_unfenced].
      destruct (m =? m0); cbn; lia.
    - (* ActFenceMbarInit *)
      unfold mbar_pending. cbn [es_mbars].
      destruct (es_mbars st m) as [mb|]; [|lia].
      destruct (mb_init_role mb =? r); cbn; lia.
    - (* TmaIssue *)
      unfold mbar_pending. mbars_same. cbn [es_mbars upd_mbar].
      eqb_case m m0; [rewrite E; cbn [mb_issued_tmas mb_completed_tmas]; lia | lia].
    - (* TmaComplete *)
      pose proof (mbar_maybe_complete_pending st m0
        (mk_mbar_record (mb_init_arrivals m1) (mb_init_role m1) (mb_init_vc m1)
           (mb_fenced_init m1) (mb_phase m1) (mb_arrived m1) n (mb_issued_tmas m1)
           (S (mb_completed_tmas m1)) (mb_phase_vc m1) (mb_phase_slots m1)
           (mb_completed_vcs m1)) m) as Hc.
      unfold mbar_pending in *. eqb_case m m0.
      + rewrite E. cbn [mb_issued_tmas mb_completed_tmas] in Hc |- *. match goal with Hl : (_ <? _) = true |- _ => apply Nat.ltb_lt in Hl end. lia.
      + lia.
    - (* ClusterSync *)
      unfold mbar_pending, bar_sync_apply. rewrite !fold_left_es_mbars by (intros; reflexivity). cbn [es_mbars log_sync]. lia.
  Qed.

  Definition nat_sum (f : nat -> nat) (l : list nat) : nat :=
    fold_right (fun m acc => f m + acc) 0 l.

  Lemma pending_tmas_bound : forall st st' (f g : nat -> nat) l,
    (forall m, mbar_pending st' m + f m <= mbar_pending st m + g m) ->
    fold_right (fun m acc => mbar_pending st' m + acc) 0 l + nat_sum f l <=
    fold_right (fun m acc => mbar_pending st m + acc) 0 l + nat_sum g l.
  Proof.
    intros st st' f g l H. unfold nat_sum. induction l as [|x l IH]; cbn; [lia|].
    specialize (H x). lia.
  Qed.

  Lemma nat_sum_indicator : forall m0 n a,
    nat_sum (fun m => if m =? m0 then 1 else 0) (seq a n) =
    (if (a <=? m0) && (m0 <? a + n) then 1 else 0).
  Proof.
    intros m0 n. induction n as [|n IH]; intros a; cbn [seq nat_sum fold_right].
    - destruct (Nat.leb_spec a m0); destruct (Nat.ltb_spec m0 (a + 0)); cbn; lia.
    - fold (nat_sum (fun m => if m =? m0 then 1 else 0) (seq (S a) n)). rewrite IH.
      destruct (Nat.eqb_spec a m0); destruct (Nat.leb_spec a m0); destruct (Nat.ltb_spec m0 (a + S n));
        destruct (Nat.leb_spec (S a) m0); destruct (Nat.ltb_spec m0 (S a + n)); cbn; lia.
  Qed.

  Lemma nat_sum_zero : forall l, nat_sum (fun _ => 0) l = 0.
  Proof. unfold nat_sum. induction l as [|x l IH]; cbn; [reflexivity|]. exact IH. Qed.

  Lemma wgmma_mu_decreases : forall R st pcs st' pcs',
    (forall m, m >= 2 * R -> es_mbars st m = None) ->
    conc_step st pcs (ConcOk st' pcs') ->
    wgmma_mu R st' pcs' < wgmma_mu R st pcs.
  Proof.
    intros R st pcs st' pcs' Hhi Hstep. unfold wgmma_mu, pending_tmas.
    inversion Hstep as [? ? r act rest ? Hlk Hla Hok
                       | |
                       | ? ? b participants threads ? Hne Hall Hok
                       |
                       | ? ? m mb ? Hmb Hlt Hok |]; subst.
    - assert (Hs : epoch_step st act = Some st') by (rewrite epoch_step_outcome_compat, Hok; reflexivity).
      pose proof (pcs_len_update _ _ _ _ Hlk) as Hlen.
      pose proof (pending_tmas_bound st st' (act_tma_complete_on act) (act_tma_issue_on act) (seq 0 (2 * R))
                    (fun m => epoch_step_pending st act st' m Hs)) as Hp.
      assert (Hi : nat_sum (act_tma_issue_on act) (seq 0 (2 * R)) <= 1).
      { destruct act; unfold act_tma_issue_on; cbv beta iota; rewrite ?nat_sum_zero; try lia.
        rewrite nat_sum_indicator. destruct (_ && _); lia. }
      lia.
    - assert (Hs : epoch_step st (ActBarSync b participants threads) = Some st')
        by (rewrite epoch_step_outcome_compat, Hok; reflexivity).
      destruct participants as [|r0 ps]; [contradiction|].
      destruct (Hall r0 (or_introl eq_refl)) as [rest Hlk].
      assert (Hlt : pcs_len (advance_barrier_pcs (r0 :: ps) pcs) < pcs_len pcs).
      { eapply pcs_len_advance_lt; [|exact Hlk]. cbn. rewrite Nat.eqb_refl. reflexivity. }
      pose proof (pending_tmas_bound st st' (fun _ => 0) (fun _ => 0) (seq 0 (2 * R))
                    (fun m => epoch_step_pending st _ st' m Hs)) as Hp.
      rewrite !nat_sum_zero in Hp. lia.
    - assert (Hs : epoch_step st (ActMbarTmaComplete m) = Some st')
        by (rewrite epoch_step_outcome_compat, Hok; reflexivity).
      assert (Hm : m < 2 * R).
      { destruct (Nat.lt_ge_cases m (2 * R)) as [H|H]; [exact H|]. rewrite (Hhi m H) in Hmb. discriminate. }
      pose proof (pending_tmas_bound st st' (act_tma_complete_on (ActMbarTmaComplete m)) (fun _ => 0) (seq 0 (2 * R))
                    (fun m' => epoch_step_pending st _ st' m' Hs)) as Hp.
      unfold act_tma_complete_on in Hp; cbv beta iota in Hp. rewrite nat_sum_indicator, nat_sum_zero in Hp.
      replace ((0 <=? m) && (m <? 0 + 2 * R)) with true in Hp
        by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
      lia.
  Qed.

End Ranking.

(** ** 4. Progress: No Reachable Deadlock *)

Section Progress.

  Lemma step_blocked_is_try_wait : forall st a,
    epoch_step_outcome st a = StepBlocked -> exists r m p el, a = ActMbarTryWait r m p el.
  Proof.
    intros st a H. unfold epoch_step_outcome in H.
    destruct (negb (act_wf st a)); [discriminate|].
    destruct a; try (destruct (epoch_step_core st _); discriminate); eauto.
  Qed.

  Lemma local_progress : forall st pcs r a rest,
    ~ conc_step st pcs ConcErr ->
    lookup_pc r pcs = Some (a :: rest) ->
    is_local_action a = true ->
    (forall r' m p el, a <> ActMbarTryWait r' m p el) ->
    conc_can_progress st pcs.
  Proof.
    intros st pcs r a rest Hne Hlk Hla Hnw.
    destruct (epoch_step_outcome st a) as [st'| |] eqn:E.
    - exists st', (update_pc r rest pcs). eapply ConcStepLocalOk; eauto.
    - apply step_blocked_is_try_wait in E as (r' & m & p & el & ->). exfalso. eapply Hnw; reflexivity.
    - exfalso. apply Hne. eapply ConcStepLocalErr; eauto.
  Qed.

  Lemma wait_progress : forall st pcs r r' m p el rest mb,
    ~ conc_step st pcs ConcErr ->
    lookup_pc r pcs = Some (ActMbarTryWait r' m p el :: rest) ->
    es_mbars st m = Some mb ->
    Bool.eqb (Nat.odd (mb_phase mb)) p = false ->
    conc_can_progress st pcs.
  Proof.
    intros st pcs r r' m p el rest mb Hne Hlk Hmb Hpar.
    destruct (epoch_step_outcome st (ActMbarTryWait r' m p el)) as [st'| |] eqn:E.
    - exists st', (update_pc r rest pcs). eapply ConcStepLocalOk; eauto.
    - exfalso. unfold epoch_step_outcome in E.
      destruct (negb (act_wf st _)); [discriminate|].
      rewrite Hmb in E.
      destruct (mbar_visible_to _ _ _); [|discriminate].
      rewrite Hpar in E. destruct (mb_phase mb); [discriminate|].
      destruct (mb_completed_vcs mb _); discriminate.
    - exfalso. apply Hne. eapply ConcStepLocalErr; eauto.
  Qed.

  Lemma bar_progress : forall st pcs b ps th,
    ~ conc_step st pcs ConcErr ->
    ps <> [] ->
    all_at_barrier b ps th pcs ->
    conc_can_progress st pcs.
  Proof.
    intros st pcs b ps th Hne Hps Hall.
    destruct (epoch_step_outcome st (ActBarSync b ps th)) as [st'| |] eqn:E.
    - exists st', (advance_barrier_pcs ps pcs). eapply ConcStepBarrierOk; eauto.
    - apply step_blocked_is_try_wait in E as (? & ? & ? & ? & ?). discriminate.
    - exfalso. apply Hne. eapply ConcStepBarrierErr; eauto.
  Qed.

  Lemma env_progress : forall st pcs m mb,
    ~ conc_step st pcs ConcErr ->
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    conc_can_progress st pcs.
  Proof.
    intros st pcs m mb Hne Hmb Hlt.
    destruct (epoch_step_outcome st (ActMbarTmaComplete m)) as [st'| |] eqn:E.
    - exists st', pcs. eapply ConcStepEnvTmaOk; eauto.
    - apply step_blocked_is_try_wait in E as (? & ? & ? & ? & ?). discriminate.
    - exfalso. apply Hne. eapply ConcStepEnvTmaErr; eauto.
  Qed.

  Lemma pending_dec : forall st n,
    (exists m mb, m < n /\ es_mbars st m = Some mb /\ mb_completed_tmas mb < mb_issued_tmas mb) \/
    (forall m mb, m < n -> es_mbars st m = Some mb -> mb_issued_tmas mb <= mb_completed_tmas mb).
  Proof.
    intros st n. induction n as [|n [IH | IH]].
    - right. intros. lia.
    - left. destruct IH as (m & mb & Hm & H1 & H2). exists m, mb. split_and; [lia | exact H1 | exact H2].
    - destruct (es_mbars st n) as [mb|] eqn:E.
      + destruct (Nat.lt_ge_cases (mb_completed_tmas mb) (mb_issued_tmas mb)) as [Hl|Hl].
        * left. exists n, mb. split_and; [lia | exact E | exact Hl].
        * right. intros m mb' Hm Hmb'. destruct (Nat.eq_dec m n) as [->|Hne].
          -- rewrite E in Hmb'. inversion Hmb'; subst. exact Hl.
          -- apply (IH m); [lia | exact Hmb'].
      + right. intros m mb' Hm Hmb'. destruct (Nat.eq_dec m n) as [->|Hne].
        -- rewrite E in Hmb'. discriminate.
        -- apply (IH m); [lia | exact Hmb'].
  Qed.

  (** Facts of [wgmma_raw_slot_inv] used by the progress argument. *)
  Lemma wgmma_raw_facts : forall R total pg p_pc g c0_pc c1_pc st s,
    wgmma_raw_slot_inv R total pg p_pc g c0_pc c1_pc st s ->
    let ps := prod_started_cycles R total pg p_pc s in
    let c0 := cons0_arrived_cycles R total g c0_pc s in
    let c1 := cons1_arrived_cycles R total g c1_pc s in
    exists fm em,
      es_mbars st s = Some fm /\ es_mbars st (R + s) = Some em /\
      c0 <= mb_phase fm /\ c1 <= mb_phase fm /\
      mb_phase fm <= ps /\ ps <= Nat.min c0 c1 + 1 /\
      mb_phase em = Nat.min c0 c1 /\
      mb_issued_tmas em = 0 /\ mb_completed_tmas em = 0 /\
      mb_completed_tmas fm <= mb_issued_tmas fm /\
      (g < total /\ s = g mod R /\ 1 <= c0_pc -> S (g / R) <= mb_phase fm) /\
      (g < total /\ s = g mod R /\ 1 <= c1_pc -> S (g / R) <= mb_phase fm) /\
      (mb_phase fm = ps \/
       (ps = S (mb_phase fm) /\
        ((pg <? total) && (s =? pg mod R) && (p_pc =? 1) = false ->
         mb_issued_tmas fm = slot_tma_issued_count R total pg p_pc s /\
         mb_completed_tmas fm < 3))).
  Proof.
    intros R total pg p_pc g c0_pc c1_pc st s H. unfold wgmma_raw_slot_inv in H. cbv zeta in H |- *.
    destruct H as (fm & em & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 &
                   H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 &
                   H25 & H26 & H27 & H28).
    exists fm, em. split_and; try assumption.
    - destruct H28 as [(Hph & _ & _ & His & Hco & _) | (ph & Hps & Hph & Hif & _)].
      + lia.
      + destruct (_ && _ && _).
        * destruct Hif as (_ & _ & His & Hco & _). lia.
        * destruct Hif as (_ & _ & _ & Hle & _). exact Hle.
    - destruct H28 as [(Hph & _) | (ph & Hps & Hph & Hif & _)]; [left; exact Hph|].
      right. subst ph. split; [exact Hps|].
      intros Hc. rewrite Hc in Hif. destruct Hif as (_ & His & Hlt & _). split; assumption.
  Qed.

  Lemma wgmma_inv_completed_le : forall R total st pcs,
    R >= 1 -> wgmma_conc_inv R total st pcs ->
    forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb <= mb_issued_tmas mb.
  Proof.
    intros R total st pcs HR
      [(pg & p_pc & g & c0_pc & c1_pc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmb_hi & Hraw & _) _]
      m mb Hmb.
    destruct (Nat.lt_ge_cases m R) as [Hm|Hm].
    - destruct (wgmma_raw_facts _ _ _ _ _ _ _ _ _ (Hraw m Hm))
        as (fm & em & Hf & _ & _ & _ & _ & _ & _ & _ & _ & Hle & _).
      rewrite Hf in Hmb. inversion Hmb; subst. exact Hle.
    - destruct (Nat.lt_ge_cases m (2 * R)) as [Hm2|Hm2].
      + destruct (wgmma_raw_facts _ _ _ _ _ _ _ _ _ (Hraw (m - R) ltac:(lia)))
          as (fm & em & _ & He & _ & _ & _ & _ & _ & Hi & Hc & _).
        replace (R + (m - R)) with m in He by lia.
        rewrite He in Hmb. inversion Hmb; subst. lia.
      + rewrite (Hmb_hi m Hm2) in Hmb. discriminate.
  Qed.

  (** The producer's [try_wait] on [empty_mbar] succeeds when it is not ahead
      of the consumers. *)
  Lemma wgmma_prod_wait_ready : forall R total pg g c0_pc c1_pc st,
    R >= 1 -> pg < total -> pg <= g ->
    wgmma_raw_slot_inv R total pg 0 g c0_pc c1_pc st (pg mod R) ->
    exists em, es_mbars st (R + pg mod R) = Some em /\ mb_phase em = pg / R.
  Proof.
    intros R total pg g c0_pc c1_pc st HR Hpg Hle Hraw.
    pose proof (Nat.mod_upper_bound pg R ltac:(lia)) as Hs.
    destruct (wgmma_raw_facts _ _ _ _ _ _ _ _ _ Hraw)
      as (fm & em & _ & He & Hc0 & Hc1 & Hps & _ & Hem & _).
    exists em. split; [exact He|]. rewrite Hem.
    unfold prod_started_cycles, cons0_arrived_cycles, cons1_arrived_cycles in *.
    replace (1 <=? 0) with false in Hps by reflexivity. rewrite andb_false_r in Hps.
    rewrite ring_slot_phase_current in Hps by lia.
    pose proof (ring_slot_phase_mono R pg g (pg mod R) ltac:(lia) Hs Hle) as Hmono.
    rewrite ring_slot_phase_current in Hmono by lia.
    destruct ((g <? total) && (pg mod R =? g mod R) && (6 <=? c0_pc));
      destruct ((g <? total) && (pg mod R =? g mod R) && (5 <=? c1_pc)); lia.
  Qed.

  (** When the producer has moved past chunk [g] and no TMA is in flight,
      [full_mbar (g mod R)] has completed the phase of chunk [g]; it cannot
      be a further phase ahead of a consumer still waiting on it. *)
  Lemma wgmma_cons_full_ready : forall R total pg g c0_pc c1_pc st,
    R >= 1 -> g < total -> (pg = total \/ g < pg) ->
    (forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb <= mb_completed_tmas mb) ->
    wgmma_raw_slot_inv R total pg 0 g c0_pc c1_pc st (g mod R) ->
    exists fm, es_mbars st (g mod R) = Some fm /\ S (g / R) <= mb_phase fm /\
      (c0_pc = 0 \/ c1_pc = 0 -> mb_phase fm = S (g / R)).
  Proof.
    intros R total pg g c0_pc c1_pc st HR Hg Hpg Hnp Hraw.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hs.
    destruct (wgmma_raw_facts _ _ _ _ _ _ _ _ _ Hraw)
      as (fm & em & Hf & _ & Hc0 & Hc1 & Hps & Hpsmin & _ & _ & _ & _ & _ & _ & Hdisj).
    exists fm. split; [exact Hf|].
    assert (HPS : S (g / R) <= prod_started_cycles R total pg 0 (g mod R)).
    { unfold prod_started_cycles.
      pose proof (ring_slot_phase_mono R (S g) pg (g mod R) ltac:(lia) Hs ltac:(lia)) as Hm.
      rewrite ring_slot_phase_step_same in Hm by lia. lia. }
    assert (Hfull : S (g / R) <= mb_phase fm).
    { destruct Hdisj as [Heq | [Hps' Hif]]; [lia|].
      replace (0 =? 1) with false in Hif by reflexivity. rewrite andb_false_r in Hif.
      destruct (Hif eq_refl) as [His Hlt].
      assert (Hc3 : slot_tma_issued_count R total pg 0 (g mod R) = 3)
        by (unfold slot_tma_issued_count; destruct (_ && _); reflexivity).
      specialize (Hnp _ _ Hf). lia. }
    split; [exact Hfull|].
    intros Hwait.
    unfold cons0_arrived_cycles, cons1_arrived_cycles in Hpsmin.
    rewrite !ring_slot_phase_current in Hpsmin by lia.
    destruct Hwait as [-> | ->].
    - replace (6 <=? 0) with false in Hpsmin by reflexivity. rewrite andb_false_r in Hpsmin. lia.
    - replace (5 <=? 0) with false in Hpsmin by reflexivity. rewrite andb_false_r in Hpsmin. lia.
  Qed.

End Progress.

Ltac wgmma_head L Hb :=
  rewrite L; unfold prod_tail, cons0_tail, cons1_tail; rewrite ?Hb;
  unfold prod_chunk_acts, cons0_chunk_acts, cons1_chunk_acts, cons0_drain_acts, cons1_drain_acts;
  cbn [skipn app]; reflexivity.

Ltac wgmma_local Hne r L Hb :=
  eapply (local_progress _ _ r _ _ Hne);
  [ wgmma_head L Hb | reflexivity | intros ? ? ? ?; discriminate ].

Ltac wgmma_bar Hne L0 L1 Hb :=
  eapply (bar_progress _ _ 1 [RoleCons0; RoleCons1] 256 Hne); [discriminate|];
  intros ? [<- | [<- | []]]; eexists; [wgmma_head L0 Hb | wgmma_head L1 Hb].

Section ProgressMain.

  Theorem wgmma_conc_progress : forall R total st pcs,
    R >= 2 ->
    wgmma_conc_inv R total st pcs ->
    conc_complete st pcs \/ conc_can_progress st pcs.
  Proof.
    intros R total st pcs HR Hinv.
    pose proof (proj2 (wgmma_conc_inv_step R total HR st pcs Hinv)) as Hne.
    pose proof (wgmma_inv_completed_le R total st pcs ltac:(lia) Hinv) as Hcle.
    destruct Hinv as [(pg & p_pc & g & c0_pc & c1_pc & Hpg & Hg & Hppc_lt & Hppc_eq & Hg_lt & Hg_eq &
                      Hpcs & Hnr & Hns & Hth & Hmb_hi & Hraw & Hop & Hunf) [Hbars Hdr]].
    assert (Lp : lookup_pc RoleProd pcs = Some (prod_tail R total pg p_pc)) by (subst pcs; reflexivity).
    assert (L0 : lookup_pc RoleCons0 pcs = Some (cons0_tail R total g c0_pc)) by (subst pcs; reflexivity).
    assert (L1 : lookup_pc RoleCons1 pcs = Some (cons1_tail R total g c1_pc)) by (subst pcs; reflexivity).
    destruct (pending_dec st (2 * R)) as [(m & mb & Hm & Hmb & Hlt) | Hnp0].
    { right. exact (env_progress _ _ _ _ Hne Hmb Hlt). }
    assert (Hnp : forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb <= mb_completed_tmas mb).
    { intros m mb Hmb. destruct (Nat.lt_ge_cases m (2 * R)) as [Hm|Hm]; [exact (Hnp0 m mb Hm Hmb)|].
      rewrite (Hmb_hi m Hm) in Hmb. discriminate. }
    (* Producer: progresses, or has issued everything it can (p_pc = 0) and is
       either finished or strictly ahead of the consumers. *)
    assert (HP : conc_can_progress st pcs \/ (p_pc = 0 /\ (pg = total \/ (g < pg /\ pg < total)))).
    { destruct (Nat.lt_ge_cases pg total) as [Hpgt|Hpge].
      - assert (Hb : (pg <? total) = true) by (apply Nat.ltb_lt; lia).
        destruct p_pc as [|[|[|[|[|p']]]]].
        + destruct (Nat.le_gt_cases pg g) as [Hle|Hgt].
          * left.
            destruct (wgmma_prod_wait_ready R total pg g c0_pc c1_pc st ltac:(lia) Hpgt Hle
                        (Hraw (pg mod R) (Nat.mod_upper_bound pg R ltac:(lia)))) as [em [Hem Hph]].
            eapply (wait_progress _ _ RoleProd RoleProd (R + pg mod R) (negb (Nat.odd (pg / R))) _ _ em Hne).
            -- wgmma_head Lp Hb.
            -- exact Hem.
            -- rewrite Hph. destruct (Nat.odd (pg / R)); reflexivity.
          * right. split; [reflexivity | right; lia].
        + left. wgmma_local Hne RoleProd Lp Hb.
        + left. wgmma_local Hne RoleProd Lp Hb.
        + left. wgmma_local Hne RoleProd Lp Hb.
        + left. wgmma_local Hne RoleProd Lp Hb.
        + exfalso. specialize (Hppc_lt Hpgt). lia.
      - right. split; [apply Hppc_eq; lia | left; lia]. }
    destruct HP as [HP | [Hp0 Hprod]]; [right; exact HP|]. subst p_pc.
    destruct (Nat.lt_ge_cases g total) as [Hgt | Hge].
    - (* Consumers inside the chunk loop *)
      right.
      assert (Hb : (g <? total) = true) by (apply Nat.ltb_lt; lia).
      destruct (wgmma_cons_full_ready R total pg g c0_pc c1_pc st ltac:(lia) Hgt
                  ltac:(lia) Hnp (Hraw (g mod R) (Nat.mod_upper_bound g R ltac:(lia))))
        as [fm [Hfm [Hfull Hwait]]].
      assert (Hpar : forall c, c = 0 -> c0_pc = 0 \/ c1_pc = 0 -> Bool.eqb (Nat.odd (mb_phase fm)) (Nat.odd (g / R)) = false).
      { intros _ _ Hw. rewrite (Hwait Hw), odd_succ. destruct (Nat.odd (g / R)); reflexivity. }
      destruct (Hg_lt Hgt) as [[Ha0 Ha1] | [Hb0 Hb1]].
      + destruct c0_pc as [|[|[|[|[|[|[|[|c0']]]]]]]]; try (exfalso; lia).
        * eapply (wait_progress _ _ RoleCons0 RoleCons0 (g mod R) (Nat.odd (g / R)) _ _ fm Hne);
            [wgmma_head L0 Hb | exact Hfm | exact (Hpar 0 eq_refl (or_introl eq_refl))].
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * destruct c1_pc as [|[|[|[|[|[|[|c1']]]]]]]; try (exfalso; lia).
          -- eapply (wait_progress _ _ RoleCons1 RoleCons1 (g mod R) (Nat.odd (g / R)) _ _ fm Hne);
               [wgmma_head L1 Hb | exact Hfm | exact (Hpar 0 eq_refl (or_intror eq_refl))].
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_bar Hne L0 L1 Hb.
      + destruct c0_pc as [|[|[|[|[|[|[|[|[|[|[|[|[|c0']]]]]]]]]]]]]; try (exfalso; lia).
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * wgmma_local Hne RoleCons0 L0 Hb.
        * destruct c1_pc as [|[|[|[|[|[|[|[|[|[|[|[|c1']]]]]]]]]]]]; try (exfalso; lia).
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_local Hne RoleCons1 L1 Hb.
          -- wgmma_bar Hne L0 L1 Hb.
    - (* Consumers in the final drain *)
      assert (Hgeq : g = total) by lia. subst g.
      assert (Hb : (total <? total) = false) by apply Nat.ltb_irrefl.
      destruct (Hg_eq eq_refl) as (Hc0 & Hc1 & Hiff).
      destruct c0_pc as [|[|[|c0']]]; try (exfalso; lia).
      + right. wgmma_local Hne RoleCons0 L0 Hb.
      + destruct c1_pc as [|[|[|c1']]]; try (exfalso; lia).
        * right. wgmma_local Hne RoleCons1 L1 Hb.
        * right. wgmma_bar Hne L0 L1 Hb.
      + destruct c1_pc as [|[|[|c1']]]; try (exfalso; lia).
        left. destruct Hprod as [-> | Hlt]; [|exfalso; lia]. split; [|split].
        * intros r acts Hin. subst pcs. cbn [In] in Hin.
          destruct Hin as [H | [H | [H | []]]]; inversion H; subst; clear H;
            unfold prod_tail, cons0_tail, cons1_tail; rewrite Hb; reflexivity.
        * intros m mb Hmb. specialize (Hcle m mb Hmb). specialize (Hnp m mb Hmb). lia.
        * (* roles drained: no cp.async / bulk group anywhere, no producer
             wgmma group, and both consumers ended with [wgmma.wait_group 0]. *)
          intros r Hr. rewrite Hnr in Hr.
          destruct (Hdr r) as (D1 & D2 & D3 & D4 & D5).
          unfold wgmma_op_ring_inv in Hop. cbv zeta in Hop. rewrite Hb in Hop.
          cbn [andb Nat.eqb] in Hop.
          destruct Hop as (P1 & P2 & P3 & P4 & _ & _ & P7 & P8 & _).
          unfold role_drained.
          destruct r as [|[|[|r]]]; [| | | lia].
          -- destruct (D5 eq_refl) as (E1 & E2 & E3). repeat split; assumption.
          -- repeat split; assumption.
          -- repeat split; assumption.
  Qed.

End ProgressMain.

(** ** 5. Termination and Completion *)

Section Completion.

  Lemma wgmma_conc_inv_mb_hi : forall R total st pcs,
    wgmma_conc_inv R total st pcs -> forall m, m >= 2 * R -> es_mbars st m = None.
  Proof.
    intros R total st pcs
      [(pg & p_pc & g & c0_pc & c1_pc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmb_hi & _) _]. exact Hmb_hi.
  Qed.

  (** Every reachable state is complete or can step; every run from [st0]
      has at most [wgmma_mu R st0 pcs0] [ConcOk] steps; some run reaches a
      complete state. *)
  Theorem wgmma_two_ring_complete : forall R total st0 pcs0,
    R >= 2 ->
    wgmma_conc_inv R total st0 pcs0 ->
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= wgmma_mu R st0 pcs0) /\
    (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros R total st0 pcs0 HR Hinit.
    apply (concurrent_complete (wgmma_conc_inv R total) (wgmma_mu R) st0 pcs0 Hinit).
    - intros st pcs st' pcs' Hinv Hs. split.
      + exact (proj1 (wgmma_conc_inv_step R total HR st pcs Hinv) st' pcs' Hs).
      + exact (wgmma_mu_decreases R st pcs st' pcs' (wgmma_conc_inv_mb_hi _ _ _ _ Hinv) Hs).
    - intros st pcs Hinv. exact (wgmma_conc_progress R total st pcs HR Hinv).
  Qed.

  Lemma length_flat_map_const : forall A B (f : A -> list B) c l,
    (forall x, List.length (f x) = c) -> List.length (flat_map f l) = c * List.length l.
  Proof.
    intros A B f c l H. induction l as [|x l IH]; cbn; [lia|].
    rewrite length_app, H, IH. lia.
  Qed.

  Lemma wgmma_conc_pcs_len : forall R total,
    pcs_len (wgmma_conc_pcs R total) = 30 * total + 4.
  Proof.
    intros R total. unfold pcs_len, wgmma_conc_pcs. cbn [fold_right snd].
    rewrite !length_app, (length_flat_map_const _ _ (prod_chunk_acts R) 5),
      (length_flat_map_const _ _ (cons0_chunk_acts R) 13),
      (length_flat_map_const _ _ (cons1_chunk_acts R) 12), length_seq by reflexivity.
    cbn. lia.
  Qed.

  Lemma pending_tmas_zero : forall st n,
    (forall m, m < n -> mbar_pending st m = 0) -> pending_tmas st n = 0.
  Proof.
    intros st n H. unfold pending_tmas.
    assert (Hl : forall l, (forall m, In m l -> mbar_pending st m = 0) ->
                 fold_right (fun m acc => mbar_pending st m + acc) 0 l = 0).
    { induction l as [|x l IH]; intros Hin; cbn; [reflexivity|].
      rewrite (Hin x (or_introl eq_refl)), IH by (intros; apply Hin; right; assumption). reflexivity. }
    apply Hl. intros m Hm. apply in_seq in Hm. apply H. lia.
  Qed.

  Lemma wgmma_init_final_mu : forall R total st,
    wgmma_init_final R st -> wgmma_mu R st (wgmma_conc_pcs R total) = 60 * total + 8.
  Proof.
    intros R total st (_ & _ & _ & _ & _ & Hmb & _).
    unfold wgmma_mu. rewrite wgmma_conc_pcs_len, pending_tmas_zero; [lia|].
    intros m Hm. destruct (Hmb m Hm) as [ivc [E _]]. unfold mbar_pending. rewrite E. reflexivity.
  Qed.

End Completion.

(** ** 6. Program-Level Theorems for [wgmma_two_ring_program] *)

Section ProgramTheorems.

  (** For every ring depth [R >= 2]: the init statement of
      [wgmma_two_ring_program] is accepted by [async_check] with a single
      final state [st0], and from [st0] every concurrent interleaving of the
      per-role projection of the rest of the program, for any chunk count
      [total], is error-free. *)
  Theorem wgmma_two_ring_program_no_err : forall R tma_a0 tma_a1 tma_b,
    R >= 2 ->
    exists st0,
      async_check (wgmma_ring_cfg R) wgmma_roles false 0
        (wgmma_init_stmt R) (wgmma_init_state R) = Some [st0] /\
      forall total o,
        exec_concurrent st0 (wgmma_program_pcs R tma_a0 tma_a1 tma_b total) o ->
        o <> ExecErr.
  Proof.
    intros R a0 a1 b HR.
    destruct (wgmma_init_conc_inv R HR) as [st0 [Hchk Hinv]].
    exists st0. split; [exact Hchk|].
    intros total o Hexec. rewrite wgmma_two_ring_program_proj in Hexec by exact HR.
    exact (wgmma_two_ring_concurrent_no_err R total st0 HR (Hinv total) o Hexec).
  Qed.

  (** Progress, termination within [60 * total + 8] steps, and reachability
      of completion for the same program and state. *)
  Theorem wgmma_two_ring_program_complete : forall R tma_a0 tma_a1 tma_b,
    R >= 2 ->
    exists st0,
      async_check (wgmma_ring_cfg R) wgmma_roles false 0
        (wgmma_init_stmt R) (wgmma_init_state R) = Some [st0] /\
      forall total,
        let pcs0 := wgmma_program_pcs R tma_a0 tma_a1 tma_b total in
        (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
           conc_complete st pcs \/ conc_can_progress st pcs) /\
        (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 8) /\
        (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros R a0 a1 b HR.
    destruct (wgmma_init_final_exists R HR) as [st0 [Hchk Hfin]].
    exists st0. split; [exact Hchk|].
    intros total pcs0. unfold pcs0. rewrite wgmma_two_ring_program_proj by exact HR.
    destruct (wgmma_two_ring_complete R total st0 (wgmma_conc_pcs R total) HR
                (wgmma_init_final_conc_inv R total st0 HR Hfin)) as [H1 [H2 H3]].
    split; [exact H1 | split; [| exact H3]].
    intros n st pcs Hr. rewrite <- (wgmma_init_final_mu R total st0 Hfin). exact (H2 n st pcs Hr).
  Qed.

  (** [R = 3] instances. *)
  Corollary wgmma_two_ring_program_3_no_err : forall tma_a0 tma_a1 tma_b,
    exists st0,
      async_check (wgmma_ring_cfg 3) wgmma_roles false 0
        (wgmma_init_stmt 3) (wgmma_init_state 3) = Some [st0] /\
      forall total o,
        exec_concurrent st0 (wgmma_program_pcs 3 tma_a0 tma_a1 tma_b total) o ->
        o <> ExecErr.
  Proof. intros. apply wgmma_two_ring_program_no_err. lia. Qed.

End ProgramTheorems.

(** ** 7. Tile-Indexed Traces (Re-Indexing Only)

    [wgmma_tile_pcs R tiles] lists, per role, the chunks of each tile in turn,
    tile [t] covering global chunk indices [off_t .. off_t + c_t - 1] with
    [off_t] the sum of the previous tile sizes; the mbarrier ring is shared
    across tiles, so slot [k mod R] and parity [k / R] continue from the
    previous tile.  [wgmma_tile_pcs_eq] proves this equals
    [wgmma_conc_pcs R (sum tiles)], so [wgmma_tile_no_err] /
    [wgmma_tile_program_no_err] follow.

    What is NOT modelled: a tile boundary.  The consumer drain
    ([wgmma.wait_group 0] + [bar.sync 1, 256]) occurs once, after the last
    tile, and there is no epilogue (accumulator read, store to an output
    staging slot, [fence.proxy.async], [cp.async.bulk] store + commit +
    wait).  Adding one needs a new slot (the [3 * R + 6] layout of
    [wgmma_init_state] has no output staging slot), new per-tile consumer
    tails, and new invariant cases in [AsyncWgmmaTwoRingBase.v] /
    [AsyncWgmmaTwoRingCons0/1.v]; see the report of this change. *)

Section TileIndexed.

  Fixpoint tile_flat {A : Type} (f : nat -> list A) (off : nat) (tiles : list nat) : list A :=
    match tiles with
    | [] => []
    | c :: rest => flat_map f (seq off c) ++ tile_flat f (off + c) rest
    end.

  Lemma tile_flat_eq : forall A (f : nat -> list A) tiles off,
    tile_flat f off tiles = flat_map f (seq off (fold_right Nat.add 0 tiles)).
  Proof.
    intros A f tiles. induction tiles as [|c rest IH]; intros off; cbn; [reflexivity|].
    rewrite IH, seq_app, flat_map_app. reflexivity.
  Qed.

  Definition wgmma_tile_pcs (R : nat) (tiles : list nat) : role_pcs :=
    [ (RoleProd,  tile_flat (prod_chunk_acts R) 0 tiles);
      (RoleCons0, tile_flat (cons0_chunk_acts R) 0 tiles ++ cons0_drain_acts);
      (RoleCons1, tile_flat (cons1_chunk_acts R) 0 tiles ++ cons1_drain_acts) ].

  Theorem wgmma_tile_pcs_eq : forall R tiles,
    wgmma_tile_pcs R tiles = wgmma_conc_pcs R (fold_right Nat.add 0 tiles).
  Proof.
    intros R tiles. unfold wgmma_tile_pcs, wgmma_conc_pcs. rewrite !tile_flat_eq. reflexivity.
  Qed.

  Theorem wgmma_tile_no_err : forall R tiles st0,
    R >= 2 ->
    wgmma_conc_inv R (fold_right Nat.add 0 tiles) st0 (wgmma_conc_pcs R (fold_right Nat.add 0 tiles)) ->
    forall o, exec_concurrent st0 (wgmma_tile_pcs R tiles) o -> o <> ExecErr.
  Proof.
    intros R tiles st0 HR Hinv o Hexec. rewrite wgmma_tile_pcs_eq in Hexec.
    exact (wgmma_two_ring_concurrent_no_err _ _ st0 HR Hinv o Hexec).
  Qed.

  Theorem wgmma_tile_program_no_err : forall R,
    R >= 2 ->
    exists st0,
      async_check (wgmma_ring_cfg R) wgmma_roles false 0
        (wgmma_init_stmt R) (wgmma_init_state R) = Some [st0] /\
      forall tiles o, exec_concurrent st0 (wgmma_tile_pcs R tiles) o -> o <> ExecErr.
  Proof.
    intros R HR. destruct (wgmma_init_conc_inv R HR) as [st0 [Hchk Hinv]].
    exists st0. split; [exact Hchk|].
    intros tiles o Hexec. exact (wgmma_tile_no_err R tiles st0 HR (Hinv _) o Hexec).
  Qed.

End TileIndexed.

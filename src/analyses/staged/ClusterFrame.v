(** * #1702 Part 2: a CTA's local step leaves the other CTA's half alone; a cluster run is two one-CTA runs (KCert #1702)

    [ClusterShift.shift_step] relates a local action of CTA [k] in the one-CTA machine to its shift in the
    doubled-id machine.  Here:
    - [frame_step]: the shifted step changes nothing of CTA [j]'s half ([j <> k]): its roles, slots, mbarriers and
      barriers keep their records, and the environment counter only grows; so [Rk j] still holds, with the SAME
      renaming of epochs.
    - [one_cta_instance]: a doubled-id run of local actions, each tagged with its CTA, succeeds exactly when the
      projections onto CTA 0 and CTA 1 succeed as one-CTA runs, and the final states are related again.  No cross
      action, no vote and no [ActClusterSync] occur in such a run ([local_act]).
    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import ClusterShift.
Import ListNotations.

Section Frame.
Variables n NS NM NB : nat.

Definition env (st : epoch_state) : nat := rs_vc (es_roles st (2 * n)) (2 * n).

(** CTA [j]'s half of [st'] is the one of [st]. *)
Record fr (j : nat) (st st' : epoch_state) : Prop := {
  fr_n : es_n_roles st' = es_n_roles st;
  fr_s : es_n_slots st' = es_n_slots st;
  fr_th : es_role_threads st' = es_role_threads st;
  fr_roles : forall r, r < n -> es_roles st' (sr n j r) = es_roles st (sr n j r);
  fr_slots : forall s, s < NS -> es_slots st' (ss NS j s) = es_slots st (ss NS j s);
  fr_mbars : forall m, m < NM -> es_mbars st' (sm NM j m) = es_mbars st (sm NM j m);
  fr_bars : forall b, b < NB -> es_bars st' (sb NB j b) = es_bars st (sb NB j b);
  fr_env : env st <= env st';
  fr_unf : forall r2 s, s < NS -> (In (r2, ss NS j s) (es_unfenced st') <-> In (r2, ss NS j s) (es_unfenced st)) }.

Definition opt_fr (j : nat) (st : epoch_state) (o : option epoch_state) : Prop :=
  match o with Some st' => fr j st st' | None => True end.

Lemma fr_refl : forall j st, fr j st st. Proof. intros. constructor; auto; reflexivity. Qed.

Lemma Rk_frame : forall j psi d st1 st2 st2', Rk n NS NM NB j psi d st1 st2 -> fr j st2 st2' ->
  Rk n NS NM NB j psi d st1 st2'.
Proof.
  intros j psi d st1 st2 st2' H F. destruct H, F. constructor.
  - exact rk_k.
  - exact rk_n1.
  - rewrite fr_n0. exact rk_n2.
  - exact rk_s1.
  - rewrite fr_s0. exact rk_s2.
  - intros r R. rewrite fr_th0. auto.
  - unfold role_threads_sum. rewrite fr_th0. exact rk_wg.
  - exact rk_nb.
  - unfold roles_layout_ok. rewrite fr_n0, fr_th0. exact rk_lay.
  - exact rk_mono.
  - exact rk_zero.
  - exact rk_c1.
  - unfold env in fr_env0. lia.
  - intros r R. rewrite fr_roles0 by exact R. auto.
  - intros s Sl. rewrite fr_slots0 by exact Sl. auto.
  - intros m Mm. rewrite fr_mbars0 by exact Mm. auto.
  - intros b Bb. rewrite fr_bars0 by exact Bb. auto.
  - destruct rk_unf as [U1 U2]. split; [exact U1|]. intros r2 s Sl. rewrite fr_unf0 by exact Sl. apply U2, Sl.
Qed.

Section J.
Variable j : nat.
Hypothesis Hj : j < 2.

Lemma fr_upd_role : forall st a x rs, fr j st a -> x <> 2 * n -> (forall r, r < n -> x <> sr n j r) ->
  fr j st (upd_role a x rs).
Proof.
  intros st a x rs F X Y. destruct F. constructor; unfold env in *; cbn [upd_role es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  - intros r R. destruct (Nat.eqb_spec (sr n j r) x) as [E|]; [exfalso; apply (Y r R); auto|auto].
  - destruct (Nat.eqb_spec (2 * n) x); [lia|assumption].
Qed.
Lemma fr_upd_env : forall st a rs, fr j st a -> env a <= rs_vc rs (2 * n) -> fr j st (upd_role a (2 * n) rs).
Proof.
  intros st a rs F L. destruct F. constructor; unfold env in *; cbn [upd_role es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  - intros r R. destruct (Nat.eqb_spec (sr n j r) (2 * n)) as [E|]; [exfalso; apply (sr_env n j Hj r R); auto|auto].
  - rewrite Nat.eqb_refl. lia.
Qed.
Lemma fr_upd_slot : forall st a x sl, fr j st a -> (forall s, s < NS -> x <> ss NS j s) -> fr j st (upd_slot a x sl).
Proof.
  intros st a x sl F Y. destruct F. constructor; unfold env in *; cbn [upd_slot es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros s Sl. destruct (Nat.eqb_spec (ss NS j s) x) as [E|]; [exfalso; apply (Y s Sl); auto|auto].
Qed.
Lemma fr_upd_mbar : forall st a x mb, fr j st a -> (forall m, m < NM -> x <> sm NM j m) -> fr j st (upd_mbar a x mb).
Proof.
  intros st a x mb F Y. destruct F. constructor; unfold env in *; cbn [upd_mbar es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros m Mm. destruct (Nat.eqb_spec (sm NM j m) x) as [E|]; [exfalso; apply (Y m Mm); auto|auto].
Qed.
Lemma fr_upd_bar : forall st a x br, fr j st a -> (forall b, b < NB -> x <> sb NB j b) -> fr j st (upd_bar a x br).
Proof.
  intros st a x br F Y. destruct F. constructor; unfold env in *; cbn [upd_bar es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros b Bb. destruct (Nat.eqb_spec (sb NB j b) x) as [E|]; [exfalso; apply (Y b Bb); auto|auto].
Qed.
Lemma fr_set_unf : forall st a l, fr j st a ->
  (forall r2 s, s < NS -> (In (r2, ss NS j s) l <-> In (r2, ss NS j s) (es_unfenced a))) -> fr j st (set_unfenced a l).
Proof.
  intros st a l F U. destruct F. constructor; unfold env in *; cbn [set_unfenced es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars es_unfenced]; auto.
  intros r2 s Sl. rewrite U by exact Sl. apply fr_unf0, Sl.
Qed.
Lemma fr_log : forall st a p, fr j st a -> fr j st (log_sync a p).
Proof. intros st a p F. destruct F. constructor; auto. Qed.
Lemma fr_fold : forall (f : epoch_state -> nat -> epoch_state) l st a, fr j st a ->
  (forall a x, In x l -> fr j st a -> fr j st (f a x)) -> fr j st (fold_left f l a).
Proof.
  intros f l. induction l as [|x l IH]; intros st a F G; [exact F|]. cbn. apply IH.
  - apply G; [left; reflexivity|exact F].
  - intros a' y Y. apply G. right. exact Y.
Qed.
Lemma fr_step_shape : forall st a x b, fr j st a -> (forall s, s < NS -> x <> ss NS j s) ->
  (b = a \/ exists sl, b = upd_slot a x sl) -> fr j st b.
Proof. intros st a x b F Y [->|[sl ->]]; [exact F|apply fr_upd_slot; assumption]. Qed.

Section K.
Variable k : nat.
Hypotheses (Hk : k < 2) (Hkj : k <> j).

Lemma own_role : forall r r', r < n -> r' < n -> sr n k r <> sr n j r'.
Proof. intros r r' R R'. unfold sr. assert (C : k = 0 /\ j = 1 \/ k = 1 /\ j = 0) by lia. destruct C as [[E1 E2]|[E1 E2]]; rewrite E1, E2; lia. Qed.
Lemma own_slot : forall s s', s < NS -> s' < NS -> ss NS k s <> ss NS j s'.
Proof. intros s s' S1 S2. unfold ss. assert (C : k = 0 /\ j = 1 \/ k = 1 /\ j = 0) by lia. destruct C as [[E1 E2]|[E1 E2]]; rewrite E1, E2; lia. Qed.
Lemma own_mbar : forall m m', m < NM -> m' < NM -> sm NM k m <> sm NM j m'.
Proof. intros m m' M1 M2. unfold sm. assert (C : k = 0 /\ j = 1 \/ k = 1 /\ j = 0) by lia. destruct C as [[E1 E2]|[E1 E2]]; rewrite E1, E2; lia. Qed.
Lemma own_bar : forall b b', b < NB -> b' < NB -> sb NB k b <> sb NB j b'.
Proof. intros b b' B1 B2. unfold sb. assert (C : k = 0 /\ j = 1 \/ k = 1 /\ j = 0) by lia. destruct C as [[E1 E2]|[E1 E2]]; rewrite E1, E2; lia. Qed.
Lemma own_sls : forall l, in_S NS l -> forall x, In x (sls NS k l) -> forall s, s < NS -> x <> ss NS j s.
Proof.
  intros l L x I s Sl. unfold sls in I. apply in_map_iff in I as (y & <- & Y). unfold in_S in L. rewrite Forall_forall in L.
  apply own_slot; auto.
Qed.

Lemma fr_role : forall st a r rs, fr j st a -> r < n -> fr j st (upd_role a (sr n k r) rs).
Proof.
  intros st a r rs F R. apply fr_upd_role; [exact F|apply (sr_env n k Hk r R)|]. intros r' R'. apply own_role; assumption.
Qed.
Lemma fr_slot : forall st a s sl, fr j st a -> s < NS -> fr j st (upd_slot a (ss NS k s) sl).
Proof. intros st a s sl F Sl. apply fr_upd_slot; [exact F|]. intros s' S'. apply own_slot; assumption. Qed.
Lemma fr_mbar : forall st a m mb, fr j st a -> m < NM -> fr j st (upd_mbar a (sm NM k m) mb).
Proof. intros st a m mb F Mm. apply fr_upd_mbar; [exact F|]. intros m' M'. apply own_mbar; assumption. Qed.
Lemma fr_fold_sls : forall (f : epoch_state -> slot_id -> epoch_state) l st a, fr j st a -> in_S NS l ->
  (forall a x, f a x = a \/ exists sl, f a x = upd_slot a x sl) -> fr j st (fold_left f (sls NS k l) a).
Proof.
  intros f l st a F L G. apply fr_fold; [exact F|]. intros a' x I Fa. apply (fr_step_shape st a' x); [exact Fa| |apply G].
  apply (own_sls l L x I).
Qed.

(** The mbarrier completion of a CTA-[k] mbarrier whose phase slots are CTA [k]'s. *)
Lemma fr_mc : forall st m mb, es_n_roles st = 2 * n -> m < NM ->
  (forall x, In x (mb_phase_slots mb) -> forall s, s < NS -> x <> ss NS j s) ->
  fr j st (mbar_maybe_complete st (sm NM k m) mb).
Proof.
  intros st m mb Hn Mm Sl. unfold mbar_maybe_complete. destruct (_ && _ && _).
  - unfold role_env. rewrite Hn. cbv beta zeta. apply fr_fold.
    + apply fr_mbar; [|exact Mm]. apply fr_upd_env; [apply fr_refl|]. cbn [set_role_vc rs_vc]. unfold env, vc_set.
      rewrite Nat.eqb_refl. lia.
    + intros a x I Fa. apply (fr_step_shape st a x); [exact Fa|apply Sl, I|].
      destruct (sl_owner (es_slots a x)); try (left; reflexivity). destruct (_ && _); [right; eexists; reflexivity|left; reflexivity].
  - apply fr_mbar; [apply fr_refl|exact Mm].
Qed.

Lemma fr_bar_sync : forall st a ps, fr j st a -> Forall (fun r => r < n) ps -> fr j st (bar_sync_apply a (map (sr n k) ps)).
Proof.
  intros st a ps F P. unfold bar_sync_apply. cbv beta zeta.
  assert (G : forall (g : epoch_state -> role_id -> role_state) a0, fr j st a0 ->
            fr j st (fold_left (fun acc r => upd_role acc r (g acc r)) (map (sr n k) ps) a0)).
  { intros g a0 F0. apply fr_fold; [exact F0|]. intros a' x I Fa. apply in_map_iff in I as (r & <- & I).
    rewrite Forall_forall in P. apply fr_role; [exact Fa|apply P, I]. }
  apply G. apply G. apply fr_log. exact F.
Qed.
Lemma fr_bar_bind : forall st a b ps t, fr j st a -> b < NB -> fr j st (bar_bind a (sb NB k b) ps t).
Proof.
  intros st a b ps t F Bb. unfold bar_bind. destruct (es_bars a (sb NB k b)); [exact F|].
  apply fr_upd_bar; [exact F|]. intros b' B'. apply own_bar; assumption.
Qed.

Ltac shape := cbn beta; repeat match goal with |- context [match ?t with _ => _ end] => destruct t end;
  first [left; reflexivity | right; eexists; reflexivity].
Ltac go := repeat match goal with
  | |- opt_fr _ _ None => exact I
  | |- opt_fr _ _ (Some _) => cbn [opt_fr]
  | |- opt_fr _ _ (if ?b then _ else _) => destruct b
  | |- opt_fr _ _ (match ?x with _ => _ end) => let E := fresh "E" in destruct x eqn:E
  end.

Section Step.
Variables (phi : nat -> nat) (c : nat) (st1 : epoch_state) (psi : nat -> nat) (d : nat) (st1' st2 : epoch_state).
Hypotheses (H : Rk n NS NM NB k phi c st1 st2) (H' : Rk n NS NM NB j psi d st1' st2).

Lemma mb_slots_k : forall m mb, m < NM -> es_mbars st2 (sm NM k m) = Some mb ->
  forall x, In x (mb_phase_slots mb) -> forall s, s < NS -> x <> ss NS j s.
Proof.
  intros m mb Mm E. pose proof (rk_mbars _ _ _ _ _ _ _ _ _ H m Mm) as O. rewrite E in O.
  destruct (es_mbars st1 m); cbn in O; [|contradiction]. destruct O as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sl & SlS & _).
  rewrite Sl. apply own_sls, SlS.
Qed.

Lemma fence_elem : forall r a x, r < n -> fr j st2 a ->
  fr j st2 (match sl_proxy (es_slots a x), sl_writer (es_slots a x) with
            | VisGeneric, Some (wr, we) =>
                if (wr =? sr n k r) && vc_happens_after (rs_vc (es_roles st2 (sr n k r))) wr we then
                  upd_slot a x (mk_slot_record (sl_writer (es_slots a x)) (sl_readers (es_slots a x)) VisBoth (sl_owner (es_slots a x)))
                else a
            | _, _ => a end).
Proof.
  intros r a x R Fa.
  destruct (Nat.ltb_spec x (j * NS)) as [Lo|Lo]; [|destruct (Nat.ltb_spec x (j * NS + NS)) as [Hi|Hi]].
  1, 3: apply (fr_step_shape st2 a x); [exact Fa|intros s Sl; unfold ss; lia|shape].
  replace x with (ss NS j (x - j * NS)) by (unfold ss; lia). assert (Sl : x - j * NS < NS) by lia.
  rewrite (fr_slots _ _ _ Fa _ Sl). pose proof (rk_slots _ _ _ _ _ _ _ _ _ H' _ Sl) as (W & _).
  destruct (sl_proxy _); try exact Fa. destruct (sl_writer (es_slots st1' _)) as [p|], (sl_writer (es_slots st2 _)) as [[wr we]|];
    cbn [opt_rel] in W; try contradiction; try exact Fa.
  replace (wr =? sr n k r) with false; [exact Fa|]. symmetry. apply Nat.eqb_neq.
  destruct W as [[P1 E]|[P1 [_ E]]]; injection E as -> ->.
  - intros E. apply (own_role r (fst p) R P1). auto.
  - apply not_eq_sym, (sr_env n k Hk r R).
Qed.

Lemma fr_fenceinit : forall r, r < n ->
  fr j st2 (mk_epoch_state (es_n_roles st2) (es_n_slots st2) (es_role_threads st2) (es_roles st2) (es_slots st2)
    (fun m => match es_mbars st2 m with
              | Some mb => if mb_init_role mb =? sr n k r
                           then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (es_roles st2 (sr n k r))) true
                                  (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb)
                                  (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
                           else Some mb
              | None => None end)
    (es_mbar_ids st2) (es_bars st2) (es_syncs st2) (es_unfenced st2)).
Proof.
  intros r R. constructor; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_unfenced];
    auto; try reflexivity.
  intros m Mm. pose proof (rk_mbars _ _ _ _ _ _ _ _ _ H' m Mm) as O.
  destruct (es_mbars st1' m), (es_mbars st2 (sm NM j m)) as [mb2|]; cbn in O; try contradiction; [|reflexivity].
  destruct O as (_ & I1 & I2 & _). rewrite I2. replace (sr n j _ =? sr n k r) with false; [reflexivity|].
  symmetry. apply Nat.eqb_neq. apply not_eq_sym, own_role; assumption.
Qed.

Theorem frame_core : forall a, local_act n NS NM NB a -> opt_fr j st2 (epoch_step_core st2 (sh_act n NS NM NB k a)).
Proof.
  intros a La. pose proof (rk_n2 _ _ _ _ _ _ _ _ _ H) as Hn.
  destruct a; cbn [local_act] in La; try contradiction; repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end;
    cbn [sh_act epoch_step_core].
  - (* write *) go. apply fr_slot; [apply fr_role; [apply fr_refl|assumption]|assumption].
  - (* read *) go. apply fr_slot; [apply fr_role; [|assumption]|assumption].
    apply fr_set_unf; [apply fr_refl|]. intros r2 s' Sl. rewrite in_unf_add. split; [|intros I; right; exact I].
    intros [E|I]; [|exact I]. injection E as _ E. exfalso. apply (own_slot s s'); auto.
  - (* reg read *) go. apply fr_refl.
  - (* reg write *) go. apply fr_role; [apply fr_refl|assumption].
  - (* cp.async issue *) go. apply fr_slot; [apply fr_role; [apply fr_refl|assumption]|assumption].
  - (* cp.async commit *) go. apply fr_role; [apply fr_refl|assumption].
  - (* cp.async wait *)
    go. pose proof (rk_roles _ _ _ _ _ _ _ _ _ H r ltac:(assumption)) as (_ & Q & QS & _).
    rewrite Q, firstn_map, sls_concat. apply fr_fold_sls; [apply fr_role; [apply fr_refl|assumption]| |intros; shape].
    apply in_S_concat, Forall_firstn', QS.
  - (* fence.proxy.async *)
    destruct elected; go; [apply fr_refl|]. apply fr_set_unf.
    + apply fr_fold; [apply fr_refl|]. intros a x _ Fa. apply fence_elem; assumption.
    + intros r2 s' Sl. rewrite in_unf_clear. cbn [fst].
      assert (Fu : forall l (a0 : epoch_state), es_unfenced (fold_left (fun acc s => match sl_proxy (es_slots acc s), sl_writer (es_slots acc s) with
          | VisGeneric, Some (wr, we) => if (wr =? sr n k r) && vc_happens_after (rs_vc (es_roles st2 (sr n k r))) wr we then
              upd_slot acc s (mk_slot_record (sl_writer (es_slots acc s)) (sl_readers (es_slots acc s)) VisBoth (sl_owner (es_slots acc s))) else acc
          | _, _ => acc end) l a0) = es_unfenced a0).
      { induction l as [|x l IH]; intros a0; [reflexivity|]. cbn [fold_left]. rewrite IH.
        destruct (sl_proxy _); try reflexivity. destruct (sl_writer _) as [[wr we]|]; try reflexivity.
        destruct (_ && _); reflexivity. }
      rewrite Fu. split; [intros [_ I]; exact I|]. intros I. split; [|exact I]. intros ->.
      destruct (rk_unf _ _ _ _ _ _ _ _ _ H') as [U1 U2]. apply (U2 _ s' Sl) in I as (r0 & E & I0).
      apply (own_role r r0); [assumption|exact (U1 _ _ I0)|exact E].
  - (* bar.sync *)
    destruct participants as [|p0 ps]; [exact I|]. cbn [map]. go. change (sr n k p0 :: map (sr n k) ps) with (map (sr n k) (p0 :: ps)).
    apply fr_bar_sync; [apply fr_bar_bind; [apply fr_refl|assumption]|assumption].
  - (* wgmma fence *) go. apply fr_role; [apply fr_refl|assumption].
  - (* wgmma issue *) go. apply fr_fold_sls; [apply fr_role; [apply fr_refl|assumption]|assumption|intros; shape].
  - (* wgmma commit *) go. apply fr_role; [apply fr_refl|assumption].
  - (* wgmma wait *)
    go. pose proof (rk_roles _ _ _ _ _ _ _ _ _ H r ltac:(assumption)) as (_ & _ & _ & _ & _ & W & WS & _).
    rewrite W, firstn_map, wg_retired. apply fr_fold_sls; [apply fr_role; [apply fr_refl|assumption]| |intros; shape].
    apply in_S_wg, Forall_firstn', WS.
  - (* bulk store issue *) go. apply fr_fold_sls; [apply fr_role; [apply fr_refl|assumption]|assumption|intros; shape].
  - (* bulk commit *) go. apply fr_role; [apply fr_refl|assumption].
  - (* bulk wait *)
    go. pose proof (rk_roles _ _ _ _ _ _ _ _ _ H r ltac:(assumption)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bq & BS & _).
    rewrite Bq, firstn_map, sls_concat. apply fr_fold_sls; [apply fr_role; [apply fr_refl|assumption]| |intros; shape].
    apply in_S_concat, Forall_firstn', BS.
  - (* mbarrier init *) go. apply fr_mbar; [apply fr_role; [apply fr_refl|assumption]|assumption].
  - (* fence.mbarrier_init *) go. apply fr_fenceinit. assumption.
  - (* expect_tx *) go. apply fr_mc; [exact Hn|assumption|]. cbn [mb_phase_slots]. apply (mb_slots_k m m0); assumption.
  - (* TMA issue *)
    go. apply fr_fold_sls; [apply fr_mbar; [apply fr_refl|assumption]|assumption|intros; shape].
  - (* TMA complete *) go. apply fr_mc; [exact Hn|assumption|]. cbn [mb_phase_slots]. apply (mb_slots_k m m0); assumption.
  - (* arrive *) go. apply fr_mc; [exact Hn|assumption|]. cbn [mb_phase_slots]. apply (mb_slots_k m m0); assumption.
  - (* try_wait *) go; [apply fr_refl|apply fr_role; [apply fr_refl|assumption]].
  - (* arrive per warp *) go. apply fr_mc; [exact Hn|assumption|]. cbn [mb_phase_slots]. apply (mb_slots_k m m0); assumption.
Qed.

Theorem frame_step : forall a st2', local_act n NS NM NB a -> epoch_step st2 (sh_act n NS NM NB k a) = Some st2' ->
  Rk n NS NM NB j psi d st1' st2'.
Proof.
  intros a st2' La E. unfold epoch_step in E. destruct (act_wf _ _); [|discriminate].
  pose proof (frame_core a La) as F. rewrite E in F. exact (Rk_frame _ _ _ _ _ _ H' F).
Qed.
End Step.
End K.
End J.

(** ** A cluster run of local actions is two one-CTA runs *)
Definition dbl (ps : list (nat * epoch_action)) : list epoch_action := map (fun p => sh_act n NS NM NB (fst p) (snd p)) ps.
Definition proj (k : nat) (ps : list (nat * epoch_action)) : list epoch_action := map snd (filter (fun p => fst p =? k) ps).

Theorem one_cta_instance : forall ps phi0 c0 phi1 c1 sa sb st2,
  Rk n NS NM NB 0 phi0 c0 sa st2 -> Rk n NS NM NB 1 phi1 c1 sb st2 ->
  Forall (fun p => fst p < 2 /\ local_act n NS NM NB (snd p)) ps ->
  match run_actions st2 (dbl ps) with
  | Some st2' => exists sa' sb', run_actions sa (proj 0 ps) = Some sa' /\ run_actions sb (proj 1 ps) = Some sb' /\
      (exists phi c, Rk n NS NM NB 0 phi c sa' st2') /\ (exists phi c, Rk n NS NM NB 1 phi c sb' st2')
  | None => run_actions sa (proj 0 ps) = None \/ run_actions sb (proj 1 ps) = None
  end.
Proof.
  induction ps as [|[k a] ps IH]; intros phi0 c0 phi1 c1 sa sb st2 H0 H1 F.
  - cbn. exists sa, sb. split; [reflexivity|split; [reflexivity|split; eauto]].
  - inversion F as [|? ? [K La] F']; subst. cbn [fst snd] in K, La. unfold dbl, proj in *. cbn [map filter run_actions fst snd].
    destruct k as [|[|k]]; [| |lia]; cbn [Nat.eqb]; cbn [map filter run_actions fst snd].
    + pose proof (shift_step n NS NM NB 0 ltac:(lia) _ _ _ _ a H0 La) as S.
      destruct (epoch_step sa a) as [sa1|] eqn:E1, (epoch_step st2 (sh_act n NS NM NB 0 a)) as [s21|] eqn:E2;
        cbn in S; try contradiction.
      * destruct S as (phi' & c' & R0). pose proof (frame_step 1 ltac:(lia) 0 ltac:(lia) ltac:(lia) _ _ _ _ _ _ _ H0 H1 a s21 La E2) as R1.
        exact (IH _ _ _ _ _ _ _ R0 R1 F').
      * left. reflexivity.
    + pose proof (shift_step n NS NM NB 1 ltac:(lia) _ _ _ _ a H1 La) as S.
      destruct (epoch_step sb a) as [sb1|] eqn:E1, (epoch_step st2 (sh_act n NS NM NB 1 a)) as [s21|] eqn:E2;
        cbn in S; try contradiction.
      * destruct S as (phi' & c' & R1). pose proof (frame_step 0 ltac:(lia) 1 ltac:(lia) ltac:(lia) _ _ _ _ _ _ _ H1 H0 a s21 La E2) as R0.
        exact (IH _ _ _ _ _ _ _ R0 R1 F').
      * right. reflexivity.
Qed.
End Frame.

(** * The warp vote through a flag bank gives one decision (KCert #1702)

    The epoch machine accepts [ActVoteStore] / [ActVoteRead] only in an order that barriers fix.  This file shows
    what that buys, thread by thread, for a run [tr] the machine accepted from a fresh state.

    Memory model ([may_observe]).  It is an adversary that knows only what P1 (spec/target/PtxBarSync.v) promises: a
    [bar.sync] orders the earlier accesses of its participants' threads before their later ones ([bar_between]), and
    nothing else orders two threads, also not two threads of one role.  A load may return the word of any store that
    is not ordered after it and not overwritten before it, and an arbitrary word when no store is ordered before it.

    - [vote_read_observes]: in an accepted run, a load of evaluation [g] returns the words of THE store of [g].
    - [vote_decision_uniform]: any two threads, of the same or of different roles, that AND the same banks at the
      same evaluation obtain the same decision.  [vote_decision_block_uniform] states it as P6
      ([ptx_block_uniform_branch]) for the branch conditions so computed.
    - [vote_decision_spec]: under the vote premise P7, the decision is true exactly when every lane of every voting
      warp passed its guard.

    The conditions are needed.  [vote_unordered_diverges]: without the barrier (a run the machine rejects) two
    threads of ONE role can decide differently.  [vote_other_banks_diverge]: in an accepted run, roles that read
    different banks can decide differently.  The second is what the production two-consumer kernels do: each consumer
    warpgroup ANDs its own A votes, so their decision is uniform over a warpgroup, not over the block. *)

From Stdlib Require Import Strings.String NArith.NArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxVoteSync PtxUniformBranch PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** Events of a run and what a load may return *)

Definition store_at (tr : list epoch_action) (i : nat) (r : role_id) (s : slot_id) (g : nat) : Prop :=
  exists w el, nth_error tr i = Some (ActVoteStore r s w g el).
Definition read_at (tr : list epoch_action) (j : nat) (r : role_id) (s : slot_id) (w g : nat) : Prop :=
  nth_error tr j = Some (ActVoteRead r s w g).
(** A barrier of both roles completed between events [i] and [j]. *)
(** The participant lists of a synchronisation: a named barrier, or the cluster barrier (#1702 Part 2), which orders every
    role of the cluster as [bar.sync] orders its participants. *)
Definition bar_ps (a : epoch_action) : list (list role_id) :=
  match a with ActBarSync _ ps _ | ActClusterSync ps _ => [ps] | _ => [] end.
Definition sync_at (tr : list epoch_action) (k : nat) (ps : list role_id) : Prop :=
  exists x, nth_error tr k = Some x /\ In ps (bar_ps x).
Definition bar_between (tr : list epoch_action) (i j : nat) (a b : role_id) : Prop :=
  exists k ps, i < k < j /\ sync_at tr k ps /\ In a ps /\ In b ps.

(** The load of bank [s] by a thread of role [r] at event [j] may return the word of the store at event [i]
    ([Some i]), or an arbitrary word ([None]). *)
Definition may_observe (tr : list epoch_action) (s : slot_id) (j : nat) (r : role_id) (o : option nat) : Prop :=
  match o with
  | Some i =>
      exists ri g, store_at tr i ri s g /\
        ~ bar_between tr j i r ri /\
        ~ (exists i' ri' g', store_at tr i' ri' s g' /\
             ((ri' = ri /\ i < i') \/ bar_between tr i i' ri ri') /\ bar_between tr i' j ri' r)
  | None => ~ exists i ri g, store_at tr i ri s g /\ bar_between tr i j ri r
  end.

(** ** Flag banks change only through vote actions *)

Definition flag_of (o : async_owner) : option flag_bank :=
  match o with OwnerFlag fb => Some fb | _ => None end.
Definition slot_flag (st : epoch_state) (s : slot_id) : option flag_bank := flag_of (sl_owner (es_slots st s)).
Definition is_vote (a : epoch_action) : bool :=
  match a with ActVoteStore _ _ _ _ _ | ActVoteRead _ _ _ _ => true | _ => false end.

Lemma slot_flag_upd : forall st x sl s,
  slot_flag (upd_slot st x sl) s = if Nat.eqb s x then flag_of (sl_owner sl) else slot_flag st s.
Proof. intros st x sl s. unfold slot_flag. cbn. destruct (Nat.eqb s x); reflexivity. Qed.

Lemma slot_flag_fold : forall A (f : epoch_state -> A -> epoch_state) (l : list A) st s F,
  (forall acc x, In x l -> slot_flag acc s = F -> slot_flag (f acc x) s = F) ->
  slot_flag st s = F -> slot_flag (fold_left f l st) s = F.
Proof.
  intros A f l. induction l as [|x l IH]; intros st s F Hf H; cbn; [exact H|].
  apply IH; [intros acc y Hy; apply Hf; right; exact Hy|]. apply Hf; [left; reflexivity|exact H].
Qed.

Lemma slot_flag_maybe_complete : forall st m mb s, slot_flag (mbar_maybe_complete st m mb) s = slot_flag st s.
Proof.
  intros st m mb s. unfold mbar_maybe_complete. destruct (_ && _ && _); [|reflexivity].
  cbv zeta. apply slot_flag_fold; [|reflexivity].
  intros acc x _ H. destruct (sl_owner (es_slots acc x)) eqn:E; try exact H.
  destruct (_ && _); [|exact H]. rewrite slot_flag_upd.
  destruct (Nat.eqb_spec s x) as [->|]; [|exact H]. rewrite <- H. unfold slot_flag. rewrite E. reflexivity.
Qed.

Lemma slot_flag_bar : forall st b ps n s, slot_flag (bar_sync_apply (bar_bind st b ps n) ps) s = slot_flag st s.
Proof.
  intros st b ps n s. unfold bar_sync_apply. cbv zeta.
  apply slot_flag_fold; [intros acc x _ H; exact H|].
  apply slot_flag_fold; [intros acc x _ H; exact H|].
  unfold bar_bind. destruct (es_bars st b); reflexivity.
Qed.

Lemma writable_no_flag : forall vc sl, slot_writable_by vc sl = true -> flag_of (sl_owner sl) = None.
Proof.
  intros vc sl H. unfold slot_writable_by, slot_owner_is_none in H. destruct (sl_owner sl); [reflexivity|discriminate..].
Qed.

Ltac step_cond H E := match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate H] end.

Lemma slot_flag_step : forall st a st' s,
  epoch_step_core st a = Some st' -> is_vote a = false -> slot_flag st' s = slot_flag st s.
Proof.
  intros st a st' s H Hv. destruct a; try discriminate Hv; cbn [epoch_step_core] in H; cbv zeta in H.
  - (* GenericWrite *) destruct (slot_writable_by _ _) eqn:E; [|discriminate]. injection H as <-.
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s s0) as [->|]; [|reflexivity].
    unfold slot_flag. rewrite (writable_no_flag _ _ E). reflexivity.
  - (* GenericRead *) destruct (_ && _ && _); [|discriminate]. injection H as <-.
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s s0) as [->|]; reflexivity.
  - destruct (reg_in_flight _ _); [discriminate|]. injection H as <-. reflexivity.
  - destruct (reg_in_flight _ _); [discriminate|]. injection H as <-. reflexivity.
  - (* CpAsyncIssue *) destruct (slot_writable_by _ _) eqn:E; [|discriminate]. injection H as <-.
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s s0) as [->|]; [|reflexivity].
    unfold slot_flag. rewrite (writable_no_flag _ _ E). reflexivity.
  - injection H as <-. reflexivity.
  - (* CpAsyncWait *) injection H as <-. apply slot_flag_fold; [|reflexivity].
    intros acc x _ H. destruct (nat_in_list _ _); [exact H|].
    destruct (sl_owner (es_slots acc x)) eqn:E; try exact H. destruct (Nat.eqb _ _); [|exact H].
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    rewrite <- H. unfold slot_flag. rewrite E. reflexivity.
  - (* FenceProxyAsync *) destruct elected; injection H as <-; [reflexivity|]. apply slot_flag_fold; [|reflexivity].
    intros acc x _ H. destruct (sl_proxy (es_slots acc x)); try exact H.
    destruct (sl_writer (es_slots acc x)) as [[wr we]|]; [|exact H]. destruct (_ && _); [|exact H].
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s x) as [->|]; exact H.
  - (* BarSync *) destruct participants; [discriminate|]. destruct (bar_ok _ _ _ _); [|discriminate].
    injection H as <-. apply slot_flag_bar.
  - injection H as <-. reflexivity.
  - (* WgmmaIssue *) step_cond H E. injection H as <-.
    apply andb_prop in E as [_ E]. rewrite forallb_forall in E.
    apply slot_flag_fold; [|reflexivity]. intros acc x Hx H. rewrite slot_flag_upd.
    destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    specialize (E x Hx). apply andb_prop in E as [E _]. apply andb_prop in E as [_ E].
    transitivity (@None flag_bank).
    + cbn [sl_owner]. unfold add_wgmma_owner. destruct (sl_owner (es_slots acc x)); reflexivity.
    + unfold slot_flag. destruct (sl_owner (es_slots st x)); try reflexivity; discriminate E.
  - injection H as <-. reflexivity.
  - (* WgmmaWait *) injection H as <-. apply slot_flag_fold; [|reflexivity].
    intros acc x _ H. rewrite slot_flag_upd. destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    rewrite <- H. unfold slot_flag. cbn [sl_owner]. unfold release_wgmma_owner.
    destruct (sl_owner (es_slots acc x)); try reflexivity. destruct (dec_wgmma_reader _ _); reflexivity.
  - (* BulkStoreIssue *) step_cond H E. injection H as <-.
    rewrite forallb_forall in E.
    apply slot_flag_fold; [|reflexivity]. intros acc x Hx H. rewrite slot_flag_upd.
    destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    specialize (E x Hx). apply andb_prop in E as [E _]. apply andb_prop in E as [_ E].
    unfold slot_flag. cbn [sl_owner flag_of]. destruct (sl_owner (es_slots st x)); try reflexivity; discriminate E.
  - injection H as <-. reflexivity.
  - (* BulkWait *) injection H as <-. apply slot_flag_fold; [|reflexivity].
    intros acc x _ H. destruct (nat_in_list _ _); [exact H|].
    destruct (sl_owner (es_slots acc x)) eqn:E; try exact H. destruct (Nat.eqb _ _); [|exact H].
    rewrite slot_flag_upd. destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    rewrite <- H. unfold slot_flag. rewrite E. reflexivity.
  - (* MbarInit *) destruct (Nat.eqb arrivals 0); [discriminate|].
    destruct (es_mbars st m); [discriminate|]. injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - (* ExpectTx *) destruct (es_mbars st m); [|discriminate].
    step_cond H E.
    injection H as <-. apply slot_flag_maybe_complete.
  - (* TmaIssue *) destruct (es_mbars st m); [|discriminate].
    step_cond H E. injection H as <-.
    apply andb_prop in E as [_ E]. rewrite forallb_forall in E.
    apply slot_flag_fold; [|reflexivity]. intros acc x Hx H. rewrite slot_flag_upd.
    destruct (Nat.eqb_spec s x) as [->|]; [|exact H].
    unfold slot_flag. rewrite (writable_no_flag _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (E x Hx)))))). reflexivity.
  - (* TmaComplete *) destruct (es_mbars st m); [|discriminate]. destruct (mb_pending_tx _); [discriminate|].
    destruct (_ <? _); [|discriminate]. injection H as <-. apply slot_flag_maybe_complete.
  - (* Arrive *) destruct (es_mbars st m); [|discriminate].
    step_cond H E.
    injection H as <-. apply slot_flag_maybe_complete.
  - (* TryWait *) destruct (es_mbars st m); [|discriminate]. destruct (mbar_visible_to _ _ _); [|discriminate].
    destruct (Bool.eqb _ _); [discriminate|]. destruct (mb_phase _); [injection H as <-; reflexivity|].
    destruct (mb_completed_vcs _ _); [|discriminate]. injection H as <-. reflexivity.
  - (* ArriveWarps *) destruct (es_mbars st m); [|discriminate].
    step_cond H E.
    injection H as <-. apply slot_flag_maybe_complete.
  - (* ClusterSync *) destruct participants as [|r ps]; [discriminate|]. step_cond H E. injection H as <-.
    unfold bar_sync_apply. cbv zeta.
    apply slot_flag_fold; [intros acc x _ H; exact H|].
    apply slot_flag_fold; [intros acc x _ H; exact H|]. reflexivity.
Qed.

(** ** The sync log is the run's barriers *)

(** Number of barriers among the first [i] events: the stamp of event [i]. *)
Definition stamp (tr : list epoch_action) (i : nat) : nat := length (flat_map bar_ps (firstn i tr)).

Lemma syncs_fold : forall A (f : epoch_state -> A -> epoch_state) (l : list A) st,
  (forall acc x, es_syncs (f acc x) = es_syncs acc) -> es_syncs (fold_left f l st) = es_syncs st.
Proof.
  intros A f l. induction l as [|x l IH]; intros st Hf; cbn; [reflexivity|]. rewrite IH by exact Hf. apply Hf.
Qed.

Ltac syncs_body :=
  intros acc x; cbv zeta;
  repeat match goal with |- context [match ?e with _ => _ end] => destruct e end; reflexivity.

Lemma step_syncs : forall st a st',
  epoch_step_core st a = Some st' -> es_syncs st' = rev (bar_ps a) ++ es_syncs st.
Proof.
  assert (Hmc : forall st m mb, es_syncs (mbar_maybe_complete st m mb) = es_syncs st).
  { intros st m mb. unfold mbar_maybe_complete. destruct (_ && _ && _); [|reflexivity].
    cbv zeta. rewrite syncs_fold by syncs_body. reflexivity. }
  intros st a st' H. destruct a; cbn [epoch_step_core] in H; cbv zeta in H;
    repeat match type of H with
    | (if ?c then _ else _) = Some _ => destruct c; try discriminate
    | match ?e with _ => _ end = Some _ => destruct e; try discriminate
    end; injection H as <-; cbn [bar_ps rev app];
    try (rewrite Hmc; reflexivity);
    try (rewrite syncs_fold by syncs_body; reflexivity);
    try (cbn [es_syncs set_unfenced]; rewrite syncs_fold by syncs_body; reflexivity); try reflexivity.
  - unfold bar_sync_apply. cbv zeta.
    rewrite syncs_fold by syncs_body. rewrite syncs_fold by syncs_body.
    unfold bar_bind. destruct (es_bars st b); reflexivity.
  - unfold bar_sync_apply. cbv zeta.
    rewrite syncs_fold by syncs_body. rewrite syncs_fold by syncs_body. reflexivity.
Qed.

Lemma run_snoc : forall tr st a st',
  run_actions st (tr ++ [a]) = Some st' ->
  exists sm, run_actions st tr = Some sm /\ epoch_step sm a = Some st'.
Proof.
  induction tr as [|x tr IH]; intros st a st' H; cbn in *.
  - destruct (epoch_step st a) as [s1|] eqn:E; [|discriminate]. injection H as <-. eauto.
  - destruct (epoch_step st x) as [s1|]; [|discriminate]. exact (IH _ _ _ H).
Qed.

Lemma step_core : forall st a st', epoch_step st a = Some st' -> epoch_step_core st a = Some st'.
Proof. intros st a st' H. unfold epoch_step in H. destruct (act_wf st a); [exact H|discriminate]. Qed.

Lemma run_syncs : forall tr st st',
  run_actions st tr = Some st' -> es_syncs st' = rev (flat_map bar_ps tr) ++ es_syncs st.
Proof.
  induction tr as [|a tr IH]; intros st st' H; cbn in H; [injection H as <-; reflexivity|].
  destruct (epoch_step st a) as [s1|] eqn:E; [|discriminate].
  rewrite (IH _ _ H), (step_syncs _ _ _ (step_core _ _ _ E)). cbn [flat_map].
  rewrite rev_app_distr, app_assoc. reflexivity.
Qed.

(** An element past position [k] of the barrier list is a barrier event after every event with stamp at most [k]. *)
Lemma bars_after : forall tr k ps,
  In ps (skipn k (flat_map bar_ps tr)) ->
  exists pos, sync_at tr pos ps /\ k <= stamp tr pos.
Proof.
  induction tr as [|a tr IH]; intros k ps H; [destruct k; destruct H|].
  cbn [flat_map] in H. rewrite skipn_app in H. apply in_app_or in H as [H|H].
  - destruct k as [|k].
    + exists 0. split; [exists a; split; [reflexivity|exact H]|]. unfold stamp. cbn. lia.
    + exfalso. destruct a; cbn [bar_ps skipn] in H; try exact H; destruct k; cbn in H; exact H.
  - destruct (IH _ _ H) as (pos & Hn & Hk). exists (S pos). split; [exact Hn|].
    unfold stamp in *. cbn [firstn flat_map]. rewrite length_app. lia.
Qed.

Lemma stamp_mono : forall tr i pos ps,
  sync_at tr pos ps -> pos < i -> stamp tr pos < stamp tr i.
Proof.
  intros tr i pos ps (x & Hn & Hp) Hlt. unfold stamp. apply nth_error_split in Hn as (l1 & l2 & -> & <-).
  replace i with (length l1 + S (i - S (length l1))) by lia.
  rewrite <- (Nat.add_0_r (length l1)) at 1. rewrite !firstn_app_2, !flat_map_app, !length_app.
  cbn [firstn flat_map app length]. destruct (bar_ps x) as [|y ys]; [destruct Hp|]. cbn [app length]. rewrite length_app. lia.
Qed.

(** What [synced_since] means for a run: a barrier of both roles after the stamped event. *)
Lemma synced_since_between : forall n m T tr st i a b x,
  run_actions (init_epoch_state n m T) tr = Some st ->
  nth_error tr i = Some x -> bar_ps x = [] ->
  synced_since (es_syncs st) (stamp tr i) a b = true ->
  bar_between tr i (length tr) a b.
Proof.
  intros n m T tr st i a b x Hrun Hi Hx H. unfold synced_since in H.
  rewrite (run_syncs _ _ _ Hrun) in H. cbn [es_syncs init_epoch_state] in H. rewrite app_nil_r in H.
  apply existsb_exists in H as (ps & Hin & Hab). apply andb_prop in Hab as [Ha Hb].
  apply nat_in_list_true_iff in Ha. apply nat_in_list_true_iff in Hb.
  rewrite firstn_rev, length_rev in Hin. apply in_rev in Hin.
  set (L := flat_map bar_ps tr) in *.
  assert (Hle : stamp tr i <= length L).
  { unfold stamp, L. rewrite <- (firstn_skipn i tr) at 2. rewrite flat_map_app, length_app. lia. }
  replace (length L - (length L - stamp tr i)) with (stamp tr i) in Hin by lia.
  destruct (bars_after _ _ _ Hin) as (pos & Hn & Hk).
  exists pos, ps. split; [|split; [exact Hn|split; assumption]].
  split; [|destruct Hn as (y & Hy & _); apply nth_error_Some; rewrite Hy; discriminate].
  destruct (Nat.lt_trichotomy pos i) as [Hl|[->|Hl]]; [|exfalso|exact Hl].
  - pose proof (stamp_mono _ _ _ _ Hn Hl). lia.
  - destruct Hn as (y & Hy & Hp). rewrite Hi in Hy. injection Hy as <-. rewrite Hx in Hp. destruct Hp.
Qed.

(** ** The flag-bank invariant *)

Definition reads_follow (tr : list epoch_action) (s : slot_id) : Prop :=
  forall j r w g, read_at tr j r s w g ->
    exists i ri, i < j /\ store_at tr i ri s g /\ bar_between tr i j ri r /\
                 forall i' r' g', store_at tr i' r' s g' -> i < i' -> j < i'.
Definition stores_follow (tr : list epoch_action) (s : slot_id) : Prop :=
  forall i ri g, store_at tr i ri s g ->
    (forall j r w g', read_at tr j r s w g' -> j < i -> bar_between tr j i r ri) /\
    (forall i' r' g', store_at tr i' r' s g' -> i' < i -> r' = ri /\ g' < g).

Definition bank_inv (tr : list epoch_action) (s : slot_id) (F : option flag_bank) : Prop :=
  match F with
  | None => (forall i r g, ~ store_at tr i r s g) /\ (forall j r w g, ~ read_at tr j r s w g)
  | Some fb =>
      (exists i, store_at tr i (fb_role fb) s (fb_gen fb) /\ fb_stamp fb = stamp tr i /\
                 forall i' r' g', store_at tr i' r' s g' -> i' <= i) /\
      (forall j r w g, read_at tr j r s w g -> In (r, stamp tr j) (fb_readers fb))
  end.

Lemma nth_snoc : forall (tr : list epoch_action) a i x,
  nth_error (tr ++ [a]) i = Some x -> (i < length tr /\ nth_error tr i = Some x) \/ (i = length tr /\ x = a).
Proof.
  intros tr a i x H. destruct (Nat.lt_ge_cases i (length tr)) as [Hl|Hg].
  - left. rewrite nth_error_app1 in H by exact Hl. auto.
  - right. rewrite nth_error_app2 in H by exact Hg.
    destruct (i - length tr) as [|k] eqn:E; [|destruct k; discriminate].
    injection H as <-. split; [lia|reflexivity].
Qed.

Lemma nth_old : forall (tr : list epoch_action) a i x,
  nth_error tr i = Some x -> nth_error (tr ++ [a]) i = Some x.
Proof. intros tr a i x H. rewrite nth_error_app1; [exact H|]. apply nth_error_Some. congruence. Qed.

Lemma stamp_old : forall tr a i, i <= length tr -> stamp (tr ++ [a]) i = stamp tr i.
Proof.
  intros tr a i H. unfold stamp. rewrite firstn_app. replace (i - length tr) with 0 by lia.
  rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma between_old : forall tr a i j x y, bar_between tr i j x y -> bar_between (tr ++ [a]) i j x y.
Proof.
  intros tr a i j x y (k & ps & Hk & (z & Hn & Hz) & H). exists k, ps.
  split; [exact Hk|]. split; [exists z; split; [apply nth_old; exact Hn|exact Hz]|exact H].
Qed.

Lemma store_old : forall tr a i r s g, store_at tr i r s g -> store_at (tr ++ [a]) i r s g.
Proof. intros tr a i r s g (w & el & H). exists w, el. apply nth_old. exact H. Qed.
Lemma store_len : forall tr i r s g, store_at tr i r s g -> i < length tr.
Proof. intros tr i r s g (w & el & H). apply nth_error_Some. congruence. Qed.
Lemma read_len : forall tr j r s w g, read_at tr j r s w g -> j < length tr.
Proof. intros tr j r s w g H. apply nth_error_Some. unfold read_at in H. congruence. Qed.
Lemma store_snoc : forall tr a i r s g, store_at (tr ++ [a]) i r s g ->
  store_at tr i r s g \/ (i = length tr /\ exists w el, a = ActVoteStore r s w g el).
Proof.
  intros tr a i r s g (w & el & H). apply nth_snoc in H as [[_ H]|[Hi H]]; [left; exists w, el; exact H|].
  right. split; [exact Hi|]. exists w, el. symmetry. exact H.
Qed.
Lemma read_snoc : forall tr a j r s w g, read_at (tr ++ [a]) j r s w g ->
  read_at tr j r s w g \/ (j = length tr /\ a = ActVoteRead r s w g).
Proof. intros tr a j r s w g H. apply nth_snoc in H as [[_ H]|[Hj H]]; auto. Qed.

Lemma flag_inv : forall n m T s tr st,
  run_actions (init_epoch_state n m T) tr = Some st ->
  reads_follow tr s /\ stores_follow tr s /\ bank_inv tr s (slot_flag st s).
Proof.
  intros n m T s tr. induction tr as [|a tr IH] using rev_ind; intros st Hrun.
  { injection Hrun as <-. split; [|split].
    - intros j r w g H. destruct j; discriminate H.
    - intros i r g (w & el & H). destruct i; discriminate H.
    - split; [intros i r g (w & el & H); destruct i; discriminate H|intros j r w g H; destruct j; discriminate H]. }
  destruct (run_snoc _ _ _ _ Hrun) as (sm & Hsm & Hstep). specialize (IH _ Hsm) as (HR & HS & HB).
  apply step_core in Hstep.
  (* the events of slot [s] are old ones unless [a] is a vote action on [s] *)
  destruct (match a with ActVoteStore _ x _ _ _ | ActVoteRead _ x _ _ => Nat.eqb x s | _ => false end) eqn:Ea.
  2: { assert (Hst : forall i r g, store_at (tr ++ [a]) i r s g -> store_at tr i r s g).
       { intros i r g H. apply store_snoc in H as [H|(_ & w & el & ->)]; [exact H|].
         rewrite Nat.eqb_refl in Ea. discriminate. }
       assert (Hrd : forall j r w g, read_at (tr ++ [a]) j r s w g -> read_at tr j r s w g).
       { intros j r w g H. apply read_snoc in H as [H|(_ & ->)]; [exact H|].
         rewrite Nat.eqb_refl in Ea. discriminate. }
       assert (HF : slot_flag st s = slot_flag sm s).
       { destruct (is_vote a) eqn:Ev; [|exact (slot_flag_step _ _ _ _ Hstep Ev)].
         destruct a; try discriminate Ev; cbn [epoch_step_core] in Hstep; apply Nat.eqb_neq in Ea.
         - destruct (vote_store_ok _ _ _ _); [|discriminate]. injection Hstep as <-.
           rewrite slot_flag_upd. destruct (Nat.eqb_spec s s0); [congruence|reflexivity].
         - destruct (sl_owner (es_slots sm s0)); try discriminate. destruct (_ && _ && _); [|discriminate].
           injection Hstep as <-. rewrite slot_flag_upd. destruct (Nat.eqb_spec s s0); [congruence|reflexivity]. }
       rewrite HF. split; [|split].
       - intros j r w g H. destruct (HR _ _ _ _ (Hrd _ _ _ _ H)) as (i & ri & Hij & Hs & Hbt & Hn).
         exists i, ri. split; [exact Hij|]. split; [apply store_old, Hs|]. split; [apply between_old, Hbt|].
         intros i' r' g' H'. exact (Hn _ _ _ (Hst _ _ _ H')).
       - intros i ri g H. destruct (HS _ _ _ (Hst _ _ _ H)) as [H1 H2]. split.
         + intros j r w g' Hj Hlt. apply between_old. exact (H1 _ _ _ _ (Hrd _ _ _ _ Hj) Hlt).
         + intros i' r' g' H'. exact (H2 _ _ _ (Hst _ _ _ H')).
       - unfold bank_inv in *. destruct (slot_flag sm s) as [fb|].
         + destruct HB as [(i & Hs & Hk & Hm) Hrs]. split.
           * exists i. split; [apply store_old, Hs|]. split.
             { rewrite stamp_old; [exact Hk|]. apply Nat.lt_le_incl, (store_len _ _ _ _ _ Hs). }
             intros i' r' g' H'. exact (Hm _ _ _ (Hst _ _ _ H')).
           * intros j r w g Hj. apply Hrd in Hj. rewrite stamp_old; [exact (Hrs _ _ _ _ Hj)|].
             apply Nat.lt_le_incl, (read_len _ _ _ _ _ _ Hj).
         + destruct HB as [H1 H2]. split; [intros i r g H; exact (H1 _ _ _ (Hst _ _ _ H))|].
           intros j r w g H. exact (H2 _ _ _ _ (Hrd _ _ _ _ H)). }
  assert (Hlen : length (es_syncs sm) = stamp (tr ++ [a]) (length tr)).
  { rewrite stamp_old by lia. rewrite (run_syncs _ _ _ Hsm). cbn [es_syncs init_epoch_state].
    rewrite app_nil_r, length_rev. unfold stamp. rewrite firstn_all. reflexivity. }
  destruct a; try discriminate Ea; apply Nat.eqb_eq in Ea; subst s0; cbn [epoch_step_core] in Hstep.
  - (* a vote store on [s] *)
    destruct (vote_store_ok (es_syncs sm) r gen (es_slots sm s)) as [rds|] eqn:Eok; [|discriminate].
    injection Hstep as <-. rewrite slot_flag_upd, Nat.eqb_refl. cbn [flag_slot sl_owner flag_of].
    assert (Hnew : store_at (tr ++ [ActVoteStore r s warps gen elected]) (length tr) r s gen).
    { exists warps, elected. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    assert (Hrd : forall j r0 w g, read_at (tr ++ [ActVoteStore r s warps gen elected]) j r0 s w g -> read_at tr j r0 s w g).
    { intros j r0 w g H. apply read_snoc in H as [H|(_ & H)]; [exact H|discriminate H]. }
    (* facts about the old stores and reads of the bank *)
    assert (Hold : (forall j r0 w g, read_at tr j r0 s w g -> bar_between tr j (length tr) r0 r /\ In (r0, stamp tr j) rds) /\
                   (forall i r' g', store_at tr i r' s g' -> r' = r /\ g' < gen)).
    { unfold vote_store_ok in Eok. unfold bank_inv, slot_flag in HB.
      destruct (sl_owner (es_slots sm s)) eqn:Eo; cbn [flag_of] in HB; try discriminate.
      - destruct HB as [H1 H2]. split; [intros j r0 w g H; destruct (H2 _ _ _ _ H)|intros i r' g' H; destruct (H1 _ _ _ H)].
      - destruct (Nat.eqb (fb_role fb) r && (fb_gen fb <? gen) && _) eqn:E; [|discriminate]. injection Eok as <-.
        apply andb_prop in E as [E Ef]. apply andb_prop in E as [Er Eg].
        apply Nat.eqb_eq in Er. apply Nat.ltb_lt in Eg. rewrite forallb_forall in Ef.
        destruct HB as [(i & Hs & _ & Hm) Hrs]. split.
        + intros j r0 w g H. specialize (Hrs _ _ _ _ H). split; [|exact Hrs].
          eapply synced_since_between; [exact Hsm|exact H|reflexivity|]. exact (Ef _ Hrs).
        + intros i' r' g' H. pose proof (Hm _ _ _ H) as Hle.
          destruct (Nat.eq_dec i' i) as [->|Hne].
          * destruct H as (w1 & e1 & H). destruct Hs as (w2 & e2 & Hs). rewrite Hs in H. injection H as <- _ <- _.
            split; [exact Er|exact Eg].
          * destruct (HS _ _ _ Hs) as [_ H2]. destruct (H2 _ _ _ H ltac:(lia)) as [-> Hg]. split; [exact Er|lia]. }
    destruct Hold as [Hrold Hsold]. split; [|split].
    + intros j r0 w g H. apply Hrd in H. pose proof (read_len _ _ _ _ _ _ H) as Hj.
      destruct (HR _ _ _ _ H) as (i & ri & Hij & Hs & Hbt & Hn).
      exists i, ri. split; [exact Hij|]. split; [apply store_old, Hs|]. split; [apply between_old, Hbt|].
      intros i' r' g' H'. apply store_snoc in H' as [H'|[-> _]]; [exact (Hn _ _ _ H')|lia].
    + intros i ri g H. apply store_snoc in H as [H|(-> & w & el & H)].
      * pose proof (store_len _ _ _ _ _ H) as Hi. destruct (HS _ _ _ H) as [H1 H2]. split.
        -- intros j r0 w g' Hj Hlt. apply between_old. exact (H1 _ _ _ _ (Hrd _ _ _ _ Hj) Hlt).
        -- intros i' r' g' H' Hlt. apply store_snoc in H' as [H'|[-> _]]; [exact (H2 _ _ _ H' Hlt)|lia].
      * injection H as <- <- <- <-. split.
        -- intros j r0 w0 g' Hj _. apply between_old. exact (proj1 (Hrold _ _ _ _ (Hrd _ _ _ _ Hj))).
        -- intros i' r' g' H' Hlt. apply store_snoc in H' as [H'|[-> _]]; [exact (Hsold _ _ _ H')|lia].
    + split.
      * exists (length tr). cbn [fb_role fb_gen fb_stamp]. split; [exact Hnew|]. split; [exact Hlen|].
        intros i' r' g' H'. apply store_snoc in H' as [H'|[-> _]]; [|lia]. pose proof (store_len _ _ _ _ _ H'). lia.
      * intros j r0 w g H. apply Hrd in H. pose proof (read_len _ _ _ _ _ _ H). rewrite stamp_old by lia.
        exact (proj2 (Hrold _ _ _ _ H)).
  - (* a vote read of [s] *)
    unfold bank_inv, slot_flag in HB. destruct (sl_owner (es_slots sm s)) eqn:Eo; try discriminate.
    cbn [flag_of] in HB. destruct (_ && _ && _) eqn:E; [|discriminate]. injection Hstep as <-.
    rewrite slot_flag_upd, Nat.eqb_refl. cbn [flag_slot sl_owner flag_of].
    apply andb_prop in E as [E Esy]. apply andb_prop in E as [_ Eg]. apply Nat.eqb_eq in Eg.
    destruct HB as [(i0 & Hs0 & Hk0 & Hm0) Hrs]. pose proof (store_len _ _ _ _ _ Hs0) as Hi0.
    assert (Hst : forall i r0 g, store_at (tr ++ [ActVoteRead r s warps gen]) i r0 s g -> store_at tr i r0 s g).
    { intros i r0 g H. apply store_snoc in H as [H|(_ & w & el & H)]; [exact H|discriminate H]. }
    split; [|split].
    + intros j r0 w g H. apply read_snoc in H as [H|(-> & H)].
      * destruct (HR _ _ _ _ H) as (i & ri & Hij & Hs & Hbt & Hn).
        exists i, ri. split; [exact Hij|]. split; [apply store_old, Hs|]. split; [apply between_old, Hbt|].
        intros i' r' g' H'. exact (Hn _ _ _ (Hst _ _ _ H')).
      * injection H as <- <- <-. exists i0, (fb_role fb). split; [exact Hi0|].
        split; [rewrite <- Eg; apply store_old, Hs0|]. split.
        -- apply between_old. destruct Hs0 as (w0 & e0 & Hs0).
           eapply synced_since_between; [exact Hsm|exact Hs0|reflexivity|]. rewrite <- Hk0. exact Esy.
        -- intros i' r' g' H' Hlt. pose proof (Hm0 _ _ _ (Hst _ _ _ H')). lia.
    + intros i ri g H. apply Hst in H. pose proof (store_len _ _ _ _ _ H) as Hi. destruct (HS _ _ _ H) as [H1 H2]. split.
      * intros j r0 w g' Hj Hlt. apply between_old. apply read_snoc in Hj as [Hj|(-> & _)]; [exact (H1 _ _ _ _ Hj Hlt)|lia].
      * intros i' r' g' H'. exact (H2 _ _ _ (Hst _ _ _ H')).
    + split; cbn [fb_role fb_gen fb_stamp fb_readers].
      * exists i0. split; [apply store_old, Hs0|]. split; [rewrite stamp_old by lia; exact Hk0|].
        intros i' r' g' H'. exact (Hm0 _ _ _ (Hst _ _ _ H')).
      * intros j r0 w g H. apply read_snoc in H as [H|(-> & H)].
        -- pose proof (read_len _ _ _ _ _ _ H). rewrite stamp_old by lia. right. exact (Hrs _ _ _ _ H).
        -- injection H as <- <- <-. left. rewrite Hlen. reflexivity.
Qed.

(** ** What an accepted read returns *)

(** An evaluation of a bank is stored once. *)
Theorem vote_store_unique : forall n m T tr st s i1 i2 r1 r2 g,
  run_actions (init_epoch_state n m T) tr = Some st ->
  store_at tr i1 r1 s g -> store_at tr i2 r2 s g -> i1 = i2.
Proof.
  intros n m T tr st s i1 i2 r1 r2 g Hrun H1 H2. destruct (flag_inv _ _ _ s _ _ Hrun) as (_ & HS & _).
  destruct (Nat.lt_trichotomy i1 i2) as [Hl|[He|Hl]]; [|exact He|].
  - destruct (proj2 (HS _ _ _ H2) _ _ _ H1 Hl). lia.
  - destruct (proj2 (HS _ _ _ H1) _ _ _ H2 Hl). lia.
Qed.

Theorem vote_read_observes : forall n m T tr st s j r w g o,
  run_actions (init_epoch_state n m T) tr = Some st ->
  read_at tr j r s w g -> may_observe tr s j r o ->
  exists i ri, o = Some i /\ store_at tr i ri s g.
Proof.
  intros n m T tr st s j r w g o Hrun Hj Ho. destruct (flag_inv _ _ _ s _ _ Hrun) as (HR & HS & _).
  destruct (HR _ _ _ _ Hj) as (i0 & r0 & Hlt & Hs0 & Hbt & Hnext).
  destruct o as [i|]; cbn [may_observe] in Ho.
  - destruct Ho as (ri & gi & Hs & Hafter & Hover). exists i0, r0. split; [|exact Hs0]. f_equal.
    destruct (Nat.lt_trichotomy i i0) as [Hl|[He|Hl]]; [|exact He|]; exfalso.
    + apply Hover. exists i0, r0, g. split; [exact Hs0|]. split; [|exact Hbt].
      left. split; [|exact Hl]. symmetry. exact (proj1 (proj2 (HS _ _ _ Hs0) _ _ _ Hs Hl)).
    + apply Hafter. apply (proj1 (HS _ _ _ Hs) _ _ _ _ Hj). exact (Hnext _ _ _ Hs Hl).
  - exfalso. apply Ho. exists i0, r0, g. split; assumption.
Qed.

(** ** The decision *)

(** [val i k]: the word warp [k] of the voting role stored at event [i]. A load that may return an arbitrary word may
    return any bit. *)
Definition word_observed (tr : list epoch_action) (val : nat -> nat -> bool) (s : slot_id) (j : nat) (r : role_id)
    (k : nat) (b : bool) : Prop :=
  (exists i, may_observe tr s j r (Some i) /\ b = val i k) \/ may_observe tr s j r None.

(** A thread of role [r] loaded the words of [banks] (slot, warps) at evaluation [g], and [d] is their conjunction:
    the value [NvvmVoteRead] computes. Nothing relates the words two threads load. *)
Definition thread_decides (tr : list epoch_action) (val : nat -> nat -> bool) (g : nat) (r : role_id)
    (banks : list (slot_id * nat)) (d : bool) : Prop :=
  exists bits : slot_id -> nat -> bool,
    (forall s w, In (s, w) banks ->
       exists j, read_at tr j r s w g /\ forall k, k < w -> word_observed tr val s j r k (bits s k)) /\
    d = forallb (fun b => forallb (bits (fst b)) (seq 0 (snd b))) banks.

Lemma word_observed_exact : forall n m T tr st val s j r w g k b,
  run_actions (init_epoch_state n m T) tr = Some st ->
  read_at tr j r s w g -> word_observed tr val s j r k b ->
  exists i ri, store_at tr i ri s g /\ b = val i k.
Proof.
  intros n m T tr st val s j r w g k b Hrun Hj [(i & Ho & ->)|Ho];
    destruct (vote_read_observes _ _ _ _ _ _ _ _ _ _ _ Hrun Hj Ho) as (i' & ri & E & Hs); [|discriminate].
  injection E as ->. exists i', ri. split; [exact Hs|reflexivity].
Qed.

Theorem vote_decision_uniform : forall n m T tr st val g r1 r2 banks d1 d2,
  run_actions (init_epoch_state n m T) tr = Some st ->
  thread_decides tr val g r1 banks d1 -> thread_decides tr val g r2 banks d2 -> d1 = d2.
Proof.
  intros n m T tr st val g r1 r2 banks d1 d2 Hrun (b1 & H1 & ->) (b2 & H2 & ->).
  assert (E : forall s w k, In (s, w) banks -> k < w -> b1 s k = b2 s k).
  { intros s w k Hin Hk. destruct (H1 _ _ Hin) as (j1 & Hj1 & O1). destruct (H2 _ _ Hin) as (j2 & Hj2 & O2).
    destruct (word_observed_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hj1 (O1 k Hk)) as (i1 & ri1 & S1 & ->).
    destruct (word_observed_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hj2 (O2 k Hk)) as (i2 & ri2 & S2 & ->).
    rewrite (vote_store_unique _ _ _ _ _ _ _ _ _ _ _ Hrun S1 S2). reflexivity. }
  clear H1 H2. induction banks as [|[s w] rest IH]; [reflexivity|]. cbn [forallb fst snd]. f_equal.
  - assert (Ew : forall l, (forall k, In k l -> k < w) -> forallb (b1 s) l = forallb (b2 s) l).
    { induction l as [|k l IHl]; intros Hl; [reflexivity|]. cbn [forallb].
      rewrite (E s w k (or_introl eq_refl) (Hl k (or_introl eq_refl))), IHl; [reflexivity|].
      intros x Hx. apply Hl. right. exact Hx. }
    apply Ew. intros k Hk. apply in_seq in Hk. lia.
  - apply IH. intros s' w' k Hin. apply (E s' w' k). right. exact Hin.
Qed.

(** The same as P6 for a list of branch conditions, each computed by every evaluating thread from the banks
    [banks c g] at its [g]-th evaluation. *)
Theorem vote_decision_block_uniform : forall n m T tr st val (conds : list string)
    (banks : string -> nat -> list (slot_id * nat)) eval,
  run_actions (init_epoch_state n m T) tr = Some st ->
  (forall c g t v, In c conds -> eval c g t v -> exists r, thread_decides tr val g r (banks c g) v) ->
  ptx_block_uniform_branch conds eval.
Proof.
  intros n m T tr st val conds banks eval Hrun Hev c Hc g t u v w Hv Hw.
  destruct (Hev _ _ _ _ Hc Hv) as [r1 H1]. destruct (Hev _ _ _ _ Hc Hw) as [r2 H2].
  exact (vote_decision_uniform _ _ _ _ _ _ _ _ _ _ _ _ Hrun H1 H2).
Qed.

(** Under P7, when the stored words are the warps' votes over the lane guards [pred i k l], the decision is true
    exactly when every lane of every voting warp passed. *)
Theorem vote_decision_spec : forall device, ptx_vote_sync_all device ->
  forall n m T tr st val (pred : nat -> nat -> nat -> bool) g r banks d,
  run_actions (init_epoch_state n m T) tr = Some st ->
  (forall i ri s g' k, store_at tr i ri s g' -> device (pred i k) 0 (val i k)) ->
  thread_decides tr val g r banks d ->
  (d = true <-> forall s w, In (s, w) banks ->
     exists i ri, store_at tr i ri s g /\ forall k l, k < w -> l < 32 -> pred i k l = true).
Proof.
  intros device P7 n m T tr st val pred g r banks d Hrun Hval (bits & H & ->). rewrite forallb_forall.
  assert (L0 : 0 < 32) by lia. split.
  - intros Hall s w Hin. destruct (H _ _ Hin) as (j & Hj & O). specialize (Hall _ Hin). cbn [fst snd] in Hall.
    rewrite forallb_forall in Hall.
    destruct (flag_inv _ _ _ s _ _ Hrun) as (HR & _). destruct (HR _ _ _ _ Hj) as (i & ri & _ & Hs & _).
    exists i, ri. split; [exact Hs|]. intros k l Hk Hl.
    destruct (word_observed_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hj (O k Hk)) as (i' & ri' & Hs' & E).
    rewrite (vote_store_unique _ _ _ _ _ _ _ _ _ _ _ Hrun Hs' Hs) in E.
    apply (proj1 (ptx_vote_sync_true device P7 _ _ _ L0 (Hval i ri s g k Hs))); [|exact Hl].
    rewrite <- E. apply Hall, in_seq. lia.
  - intros Hp [s w] Hin. cbn [fst snd]. apply forallb_forall. intros k Hk. apply in_seq in Hk.
    destruct (H _ _ Hin) as (j & Hj & O). destruct (Hp _ _ Hin) as (i & ri & Hs & Hl).
    destruct (word_observed_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hj (O k (proj2 Hk))) as (i' & ri' & Hs' & ->).
    rewrite (vote_store_unique _ _ _ _ _ _ _ _ _ _ _ Hrun Hs' Hs).
    apply (proj2 (ptx_vote_sync_true device P7 _ _ _ L0 (Hval i ri s g k Hs))).
    intros l Hlt. apply Hl; [lia|exact Hlt].
Qed.

(** Every interleaving of the concurrent semantics is a run, so the theorems above apply to it. *)
Theorem conc_reach_run : forall k st pcs st' pcs',
  conc_reach_n k st pcs st' pcs' -> exists tr, run_actions st tr = Some st'.
Proof.
  intros k st pcs st' pcs' H. induction H as [st pcs|k st pcs st1 pcs1 st2 pcs2 Hstep _ [tr IH]]; [exists []; reflexivity|].
  assert (Hs : exists a, epoch_step st a = Some st1).
  { inversion Hstep; subst;
      match goal with E : epoch_step_outcome st ?a = StepOk _ |- _ =>
        exists a; rewrite epoch_step_outcome_compat, E; reflexivity end. }
  destruct Hs as [a Ha]. exists (a :: tr). cbn [run_actions]. rewrite Ha. exact IH.
Qed.

(** ** The same under the epoch bridge (#1703)
    [may_observe] above models the ordering. Here the words are the ones a device read, and the bridge premise
    replaces the model: in an execution of an accepted and settled launch, a flag word loaded at evaluation [g] is the
    word the one store of [g] left there, so two threads that load it get the same word. *)
Section Bridge.
  Context {V : Type}.

  Lemma sched_run : forall st p acts st' p', bridge_sched st p acts st' p' -> run_actions st acts = Some st'.
  Proof.
    intros st p acts st' p' H. induction H as [|st p a st1 p1 acts st2 p2 _ Hs _ IH]; [reflexivity|].
    cbn [run_actions]. rewrite Hs. exact IH.
  Qed.

  Definition stored_by (pre : list (hw_event V)) (s : slot_id) (g : nat) (img : image V) : Prop :=
    exists i e r w el, nth_error pre i = Some e /\ ev_act e = ActVoteStore r s w g el /\ img = ev_image e s.
  Definition flags_assigned (pre : list (hw_event V)) (st : epoch_state) (av : assigned V) : Prop :=
    forall s fb, slot_flag st s = Some fb -> exists img, av_mem av s = Some (SrcStore, img) /\ stored_by pre s (fb_gen fb) img.

  Lemma stored_by_app : forall pre e s g img, stored_by pre s g img -> stored_by (pre ++ [e]) s g img.
  Proof.
    intros pre e s g img (i & x & r & w & el & Hi & H). exists i, x, r, w, el. split; [|exact H].
    rewrite nth_error_app1; [exact Hi|]. apply nth_error_Some. congruence.
  Qed.

  Lemma flag_not_in_flight : forall st s fb, slot_flag st s = Some fb -> in_flight st s = false.
  Proof. intros st s fb H. unfold slot_flag, in_flight in *. destruct (sl_owner (es_slots st s)); first [discriminate H|reflexivity]. Qed.

  Lemma flags_assigned_step : forall pre st av e st', epoch_step st (ev_act e) = Some st' ->
    flags_assigned pre st av -> flags_assigned (pre ++ [e]) st' (assign st st' e av).
  Proof.
    intros pre st av e st' Hs Inv s fb Hfb. pose proof (step_core _ _ _ Hs) as Hc.
    assert (Keep : slot_flag st s = Some fb -> (forall s0, act_data_of (ev_act e) = DataStore s0 -> s <> s0) ->
              exists img, av_mem (assign st st' e av) s = Some (SrcStore, img) /\ stored_by (pre ++ [e]) s (fb_gen fb) img).
    { intros H Hd. destruct (Inv _ _ H) as (img & Ha & Hb). exists img. split; [|apply stored_by_app, Hb].
      cbn [assign av_mem]. rewrite (flag_not_in_flight _ _ _ H). cbn [andb].
      destruct (act_data_of (ev_act e)) as [|s0| |]; try exact Ha.
      destruct (Nat.eqb_spec s s0) as [E|]; [destruct (Hd s0 eq_refl E)|exact Ha]. }
    destruct (is_vote (ev_act e)) eqn:Ev.
    2: { rewrite (slot_flag_step _ _ _ s Hc Ev) in Hfb. apply (Keep Hfb). intros s0 Hd E. subst s0.
         destruct (ev_act e); try discriminate Ev; try discriminate Hd. injection Hd as ->.
         cbn [epoch_step_core] in Hc. cbv zeta in Hc. destruct (slot_writable_by _ _) eqn:Ew; [|discriminate Hc].
         unfold slot_flag in Hfb. rewrite (writable_no_flag _ _ Ew) in Hfb. discriminate Hfb. }
    destruct (ev_act e) eqn:Ea; try discriminate Ev; cbn [epoch_step_core] in Hc.
    - destruct (vote_store_ok _ _ _ _) eqn:Eok; [|discriminate]. injection Hc as <-.
      rewrite slot_flag_upd in Hfb. destruct (Nat.eqb_spec s s0) as [->|Hne].
      + injection Hfb as <-. cbn [fb_gen assign av_mem]. rewrite Ea. cbn [act_data_of]. rewrite Nat.eqb_refl.
        assert (F : in_flight st s0 = false).
        { unfold vote_store_ok in Eok. unfold in_flight. destruct (sl_owner (es_slots st s0)); first [discriminate Eok|reflexivity]. }
        rewrite F. cbn [andb]. eexists. split; [reflexivity|].
        exists (length pre), e, r, warps, elected. rewrite nth_error_app2, Nat.sub_diag by lia. auto.
      + apply (Keep Hfb). intros s1 Hd. injection Hd as <-. exact Hne.
    - destruct (sl_owner (es_slots st s0)) eqn:Eo; try discriminate. destruct (_ && _ && _); [|discriminate].
      injection Hc as <-. rewrite slot_flag_upd in Hfb. destruct (Nat.eqb_spec s s0) as [->|Hne].
      + injection Hfb as <-. cbn [fb_gen].
        assert (H0 : slot_flag st s0 = Some fb0) by (unfold slot_flag; rewrite Eo; reflexivity).
        destruct (Inv _ _ H0) as (img & Ha & Hb). exists img. split; [|apply stored_by_app, Hb].
        cbn [assign av_mem]. rewrite (flag_not_in_flight _ _ _ H0), Ea. exact Ha.
      + apply (Keep Hfb). intros s1 Hd. discriminate Hd.
  Qed.

  Lemma observed_flags : forall tail pre st av st', run_actions st (map ev_act tail) = Some st' ->
    flags_assigned pre st av -> trace_observes (SrcStore, RdGeneric) st av tail ->
    forall j e r s w g o v, nth_error tail j = Some e -> ev_act e = ActVoteRead r s w g -> In (s, o, v) (ev_reads e) ->
    exists img, stored_by (pre ++ tail) s g img /\ forall x, img o = Some x -> v = x.
  Proof.
    induction tail as [|e0 tail IH]; intros pre st av st' Hrun Inv Hobs j e r s w g o v Hj Ha Hin; [destruct j; discriminate Hj|].
    cbn [map run_actions] in Hrun. cbn [trace_observes] in Hobs.
    destruct (epoch_step st (ev_act e0)) as [s1|] eqn:Es; [|discriminate]. destruct Hobs as [He Hobs].
    destruct j as [|j].
    - injection Hj as ->. unfold event_observes in He. rewrite Ha in He, Es. cbn [act_data_of fst snd] in He.
      apply step_core in Es. cbn [epoch_step_core] in Es. destruct (sl_owner (es_slots st s)) eqn:Eo; try discriminate.
      destruct (_ && _ && _) eqn:E; [|discriminate]. apply andb_prop in E as [E _]. apply andb_prop in E as [_ E].
      apply Nat.eqb_eq in E.
      destruct (Inv s fb) as (img & Hm & i & x & ri & wi & el & Hi & Hact & Himg); [unfold slot_flag; rewrite Eo; reflexivity|].
      exists img. split.
      + exists i, x, ri, wi, el. rewrite <- E. split; [|auto]. rewrite nth_error_app1; [exact Hi|]. apply nth_error_Some. congruence.
      + intros y Hy. exact (He eq_refl s o v img y Hin (or_introl eq_refl) Hm Hy).
    - replace (pre ++ e0 :: tail) with ((pre ++ [e0]) ++ tail) by (rewrite <- app_assoc; reflexivity).
      exact (IH _ _ _ _ Hrun (flags_assigned_step _ _ _ _ _ Es Inv) Hobs j e r s w g o v Hj Ha Hin).
  Qed.

  Theorem bridge_vote_word : forall (device : bridge_device V), epoch_bridge_clause device (SrcStore, RdGeneric) ->
    forall n slots T p tr st' p', device (init_epoch_state n slots T) p tr ->
    bridge_safe (init_epoch_state n slots T) p -> (forall r, r < n -> thread_settled (p r)) ->
    bridge_sched (init_epoch_state n slots T) p (map ev_act tr) st' p' ->
    forall s g, (exists j e r w, nth_error tr j = Some e /\ ev_act e = ActVoteRead r s w g) ->
    exists img, stored_by tr s g img /\
      forall j e r w o v x, nth_error tr j = Some e -> ev_act e = ActVoteRead r s w g -> In (s, o, v) (ev_reads e) ->
      img o = Some x -> v = x.
  Proof.
    intros device B n slots T p tr st' p' Hd Safe Hset Sch s g (j0 & e0 & r0 & w0 & Hj0 & Ha0).
    pose proof (sched_run _ _ _ _ _ Sch) as Hrun.
    pose proof (B n slots T p tr st' p' Hd Safe (or_introl Hset) Sch) as Hobs.
    assert (Inv : flags_assigned [] (init_epoch_state n slots T) assigned0) by (intros x fb H; discriminate H).
    assert (Hst : exists i ri, store_at (map ev_act tr) i ri s g).
    { destruct (flag_inv _ _ _ s _ _ Hrun) as (HR & _). destruct (HR j0 r0 w0 g) as (i & ri & _ & Hs & _); [|eauto].
      unfold read_at. rewrite nth_error_map, Hj0. cbn. rewrite Ha0. reflexivity. }
    destruct Hst as (i & ri & w & el & Hi). rewrite nth_error_map in Hi.
    destruct (nth_error tr i) as [e|] eqn:Ei; [|discriminate]. injection Hi as Hi.
    exists (ev_image e s). split; [exists i, e, ri, w, el; auto|].
    intros j e' r w' o v x Hj Ha Hin Hx.
    destruct (observed_flags tr [] _ _ _ Hrun Inv Hobs j e' r s w' g o v Hj Ha Hin)
      as (img & (i2 & e2 & r2 & w2 & el2 & Hi2 & Ha2 & ->) & Hv).
    apply Hv. assert (E : i2 = i).
    { eapply vote_store_unique with (s := s) (g := g); [exact Hrun| |].
      - exists w2, el2. rewrite nth_error_map. change (nth_error tr i2 = Some e2) in Hi2. rewrite Hi2. cbn. rewrite Ha2. reflexivity.
      - exists w, el. rewrite nth_error_map, Ei. cbn. rewrite Hi. reflexivity. }
    subst i2. change (nth_error tr i = Some e2) in Hi2. rewrite Ei in Hi2. injection Hi2 as <-. exact Hx.
  Qed.
End Bridge.

(** ** The conditions are needed *)

Section Needed.
  Let threads (_ : role_id) : nat := 128.
  Let init3 := init_epoch_state 3 4 threads.

  (** No barrier between the store and the load: the machine rejects the run, and two threads of the voting role
      itself can decide differently. *)
  Let racy := [ActVoteStore 1 0 4 0 false; ActVoteRead 1 0 4 0].

  Theorem vote_unordered_diverges :
    run_actions init3 racy = None /\
    forall val d, thread_decides racy val 0 1 [(0, 4)] d.
  Proof.
    split; [vm_compute; reflexivity|]. intros val d. exists (fun _ _ => d). split.
    - intros s w [E|[]]. injection E as <- <-. exists 1. split; [reflexivity|]. intros k _. right.
      intros (i & ri & g & _ & pos & ps & Hpos & (x & Hn & Hx) & _).
      destruct pos as [|[|pos]]; [lia|injection Hn as <-; destruct Hx|lia].
    - destruct d; reflexivity.
  Qed.

  (** Roles that read different banks: the run is accepted and their decisions differ when the votes do. *)
  Let split_run :=
    [ActVoteStore 1 0 4 0 false; ActVoteStore 2 1 4 0 false; ActBarSync 1 [1; 2] 256;
     ActVoteRead 1 0 4 0; ActVoteRead 2 1 4 0].

  Theorem vote_other_banks_diverge :
    (exists st, run_actions init3 split_run = Some st) /\
    let val := fun i _ => Nat.eqb i 0 in
    thread_decides split_run val 0 1 [(0, 4)] true /\ thread_decides split_run val 0 2 [(1, 4)] false.
  Proof.
    assert (Hrun : exists st, run_actions init3 split_run = Some st) by (eexists; vm_compute; reflexivity).
    split; [exact Hrun|]. cbv zeta.
    assert (Obs : forall s i j r, nth_error split_run i = Some (ActVoteStore r s 4 0 false) ->
              nth_error split_run j = Some (ActVoteRead r s 4 0) -> i < j -> may_observe split_run s j r (Some i)).
    { intros s i j r Hi Hj Hlt. exists r, 0. split; [exists 4, false; exact Hi|]. split.
      - intros (k & ps & Hk & _). lia.
      - intros (i' & ri' & g' & (w & el & H') & Hor & _).
        assert (Hlt' : i < i') by (destruct Hor as [[_ H]|(k & ps & Hk & _)]; lia).
        destruct i as [|[|[|[|[|i]]]]]; cbn in Hi; try discriminate; try (destruct i; discriminate);
          destruct i' as [|[|[|[|[|i']]]]]; cbn in H'; try discriminate; try lia; try (destruct i'; discriminate).
        congruence. }
    split.
    - exists (fun _ _ => true). split; [|reflexivity]. intros s w [E|[]]. injection E as <- <-.
      exists 3. split; [reflexivity|]. intros k _. left. exists 0. split; [apply Obs; [reflexivity..|lia]|reflexivity].
    - exists (fun _ _ => false). split; [|reflexivity]. intros s w [E|[]]. injection E as <- <-.
      exists 4. split; [reflexivity|]. intros k _. left. exists 1. split; [apply Obs; [reflexivity..|lia]|reflexivity].
  Qed.
End Needed.

(** ** The printed ops *)

(** The events of one [NvvmVoteRead]: every thread of every executing role loads the same banks at the same
    evaluation, so the decision is uniform over the threads that run the op. *)
Theorem vote_read_op_uniform : forall n m T cfg roles el it d banks pre post st val r1 r2 d1 d2,
  let acts := lower_nvvm_op cfg roles el it (NvvmVoteRead d banks) in
  let slots := map (fun b => (acc_slot_index cfg (fst b) it, snd b)) banks in
  run_actions (init_epoch_state n m T) (pre ++ acts ++ post) = Some st ->
  (forall r s w, In r roles -> In (s, w) slots -> In (ActVoteRead r s w it) acts) /\
  (thread_decides (pre ++ acts ++ post) val it r1 slots d1 ->
   thread_decides (pre ++ acts ++ post) val it r2 slots d2 -> d1 = d2).
Proof.
  intros n m T cfg roles el it d banks pre post st val r1 r2 d1 d2 acts slots Hrun. split.
  - intros r s w Hr Hin. apply in_map_iff in Hin as (b & E & Hb). injection E as <- <-.
    apply in_flat_map. exists r. split; [exact Hr|]. apply in_map_iff. exists b. split; [reflexivity|exact Hb].
  - apply (vote_decision_uniform _ _ _ _ _ _ _ _ _ _ _ _ Hrun).
Qed.

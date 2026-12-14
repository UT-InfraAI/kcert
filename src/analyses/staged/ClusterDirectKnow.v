(** * Phased knowledge soundness for 2-CTA Cluster Direct-RNE (KCert #1702 Part 2 / #1706 Wave 3)

    Proves [cld_program_phased_mc] ([ClusterPhaseSoundMc.cluster_phased_mc]) and combines
    [ClusterDirectDef.cld_program_wf], [ClusterDirectSafeEnd.cld_program_safe],
    [cld_program_phased_mc], and [ClusterPhaseSoundMc.cluster_phase_sound_mc_holds]
    into [cld_program_sound].

    Uses [ClusterDirectSafeEnd.cld_step_preserves] to discharge [epoch_step_outcome <> StepErr]
    automatically along the canonical lockstep schedule, keeping the knowledge proof compact.

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower
  ClusterDirectDef ClusterDirectSafe ClusterDirectSafeInit ClusterDirectSafeProd
  ClusterDirectSafeCons ClusterDirectSafeEnd ClusterPhaseSoundMc.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

(** ** 1. Knowledge & Monotonicity Helpers *)

Lemma fact_eqb_refl : forall f, fact_eqb f f = true.
Proof. intros [r|r|m]; cbn; apply Nat.eqb_refl. Qed.

Lemma fact_eqb_eq : forall f g, fact_eqb f g = true <-> f = g.
Proof.
  intros [r1|r1|m1] [r2|r2|m2]; cbn; split; intro H; try discriminate;
    try (apply Nat.eqb_eq in H; subst; reflexivity);
    try (injection H as ->; apply Nat.eqb_refl).
Qed.

Lemma fact_eqb_neq : forall f g, fact_eqb f g = false <-> f <> g.
Proof.
  intros f g. split; intro H.
  - intro Heq; subst; rewrite fact_eqb_refl in H; discriminate.
  - destruct (fact_eqb f g) eqn:E; [apply fact_eqb_eq in E; contradiction | reflexivity].
Qed.

Lemma count_of_learn_same : forall f n k,
  count_of (learn f n k) f = Nat.max (count_of k f) n.
Proof.
  intros f n k; unfold count_of; induction k as [|[g x] rest IH]; cbn [learn find fst snd].
  - rewrite fact_eqb_refl; cbn; lia.
  - destruct (fact_eqb g f) eqn:E; cbn [find fst snd]; rewrite E; cbn [snd]; [reflexivity | exact IH].
Qed.

Lemma count_of_learn_other : forall f g n k,
  f <> g -> count_of (learn f n k) g = count_of k g.
Proof.
  intros f g n k Hne; unfold count_of; induction k as [|[h x] rest IH]; cbn [learn find fst snd].
  - rewrite (proj2 (fact_eqb_neq _ _) Hne); reflexivity.
  - destruct (fact_eqb h f) eqn:E1; cbn [find fst snd].
    + destruct (fact_eqb h g) eqn:E2; [apply fact_eqb_eq in E1, E2; subst; contradiction | reflexivity].
    + destruct (fact_eqb h g); [reflexivity | exact IH].
Qed.

Lemma count_of_learn_ge : forall f n k g,
  count_of k g <= count_of (learn f n k) g.
Proof.
  intros f n k g. destruct (fact_eqb f g) eqn:E.
  - apply fact_eqb_eq in E; subst; rewrite count_of_learn_same; lia.
  - apply fact_eqb_neq in E; rewrite count_of_learn_other by exact E; lia.
Qed.

Lemma count_of_join_ge_r : forall a b f,
  count_of b f <= count_of (know_join a b) f.
Proof.
  induction a as [|[g x] rest IH]; intros b f; cbn [know_join fold_left]; [lia|].
  eapply Nat.le_trans; [apply count_of_learn_ge | apply IH].
Qed.

Lemma count_of_join_ge_l : forall a b f,
  count_of a f <= count_of (know_join a b) f.
Proof.
  induction a as [|[g x] rest IH]; intros b f; cbn [know_join fold_left]; [unfold count_of; cbn; lia|].
  unfold count_of at 1; cbn [find fst snd]. destruct (fact_eqb g f) eqn:E.
  - apply fact_eqb_eq in E; subst g.
    eapply Nat.le_trans; [|apply count_of_join_ge_r].
    rewrite count_of_learn_same; cbn [snd]; lia.
  - apply IH.
Qed.

Definition know_le (B : fact -> nat) (k : know) : Prop :=
  Forall (fun e => snd e <= B (fst e)) k.

Lemma know_le_count : forall B k f, know_le B k -> count_of k f <= B f.
Proof.
  intros B k f H; unfold count_of; induction H as [|[g x] rest Hx Hrest IH]; cbn [find fst snd]; [lia|].
  destruct (fact_eqb g f) eqn:E; [apply fact_eqb_eq in E; subst; exact Hx | exact IH].
Qed.

Lemma know_le_mono : forall B1 B2 k,
  (forall f, B1 f <= B2 f) -> know_le B1 k -> know_le B2 k.
Proof.
  intros B1 B2 k Hle H; eapply Forall_impl; [|exact H]; intros [g x] Hx; cbn in *; specialize (Hle g); lia.
Qed.

Lemma know_le_learn : forall B f n k,
  know_le B k -> n <= B f -> know_le B (learn f n k).
Proof.
  intros B f n k H Hn; induction H as [|[g x] rest Hx Hrest IH]; cbn [learn].
  - constructor; [exact Hn | constructor].
  - destruct (fact_eqb g f) eqn:E.
    + apply fact_eqb_eq in E; subst; constructor; [cbn in *; lia | exact Hrest].
    + constructor; [exact Hx | exact IH].
Qed.

Lemma know_le_join : forall B a b,
  know_le B a -> know_le B b -> know_le B (know_join a b).
Proof.
  intros B a; induction a as [|[g x] rest IH]; intros b Ha Hb; cbn [know_join fold_left]; [exact Hb|].
  inversion Ha as [|? ? Hx Hrest]; subst; apply IH; [exact Hrest | apply know_le_learn; assumption].
Qed.

Lemma know_le_fold_join : forall B (f : role_id -> know) ps acc,
  (forall r, In r ps -> know_le B (f r)) ->
  know_le B acc ->
  know_le B (fold_left (fun k r => know_join (f r) k) ps acc).
Proof.
  intros B f ps; induction ps as [|r ps IH]; intros acc Hf Hacc; cbn [fold_left]; [exact Hacc|].
  apply IH; [intros q Hq; apply Hf; right; exact Hq | apply know_le_join; [apply Hf; left; reflexivity | exact Hacc]].
Qed.

Lemma count_of_fold_join_ge_acc : forall (f : role_id -> know) ps acc g,
  count_of acc g <= count_of (fold_left (fun k r => know_join (f r) k) ps acc) g.
Proof.
  intros f ps; induction ps as [|r ps IH]; intros acc g; cbn [fold_left]; [lia|].
  eapply Nat.le_trans; [apply count_of_join_ge_r | apply IH].
Qed.

Lemma count_of_fold_join_ge_in : forall (f : role_id -> know) ps acc r g,
  In r ps ->
  count_of (f r) g <= count_of (fold_left (fun k r0 => know_join (f r0) k) ps acc) g.
Proof.
  intros f ps; induction ps as [|x ps IH]; intros acc r g Hin; cbn [fold_left]; [destruct Hin|].
  destruct Hin as [<- | Hin].
  - eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_fold_join_ge_acc].
  - apply IH; exact Hin.
Qed.

Lemma count_of_role_gives_ge_lead : forall st ks r f,
  count_of (kn_lead ks r) f <= count_of (role_gives st ks r) f.
Proof.
  intros; unfold role_gives; eapply Nat.le_trans; [apply count_of_learn_ge | apply count_of_learn_ge].
Qed.

Lemma count_of_role_gives_acc : forall st ks r,
  own_epoch st r <= count_of (role_gives st ks r) (FAcc r).
Proof.
  intros; unfold role_gives; rewrite count_of_learn_same; lia.
Qed.

Lemma count_of_role_gives_fence : forall st ks r,
  kn_fence ks r <= count_of (role_gives st ks r) (FFence r).
Proof.
  intros; unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same; lia.
Qed.

Lemma knows_mono : forall k1 k2 f n,
  count_of k1 f <= count_of k2 f -> knows k1 f n = true -> knows k2 f n = true.
Proof.
  intros k1 k2 f n Hle Hk; unfold knows in *; apply Nat.leb_le in Hk; apply Nat.leb_le; lia.
Qed.

Lemma knows_mbar_mono : forall ks1 ks2 k1 k2 m,
  kn_init ks2 m = kn_init ks1 m ->
  (forall f, count_of k1 f <= count_of k2 f) ->
  knows_mbar ks1 k1 m = true -> knows_mbar ks2 k2 m = true.
Proof.
  intros ks1 ks2 k1 k2 m Hi Hle Hk; unfold knows_mbar in *; rewrite Hi.
  destruct (kn_init ks1 m) as [[[r e] n]|]; [|discriminate].
  apply andb_prop in Hk as [H1 H2]; apply andb_true_intro; split; eapply knows_mono; try eassumption; apply Hle.
Qed.

Lemma knows_readers_mono : forall st k1 k2 s,
  (forall f, count_of k1 f <= count_of k2 f) ->
  knows_readers st k1 s = true -> knows_readers st k2 s = true.
Proof.
  intros st k1 k2 s Hle H; unfold knows_readers in *; rewrite forallb_forall in H |- *.
  intros x Hx; eapply knows_mono; [apply Hle | exact (H x Hx)].
Qed.

(** ** 2. Multi-Step [cluster_know_sched_mc], Step-Existence, and Universal Knowledge Monotonicity *)

Inductive cksched : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) ->
    epoch_state -> kstate -> role_progs -> Prop :=
| CksNil : forall st ks p, cksched st ks p [] st ks p
| CksCons : forall st ks p a st1 p1 tr st2 ks2 p2,
    cluster_ready st p a p1 ->
    epoch_step st a = Some st1 ->
    cluster_needs_met st ks a = true ->
    cksched st1 (cluster_teach_mc st st1 ks a) p1 tr st2 ks2 p2 ->
    cksched st ks p ((a, cluster_act_phase st a) :: tr) st2 ks2 p2.

Lemma cksched_to_know : forall st0 ks0 p0 tr st1 ks1 p1,
  cksched st0 ks0 p0 tr st1 ks1 p1 ->
  cluster_know_sched_mc st0 ks0 p0 tr st1 p1.
Proof. induction 1; econstructor; eassumption. Qed.

Lemma cksched_trans : forall st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2,
  cksched st0 ks0 p0 tr1 st1 ks1 p1 ->
  cksched st1 ks1 p1 tr2 st2 ks2 p2 ->
  cksched st0 ks0 p0 (tr1 ++ tr2) st2 ks2 p2.
Proof.
  intros st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2 H1 H2; induction H1; [exact H2|].
  cbn [app]; econstructor; eauto.
Qed.

Lemma cksched_one : forall st ks p a st1 p1,
  cluster_ready st p a p1 ->
  epoch_step st a = Some st1 ->
  cluster_needs_met st ks a = true ->
  cksched st ks p [(a, cluster_act_phase st a)] st1 (cluster_teach_mc st st1 ks a) p1.
Proof. intros; econstructor; [eassumption | eassumption | eassumption | constructor]. Qed.

Lemma cready_ext_local : forall st p a p1 q,
  cluster_ready st p a p1 -> (forall r, p r = q r) ->
  exists q1, cluster_ready st q a q1 /\ forall r, p1 r = q1 r.
Proof.
  intros st p a p1 q H E. destruct H as [r a rest Hp Ra | b ps n Ne Hps | ps n Ne Hps | m mb M Lt Pt].
  - exists (set_prog q r rest). split; [apply CReadyRole; [rewrite <- E; exact Hp | exact Ra]|].
    intros x; unfold set_prog; destruct (x =? r); auto.
  - exists (pass_barrier q ps). split; [apply CReadyBar; [exact Ne | intros x I; rewrite <- E; auto]|].
    intros x; unfold pass_barrier; rewrite E; reflexivity.
  - exists (pass_barrier q ps). split; [apply CReadyCluster; [exact Ne | intros x I; rewrite <- E; auto]|].
    intros x; unfold pass_barrier; rewrite E; reflexivity.
  - exists q; split; [eapply CReadyTma; eauto | exact E].
Qed.

Lemma cksched_ext : forall st0 ks0 p1 tr st1 ks1 p1',
  cksched st0 ks0 p1 tr st1 ks1 p1' ->
  forall p2, (forall r, p1 r = p2 r) ->
  exists p2', cksched st0 ks0 p2 tr st1 ks1 p2' /\ forall r, p1' r = p2' r.
Proof.
  induction 1 as [st ks p | st ks p a st1 p1 tr st2 ks2 p2 Hrd Hs Hnm Hrest IH]; intros q Hext.
  - exists q; split; [constructor | exact Hext].
  - destruct (cready_ext_local _ _ _ _ _ Hrd Hext) as (q1 & Hrd1 & Hext1).
    destruct (IH q1 Hext1) as (q2 & Hrest2 & Hext2).
    exists q2; split; [econstructor; eassumption | exact Hext2].
Qed.

Lemma non_trywait_step_some : forall st a,
  (match a with ActMbarTryWait _ _ _ _ => False | _ => True end) ->
  epoch_step_outcome st a <> StepErr ->
  exists st', epoch_step st a = Some st'.
Proof.
  intros st a Hntw Hne; unfold epoch_step_outcome in Hne; unfold epoch_step.
  destruct (act_wf st a) eqn:Hwf; [|exfalso; apply Hne; reflexivity].
  destruct (epoch_step_core st a) as [st'|] eqn:Ecore; [exists st'; reflexivity|].
  destruct a; try (exfalso; apply Hne; reflexivity); contradiction.
Qed.

Lemma trywait_step_some : forall st r m par el mb,
  es_mbars st m = Some mb ->
  Nat.odd (mb_phase mb) <> par ->
  epoch_step_outcome st (ActMbarTryWait r m par el) <> StepErr ->
  exists st', epoch_step st (ActMbarTryWait r m par el) = Some st'.
Proof.
  intros st r m par el mb Hmb Hpar Hne; unfold epoch_step_outcome in Hne; unfold epoch_step.
  destruct (act_wf st (ActMbarTryWait r m par el)) eqn:Hwf; [|exfalso; apply Hne; reflexivity].
  cbn [epoch_step_core] in *; rewrite Hmb in *.
  destruct (Bool.eqb (Nat.odd (mb_phase mb)) par) eqn:Eb.
  - apply Bool.eqb_prop in Eb; contradiction.
  - destruct (epoch_step_core st (ActMbarTryWait r m par el)) as [st'|] eqn:Ecore;
      cbn [epoch_step_core] in Ecore; rewrite Hmb, Eb in Ecore.
    + exists st'; exact Ecore.
    + exfalso; cbn [negb] in Hne; destruct (mbar_visible_to (rs_vc (es_roles st r)) r mb);
        [destruct (mb_phase mb) as [|prev]; [discriminate | destruct (mb_completed_vcs mb prev); [discriminate | apply Hne; reflexivity]]
        |apply Hne; reflexivity].
Qed.

(** State bound function for [know_le]: every fact count in [ks] is bounded by current state. *)
Definition cur_bound (st : epoch_state) (ks : kstate) (f : fact) : nat :=
  match f with
  | FAcc r => own_epoch st r
  | FFence r => kn_fence ks r
  | FPhase m => phase_of st m
  end.

Definition ks_ok (st : epoch_state) (ks : kstate) : Prop :=
  (forall r, know_le (cur_bound st ks) (kn_all ks r)) /\
  (forall r, know_le (cur_bound st ks) (kn_lead ks r)) /\
  (forall m, know_le (cur_bound st ks) (kn_now ks m)) /\
  (forall m, know_le (cur_bound st ks) (kn_done ks m)) /\
  (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
  (forall e x, In (e, x) (kn_env ks) -> e <= own_epoch st (role_env st)).

Lemma ks_ok_init : forall st, ks_ok st kstate0.
Proof.
  intro st; repeat split; intros; try constructor; try lia; try contradiction.
Qed.

Lemma nodupb_NoDup_local : forall l, nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intro H; [constructor|].
  cbn [nodupb] in H; apply andb_prop in H as [Hni Htl]; constructor;
    [apply negb_true_iff in Hni; intro Hin; apply nat_in_list_true_iff in Hin; congruence | apply IH; exact Htl].
Qed.

Lemma mbar_maybe_complete_own_mono : forall st m mb r,
  own_epoch st r <= own_epoch (mbar_maybe_complete st m mb) r.
Proof.
  intros st m mb r; unfold mbar_maybe_complete, own_epoch; destruct (_ && _ && _); [|cbn; lia].
  cbv zeta; set (st1 := upd_mbar (upd_role st (role_env st) _) m _).
  assert (Hfl : forall (new_sl : slot_record) sls s0, es_roles (fold_left (fun acc s => let sl := es_slots acc s in
    match sl_owner sl with OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb) then upd_slot acc s new_sl else acc | _ => acc end) sls s0) = es_roles s0).
  { intros new_sl sls; induction sls as [|x xs IH]; intro s0; cbn [fold_left]; [reflexivity|].
    rewrite IH; destruct (sl_owner (es_slots s0 x)); try reflexivity; destruct (_ && _); reflexivity. }
  rewrite Hfl; unfold st1; cbn [es_roles upd_mbar].
  destruct (Nat.eqb_spec r (role_env st)) as [-> | Hne];
    [rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl; lia
    |rewrite upd_role_other by exact Hne; lia].
Qed.

Lemma bar_sync_apply_vc_mono_local : forall st ps r,
  NoDup ps -> own_epoch st r <= own_epoch (bar_sync_apply st ps) r.
Proof.
  intros st ps r Hnd; unfold own_epoch, bar_sync_apply; cbv zeta.
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  assert (Hfset : forall l v s0 q, es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) v)) l s0) q =
    if nat_in_list q l then set_role_vc (es_roles s0 q) v else es_roles s0 q).
  { induction l as [|x l IH]; intros v s0 q; cbn [fold_left nat_in_list existsb]; [reflexivity|].
    rewrite IH; destruct (Nat.eqb_spec q x) as [-> | Hne]; cbn [orb];
      [destruct (nat_in_list x l); rewrite upd_role_same; cbn [set_role_vc]; reflexivity
      |fold (nat_in_list q l); destruct (nat_in_list q l); rewrite upd_role_other by exact Hne; reflexivity]. }
  assert (Hfinc : forall l s0 q, NoDup l ->
    rs_vc (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) l s0) q) q =
    if nat_in_list q l then S (rs_vc (es_roles s0 q) q) else rs_vc (es_roles s0 q) q).
  { induction l as [|x l IH]; intros s0 q Hnd0; cbn [fold_left nat_in_list existsb]; [reflexivity|].
    inversion Hnd0 as [|? ? Hni Hntl]; subst.
    rewrite IH by exact Hntl; destruct (Nat.eqb_spec q x) as [-> | Hne]; cbn [orb].
    - rewrite (proj2 (nat_in_list_false_iff _ _) Hni), upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc; rewrite Nat.eqb_refl; lia.
    - rewrite upd_role_other by exact Hne; reflexivity. }
  assert (Hfj : forall l acc q, In q l -> rs_vc (es_roles st1 q) q <= fold_left (fun a p => vc_join a (rs_vc (es_roles st1 p))) l acc q).
  { induction l as [|x l IH]; intros acc q Hin; [destruct Hin|].
    cbn [fold_left]; destruct Hin as [-> | Hin].
    - assert (Hacc : forall l0 a0, a0 q <= fold_left (fun a p => vc_join a (rs_vc (es_roles st1 p))) l0 a0 q).
      { induction l0 as [|y l0 IH0]; intro a0; cbn [fold_left]; [lia|].
        eapply Nat.le_trans; [|apply IH0]; unfold vc_join; lia. }
      eapply Nat.le_trans; [|apply Hacc]; unfold vc_join; lia.
    - apply IH; exact Hin. }
  rewrite Hfset; destruct (nat_in_list r ps) eqn:Hin.
  - cbn [rs_vc set_role_vc]; apply nat_in_list_true_iff in Hin.
    eapply Nat.le_trans; [|apply Hfj; exact Hin]; unfold st1; rewrite Hfinc by exact Hnd;
      rewrite (proj2 (nat_in_list_true_iff _ _) Hin); cbn [es_roles log_sync]; lia.
  - unfold st1; rewrite Hfinc by exact Hnd; rewrite Hin; cbn [es_roles log_sync]; lia.
Qed.

Lemma fold_left_es_roles : forall A (f : epoch_state -> A -> epoch_state) l s0,
  (forall s x, es_roles (f s x) = es_roles s) ->
  es_roles (fold_left f l s0) = es_roles s0.
Proof.
  intros A f l; induction l as [|x l IH]; intros s0 Hf; cbn [fold_left]; [reflexivity | rewrite IH by exact Hf; apply Hf].
Qed.

Lemma epoch_step_own_epoch_mono : forall st a st' r,
  epoch_step st a = Some st' -> own_epoch st r <= own_epoch st' r.
Proof.
  intros st a st' r Hs; unfold epoch_step in Hs; destruct (act_wf st a) eqn:Hwf; [|discriminate].
  unfold own_epoch in *; destruct a; cbn [epoch_step_core] in Hs;
    repeat match goal with
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
    | H : (if ?x then _ else _) = Some _ |- _ => destruct x eqn:?; try discriminate
    | H : Some _ = Some _ |- _ => injection H as <-
    end;
    try (unfold own_epoch; apply mbar_maybe_complete_own_mono);
    cbv zeta; cbn [es_roles upd_slot upd_mbar upd_bar set_unfenced];
    repeat (rewrite fold_left_es_roles by (intros; repeat match goal with |- context [match ?x with _ => _ end] => destruct x | |- context [if ?x then _ else _] => destruct x end; try reflexivity; apply fold_left_es_roles; intros; repeat match goal with |- context [match ?x with _ => _ end] => destruct x | |- context [if ?x then _ else _] => destruct x end; reflexivity));
    try (cbn [es_roles upd_slot upd_mbar upd_bar set_unfenced]; lia);
    try (cbn [es_roles upd_slot upd_mbar upd_bar set_unfenced];
         match goal with |- context [upd_role _ ?r0 _] =>
           destruct (Nat.eqb_spec r r0) as [-> | Hne];
           [rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc, vc_join; rewrite ?Nat.eqb_refl; lia
           |rewrite upd_role_other by exact Hne; cbn [es_roles set_unfenced]; lia]
         end);
    try (eapply Nat.le_trans; [|apply mbar_maybe_complete_own_mono]; unfold own_epoch; cbn [es_roles];
         match goal with |- context [upd_role _ ?r0 _] =>
           destruct (Nat.eqb_spec r r0) as [-> | Hne];
           [rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc; rewrite Nat.eqb_refl; lia
           |rewrite upd_role_other by exact Hne; lia]
         end);
    try (match goal with |- context [bar_sync_apply ?s0 ?ps] =>
           unfold act_wf in Hwf; cbn [act_shape_ok] in Hwf; repeat rewrite andb_true_iff in Hwf;
           assert (Hnd : NoDup ps) by (apply nodupb_NoDup_local; tauto);
           pose proof (bar_sync_apply_vc_mono_local s0 ps r Hnd) as Hle;
           unfold own_epoch, bar_bind in Hle |- *; try (destruct (es_bars st _); cbn [es_roles upd_bar] in Hle); exact Hle
         end);
    try (destruct (es_roles st _); cbn [es_roles rs_vc set_role_vc upd_role]; destruct (Nat.eqb_spec r _); lia).
Qed.

Lemma cur_bound_step_mono : forall st a st' ks,
  epoch_step st a = Some st' ->
  (forall r, own_epoch st r <= own_epoch st' r) /\
  (forall m, phase_of st m <= phase_of st' m) /\
  (forall r, kn_fence ks r <= kn_fence (cluster_teach_mc st st' ks a) r).
Proof.
  intros st a st' ks Hs.
  assert (Hvc : forall r, own_epoch st r <= own_epoch st' r) by (intro r; exact (epoch_step_own_epoch_mono st a st' r Hs)).
  assert (Hph : forall m, phase_of st m <= phase_of st' m).
  { intro m; destruct (ClusterPhaseSoundMc.phase_step st a st' m Hs) as [-> | [-> _]]; lia. }
  assert (Hf : forall r, kn_fence ks r <= kn_fence (cluster_teach_mc st st' ks a) r).
  { intro q; destruct a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; cbv zeta;
      try (destruct (phase_of st _ =? phase_of st' _)); try (destruct elected);
      cbn [set_kn set_fence fence_reads kn_fence]; unfold upd; try (match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b) as [-> |] end); cbn [fence_reads kn_fence]; lia. }
  auto.
Qed.

Lemma know_le_role_gives : forall st ks r,
  know_le (cur_bound st ks) (kn_lead ks r) ->
  know_le (cur_bound st ks) (role_gives st ks r).
Proof.
  intros st ks r H; unfold role_gives; apply know_le_learn; [apply know_le_learn; [exact H | cbn; lia] | cbn; lia].
Qed.

Lemma close_phase_preserves_ks_ok : forall st st' m ks,
  (forall r, own_epoch st r <= own_epoch st' r) ->
  (forall m0, phase_of st m0 <= phase_of st' m0) ->
  es_n_roles st' = es_n_roles st ->
  ks_ok st' ks ->
  ks_ok st' (close_phase st st' m ks).
Proof.
  intros st st' m ks Hvc Hph Hnr (H1 & H2 & H3 & H4 & H5 & H6).
  unfold close_phase; destruct (phase_of st m =? phase_of st' m); [repeat split; assumption|].
  repeat split; try assumption.
  - intro m0; cbn [kn_now]; unfold upd; destruct (m0 =? m); [constructor | apply H3].
  - intro m0; cbn [kn_done]; unfold upd; destruct (Nat.eqb_spec m0 m) as [-> |];
      [apply know_le_learn; [apply H3 | cbn; lia] | apply H4].
  - intros e x [Heq | Hin]; [injection Heq as <- _; lia | exact (H6 e x Hin)].
Qed.

Lemma ks_ok_lift_state : forall st1 st2 ks,
  (forall r, own_epoch st1 r <= own_epoch st2 r) ->
  (forall m, phase_of st1 m <= phase_of st2 m) ->
  es_n_roles st2 = es_n_roles st1 ->
  ks_ok st1 ks -> ks_ok st2 ks.
Proof.
  intros st1 st2 ks Hvc Hph Hnr (H1 & H2 & H3 & H4 & H5 & H6).
  assert (Hb : forall f, cur_bound st1 ks f <= cur_bound st2 ks f) by (intros [r|r|m]; cbn; auto).
  repeat split; try (intro; eapply know_le_mono; [exact Hb |]); auto.
  intros e x Hin; unfold role_env; rewrite Hnr; pose proof (H6 e x Hin); pose proof (Hvc (role_env st1)); unfold role_env in *; lia.
Qed.

Lemma ks_ok_step : forall st a st' ks,
  epoch_step st a = Some st' ->
  ks_ok st ks ->
  ks_ok st' (cluster_teach_mc st st' ks a).
Proof.
  intros st a st' ks Hs Hok.
  destruct (cur_bound_step_mono st a st' ks Hs) as (Hvc & Hph & _).
  destruct (epoch_step_shape st a st' Hs) as (Hnr & _ & _).
  pose proof (ks_ok_lift_state st st' ks Hvc Hph Hnr Hok) as Hok'.
  destruct Hok' as (H1 & H2 & H3 & H4 & H5 & H6).
  destruct a; cbn [cluster_teach_mc cluster_teach teach];
    try (repeat split; assumption).
  - (* ActFenceProxyAsync *)
    destruct elected; [repeat split; assumption|].
    assert (Hb : forall f, cur_bound st' ks f <= cur_bound st' (set_fence (fence_reads st ks r) r
      (fun s => match sl_proxy (es_slots st s), sl_proxy (es_slots st' s) with VisGeneric, VisBoth => Some (r, S (kn_fence ks r)) | _, _ => kn_px ks s end) (kn_init ks)) f).
    { intros [q|q|m]; cbn; [lia | unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; cbn [fence_reads kn_fence]; lia | lia]. }
    repeat split; cbn [set_fence fence_reads kn_all kn_lead kn_now kn_done kn_env]; try (intro; eapply know_le_mono; [exact Hb |]); auto.
  - (* ActBarSync *)
    set (k := fold_left (fun k0 q => know_join (role_gives st ks q) k0) participants []).
    assert (Hk : know_le (cur_bound st' ks) k).
    { apply know_le_fold_join; [|constructor].
      intros q _; apply know_le_mono with (B1 := cur_bound st ks); [intros [x|x|m]; cbn; auto|].
      apply know_le_role_gives; destruct Hok as (_ & H20 & _); apply H20. }
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption;
      try (intro q; destruct (nat_in_list q participants); [exact Hk | first [apply H1 | apply H2]]).
    intros q f; destruct (nat_in_list q participants); [lia | apply H5].
  - (* ActFenceMbarInit *)
    assert (Hb : forall f, cur_bound st' ks f <= cur_bound st' (set_fence ks r (kn_px ks)
      (fun m => match kn_init ks m, es_mbars st m with None, Some mb => if mb_init_role mb =? r then Some (r, own_epoch st r, S (kn_fence ks r)) else None | i, _ => i end)) f).
    { intros [q|q|m]; cbn; [lia | unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; cbn [fence_reads kn_fence]; lia | lia]. }
    repeat split; cbn [set_fence fence_reads kn_all kn_lead kn_now kn_done kn_env]; try (intro; eapply know_le_mono; [exact Hb |]); auto.
  - (* ActMbarExpectTx *)
    apply close_phase_preserves_ks_ok; try assumption.
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption.
    intro m0; unfold upd; destruct (Nat.eqb_spec m0 m) as [-> |]; [|apply H3].
    apply know_le_join; [|apply H3].
    destruct elected; [apply H2 | apply know_le_mono with (B1 := cur_bound st ks); [intros [x|x|m1]; cbn; auto | apply know_le_role_gives; destruct Hok as (_ & H20 & _); apply H20]].
  - (* ActMbarTmaIssue *)
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption.
    intro m0; unfold upd; destruct (Nat.eqb_spec m0 m) as [-> |]; [|apply H3].
    apply know_le_join; [apply H2 | apply H3].
  - (* ActMbarTmaComplete *)
    apply close_phase_preserves_ks_ok; try assumption; repeat split; assumption.
  - (* ActMbarArrive *)
    apply close_phase_preserves_ks_ok; try assumption.
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption.
    intro m0; unfold upd; destruct (Nat.eqb_spec m0 m) as [-> |]; [|apply H3].
    apply know_le_join; [|apply H3].
    destruct elected; [apply H2 | apply know_le_mono with (B1 := cur_bound st ks); [intros [x|x|m1]; cbn; auto | apply know_le_role_gives; destruct Hok as (_ & H20 & _); apply H20]].
  - (* ActMbarTryWait *)
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption.
    + intro q; destruct elected; [apply H1 | unfold upd; destruct (Nat.eqb_spec q r); [apply know_le_join; [apply H4 | apply H1] | apply H1]].
    + intro q; unfold upd; destruct (Nat.eqb_spec q r); [apply know_le_join; [apply H4 | apply H2] | apply H2].
    + intros q f; destruct elected.
      * unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; [eapply Nat.le_trans; [apply H5 | apply count_of_join_ge_r] | apply H5].
      * unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; [|apply H5].
        unfold know_join; clear - H5.
        (* Monotonicity of know_join in the 2nd argument *)
        assert (Hmj : forall l a b, (forall f0, count_of a f0 <= count_of b f0) ->
          forall f0, count_of (fold_left (fun k e => learn (fst e) (snd e) k) l a) f0 <=
                     count_of (fold_left (fun k e => learn (fst e) (snd e) k) l b) f0).
        { induction l as [|[g x] rest IH]; intros a b Hab f0; cbn [fold_left]; [apply Hab|].
          apply IH; intro f1; destruct (fact_eqb g f1) eqn:E;
            [apply fact_eqb_eq in E; subst; rewrite !count_of_learn_same; specialize (Hab f1); lia
            |apply fact_eqb_neq in E; rewrite !count_of_learn_other by exact E; apply Hab]. }
        apply Hmj; apply H5.
  - (* ActMbarArriveWarps *)
    apply close_phase_preserves_ks_ok; try assumption.
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption.
    intro m0; unfold upd; destruct (Nat.eqb_spec m0 m) as [-> |]; [|apply H3].
    apply know_le_join; [|apply H3].
    apply know_le_mono with (B1 := cur_bound st ks); [intros [x|x|m1]; cbn; auto | apply know_le_role_gives; destruct Hok as (_ & H20 & _); apply H20].
  - (* ActClusterSync *)
    set (k := fold_left (fun k0 q => know_join (role_gives st ks q) k0) participants []).
    assert (Hk : know_le (cur_bound st' ks) k).
    { apply know_le_fold_join; [|constructor].
      intros q _; apply know_le_mono with (B1 := cur_bound st ks); [intros [x|x|m]; cbn; auto|].
      apply know_le_role_gives; destruct Hok as (_ & H20 & _); apply H20. }
    repeat split; cbn [set_kn kn_all kn_lead kn_now kn_done kn_env]; try assumption;
      try (intro q; destruct (nat_in_list q participants); [exact Hk | first [apply H1 | apply H2]]).
    intros q f; destruct (nat_in_list q participants); [lia | apply H5].
Qed.

Lemma kn_all_lead_step_mono : forall st a st' ks,
  epoch_step st a = Some st' ->
  ks_ok st ks ->
  (forall r f, count_of (kn_all ks r) f <= count_of (kn_all (cluster_teach_mc st st' ks a) r) f) /\
  (forall r f, count_of (kn_lead ks r) f <= count_of (kn_lead (cluster_teach_mc st st' ks a) r) f).
Proof.
  intros st a st' ks Hs (_ & _ & _ & _ & Hall_lead & _).
  destruct a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; cbv zeta;
    try (destruct (phase_of st _ =? phase_of st' _); cbn [set_kn kn_all kn_lead]; split; intros; lia);
    try (cbn [set_kn set_fence fence_reads kn_all kn_lead]; split; intros; lia).
  - (* ActFenceProxyAsync *)
    destruct elected; cbn [set_fence fence_reads kn_all kn_lead]; split; intros; lia.
  - (* ActBarSync *)
    cbn [set_kn kn_all kn_lead]; split; (intros q f; destruct (nat_in_list q participants) eqn:Hin; [|lia];
      apply nat_in_list_true_iff in Hin;
      eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ q f Hin)];
      eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]; first [apply Hall_lead | lia]).
  - (* ActMbarTryWait *)
    cbn [set_kn kn_all kn_lead]; split; intros q f.
    + destruct elected; [lia|]; unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; [apply count_of_join_ge_r | lia].
    + unfold upd; destruct (Nat.eqb_spec q r) as [-> |]; [apply count_of_join_ge_r | lia].
  - (* ActClusterSync *)
    cbn [set_kn kn_all kn_lead]; split; (intros q f; destruct (nat_in_list q participants) eqn:Hin; [|lia];
      apply nat_in_list_true_iff in Hin;
      eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ q f Hin)];
      eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]; first [apply Hall_lead | lia]).
Qed.

Definition same_queues (st1 st2 : epoch_state) : Prop :=
  forall r,
    rs_wgmma_queue (es_roles st1 r) = rs_wgmma_queue (es_roles st2 r) /\
    rs_wgmma_pending_smem (es_roles st1 r) = rs_wgmma_pending_smem (es_roles st2 r) /\
    rs_bulk_queue (es_roles st1 r) = rs_bulk_queue (es_roles st2 r) /\
    rs_bulk_pending (es_roles st1 r) = rs_bulk_pending (es_roles st2 r).

Lemma same_queues_refl : forall st, same_queues st st.
Proof. intros st r; repeat split; reflexivity. Qed.

Lemma same_queues_trans : forall st1 st2 st3, same_queues st1 st2 -> same_queues st2 st3 -> same_queues st1 st3.
Proof.
  intros st1 st2 st3 H1 H2 r; destruct (H1 r) as (A1 & A2 & A3 & A4); destruct (H2 r) as (B1 & B2 & B3 & B4);
    repeat split; congruence.
Qed.

Lemma bar_sync_apply_same_queues : forall st ps, same_queues st (bar_sync_apply st ps).
Proof.
  intros st ps q; unfold bar_sync_apply; cbv zeta.
  assert (Hfl : forall (l : list role_id) (f : epoch_state -> role_id -> vclock) s0,
    same_queues s0 (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (f acc p))) l s0)).
  { intros l f; induction l as [|x l IH]; intro s0; cbn [fold_left]; [apply same_queues_refl|].
    eapply same_queues_trans; [|apply IH]; intro r0; unfold upd_role; cbn [es_roles];
      destruct (Nat.eqb_spec r0 x) as [-> |]; cbn [set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_bulk_queue rs_bulk_pending]; repeat split; reflexivity. }
  assert (H1 : same_queues (log_sync st ps) (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)))
    by apply Hfl.
  assert (H2 : same_queues (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps))
                           (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (fold_left (fun a p0 => vc_join a (rs_vc (es_roles (fold_left (fun acc0 p1 => upd_role acc0 p1 (set_role_vc (es_roles acc0 p1) (vc_inc p1 (rs_vc (es_roles acc0 p1))))) ps (log_sync st ps)) p0))) ps vc_empty))) ps (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps))))
    by apply Hfl.
  exact (same_queues_trans _ _ _ H1 H2 q).
Qed.

Lemma mbar_maybe_complete_same_queues : forall st m mb, same_queues st (mbar_maybe_complete st m mb).
Proof.
  intros st m mb q; unfold mbar_maybe_complete; destruct (_ && _ && _); [|repeat split; reflexivity].
  rewrite fold_left_es_roles; [|intros acc s0; destruct (sl_owner (es_slots acc s0)); try reflexivity; destruct ((_ =? _) && _); reflexivity].
  unfold upd_mbar, upd_role; cbn [es_roles]; destruct (Nat.eqb_spec q (role_env st)) as [-> |]; cbn; repeat split; reflexivity.
Qed.

Lemma step_same_queues : forall st a st',
  (match a with
   | ActCpAsyncWait _ _ | ActWgmmaIssue _ _ _ | ActWgmmaCommit _ | ActWgmmaWait _ _
   | ActBulkStoreIssue _ _ | ActBulkCommit _ | ActBulkWait _ _ => False
   | _ => True end) ->
  epoch_step st a = Some st' ->
  same_queues st st'.
Proof.
  intros st a st' Hno Hs; unfold epoch_step in Hs; destruct (act_wf st a); [|discriminate].
  destruct a; cbn [epoch_step_core] in Hs; try contradiction;
    repeat match type of Hs with
    | (if ?b then _ else _) = _ => destruct b; try discriminate
    | match ?x with _ => _ end = _ => destruct x; try discriminate
    end; injection Hs as <-;
    try apply same_queues_refl;
    try apply bar_sync_apply_same_queues;
    try apply mbar_maybe_complete_same_queues;
    try (intro q; unfold upd_role, upd_slot, upd_mbar, set_role_vc; cbn [es_roles];
         repeat match goal with |- context [?x =? ?y] => destruct (Nat.eqb_spec x y) as [-> |] end;
         cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_bulk_queue rs_bulk_pending]; repeat split; reflexivity);
    try (intro q; rewrite fold_left_es_roles by (intros; reflexivity);
         unfold upd_role, upd_slot, upd_mbar, set_role_vc; cbn [es_roles];
         repeat match goal with |- context [?x =? ?y] => destruct (Nat.eqb_spec x y) as [-> |] end;
         cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_bulk_queue rs_bulk_pending]; repeat split; reflexivity).
  - (* ActFenceProxyAsync *)
    intro q; unfold set_unfenced; cbn [es_roles];
      rewrite fold_left_es_roles by (intros acc s0; destruct (sl_proxy (es_slots acc s0)); try reflexivity;
        destruct (sl_writer (es_slots acc s0)) as [[? ?]|]; try reflexivity; destruct (_ && _); reflexivity);
      repeat split; reflexivity.
  - (* ActBarSync *)
    eapply same_queues_trans; [|apply bar_sync_apply_same_queues];
      intro q; unfold bar_bind; destruct (es_bars st b); repeat split; reflexivity.
Qed.

(** ** 3. Epilogue Cleanliness & Canonical Lockstep Invariant *)

Section CldKnow.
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

  Definition cld_epi_item_phased (clean : slot_id -> bool) (it : cld_epi_item) : Prop :=
    match it with
    | CldEpiSc _ | CldEpiBulk _ _ | CldEpiConsBar => True
    | CldEpiCarryWrite s _ _ => clean s = true
    | CldEpiCarryRead s _ _ => clean s = true
    | CldEpiCarryRW _ _ _ _ => False
    end.

  Definition cld_epi_step_clean (clean : slot_id -> bool) (it : cld_epi_item) : slot_id -> bool :=
    match it with
    | CldEpiSc _ => clean
    | CldEpiBulk _ _ | CldEpiConsBar => fun _ => true
    | CldEpiCarryWrite s _ _ | CldEpiCarryRead s _ _ | CldEpiCarryRW s _ _ _ =>
        fun x => if x =? s then false else clean x
    end.

  Fixpoint cld_epi_items_phased (clean : slot_id -> bool) (its : list cld_epi_item) : Prop :=
    match its with
    | [] => True
    | it :: rest => cld_epi_item_phased clean it /\ cld_epi_items_phased (cld_epi_step_clean clean it) rest
    end.

  Fixpoint cld_epi_items_clean (clean : slot_id -> bool) (its : list cld_epi_item) : slot_id -> bool :=
    match its with
    | [] => clean
    | it :: rest => cld_epi_items_clean (cld_epi_step_clean clean it) rest
    end.

  Fixpoint cld_tiles_phased_ok (clean : slot_id -> bool) (epi : nat -> list cld_epi_item) (t count : nat) : Prop :=
    match count with
    | 0 => True
    | S count' =>
        cld_epi_items_phased clean (epi t) /\
        cld_tiles_phased_ok (cld_epi_items_clean clean (epi t)) epi (S t) count'
    end.

  Definition cld_program_phased_ok : Prop :=
    forall k c, k < 2 -> c < cld_n_cons cp ->
      cld_tiles_phased_ok (fun _ => true) (cldp_cons_tile_epi P k c) 0 T.

  Definition all_mbars_known (ks : kstate) (k : know) : Prop :=
    forall k0 s0, k0 < 2 -> s0 < R ->
      knows_mbar ks k (cld_mfull cp k0 s0) = true /\
      knows_mbar ks k (cld_mempty cp k0 s0) = true.

  Definition cld_mbar_inits_ok (ks : kstate) : Prop :=
    forall k0 s0, k0 < 2 -> s0 < R ->
      (exists e f, kn_init ks (cld_mfull cp k0 s0) = Some (cld_prod cp k0, e, f)) /\
      (exists e f, kn_init ks (cld_mempty cp k0 s0) = Some (cld_prod cp k0, e, f)).

  Definition stage_env_ok (g : nat) (st : epoch_state) (ks : kstate) : Prop :=
    forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
      let sl := es_slots st (cld_slot cp k0 x) in
      kn_rf ks (cld_slot cp k0 x) = [] /\
      match rev_of R g s0 with
      | 0 => sl_writer sl = None /\ sl_readers sl = []
      | S p' =>
          (exists e, sl_writer sl = Some (env_r, e) /\
             find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k0 s0, S p'))) /\
          (forall rr re, In (rr, re) (sl_readers sl) ->
             exists c0, c0 < cld_n_cons cp /\ rr = cld_role cp k0 c0 /\ re <= own_epoch st rr)
      end.

  Definition cld_queues_ok (g : nat) (dr : bool) (st : epoch_state) : Prop :=
    forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
      let rs := es_roles st (cld_role cp k0 c0) in
      rs_wgmma_pending_smem rs = [] /\
      rs_bulk_pending rs = [] /\
      rs_bulk_queue rs = [] /\
      if dr then rs_wgmma_queue rs = []
      else exists grp, rs_wgmma_queue rs = [grp] /\
             Forall (fun y => exists x, In x (cld_stage_slots cp k0 ((g - 1) mod R)) /\ y = cld_slot cp k0 x)
                    (wg_smem_slots grp).

  Record lock_k_inv (g : nat) (dr : bool) (clean : nat -> nat -> slot_id -> bool)
      (st : epoch_state) (ks : kstate) : Prop := {
    lk_ks_ok : ks_ok st ks;
    lk_meta : es_n_roles st = 2 * n /\ es_role_threads st = cld_threads;
    lk_env_bound : forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r;
    lk_inits : cld_mbar_inits_ok ks;
    lk_all_mbar : forall r, r < 2 * n -> all_mbars_known ks (kn_all ks r) /\ all_mbars_known ks (kn_lead ks r);
    lk_full_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      exists mb, es_mbars st (cld_mfull cp k0 s0) = Some mb /\
        mb_init_arrivals mb = 1 /\
        mb_phase mb = rev_of R g s0 /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', rev_of R g s0 = S p' ->
          S p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    lk_empty_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      let pe := rev_of R (if dr then g else g - 1) s0 in
      exists mb, es_mbars st (cld_mempty cp k0 s0) = Some mb /\
        mb_init_arrivals mb = cld_empty_arrivals cp /\
        mb_phase mb = pe /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', pe = S p' ->
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp (1 - k0) s0)) /\
          (forall x, In x (cld_stage_slots cp k0 s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp k0 x) = true) /\
          (forall x, In x (cld_stage_slots cp (1 - k0) s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp (1 - k0) x) = true));
    lk_prod_know : forall k0 s0, k0 < 2 -> s0 < R ->
      rev_of R g s0 <= S (count_of (kn_lead ks (cld_prod cp k0)) (FPhase (cld_mempty cp k0 s0)));
    lk_cons_know : forall k0 c0 s0, k0 < 2 -> c0 < cld_n_cons cp -> s0 < R ->
      let pf := rev_of R g s0 in
      pf <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s0)) /\
      (forall p', pf = S p' ->
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s0)) /\
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    lk_stage : stage_env_ok g st ks;
    lk_queues : cld_queues_ok g dr st;
    lk_priv_owner : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp ->
      (In x (cld_bulk_slots cp c0) \/ In x (cld_carry_slots cp c0)) ->
      let r := cld_role cp k0 c0 in
      let sl := es_slots st (cld_slot cp k0 x) in
      (match sl_writer sl with None => True | Some (q, e) => q = r /\ e <= own_epoch st r end) /\
      (forall q e, In (q, e) (sl_readers sl) -> q = r /\ e <= own_epoch st r);
    lk_bulk_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true;
    lk_carry_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_carry_slots cp c0) ->
      clean k0 c0 x = true ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true
  }.

  Local Ltac split_and := repeat (cbv zeta; match goal with |- _ /\ _ => split end).

  Lemma is_sc_step_meta : forall r a st st',
    is_sc_r r a = true ->
    epoch_step st a = Some st' ->
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_slots st' = es_slots st /\
    es_mbars st' = es_mbars st /\
    es_mbar_ids st' = es_mbar_ids st /\
    es_unfenced st' = es_unfenced st /\
    same_queues st st' /\
    (forall q, own_epoch st' q = own_epoch st q) /\
    (forall ks, cluster_needs_met st ks a = true) /\
    (forall ks, cluster_teach_mc st st' ks a = ks).
  Proof.
    intros r a st st' Hsc Hs; pose proof (step_same_queues st a st' ltac:(destruct a; cbn in Hsc; try discriminate; exact I) Hs) as Hsq;
      destruct a; cbn [is_sc_r] in Hsc; try discriminate;
      unfold epoch_step in Hs; destruct (act_wf st _); try discriminate;
      cbn [epoch_step_core] in Hs.
    - match type of Hs with (if ?b then _ else _) = _ => destruct b; try discriminate end;
        injection Hs as <-; repeat split; try reflexivity; apply Hsq.
    - match type of Hs with (if ?b then _ else _) = _ => destruct b; try discriminate end;
        injection Hs as <-; repeat split; try reflexivity; try apply Hsq; intro q; unfold own_epoch; cbn [es_roles];
        destruct (Nat.eqb_spec q r0) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity].
  Qed.

  Lemma cksched_sc_list : forall r l st ks p tail,
    cld_inv cp P st p ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      (forall q, p' q = set_prog p r tail q) /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      es_mbar_ids st' = es_mbar_ids st /\
      es_unfenced st' = es_unfenced st /\
      same_queues st st' /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros r l; induction l as [|a rest IH]; intros st ks p tail Hinv Hsc Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl.
      intro q; unfold set_prog; destruct (Nat.eqb_spec q r) as [-> |]; [exact Hpr | reflexivity].
    - cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hrest].
      assert (Hact : act_role a = Some r) by (destruct a; cbn [is_sc_r act_role] in *; try discriminate; apply Nat.eqb_eq in Ha; subst; reflexivity).
      assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (destruct a; cbn in Ha; try discriminate; exact I).
      assert (Hrd : cluster_ready st p a (set_prog p r (rest ++ tail))) by (eapply CReadyRole; [exact Hpr | exact Hact]).
      destruct (cld_step_preserves cp P Hwf Hpok st p a (set_prog p r (rest ++ tail)) Hinv Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
      destruct (is_sc_step_meta r a st st1 Ha Hs1) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & Msq & M8 & Mnm & Mtc).
      specialize (Hnext st1 Hs1).
      assert (Hpr1 : set_prog p r (rest ++ tail) r = rest ++ tail) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st1 ks (set_prog p r (rest ++ tail)) tail Hnext Hrest Hpr1)
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & Nsq & N8).
      exists ((a, cluster_act_phase st a) :: tr2), st2, p2.
      split_and; try assumption; try congruence.
      + econstructor; [exact Hrd | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
      + intro q; rewrite Hp2; unfold set_prog; destruct (q =? r); reflexivity.
      + eapply same_queues_trans; [exact Msq | exact Nsq].
  Qed.

  (** ** 4. Init Phase to [lock_k_inv 0 true] *)

  Lemma cld_mbar_inits_step : forall k s_start count st ks p tail,
    k < 2 -> s_start + count <= R ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    p (cld_prod cp k) =
      flat_map (fun s => [ActMbarInit (cld_prod cp k) (cld_mfull cp k s) 1;
                          ActMbarInit (cld_prod cp k) (cld_mempty cp k s) (cld_empty_arrivals cp)])
               (seq s_start count) ++ tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks /\
      (forall q, p' q = set_prog p (cld_prod cp k) tail q) /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_unfenced st' = es_unfenced st /\
      same_queues st st' /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      (forall s0, s_start <= s0 < s_start + count ->
        (exists mb, es_mbars st' (cld_mfull cp k s0) = Some mb /\
          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = 1 /\
          mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
          mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists mb, es_mbars st' (cld_mempty cp k s0) = Some mb /\
          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = cld_empty_arrivals cp /\
          mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
          mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [])) /\
      (forall m, (forall s0, s_start <= s0 < s_start + count -> m <> cld_mfull cp k s0 /\ m <> cld_mempty cp k s0) ->
        es_mbars st' m = es_mbars st m).
  Proof.
    intros k s_start count; revert s_start; induction count as [|cnt IH]; intros s_start st ks p tail Hk Hle Hinv Hks Hpr.
    - cbn [seq flat_map app] in Hpr; exists [], st, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl; try lia.
      intro q; unfold set_prog; destruct (Nat.eqb_spec q (cld_prod cp k)) as [-> |]; [exact Hpr | reflexivity].
    - cbn [seq flat_map app] in Hpr.
      set (pr := cld_prod cp k) in *.
      set (a1 := ActMbarInit pr (cld_mfull cp k s_start) 1).
      set (a2 := ActMbarInit pr (cld_mempty cp k s_start) (cld_empty_arrivals cp)).
      set (rest1 := flat_map (fun s => [ActMbarInit pr (cld_mfull cp k s) 1;
                                        ActMbarInit pr (cld_mempty cp k s) (cld_empty_arrivals cp)]) (seq (S s_start) cnt) ++ tail).
      (* Step 1: init mfull *)
      assert (Hrd1 : cluster_ready st p a1 (set_prog p pr (a2 :: rest1))) by (eapply CReadyRole; [exact Hpr | reflexivity]).
      destruct (cld_step_preserves cp P Hwf Hpok st p a1 _ Hinv Hrd1) as [Hne1 Hnext1].
      destruct (non_trywait_step_some st a1 I Hne1) as [st1 Hs1].
      assert (Hks1 : ks_ok st1 ks) by (exact (ks_ok_step st a1 st1 ks Hs1 Hks)).
      specialize (Hnext1 st1 Hs1).
      assert (Hm1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                    es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                    es_unfenced st1 = es_unfenced st /\
                    (exists mb, es_mbars st1 (cld_mfull cp k s_start) = Some mb /\
                      mb_init_role mb = pr /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\
                      mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                    (forall m, m <> cld_mfull cp k s_start -> es_mbars st1 m = es_mbars st m)).
      { unfold epoch_step in Hs1; destruct (act_wf st a1); [|discriminate]; unfold a1 in Hs1; cbn [epoch_step_core] in Hs1.
        destruct (es_mbars st (cld_mfull cp k s_start)); [discriminate|]; injection Hs1 as <-.
        repeat split; try reflexivity.
        - eexists; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; repeat split; reflexivity.
        - intros m Hne; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity. }
      destruct Hm1 as (A1 & A2 & A3 & A4 & A5 & Amf & Amo1).
      (* Step 2: init mempty *)
      set (p1 := set_prog p pr (a2 :: rest1)).
      assert (Hpr1 : p1 pr = a2 :: rest1) by (unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd2 : cluster_ready st1 p1 a2 (set_prog p1 pr rest1)) by (eapply CReadyRole; [exact Hpr1 | reflexivity]).
      destruct (cld_step_preserves cp P Hwf Hpok st1 p1 a2 _ Hnext1 Hrd2) as [Hne2 Hnext2].
      destruct (non_trywait_step_some st1 a2 I Hne2) as [st2 Hs2].
      assert (Hks2 : ks_ok st2 ks) by (exact (ks_ok_step st1 a2 st2 ks Hs2 Hks1)).
      specialize (Hnext2 st2 Hs2).
      assert (Hm2 : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                    es_role_threads st2 = es_role_threads st1 /\ es_slots st2 = es_slots st1 /\
                    es_unfenced st2 = es_unfenced st1 /\
                    (exists mb, es_mbars st2 (cld_mempty cp k s_start) = Some mb /\
                      mb_init_role mb = pr /\ mb_init_arrivals mb = cld_empty_arrivals cp /\ mb_phase mb = 0 /\
                      mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                    (forall m, m <> cld_mempty cp k s_start -> es_mbars st2 m = es_mbars st1 m)).
      { unfold epoch_step in Hs2; destruct (act_wf st1 a2); [|discriminate]; unfold a2 in Hs2; cbn [epoch_step_core] in Hs2.
        repeat match type of Hs2 with (if ?b then _ else _) = _ => destruct b; try discriminate | match ?x with _ => _ end = _ => destruct x; try discriminate end; injection Hs2 as <-.
        repeat split; try reflexivity.
        - eexists; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; repeat split; reflexivity.
        - intros m Hne; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity. }
      destruct Hm2 as (B1 & B2 & B3 & B4 & B5 & Ame & Amo2).
      assert (Hpr2 : set_prog p1 pr rest1 pr = rest1) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH (S s_start) st2 ks (set_prog p1 pr rest1) tail Hk ltac:(lia) Hnext2 Hks2 Hpr2)
        as (tr3 & st3 & p3 & Hck3 & Hinv3 & Hks3 & Hp3 & C1 & C2 & C3 & C4 & C5 & Csq & Cown & Cmb & Coth).
      exists ((a1, cluster_act_phase st a1) :: (a2, cluster_act_phase st1 a2) :: tr3), st3, p3.
      split_and; try assumption; try congruence.
      + econstructor; [exact Hrd1 | exact Hs1 | reflexivity |].
        econstructor; [exact Hrd2 | exact Hs2 | reflexivity | exact Hck3].
      + intro q; rewrite Hp3; unfold p1, set_prog; destruct (q =? pr); reflexivity.
      + eapply same_queues_trans; [eapply step_same_queues; [| exact Hs1]; exact I|];
          eapply same_queues_trans; [eapply step_same_queues; [| exact Hs2]; exact I | exact Csq].
      + intro q; pose proof (epoch_step_own_epoch_mono st a1 st1 q Hs1);
          pose proof (epoch_step_own_epoch_mono st1 a2 st2 q Hs2); pose proof (Cown q); lia.
      + intros s0 Hs0; destruct (Nat.eqb_spec s0 s_start) as [-> | Hne].
        * split.
          -- rewrite Coth by (intros s1 Hs1'; split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia).
             rewrite Amo2 by (unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia); exact Amf.
          -- rewrite Coth by (intros s1 Hs1'; split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia); exact Ame.
        * apply Cmb; lia.
      + intros m Hm; rewrite Coth by (intros s1 Hs1'; apply Hm; lia).
        rewrite Amo2 by (exact (proj2 (Hm s_start ltac:(lia)))).
        rewrite Amo1 by (exact (proj1 (Hm s_start ltac:(lia)))); reflexivity.
  Qed.

  (** Run [cldp_init_sc] for roles [0 .. lr_cnt - 1] of CTA [k]. *)
  Lemma cld_init_sc_roles : forall k lr_cnt st ks p,
    k < 2 -> lr_cnt <= cld_n_cons cp ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    (forall c, c < lr_cnt -> p (cld_role cp k c) = cldp_init_sc P k c ++ [cld_bar0 cp k; csync L] ++ cld_cons_body cp P k c ++ [csync L]) ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks /\
      (forall c, c < lr_cnt -> p' (cld_role cp k c) = [cld_bar0 cp k; csync L] ++ cld_cons_body cp P k c ++ [csync L]) /\
      (forall r, (forall c, c < lr_cnt -> r <> cld_role cp k c) -> p' r = p r) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\ es_unfenced st' = es_unfenced st /\
      same_queues st st' /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros k lr_cnt; induction lr_cnt as [|cnt IH]; intros st ks p Hk Hle Hinv Hks Hpr.
    - exists [], st, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl; intros; lia.
    - destruct (IH st ks p Hk ltac:(lia) Hinv Hks (fun c Hc => Hpr c ltac:(lia)))
        as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hpo1 & M1 & M2 & M3 & M4 & M5 & M6 & Msq & M7).
      assert (Hprc : p1 (cld_role cp k cnt) = cldp_init_sc P k cnt ++ ([cld_bar0 cp k; csync L] ++ cld_cons_body cp P k cnt ++ [csync L])).
      { rewrite Hpo1 by (intros c Hc; unfold cld_role; lia); apply Hpr; lia. }
      pose proof (cldp_Hinit_sc cp P Hpok k cnt Hk ltac:(unfold cld_n_roles_cta; lia)) as Hsc.
      destruct (cksched_sc_list (cld_role cp k cnt) (cldp_init_sc P k cnt) st1 ks p1 _ Hinv1 Hsc Hprc)
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & N4 & N5 & _ & N7 & Nsq & N8).
      exists (tr1 ++ tr2), st2, p2; split_and; try assumption; try congruence.
      + eapply cksched_trans; [exact Hck1 | exact Hck2].
      + apply (ks_ok_lift_state st1 st2 ks); [intro q; rewrite N8; lia | intro m; unfold phase_of; rewrite N5; lia | exact N1 | exact Hks1].
      + intros c Hc; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec (cld_role cp k c) (cld_role cp k cnt)) as [Heq | Hne].
        * assert (c = cnt) by (unfold cld_role in Heq; lia); subst; reflexivity.
        * apply Hp1; assert (c <> cnt) by (intro; subst; apply Hne; reflexivity); lia.
      + intros r Hr; rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr cnt ltac:(lia)));
          apply Hpo1; intros c Hc; apply Hr; lia.
      + eapply same_queues_trans; [exact Msq | exact Nsq].
  Qed.

  (** Run all init actions for one CTA [k]: init_sc, mbar_inits, fence_mbar_init, bar0. *)
  Lemma cld_init_cta : forall k st ks p,
    k < 2 ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    (forall lr, lr < n -> p (cld_role cp k lr) = cld_role_list cp P k lr) ->
    (forall s0, s0 < R -> kn_init ks (cld_mfull cp k s0) = None /\ kn_init ks (cld_mempty cp k s0) = None) ->
    (forall m mb, es_mbars st m = Some mb -> mb_init_role mb <> cld_prod cp k) ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall lr, lr < n -> p' (cld_role cp k lr) = csync L :: cld_role_body cp P k lr ++ [csync L]) /\
      (forall r, (forall lr, lr < n -> r <> cld_role cp k lr) -> p' r = p r) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_unfenced st' = es_unfenced st /\
      same_queues st st' /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      (forall s0, s0 < R ->
        (exists mb, es_mbars st' (cld_mfull cp k s0) = Some mb /\
          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists mb, es_mbars st' (cld_mempty cp k s0) = Some mb /\
          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = cld_empty_arrivals cp /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists e f, kn_init ks' (cld_mfull cp k s0) = Some (cld_prod cp k, e, f) /\
          e <= count_of (kn_lead ks' (cld_prod cp k)) (FAcc (cld_prod cp k)) /\
          f <= count_of (kn_lead ks' (cld_prod cp k)) (FFence (cld_prod cp k))) /\
        (exists e f, kn_init ks' (cld_mempty cp k s0) = Some (cld_prod cp k, e, f) /\
          e <= count_of (kn_lead ks' (cld_prod cp k)) (FAcc (cld_prod cp k)) /\
          f <= count_of (kn_lead ks' (cld_prod cp k)) (FFence (cld_prod cp k)))) /\
      (forall m, (forall s0, s0 < R -> m <> cld_mfull cp k s0 /\ m <> cld_mempty cp k s0) ->
        es_mbars st' m = es_mbars st m /\ kn_init ks' m = kn_init ks m) /\
      (forall m, kn_rf ks' m = kn_rf ks m) /\
      (forall q, (forall lr, lr < n -> q <> cld_role cp k lr) ->
        kn_all ks' q = kn_all ks q /\ kn_lead ks' q = kn_lead ks q) /\
      (kn_env ks' = kn_env ks).
  Proof.
    intros k st ks p Hk Hinv Hks Hpr Hkni Hmbni.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    (* Step 1: producer init_sc *)
    assert (Hprod_p : p (cld_prod cp k) = cldp_init_sc P k (cld_n_cons cp) ++
        (cld_mbar_init_acts cp k ++ [cld_bar0 cp k; csync L] ++ cld_prod_body cp P k ++ [csync L])).
    { unfold cld_prod; rewrite Hpr by (unfold n, cld_n_roles_cta; lia); unfold cld_role_list, cld_role_init, cld_role_body.
      rewrite Nat.eqb_refl, Nat.ltb_irrefl, (cldp_Htail_post_nil cp P Hpok k (cld_n_cons cp) Hk ltac:(unfold cld_n_roles_cta; lia)), app_nil_r.
      repeat rewrite <- app_assoc; reflexivity. }
    pose proof (cldp_Hinit_sc cp P Hpok k (cld_n_cons cp) Hk ltac:(unfold cld_n_roles_cta; lia)) as Hsc_p.
    destruct (cksched_sc_list (cld_prod cp k) _ st ks p _ Hinv Hsc_p Hprod_p)
      as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hp1 & A1 & A2 & A3 & A4 & A5 & _ & A6 & Asq & A7).
    assert (Hks1 : ks_ok st1 ks) by (apply (ks_ok_lift_state st st1 ks); [intro q; rewrite A7; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* Step 2: producer mbar_inits *)
    assert (Hp1_prod : p1 (cld_prod cp k) =
        flat_map (fun s => [ActMbarInit (cld_prod cp k) (cld_mfull cp k s) 1;
                            ActMbarInit (cld_prod cp k) (cld_mempty cp k s) (cld_empty_arrivals cp)]) (seq 0 R) ++
        (ActFenceMbarInit (cld_prod cp k) :: [cld_bar0 cp k; csync L] ++ cld_prod_body cp P k ++ [csync L])).
    { rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; unfold cld_mbar_init_acts; repeat rewrite <- app_assoc; reflexivity. }
    destruct (cld_mbar_inits_step k 0 R st1 ks p1 _ Hk ltac:(lia) Hinv1 Hks1 Hp1_prod)
      as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & B1 & B2 & B3 & B4 & B5 & Bsq & Bown & Bmb & Both).
    (* Step 3: producer ActFenceMbarInit *)
    set (af := ActFenceMbarInit (cld_prod cp k)).
    set (ptail := [cld_bar0 cp k; csync L] ++ cld_prod_body cp P k ++ [csync L]).
    assert (Hp2_prod : p2 (cld_prod cp k) = af :: ptail) by (rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd_f : cluster_ready st2 p2 af (set_prog p2 (cld_prod cp k) ptail)) by (eapply CReadyRole; [exact Hp2_prod | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st2 p2 af _ Hinv2 Hrd_f) as [Hne_f Hnext_f].
    destruct (non_trywait_step_some st2 af I Hne_f) as [st3 Hs3].
    set (ks3 := cluster_teach_mc st2 st3 ks af).
    assert (Hks3 : ks_ok st3 ks3) by (exact (ks_ok_step st2 af st3 ks Hs3 Hks2)).
    specialize (Hnext_f st3 Hs3).
    assert (Hf_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                      es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                      es_unfenced st3 = es_unfenced st2 /\
                      (forall q, own_epoch st3 q = own_epoch st2 q) /\
                      (forall s0, s0 < R ->
                        (exists mb, es_mbars st3 (cld_mfull cp k s0) = Some mb /\
                          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
                          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                        (exists mb, es_mbars st3 (cld_mempty cp k s0) = Some mb /\
                          mb_init_role mb = cld_prod cp k /\ mb_init_arrivals mb = cld_empty_arrivals cp /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
                          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [])) /\
                      (forall m, (forall s0, s0 < R -> m <> cld_mfull cp k s0 /\ m <> cld_mempty cp k s0) ->
                        es_mbars st3 m = es_mbars st2 m)).
    { unfold epoch_step in Hs3; destruct (act_wf st2 af); [|discriminate]; unfold af in Hs3; cbn [epoch_step_core] in Hs3.
      injection Hs3 as <-; split_and; try reflexivity.
      - intros s0 Hs0; destruct (Bmb s0 ltac:(lia)) as [(mbf & Ef & Er & Eia & Ep & Ea & Etx & Ei & Ec & Eps) (mbe & Ee & Eer & Eeia & Eep & Eea & Eetx & Eei & Eec & Eeps)].
        split; cbn [es_mbars]; [rewrite Ef, Er, Nat.eqb_refl; eexists; split_and; try reflexivity; assumption
                               |rewrite Ee, Eer, Nat.eqb_refl; eexists; split_and; try reflexivity; assumption].
      - intros m Hm; cbn [es_mbars]; destruct (es_mbars st2 m) as [mb|] eqn:Em; [|reflexivity].
        assert (Hst_m : es_mbars st m = Some mb) by (rewrite <- A5, <- (Both m (fun s0 Hs0 => Hm s0 ltac:(lia))); exact Em).
        rewrite (proj2 (Nat.eqb_neq _ _) (Hmbni m mb Hst_m)); reflexivity. }
    destruct Hf_meta as (C1 & C2 & C3 & C4 & C5 & Cown & Cmb & Coth).
    (* Step 4: consumers init_sc *)
    set (p3 := set_prog p2 (cld_prod cp k) ptail).
    assert (Hp3_cons : forall c, c < cld_n_cons cp -> p3 (cld_role cp k c) = cldp_init_sc P k c ++ [cld_bar0 cp k; csync L] ++ cld_cons_body cp P k c ++ [csync L]).
    { intros c Hc; unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); rewrite Hp2;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); rewrite Hp1;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); rewrite Hpr by (unfold n, cld_n_roles_cta; lia).
      unfold cld_role_list, cld_role_init, cld_role_body.
      rewrite (proj2 (Nat.eqb_neq c (cld_n_cons cp)) ltac:(lia)), (proj2 (Nat.ltb_lt c (cld_n_cons cp)) Hc),
        (cldp_Htail_post_nil cp P Hpok k c Hk ltac:(unfold cld_n_roles_cta; lia)), app_nil_r; cbn [app];
        repeat rewrite <- app_assoc; reflexivity. }
    destruct (cld_init_sc_roles k (cld_n_cons cp) st3 ks3 p3 Hk ltac:(lia) Hnext_f Hks3 Hp3_cons)
      as (tr4 & st4 & p4 & Hck4 & Hinv4 & Hks4 & Hp4_c & Hp4_o & D1 & D2 & D3 & D4 & D5 & D6 & Dsq & D7).
    (* Step 5: CTA bar0 *)
    assert (Hp4_bar : forall r0, In r0 (cld_cta_roles cp k) ->
        exists rest, p4 r0 = cld_bar0 cp k :: rest /\
          (forall lr, lr < n -> r0 = cld_role cp k lr -> rest = csync L :: cld_role_body cp P k lr ++ [csync L])).
    { intros r0 Hin; unfold cld_cta_roles in Hin; apply in_map_iff in Hin as (lr & <- & Hlr); apply in_seq in Hlr.
      destruct (Nat.lt_ge_cases lr (cld_n_cons cp)) as [Hlt | Hge].
      - exists (csync L :: cld_cons_body cp P k lr ++ [csync L]); split; [apply Hp4_c; exact Hlt|].
        intros lr' Hlr' Heq; assert (lr = lr') by (unfold cld_role in Heq; lia); subst; unfold cld_role_body; rewrite (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity.
      - assert (Hlr_eq : lr = cld_n_cons cp) by (unfold cld_n_roles_cta in *; lia); subst lr.
        exists (csync L :: cld_prod_body cp P k ++ [csync L]); split.
        + rewrite Hp4_o by (intros c Hc; unfold cld_role; lia); unfold p3, set_prog; unfold cld_prod; rewrite Nat.eqb_refl; reflexivity.
        + intros lr' Hlr' Heq; assert (cld_n_cons cp = lr') by (unfold cld_role in Heq; lia); subst; unfold cld_role_body; rewrite Nat.ltb_irrefl; reflexivity. }
    assert (Hrd_b : cluster_ready st4 p4 (cld_bar0 cp k) (pass_barrier p4 (cld_cta_roles cp k))).
    { unfold cld_bar0; apply CReadyBar; [unfold cld_cta_roles, cld_n_roles_cta; cbn; discriminate|].
      intros r0 Hin; destruct (Hp4_bar r0 Hin) as [rest [Hr _]]; exists rest; exact Hr. }
    destruct (cld_step_preserves cp P Hwf Hpok st4 p4 (cld_bar0 cp k) _ Hinv4 Hrd_b) as [Hne_b Hnext_b].
    destruct (non_trywait_step_some st4 (cld_bar0 cp k) I Hne_b) as [st5 Hs5].
    set (ks5 := cluster_teach_mc st4 st5 ks3 (cld_bar0 cp k)).
    assert (Hks5 : ks_ok st5 ks5) by (exact (ks_ok_step st4 (cld_bar0 cp k) st5 ks3 Hs5 Hks4)).
    specialize (Hnext_b st5 Hs5).
    assert (Hb_meta : es_n_roles st5 = es_n_roles st4 /\ es_n_slots st5 = es_n_slots st4 /\
                      es_role_threads st5 = es_role_threads st4 /\ es_slots st5 = es_slots st4 /\
                      es_mbars st5 = es_mbars st4 /\ es_unfenced st5 = es_unfenced st4).
    { unfold epoch_step in Hs5; destruct (act_wf st4 (cld_bar0 cp k)); [|discriminate]; unfold cld_bar0 in Hs5; cbn [epoch_step_core] in Hs5.
      destruct (cld_cta_roles cp k) as [|r0 rs] eqn:Ers; [discriminate|].
      destruct (bar_ok st4 _ _ _); [|discriminate]; injection Hs5 as <-.
      destruct (bar_sync_keeps_meta (bar_bind st4 (cld_bar cp k 0) (r0 :: rs) (cld_cta_threads cp)) (r0 :: rs) 0) as (M1 & M2 & M3 & M4 & M5 & _ & _ & M8 & _).
      unfold bar_bind in *; destruct (es_bars st4 (cld_bar cp k 0)); cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced upd_bar] in *; split_and; assumption. }
    destruct Hb_meta as (E1 & E2 & E3 & E4 & E5 & E6).
    exists (tr1 ++ tr2 ++ [(af, cluster_act_phase st2 af)] ++ tr4 ++ [(cld_bar0 cp k, cluster_act_phase st4 (cld_bar0 cp k))]),
           st5, ks5, (pass_barrier p4 (cld_cta_roles cp k)).
    split_and; try assumption; try congruence.
    - eapply cksched_trans; [exact Hck1|]; eapply cksched_trans; [exact Hck2|].
      eapply cksched_trans; [apply cksched_one; [exact Hrd_f | exact Hs3 | reflexivity]|].
      eapply cksched_trans; [exact Hck4|]; apply cksched_one; [exact Hrd_b | exact Hs5 | reflexivity].
    - intros lr Hlr; unfold pass_barrier;
        assert (Hin : In (cld_role cp k lr) (cld_cta_roles cp k)) by (unfold cld_cta_roles; apply in_map, in_seq; unfold n in Hlr; lia);
        rewrite (proj2 (nat_in_list_true_iff _ _) Hin); destruct (Hp4_bar _ Hin) as [rest [Hr1 Hr2]];
        rewrite Hr1; cbn [tl]; exact (Hr2 lr Hlr eq_refl).
    - intros r0 Hr0; unfold pass_barrier;
        assert (Hni : ~ In r0 (cld_cta_roles cp k)) by (intro Hin; unfold cld_cta_roles in Hin; apply in_map_iff in Hin as (lr & Heq & Hlr); apply in_seq in Hlr; exact (Hr0 lr ltac:(unfold n; lia) (eq_sym Heq)));
        rewrite (proj2 (nat_in_list_false_iff _ _) Hni), Hp4_o by (intros c Hc; apply Hr0; unfold n, cld_n_roles_cta; lia).
      unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod; apply Hr0; unfold n, cld_n_roles_cta; lia); rewrite Hp2;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod; apply Hr0; unfold n, cld_n_roles_cta; lia); rewrite Hp1;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod; apply Hr0; unfold n, cld_n_roles_cta; lia); reflexivity.
    - eapply same_queues_trans; [exact Asq|]; eapply same_queues_trans; [exact Bsq|];
        eapply same_queues_trans; [eapply step_same_queues; [| exact Hs3]; exact I|];
        eapply same_queues_trans; [exact Dsq|]; eapply step_same_queues; [| exact Hs5]; exact I.
    - intro q; pose proof (epoch_step_own_epoch_mono st4 (cld_bar0 cp k) st5 q Hs5);
        rewrite D7, Cown in H; pose proof (Bown q); rewrite A7 in H0; lia.
    - intros s0 Hs0; destruct (Cmb s0 Hs0) as [Hmf Hme]; split_and;
        try (rewrite E5, D5; exact Hmf); try (rewrite E5, D5; exact Hme).
      + exists (own_epoch st2 (cld_prod cp k)), (S (kn_fence ks (cld_prod cp k))).
        destruct (Bmb s0 ltac:(lia)) as [(mbf & Emf & Erf & _) _].
        split_and.
        * unfold ks5, ks3, af, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init].
          rewrite (proj1 (Hkni s0 Hs0)), Emf, Erf, Nat.eqb_refl; reflexivity.
        * unfold ks5, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead].
          assert (Hin_p : In (cld_prod cp k) (cld_cta_roles cp k)) by (unfold cld_prod, cld_cta_roles; apply in_map, in_seq; unfold cld_n_roles_cta; lia).
          rewrite (proj2 (nat_in_list_true_iff _ _) Hin_p).
          eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp k) _ Hin_p)].
          eapply Nat.le_trans; [|apply count_of_role_gives_acc]; rewrite D7, Cown; lia.
        * unfold ks5, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead].
          assert (Hin_p : In (cld_prod cp k) (cld_cta_roles cp k)) by (unfold cld_prod, cld_cta_roles; apply in_map, in_seq; unfold cld_n_roles_cta; lia).
          rewrite (proj2 (nat_in_list_true_iff _ _) Hin_p).
          eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp k) _ Hin_p)].
          eapply Nat.le_trans; [|apply count_of_role_gives_fence]; unfold ks3, af; cbn [cluster_teach_mc cluster_teach teach set_fence kn_fence]; unfold upd; rewrite Nat.eqb_refl; lia.
      + exists (own_epoch st2 (cld_prod cp k)), (S (kn_fence ks (cld_prod cp k))).
        destruct (Bmb s0 ltac:(lia)) as [_ (mbe & Eme & Ere & _)].
        split_and.
        * unfold ks5, ks3, af, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init].
          rewrite (proj2 (Hkni s0 Hs0)), Eme, Ere, Nat.eqb_refl; reflexivity.
        * unfold ks5, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead].
          assert (Hin_p : In (cld_prod cp k) (cld_cta_roles cp k)) by (unfold cld_prod, cld_cta_roles; apply in_map, in_seq; unfold cld_n_roles_cta; lia).
          rewrite (proj2 (nat_in_list_true_iff _ _) Hin_p).
          eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp k) _ Hin_p)].
          eapply Nat.le_trans; [|apply count_of_role_gives_acc]; rewrite D7, Cown; lia.
        * unfold ks5, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead].
          assert (Hin_p : In (cld_prod cp k) (cld_cta_roles cp k)) by (unfold cld_prod, cld_cta_roles; apply in_map, in_seq; unfold cld_n_roles_cta; lia).
          rewrite (proj2 (nat_in_list_true_iff _ _) Hin_p).
          eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp k) _ Hin_p)].
          eapply Nat.le_trans; [|apply count_of_role_gives_fence]; unfold ks3, af; cbn [cluster_teach_mc cluster_teach teach set_fence kn_fence]; unfold upd; rewrite Nat.eqb_refl; lia.
    - intros m Hm; split; [rewrite E5, D5, Coth, Both, A5 by (intros s0 Hs0; apply Hm; lia); reflexivity|].
      unfold ks5, ks3, af, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init].
      destruct (kn_init ks m); [reflexivity|].
      rewrite Both, A5 by (intros s0 Hs0; apply Hm; lia); destruct (es_mbars st m) as [mb|] eqn:Em; [|reflexivity].
      rewrite (proj2 (Nat.eqb_neq _ _) (Hmbni m mb Em)); reflexivity.
    - intro m; unfold ks5, ks3, af, cld_bar0; reflexivity.
    - intros q Hq; unfold ks5, cld_bar0; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead].
      assert (Hni : ~ In q (cld_cta_roles cp k)) by (intro Hin; unfold cld_cta_roles in Hin; apply in_map_iff in Hin as (lr & Heq & Hlr); apply in_seq in Hlr; exact (Hq lr ltac:(unfold n; lia) (eq_sym Heq))).
      rewrite (proj2 (nat_in_list_false_iff _ _) Hni); split; reflexivity.
    - unfold ks5, ks3, af, cld_bar0; reflexivity.
  Qed.

  (** Run all roles' pre-tile scalar lists ([cldp_prod_pre], [cldp_cons_pre]) after init [csync]. *)
  Definition prod_from_tile (k t : nat) : list epoch_action :=
    flat_map (fun t' =>
      cldp_prod_tile_pre P k t' ++
      flat_map (fun ck' => cld_prod_chunk_acts cp P k t' ck') (seq 0 C)) (seq t (T - t)) ++ [csync L].

  Definition cons_from_tile (k c t : nat) : list epoch_action :=
    flat_map (fun t' =>
      cldp_cons_tile_pre P k c t' ++
      flat_map (fun ck' => cld_cons_chunk_acts cp P k c t' ck') (seq 0 C) ++
      flat_map (cld_epi_item_acts cp k c) (cldp_cons_tile_epi P k c t')) (seq t (T - t)) ++ [csync L].

  Lemma cld_init_to_lock0 :
    exists tr st ks p,
      cksched (cld_st0 cp) kstate0 (cld_progs cp P) tr st ks p /\
      cld_inv cp P st p /\
      lock_k_inv 0 true (fun _ _ _ => true) st ks /\
      (forall k, k < 2 -> p (cld_prod cp k) = prod_from_tile k 0) /\
      (forall k c, k < 2 -> c < cld_n_cons cp -> p (cld_role cp k c) = cons_from_tile k c 0) /\
      (forall r, 2 * n <= r -> p r = []).
  Proof.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (cld_inv_init cp P Hwf Hpok) as Hinv0.
    pose proof (ks_ok_init (cld_st0 cp)) as Hks0.
    assert (Hprogs0 : forall k lr, k < 2 -> lr < n -> cld_progs cp P (cld_role cp k lr) = cld_role_list cp P k lr).
    { intros k lr Hk Hlr; unfold cld_progs, progs_of_lists, cld_role_lists.
      set (f := fun r => cld_role_list cp P (r / cld_n_roles_cta cp) (r mod cld_n_roles_cta cp)).
      rewrite (nth_indep _ _ (f 0)) by (rewrite length_map, length_seq; unfold cld_role, n in *; nia).
      rewrite map_nth, seq_nth by (unfold cld_role, n in *; nia); cbn [Nat.add].
      unfold f, cld_role; rewrite div_shift, mod_shift by (unfold n in *; lia); reflexivity. }
    (* CTA 0 init *)
    destruct (cld_init_cta 0 (cld_st0 cp) kstate0 (cld_progs cp P) ltac:(lia) Hinv0 Hks0
                (fun lr Hlr => Hprogs0 0 lr ltac:(lia) Hlr)
                (fun s0 _ => conj eq_refl eq_refl)
                (fun m mb Em => ltac:(cbn in Em; discriminate)))
      as (tr0 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1_0 & Hp1_o & A1 & A2 & A3 & A4 & A5 & Asq0 & Aown & Amb0 & Aoth0 & Arf1 & Akl1 & Aenv1).
    (* CTA 1 init *)
    assert (Hp1_1 : forall lr, lr < n -> p1 (cld_role cp 1 lr) = cld_role_list cp P 1 lr).
    { intros lr Hlr; rewrite Hp1_o by (intros lr0 Hlr0; unfold cld_role, n in *; lia); exact (Hprogs0 1 lr ltac:(lia) Hlr). }
    assert (Hkni1 : forall s0, s0 < R -> kn_init ks1 (cld_mfull cp 1 s0) = None /\ kn_init ks1 (cld_mempty cp 1 s0) = None).
    { intros s0 Hs0; split; [exact (proj2 (Aoth0 (cld_mfull cp 1 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia)))
                            |exact (proj2 (Aoth0 (cld_mempty cp 1 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia)))]. }
    assert (Hmbni1 : forall m mb, es_mbars st1 m = Some mb -> mb_init_role mb <> cld_prod cp 1).
    { intros m mb Em; destruct (Nat.lt_ge_cases m M_) as [Hlt | Hge].
      - destruct (Nat.lt_ge_cases m R) as [Hlr | Hgr].
        + destruct (Amb0 m Hlr) as [(mb' & Em' & Er' & _) _].
          replace (cld_mfull cp 0 m) with m in Em' by (unfold cld_mfull; lia).
          rewrite Em in Em'; injection Em' as <-; rewrite Er'; unfold cld_prod, cld_role; lia.
        + destruct (Amb0 (m - R) ltac:(unfold M_, R, cld_n_mbars_cta in *; lia)) as [_ [(mb' & Em' & Er' & _) _]].
          replace (cld_mempty cp 0 (m - R)) with m in Em' by (unfold cld_mempty; fold R; lia).
          rewrite Em in Em'; injection Em' as <-; rewrite Er'; unfold cld_prod, cld_role; lia.
      - rewrite (proj1 (Aoth0 m ltac:(intros s0 Hs0; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))) in Em; cbn in Em; discriminate. }
    destruct (cld_init_cta 1 st1 ks1 p1 ltac:(lia) Hinv1 Hks1 Hp1_1 Hkni1 Hmbni1)
      as (tr1 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2_1 & Hp2_o & B1 & B2 & B3 & B4 & B5 & Bsq1 & Bown & Amb1 & Aoth1 & Arf2 & Akl2 & Aenv2).
    (* Opening csync L *)
    assert (Hp2_all : forall r, r < 2 * n -> p2 r = csync L :: cld_role_body cp P (r / n) (r mod n) ++ [csync L]).
    { intros r Hr; destruct (Nat.lt_ge_cases r n) as [Hlt | Hge].
      - rewrite Nat.div_small, Nat.mod_small by exact Hlt.
        rewrite Hp2_o by (intros lr Hlr; unfold cld_role, n in *; lia).
        replace r with (cld_role cp 0 r) at 1 by (unfold cld_role; lia); apply Hp1_0; exact Hlt.
      - assert (Hd : r / n = 1) by (replace r with (1 * n + (r - n)) by lia; apply div_shift; lia).
        assert (Hm : r mod n = r - n) by (replace r with (1 * n + (r - n)) at 1 by lia; apply mod_shift; lia).
        rewrite Hd, Hm; replace r with (cld_role cp 1 (r - n)) at 1 by (unfold cld_role; lia); apply Hp2_1; lia. }
    assert (Hrd_cs : cluster_ready st2 p2 (csync L) (pass_barrier p2 (PtxClusterWf.all_roles L))).
    { unfold csync; apply CReadyCluster; [unfold PtxClusterWf.all_roles, L; cbn [cl_n cld_layout]; fold n; replace (2 * n) with (S (2 * n - 1)) by lia; cbn; discriminate|].
      intros r Hin; unfold PtxClusterWf.all_roles in Hin; apply in_seq in Hin; unfold L in Hin; cbn [cl_n cld_layout] in Hin;
        eexists; apply Hp2_all; fold n in Hin; lia. }
    destruct (cld_step_preserves cp P Hwf Hpok st2 p2 (csync L) _ Hinv2 Hrd_cs) as [Hne_cs Hnext_cs].
    destruct (non_trywait_step_some st2 (csync L) I Hne_cs) as [st3 Hs3].
    set (ks3 := cluster_teach_mc st2 st3 ks2 (csync L)).
    assert (Hks3 : ks_ok st3 ks3) by (exact (ks_ok_step st2 (csync L) st3 ks2 Hs3 Hks2)).
    specialize (Hnext_cs st3 Hs3).
    assert (Hcs_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                       es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                       es_mbars st3 = es_mbars st2 /\ es_unfenced st3 = es_unfenced st2).
    { unfold epoch_step in Hs3; destruct (act_wf st2 (csync L)); [|discriminate]; unfold csync in Hs3; cbn [epoch_step_core] in Hs3.
      destruct (PtxClusterWf.all_roles L) as [|r0 rs] eqn:Ers; [discriminate|].
      destruct (tma_quiet st2); [|discriminate]; injection Hs3 as <-.
      destruct (bar_sync_keeps_meta st2 (r0 :: rs) 0) as (M1 & M2 & M3 & M4 & M5 & _ & _ & M8 & _); split_and; assumption. }
    destruct Hcs_meta as (C1 & C2 & C3 & C4 & C5 & C6).
    set (p3 := pass_barrier p2 (PtxClusterWf.all_roles L)).
    (* Now run cldp_prod_pre for k=0, 1 and cldp_cons_pre for (k, c)! *)
    assert (Hp3_prod : forall k, k < 2 -> p3 (cld_prod cp k) = cldp_prod_pre P k ++ prod_from_tile k 0).
    { intros k Hk; unfold p3, pass_barrier;
        assert (Hin : In (cld_prod cp k) (PtxClusterWf.all_roles L)) by (unfold PtxClusterWf.all_roles; apply in_seq; unfold L, cld_prod, cld_role; cbn [cl_n cld_layout]; unfold cld_n_roles_cta; nia);
        rewrite (proj2 (nat_in_list_true_iff _ _) Hin), Hp2_all by (unfold cld_prod, cld_role, n, cld_n_roles_cta in *; nia);
        cbn [tl]; unfold cld_prod, cld_role; rewrite div_shift, mod_shift by (unfold n, cld_n_roles_cta in *; lia);
        unfold cld_role_body; rewrite Nat.ltb_irrefl; unfold cld_prod_body, prod_from_tile; rewrite Nat.sub_0_r, <- app_assoc; reflexivity. }
    assert (Hp3_cons : forall k c, k < 2 -> c < cld_n_cons cp -> p3 (cld_role cp k c) = cldp_cons_pre P k c ++ cons_from_tile k c 0).
    { intros k c Hk Hc; unfold p3, pass_barrier;
        assert (Hin : In (cld_role cp k c) (PtxClusterWf.all_roles L)) by (unfold PtxClusterWf.all_roles; apply in_seq; unfold L, cld_role; cbn [cl_n cld_layout]; unfold cld_n_roles_cta; nia);
        rewrite (proj2 (nat_in_list_true_iff _ _) Hin), Hp2_all by (unfold cld_role, n, cld_n_roles_cta in *; nia);
        cbn [tl]; unfold cld_role; rewrite div_shift, mod_shift by (unfold n, cld_n_roles_cta in *; lia);
        unfold cld_role_body; rewrite (proj2 (Nat.ltb_lt _ _) Hc); unfold cld_cons_body, cons_from_tile; rewrite Nat.sub_0_r, <- app_assoc; reflexivity. }
    assert (Hp3_oob : forall r, 2 * n <= r -> p3 r = []).
    { intros r Hr; unfold p3, pass_barrier;
        rewrite (proj2 (nat_in_list_false_iff _ _)) by (unfold PtxClusterWf.all_roles; intro Hin; apply in_seq in Hin; unfold L in Hin; cbn [cl_n cld_layout] in Hin; fold n in Hin; lia).
      rewrite Hp2_o by (intros lr Hlr; unfold cld_role, n in *; lia); rewrite Hp1_o by (intros lr Hlr; unfold cld_role, n in *; lia).
      unfold cld_progs, progs_of_lists, cld_role_lists; rewrite nth_overflow by (rewrite length_map, length_seq; unfold n in *; lia); reflexivity. }
    (* Run producer pre for k=0, then k=1 *)
    destruct (cksched_sc_list (cld_prod cp 0) (cldp_prod_pre P 0) st3 ks3 p3 (prod_from_tile 0 0) Hnext_cs (cldp_Hprod_pre cp P Hpok 0 ltac:(lia)) (Hp3_prod 0 ltac:(lia)))
      as (trp0 & st4 & p4 & Hckp0 & Hinv4 & Hp4 & D1 & D2 & D3 & D4 & D5 & _ & D6 & Dsq & D7).
    assert (Hp4_p1 : p4 (cld_prod cp 1) = cldp_prod_pre P 1 ++ prod_from_tile 1 0).
    { rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); apply Hp3_prod; lia. }
    destruct (cksched_sc_list (cld_prod cp 1) (cldp_prod_pre P 1) st4 ks3 p4 (prod_from_tile 1 0) Hinv4 (cldp_Hprod_pre cp P Hpok 1 ltac:(lia)) Hp4_p1)
      as (trp1 & st5 & p5 & Hckp1 & Hinv5 & Hp5 & E1 & E2 & E3 & E4 & E5 & _ & E6 & Esq & E7).
    (* Helper to run cons_pre for all consumers in CTA k *)
    assert (Hrun_cons_pre : forall k cnt stx px, k < 2 -> cnt <= cld_n_cons cp -> cld_inv cp P stx px ->
      (forall c, c < cnt -> px (cld_role cp k c) = cldp_cons_pre P k c ++ cons_from_tile k c 0) ->
      exists trx stx' px', cksched stx ks3 px trx stx' ks3 px' /\ cld_inv cp P stx' px' /\
        (forall c, c < cnt -> px' (cld_role cp k c) = cons_from_tile k c 0) /\
        (forall r, (forall c, c < cnt -> r <> cld_role cp k c) -> px' r = px r) /\
        es_n_roles stx' = es_n_roles stx /\ es_role_threads stx' = es_role_threads stx /\
        es_slots stx' = es_slots stx /\ es_mbars stx' = es_mbars stx /\
        same_queues stx stx' /\
        (forall q, own_epoch stx' q = own_epoch stx q)).
    { intros k cnt; induction cnt as [|cnt IH]; intros stx px Hk Hle Hinx Hpx.
      - exists [], stx, px; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl; intros; lia.
      - destruct (IH stx px Hk ltac:(lia) Hinx (fun c Hc => Hpx c ltac:(lia))) as (tr_a & st_a & p_a & Hck_a & Hinv_a & Hp_a & Ho_a & Xa & Xrt & Xb & Xc & Xsq & Xd).
        assert (Hpc : p_a (cld_role cp k cnt) = cldp_cons_pre P k cnt ++ cons_from_tile k cnt 0)
          by (rewrite Ho_a by (intros c Hc; unfold cld_role; lia); apply Hpx; lia).
        destruct (cksched_sc_list (cld_role cp k cnt) _ st_a ks3 p_a _ Hinv_a (cldp_Hcons_pre cp P Hpok k cnt Hk ltac:(lia)) Hpc)
          as (tr_b & st_b & p_b & Hck_b & Hinv_b & Hp_b & Ya & _ & Yrt & Yb & Yc & _ & _ & Ysq & Yd).
        exists (tr_a ++ tr_b), st_b, p_b; split_and; try assumption; try congruence.
        + eapply cksched_trans; [exact Hck_a | exact Hck_b].
        + intros c Hc; rewrite Hp_b; unfold set_prog; destruct (Nat.eqb_spec (cld_role cp k c) (cld_role cp k cnt)) as [Heq | Hne];
            [assert (c = cnt) by (unfold cld_role in Heq; lia); subst; reflexivity
            |apply Hp_a; assert (c <> cnt) by (intro; subst; apply Hne; reflexivity); lia].
        + intros r Hr; rewrite Hp_b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr cnt ltac:(lia))); apply Ho_a; intros c Hc; apply Hr; lia.
        + eapply same_queues_trans; [exact Xsq | exact Ysq]. }
    assert (Hp5_c0 : forall c, c < cld_n_cons cp -> p5 (cld_role cp 0 c) = cldp_cons_pre P 0 c ++ cons_from_tile 0 c 0).
    { intros c Hc; rewrite Hp5; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); rewrite Hp4;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role; lia); apply Hp3_cons; lia. }
    destruct (Hrun_cons_pre 0 (cld_n_cons cp) st5 p5 ltac:(lia) ltac:(lia) Hinv5 Hp5_c0)
      as (trc0 & st6 & p6 & Hckc0 & Hinv6 & Hp6_c0 & Hp6_o & F1 & Frt & F2 & F3 & Fsq & F4).
    assert (Hp6_c1 : forall c, c < cld_n_cons cp -> p6 (cld_role cp 1 c) = cldp_cons_pre P 1 c ++ cons_from_tile 1 c 0).
    { intros c Hc; rewrite Hp6_o by (intros c0 Hc0; unfold cld_role, cld_n_roles_cta; lia).
      rewrite Hp5; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia); rewrite Hp4;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia); apply Hp3_cons; lia. }
    destruct (Hrun_cons_pre 1 (cld_n_cons cp) st6 p6 ltac:(lia) ltac:(lia) Hinv6 Hp6_c1)
      as (trc1 & st7 & p7 & Hckc1 & Hinv7 & Hp7_c1 & Hp7_o & G1 & Grt & G2 & G3 & Gsq & G4).
    assert (Hsq07 : same_queues (cld_st0 cp) st7).
    { eapply same_queues_trans; [exact Asq0|]; eapply same_queues_trans; [exact Bsq1|];
        eapply same_queues_trans; [eapply step_same_queues; [| exact Hs3]; exact I|];
        eapply same_queues_trans; [exact Dsq|]; eapply same_queues_trans; [exact Esq|];
        eapply same_queues_trans; [exact Fsq | exact Gsq]. }
    (* Build final lock_k_inv 0 true *)
    assert (Hst7_eq : es_n_roles st7 = es_n_roles st3 /\ es_role_threads st7 = es_role_threads st3 /\
                      es_slots st7 = es_slots st3 /\ es_mbars st7 = es_mbars st3 /\
                      (forall q, own_epoch st7 q = own_epoch st3 q))
      by (split_and; try congruence; intro q; rewrite G4, F4, E7, D7; reflexivity).
    destruct Hst7_eq as (S1 & Srt & S2 & S3 & S4).
    assert (Hks7 : ks_ok st7 ks3) by (apply (ks_ok_lift_state st3 st7 ks3); [intro q; rewrite S4; lia | intro m; unfold phase_of; rewrite S3; lia | exact S1 | exact Hks3]).
    exists (tr0 ++ tr1 ++ [(csync L, cluster_act_phase st2 (csync L))] ++ trp0 ++ trp1 ++ trc0 ++ trc1), st7, ks3, p7.
    split_and; try assumption.
    - eapply cksched_trans; [exact Hck1|]; eapply cksched_trans; [exact Hck2|].
      eapply cksched_trans; [apply cksched_one; [exact Hrd_cs | exact Hs3 | reflexivity]|].
      eapply cksched_trans; [exact Hckp0|]; eapply cksched_trans; [exact Hckp1|].
      eapply cksched_trans; [exact Hckc0 | exact Hckc1].
    - constructor; try exact Hks7.
      + (* lk_meta *)
        split; [rewrite S1, C1, B1, A1; reflexivity | rewrite Srt, C3, B3, A3; reflexivity].
      + (* lk_env_bound *)
        intros e v Hin; unfold ks3, csync in Hin; cbn [cluster_teach_mc cluster_teach teach set_kn kn_env] in Hin;
          rewrite Aenv2, Aenv1 in Hin; cbn in Hin; contradiction.
      + (* lk_inits *)
        intros k0 s0 Hk0 Hs0; destruct k0 as [|[|?]]; try lia.
        * destruct (Amb0 s0 Hs0) as (_ & _ & (ef & ff & Hef & _) & (ee & fe & Hee & _)).
          pose proof (proj2 (Aoth1 (cld_mfull cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))) as Hmf1.
          pose proof (proj2 (Aoth1 (cld_mempty cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))) as Hme1.
          split; [exists ef, ff; unfold ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_init]; rewrite Hmf1; exact Hef
                 |exists ee, fe; unfold ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_init]; rewrite Hme1; exact Hee].
        * destruct (Amb1 s0 Hs0) as (_ & _ & (ef & ff & Hef & _) & (ee & fe & Hee & _)).
          split; [exists ef, ff; unfold ks3, csync; exact Hef | exists ee, fe; unfold ks3, csync; exact Hee].
      + (* lk_all_mbar *)
        intros r Hr;
          assert (Hin_r : In r (PtxClusterWf.all_roles L)) by (unfold PtxClusterWf.all_roles; apply in_seq; unfold L; cbn [cl_n cld_layout]; fold n; lia);
          assert (Hmk : all_mbars_known ks3 (fold_left (fun k0 q => know_join (role_gives st2 ks2 q) k0) (PtxClusterWf.all_roles L) [])).
        { intros k0 s0 Hk0 Hs0;
            assert (Hin_p : In (cld_prod cp k0) (PtxClusterWf.all_roles L)) by (unfold PtxClusterWf.all_roles; apply in_seq; unfold L, cld_prod, cld_role; cbn [cl_n cld_layout]; unfold cld_n_roles_cta; nia).
          destruct k0 as [|[|?]]; try lia.
          - destruct (Amb0 s0 Hs0) as (_ & _ & (ef & ff & Hef & Hefa & Heff) & (ee & fe & Hee & Heea & Heef)).
            pose proof (proj2 (Aoth1 (cld_mfull cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))) as Hmf1.
            pose proof (proj2 (Aoth1 (cld_mempty cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))) as Hme1.
            destruct (Akl2 (cld_prod cp 0) ltac:(intros lr Hlr; unfold cld_prod, cld_role, n, cld_n_roles_cta in *; lia)) as [_ Hld0].
            split; unfold knows_mbar, ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_init]; rewrite ?Hmf1, ?Hme1, ?Hef, ?Hee;
              apply andb_true_intro; split; unfold knows; apply Nat.leb_le;
              (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp 0) _ Hin_p)]);
              (eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]); rewrite Hld0; assumption.
          - destruct (Amb1 s0 Hs0) as (_ & _ & (ef & ff & Hef & Hefa & Heff) & (ee & fe & Hee & Heea & Heef)).
            split; unfold knows_mbar, ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_init]; rewrite ?Hef, ?Hee;
              apply andb_true_intro; split; unfold knows; apply Nat.leb_le;
              (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (cld_prod cp 1) _ Hin_p)]);
              (eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]); assumption. }
        split; unfold ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead];
          rewrite (proj2 (nat_in_list_true_iff _ _) Hin_r); exact Hmk.
      + (* lk_full_ph *)
        intros k0 s0 Hk0 Hs0; rewrite S3, C5, rev_of_0 by lia; destruct k0 as [|[|?]]; try lia.
        * rewrite (proj1 (Aoth1 (cld_mfull cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))).
          destruct (Amb0 s0 Hs0) as [(mb & E1' & _ & Eia' & E2' & E3' & E4' & E5' & E6' & Eps') _]; exists mb; split_and; try assumption; intros; lia.
        * destruct (Amb1 s0 Hs0) as [(mb & E1' & _ & Eia' & E2' & E3' & E4' & E5' & E6' & Eps') _]; exists mb; split_and; try assumption; intros; lia.
      + (* lk_empty_ph *)
        intros k0 s0 Hk0 Hs0; rewrite S3, C5, rev_of_0 by lia; destruct k0 as [|[|?]]; try lia.
        * rewrite (proj1 (Aoth1 (cld_mempty cp 0 s0) ltac:(intros s1 Hs1; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia))).
          destruct (Amb0 s0 Hs0) as [_ [(mb & E1' & _ & Eia' & E2' & E3' & E4' & E5' & E6' & Eps') _]]; exists mb; split_and; try assumption; intros; lia.
        * destruct (Amb1 s0 Hs0) as [_ [(mb & E1' & _ & Eia' & E2' & E3' & E4' & E5' & E6' & Eps') _]]; exists mb; split_and; try assumption; intros; lia.
      + (* lk_prod_know *)
        intros k0 s0 Hk0 Hs0; rewrite rev_of_0 by lia; lia.
      + (* lk_cons_know *)
        intros k0 c0 s0 Hk0 Hc0 Hs0; rewrite rev_of_0 by lia; split; [lia | intros; lia].
      + (* lk_stage *)
        intros k0 s0 x Hk0 Hs0 Hx; rewrite rev_of_0 by lia; split_and.
        * unfold ks3, csync; cbn [cluster_teach_mc cluster_teach teach set_kn kn_rf]; rewrite Arf2, Arf1; reflexivity.
        * rewrite S2, C4, B4, A4; reflexivity.
        * rewrite S2, C4, B4, A4; reflexivity.
      + (* lk_queues *)
        intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Hsq07 (cld_role cp k0 c0)) as (Q1 & Q2 & Q3 & Q4);
          rewrite <- Q1, <- Q2, <- Q3, <- Q4; repeat split; reflexivity.
      + (* lk_priv_owner *)
        intros k0 c0 x Hk0 Hc0 Hx; rewrite S2, C4, B4, A4; split; [exact I | intros q e Hin; cbn in Hin; contradiction].
      + (* lk_bulk_clean *)
        intros k0 c0 x Hk0 Hc0 Hx; unfold knows_writer, knows_readers; rewrite S2, C4, B4, A4; split; reflexivity.
      + (* lk_carry_clean *)
        intros k0 c0 x Hk0 Hc0 Hx _; unfold knows_writer, knows_readers; rewrite S2, C4, B4, A4; split; reflexivity.
    - intros k Hk; rewrite Hp7_o by (intros c Hc; unfold cld_prod, cld_role, cld_n_roles_cta; nia);
        rewrite Hp6_o by (intros c Hc; unfold cld_prod, cld_role, cld_n_roles_cta; nia).
      destruct k as [|[|?]]; try lia;
        [rewrite Hp5; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia); rewrite Hp4; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
        |rewrite Hp5; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
    - intros k c Hk Hc; destruct k as [|[|?]]; try lia;
        [rewrite Hp7_o by (intros c0 Hc0; unfold cld_role, cld_n_roles_cta; lia); apply Hp6_c0; exact Hc
        |apply Hp7_c1; exact Hc].
    - intros r Hr; rewrite Hp7_o by (intros c Hc; unfold cld_role, n, cld_n_roles_cta in *; lia);
        rewrite Hp6_o by (intros c Hc; unfold cld_role, n, cld_n_roles_cta in *; lia);
        rewrite Hp5; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, n, cld_n_roles_cta in *; lia);
        rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, n, cld_n_roles_cta in *; lia);
        exact (Hp3_oob r Hr).
  Qed.

  (** ** 5. Chunk, Epilogue, and Tile Lockstep Execution *)

  (** *** 5.1 Arithmetic & Monotonicity Helpers *)

  Lemma rev_of_at_mod : forall g, rev_of R g (g mod R) = g / R.
  Proof.
    intro g; unfold rev_of; rewrite Nat.ltb_irrefl; lia.
  Qed.

  Lemma rev_of_step_same : forall g, rev_of R (S g) (g mod R) = S (rev_of R g (g mod R)).
  Proof.
    intro g; pose proof (cld_HR cp Hwf) as HR; fold R in HR.
    unfold rev_of; rewrite Nat.ltb_irrefl, Nat.add_0_r.
    pose proof (Nat.div_mod g R ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hmb.
    destruct (Nat.eq_dec (g mod R) (R - 1)) as [Heq | Hne].
    - assert (HS : S g = (S (g / R)) * R + 0) by nia.
      rewrite HS, Nat.add_0_r, Nat.div_mul, Nat.Div0.mod_mul by lia.
      replace (g mod R <? 0) with false by (symmetry; apply Nat.ltb_ge; lia); lia.
    - assert (HS : S g = (g / R) * R + S (g mod R)) by nia.
      rewrite HS, div_shift, mod_shift by lia.
      rewrite (proj2 (Nat.ltb_lt (g mod R) (S (g mod R))) ltac:(lia)); lia.
  Qed.

  Lemma rev_of_step_other : forall g s0, s0 < R -> s0 <> g mod R -> rev_of R (S g) s0 = rev_of R g s0.
  Proof.
    intros g s0 Hs0 Hne; pose proof (cld_HR cp Hwf) as HR; fold R in HR.
    unfold rev_of.
    pose proof (Nat.div_mod g R ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hmb.
    destruct (Nat.eq_dec (g mod R) (R - 1)) as [Heq | Hne1].
    - assert (HS : S g = (S (g / R)) * R + 0) by nia.
      rewrite HS, Nat.add_0_r, Nat.div_mul, Nat.Div0.mod_mul by lia.
      rewrite (proj2 (Nat.ltb_ge s0 0) ltac:(lia)), (proj2 (Nat.ltb_lt s0 (g mod R)) ltac:(lia)); lia.
    - assert (HS : S g = (g / R) * R + S (g mod R)) by nia.
      rewrite HS, div_shift, mod_shift by lia.
      destruct (Nat.ltb_spec s0 (g mod R)); destruct (Nat.ltb_spec s0 (S (g mod R))); lia.
  Qed.

  Lemma rev_of_pred_same : forall g, 0 < g -> rev_of R (g - 1) (g mod R) = rev_of R g (g mod R).
  Proof.
    intros [|g'] Hg; [lia|]; replace (S g' - 1) with g' by lia.
    pose proof (cld_HR cp Hwf) as HR; fold R in HR.
    symmetry; apply rev_of_step_other; [apply Nat.mod_upper_bound; lia|].
    pose proof (Nat.div_mod g' R ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound g' R ltac:(lia)) as Hmb.
    destruct (Nat.eq_dec (g' mod R) (R - 1)) as [Heq | Hne].
    - assert (HS : S g' = (S (g' / R)) * R) by nia.
      rewrite HS, Nat.Div0.mod_mul by lia; lia.
    - assert (HS : S g' = (g' / R) * R + S (g' mod R)) by nia.
      rewrite HS, mod_shift by lia; lia.
  Qed.

  Lemma rev_of_pred_other : forall g s0, 0 < g -> s0 < R -> s0 <> (g - 1) mod R ->
    rev_of R (g - 1) s0 = rev_of R g s0.
  Proof.
    intros [|g'] s0 Hg Hs0 Hne; [lia|]; replace (S g' - 1) with g' in * by lia.
    symmetry; apply rev_of_step_other; assumption.
  Qed.

  Lemma rev_of_pred_prev : forall g, 0 < g ->
    rev_of R g ((g - 1) mod R) = S (rev_of R (g - 1) ((g - 1) mod R)).
  Proof.
    intros [|g'] Hg; [lia|]; replace (S g' - 1) with g' by lia; apply rev_of_step_same.
  Qed.

  Lemma all_mbars_known_mono : forall ks1 ks2 k1 k2,
    (forall k0 s0, k0 < 2 -> s0 < R ->
      kn_init ks2 (cld_mfull cp k0 s0) = kn_init ks1 (cld_mfull cp k0 s0) /\
      kn_init ks2 (cld_mempty cp k0 s0) = kn_init ks1 (cld_mempty cp k0 s0)) ->
    (forall f, count_of k1 f <= count_of k2 f) ->
    all_mbars_known ks1 k1 -> all_mbars_known ks2 k2.
  Proof.
    intros ks1 ks2 k1 k2 Hini Hle Hall k0 s0 Hk0 Hs0.
    destruct (Hini k0 s0 Hk0 Hs0) as [Hf He]; destruct (Hall k0 s0 Hk0 Hs0) as [Hkf Hke].
    split; eapply knows_mbar_mono; eassumption.
  Qed.

  Lemma knows_writer_mono : forall st ks1 ks2 k1 k2 sl,
    (forall e v, find (fun x => fst x =? e) (kn_env ks1) = Some (e, v) ->
                 find (fun x => fst x =? e) (kn_env ks2) = Some (e, v)) ->
    (forall f, count_of k1 f <= count_of k2 f) ->
    knows_writer st ks1 k1 sl = true -> knows_writer st ks2 k2 sl = true.
  Proof.
    intros st ks1 ks2 k1 k2 sl Henv Hle Hw; unfold knows_writer in *.
    destruct (sl_writer (es_slots st sl)) as [[q e]|]; [|reflexivity].
    destruct (q =? role_env st).
    - destruct (find (fun x => fst x =? e) (kn_env ks1)) as [[e' [m ph]]|] eqn:Ef; [|discriminate].
      assert (He' : e' = e).
      { apply find_some in Ef as [_ Heq]; cbn in Heq; apply Nat.eqb_eq in Heq; exact Heq. }
      subst e'; rewrite (Henv e (m, ph) Ef); unfold knows in *; apply Nat.leb_le in Hw; apply Nat.leb_le;
        pose proof (Hle (FPhase m)); lia.
    - unfold knows in *; apply Nat.leb_le in Hw; apply Nat.leb_le; pose proof (Hle (FAcc q)); lia.
  Qed.

  Lemma find_env_cons_old : forall {A} (e_new : nat) (v_new : A) (l : list (nat * A)) e v,
    (forall e0 v0, In (e0, v0) l -> e0 < e_new) ->
    find (fun z => fst z =? e) l = Some (e, v) ->
    find (fun z => fst z =? e) ((e_new, v_new) :: l) = Some (e, v).
  Proof.
    intros A e_new v_new l e v Hlt Hf; cbn [find fst].
    pose proof (proj1 (find_some _ _ Hf)) as Hin; specialize (Hlt e v Hin).
    rewrite (proj2 (Nat.eqb_neq e_new e) ltac:(lia)); exact Hf.
  Qed.

  Lemma cld_total_legs_pos : forall k s, k < 2 -> s < R -> 0 < cld_total_legs cp k s.
  Proof.
    intros k s Hk Hs; unfold cld_total_legs.
    pose proof (cld_Hmc_nonempty cp Hwf 0 s ltac:(lia) Hs) as Hne.
    destruct (cld_mc_slots cp 0 s); [contradiction | cbn [length]; lia].
  Qed.

  (** *** 5.2 Producer Chunk + Multicast TMA + TMA Completions *)

  Definition prod_tma_ready (k s q : nat) (st : epoch_state) (ks : kstate) : Prop :=
    let pr := cld_prod cp k in
    ks_ok st ks /\
    es_n_roles st = 2 * n /\
    es_role_threads st = cld_threads /\
    (forall k0, k0 < 2 ->
      knows_mbar ks (kn_lead ks pr) (cld_mfull cp k0 s) = true /\
      count_of (kn_lead ks pr) (FPhase (cld_mfull cp k0 s)) = q) /\
    (forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s) ->
      knows_writer st ks (kn_lead ks pr) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_lead ks pr) (cld_slot cp k0 x) = true /\
      knows_store_fence st ks (kn_lead ks pr) (cld_slot cp k0 x) = true /\
      knows_read_fences ks (kn_lead ks pr) (cld_slot cp k0 x) = true).

  Lemma cksched_prod_tma_local : forall k s q xs st ks p tail,
    k < 2 -> s < R ->
    (forall x, In x xs -> In x (cld_stage_slots cp k s)) ->
    cld_inv cp P st p ->
    prod_tma_ready k s q st ks ->
    (exists mb, es_mbars st (cld_mfull cp k s) = Some mb /\ mb_phase mb = q) ->
    p (cld_prod cp k) = map (fun x => ActMbarTmaIssue (cld_prod cp k) (cld_mfull cp k s) [cld_slot cp k x]) xs ++ tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      prod_tma_ready k s q st' ks' /\
      (forall r0, p' r0 = set_prog p (cld_prod cp k) tail r0) /\
      same_queues st st' /\
      (forall r0, own_epoch st' r0 = own_epoch st r0) /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots st' y) = sl_readers (es_slots st y)) /\
      (forall x, In x xs -> sl_owner (es_slots st' (cld_slot cp k x)) = OwnerTma (cld_mfull cp k s) q) /\
      (forall y, (forall x, In x xs -> y <> cld_slot cp k x) -> es_slots st' y = es_slots st y) /\
      (exists mb mb', es_mbars st (cld_mfull cp k s) = Some mb /\ es_mbars st' (cld_mfull cp k s) = Some mb' /\
        mb_init_arrivals mb' = mb_init_arrivals mb /\ mb_phase mb' = mb_phase mb /\
        mb_arrived mb' = mb_arrived mb /\ mb_pending_tx mb' = mb_pending_tx mb /\
        mb_issued_tmas mb' = mb_issued_tmas mb + length xs /\ mb_completed_tmas mb' = mb_completed_tmas mb /\
        (forall y, In y (mb_phase_slots mb') <-> In y (mb_phase_slots mb) \/ exists x, In x xs /\ y = cld_slot cp k x)) /\
      (forall m, m <> cld_mfull cp k s -> es_mbars st' m = es_mbars st m) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_done ks' = kn_done ks /\ kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall m f, count_of (kn_now ks m) f <= count_of (kn_now ks' m) f).
  Proof.
    intros k s q xs; induction xs as [|x rest IH]; intros st ks p tail Hk Hs Hsub Hinv Htr (mb0 & Emb0 & Eph0) Hpr.
    - cbn [map app length] in *.
      exists [], st, ks, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl.
      + intro r0; unfold set_prog; destruct (Nat.eqb_spec r0 (cld_prod cp k)) as [-> |]; [exact Hpr | reflexivity].
      + intro y; repeat split; reflexivity.
      + intros x0 Hx0; contradiction.
      + exists mb0, mb0; split_and; try assumption; try reflexivity; try lia.
        intro y; split; [left; assumption | intros [Hin | (x0 & Hx0 & _)]; [exact Hin | contradiction]].
    - cbn [map app] in Hpr.
      set (pr := cld_prod cp k) in *.
      set (mf := cld_mfull cp k s) in *.
      set (a := ActMbarTmaIssue pr mf [cld_slot cp k x]).
      assert (Hrd : cluster_ready st p a (set_prog p pr (map (fun x0 => ActMbarTmaIssue pr mf [cld_slot cp k x0]) rest ++ tail)))
        by (eapply CReadyRole; [exact Hpr | reflexivity]).
      destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
      specialize (Hnext st1 Hs1).
      destruct Htr as (Hks & Hnr & Hrt & Hmfk & Hslk).
      assert (Hnm : cluster_needs_met st ks a = true).
      { unfold a, cluster_needs_met, needs_met.
        destruct (Hmfk k Hk) as [Hkm Hphk].
        destruct (Hslk k x Hk (Hsub x (or_introl eq_refl))) as (Hw & Hr & Hsf & Hrf).
        unfold phase_of; unfold pr, mf in *; rewrite Emb0, Eph0, Hkm, Hphk, Nat.eqb_refl; cbn [forallb].
        rewrite Hw, Hr, Hsf, Hrf; reflexivity. }
      set (ks1 := cluster_teach_mc st st1 ks a).
      assert (Hks1 : ks_ok st1 ks1) by (exact (ks_ok_step st a st1 ks Hs1 Hks)).
      assert (Hst1 : es_n_roles st1 = es_n_roles st /\ es_role_threads st1 = es_role_threads st /\
                     (forall r0, own_epoch st1 r0 = own_epoch st r0) /\
                     (forall y, sl_writer (es_slots st1 y) = sl_writer (es_slots st y) /\
                                sl_readers (es_slots st1 y) = sl_readers (es_slots st y)) /\
                     sl_owner (es_slots st1 (cld_slot cp k x)) = OwnerTma mf q /\
                     (forall y, y <> cld_slot cp k x -> es_slots st1 y = es_slots st y) /\
                     (exists mb1, es_mbars st1 mf = Some mb1 /\
                       mb_init_arrivals mb1 = mb_init_arrivals mb0 /\ mb_phase mb1 = q /\
                       mb_arrived mb1 = mb_arrived mb0 /\ mb_pending_tx mb1 = mb_pending_tx mb0 /\
                       mb_issued_tmas mb1 = S (mb_issued_tmas mb0) /\ mb_completed_tmas mb1 = mb_completed_tmas mb0 /\
                       (forall y, In y (mb_phase_slots mb1) <-> In y (mb_phase_slots mb0) \/ y = cld_slot cp k x)) /\
                     (forall m, m <> mf -> es_mbars st1 m = es_mbars st m)).
      { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
        rewrite Emb0 in Hs1; destruct (mbar_visible_to _ _ _ && _); [|discriminate]; injection Hs1 as <-.
        cbn [fold_left upd_slot upd_mbar es_n_roles es_role_threads es_roles es_mbars es_slots].
        split_and; try reflexivity.
        - intro y; destruct (Nat.eqb_spec y (cld_slot cp k x)) as [-> |]; cbn; auto.
        - rewrite Nat.eqb_refl, Eph0; reflexivity.
        - intros y Hy; rewrite (proj2 (Nat.eqb_neq _ _) Hy); reflexivity.
        - eexists; rewrite Nat.eqb_refl; split_and; try reflexivity; try exact Eph0.
          intro y; cbn [mb_phase_slots]; rewrite nat_list_union_in; cbn [In]; intuition congruence.
        - intros m Hm; rewrite (proj2 (Nat.eqb_neq _ _) Hm); reflexivity. }
      destruct Hst1 as (A1 & A2 & Aown & Asl & Aowx & Aowo & (mb1 & Emb1 & M1 & M2 & M3 & M4 & M5 & M6 & M7) & Ambo).
      assert (Htr1 : prod_tma_ready k s q st1 ks1).
      { unfold prod_tma_ready, ks1, a; split_and; try assumption; try congruence.
        intros k0 x0 Hk0 Hx0; destruct (Hslk k0 x0 Hk0 Hx0) as (Hw & Hr & Hsf & Hrf);
          destruct (Asl (cld_slot cp k0 x0)) as (Sw & Sr).
        unfold knows_writer, knows_readers, knows_store_fence, knows_read_fences, role_env in *;
          rewrite A1, Sw, Sr; cbn [cluster_teach_mc set_kn kn_lead kn_env kn_px kn_rf]; auto. }
      assert (Hpr1 : set_prog p pr (map (fun x0 => ActMbarTmaIssue pr mf [cld_slot cp k x0]) rest ++ tail) pr =
                     map (fun x0 => ActMbarTmaIssue pr mf [cld_slot cp k x0]) rest ++ tail)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st1 ks1 (set_prog p pr _) tail Hk Hs (fun z Hz => Hsub z (or_intror Hz)) Hnext Htr1 (ex_intro _ mb1 (conj Emb1 M2)) Hpr1)
        as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Htr2 & Hp2 & Bsq & Bown & Bsl & Bowr & Bowo & (mb1' & mb2 & Emb1' & Emb2 & N1 & N2 & N3 & N4 & N5 & N6 & N7) & Bmbo & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & Know).
      rewrite Emb1 in Emb1'; injection Emb1' as <-.
      exists ((a, cluster_act_phase st a) :: tr2), st2, ks2, p2.
      split_and; try assumption.
      + econstructor; [exact Hrd | exact Hs1 | exact Hnm | exact Hck2].
      + intro r0; rewrite Hp2; unfold set_prog; destruct (r0 =? pr); reflexivity.
      + eapply same_queues_trans; [eapply step_same_queues; [| exact Hs1]; exact I | exact Bsq].
      + intro r0; rewrite Bown, Aown; reflexivity.
      + intro y; destruct (Bsl y) as (X1 & X2); destruct (Asl y) as (Y1 & Y2); split_and; congruence.
      + intros x0 [<- | Hx0]; [|exact (Bowr x0 Hx0)].
        destruct (In_dec Nat.eq_dec x rest) as [Hin | Hni]; [exact (Bowr x Hin)|].
        rewrite Bowo by (intros x1 Hx1 Heq; apply Hni; replace x with x1 by (unfold cld_slot in Heq; lia); exact Hx1); exact Aowx.
      + intros y Hy; rewrite Bowo by (intros x1 Hx1; apply Hy; right; exact Hx1); apply Aowo; apply Hy; left; reflexivity.
      + exists mb0, mb2; split_and; try assumption; try congruence; [cbn [length]; lia|].
        intro y; rewrite N7, M7; cbn [In]; split; [intros [[H | ->] | (x0 & Hx0 & ->)]; [left; exact H | right; exists x; auto | right; exists x0; auto]
                                                  |intros [H | (x0 & [<- | Hx0] & ->)]; [left; left; exact H | left; right; reflexivity | right; exists x0; auto]].
      + intros m Hm; rewrite Bmbo, Ambo by exact Hm; reflexivity.
      + intros m f; eapply Nat.le_trans; [|apply Know]; unfold ks1, a; cbn [cluster_teach_mc set_kn kn_now];
          unfold upd; destruct (Nat.eqb_spec m mf) as [-> |]; [apply count_of_join_ge_r | lia].
  Qed.

  Lemma cksched_prod_tma_mc : forall k s q xs st ks p tail,
    k < 2 -> s < R ->
    (forall x, In x xs -> In x (cld_stage_slots cp k s) /\ In x (cld_stage_slots cp (1 - k) s)) ->
    cld_inv cp P st p ->
    prod_tma_ready k s q st ks ->
    (exists mbl, es_mbars st (cld_mfull cp k s) = Some mbl /\ mb_phase mbl = q) ->
    (exists mbp, es_mbars st (cld_mfull cp (1 - k) s) = Some mbp /\ mb_phase mbp = q) ->
    p (cld_prod cp k) =
      flat_map (fun x => [ActMbarTmaIssue (cld_prod cp k) (cld_mfull cp k s) [cld_slot cp k x];
                          ActMbarTmaIssue (cld_prod cp k) (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) xs ++ tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      prod_tma_ready k s q st' ks' /\
      (forall r0, p' r0 = set_prog p (cld_prod cp k) tail r0) /\
      same_queues st st' /\
      (forall r0, own_epoch st' r0 = own_epoch st r0) /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots st' y) = sl_readers (es_slots st y)) /\
      (forall k0 x, k0 < 2 -> In x xs -> sl_owner (es_slots st' (cld_slot cp k0 x)) = OwnerTma (cld_mfull cp k0 s) q) /\
      (forall y, (forall k0 x, k0 < 2 -> In x xs -> y <> cld_slot cp k0 x) -> es_slots st' y = es_slots st y) /\
      (forall k0, k0 < 2 ->
        exists mb mb', es_mbars st (cld_mfull cp k0 s) = Some mb /\ es_mbars st' (cld_mfull cp k0 s) = Some mb' /\
          mb_init_arrivals mb' = mb_init_arrivals mb /\ mb_phase mb' = mb_phase mb /\
          mb_arrived mb' = mb_arrived mb /\ mb_pending_tx mb' = mb_pending_tx mb /\
          mb_issued_tmas mb' = mb_issued_tmas mb + length xs /\ mb_completed_tmas mb' = mb_completed_tmas mb /\
          (forall y, In y (mb_phase_slots mb') <-> In y (mb_phase_slots mb) \/ exists x, In x xs /\ y = cld_slot cp k0 x)) /\
      (forall m, m <> cld_mfull cp 0 s -> m <> cld_mfull cp 1 s -> es_mbars st' m = es_mbars st m) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_done ks' = kn_done ks /\ kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall m f, count_of (kn_now ks m) f <= count_of (kn_now ks' m) f) /\
      (xs <> [] -> forall f, count_of (kn_lead ks (cld_prod cp k)) f <= count_of (kn_now ks' (cld_mfull cp (1 - k) s)) f).
  Proof.
    intros k s q xs; induction xs as [|x rest IH]; intros st ks p tail Hk Hs Hsub Hinv Htr (mbl0 & Embl0 & Ephl0) (mbp0 & Embp0 & Ephp0) Hpr.
    - cbn [flat_map app length] in *.
      exists [], st, ks, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl; try contradiction.
      + intro r0; unfold set_prog; destruct (Nat.eqb_spec r0 (cld_prod cp k)) as [-> |]; [exact Hpr | reflexivity].
      + intro y; repeat split; reflexivity.
      + intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [-> | Hne].
        * exists mbl0, mbl0; split_and; try assumption; try reflexivity; try lia.
          intro y; split; [left; assumption | intros [H | (x0 & Hx0 & _)]; [exact H | contradiction]].
        * replace k0 with (1 - k) by lia; exists mbp0, mbp0; split_and; try assumption; try reflexivity; try lia.
          intro y; split; [left; assumption | intros [H | (x0 & Hx0 & _)]; [exact H | contradiction]].
    - cbn [flat_map app] in Hpr.
      set (pr := cld_prod cp k) in *.
      set (mfl := cld_mfull cp k s) in *.
      set (mfp := cld_mfull cp (1 - k) s) in *.
      assert (Hm_neq : mfl <> mfp) by (pose proof (cld_HR cp Hwf); unfold mfl, mfp, cld_mfull, cld_n_mbars_cta; nia).
      assert (Hsl_neq : cld_slot cp k x <> cld_slot cp (1 - k) x).
      { pose proof (cld_HS cp Hwf) as HS; unfold cld_slot; destruct (Hsub x (or_introl eq_refl)) as [Hx1 _];
          pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k s Hk Hs) x Hx1); nia. }
      set (a1 := ActMbarTmaIssue pr mfl [cld_slot cp k x]).
      set (a2 := ActMbarTmaIssue pr mfp [cld_slot cp (1 - k) x]).
      set (restp := flat_map (fun x0 => [ActMbarTmaIssue pr mfl [cld_slot cp k x0]; ActMbarTmaIssue pr mfp [cld_slot cp (1 - k) x0]]) rest ++ tail).
      (* Step 1: local leg *)
      assert (Hrd1 : cluster_ready st p a1 (set_prog p pr (a2 :: restp))) by (eapply CReadyRole; [exact Hpr | reflexivity]).
      destruct (cld_step_preserves cp P Hwf Hpok st p a1 _ Hinv Hrd1) as [Hne1 Hnext1].
      destruct (non_trywait_step_some st a1 I Hne1) as [st1 Hs1].
      specialize (Hnext1 st1 Hs1).
      destruct Htr as (Hks & Hnr & Hrt & Hmfk & Hslk).
      assert (Hnm1 : cluster_needs_met st ks a1 = true).
      { unfold a1, cluster_needs_met, needs_met; destruct (Hmfk k Hk) as [Hkm Hphk];
          destruct (Hslk k x Hk (proj1 (Hsub x (or_introl eq_refl)))) as (Hw & Hr & Hsf & Hrf);
          unfold phase_of; unfold pr, mfl in *; rewrite Embl0, Ephl0, Hkm, Hphk, Nat.eqb_refl; cbn [forallb]; rewrite Hw, Hr, Hsf, Hrf; reflexivity. }
      set (ks1 := cluster_teach_mc st st1 ks a1).
      assert (Hks1 : ks_ok st1 ks1) by (exact (ks_ok_step st a1 st1 ks Hs1 Hks)).
      assert (Hst1 : es_n_roles st1 = es_n_roles st /\ es_role_threads st1 = es_role_threads st /\
                     (forall r0, own_epoch st1 r0 = own_epoch st r0) /\
                     (forall y, sl_writer (es_slots st1 y) = sl_writer (es_slots st y) /\
                                sl_readers (es_slots st1 y) = sl_readers (es_slots st y)) /\
                     sl_owner (es_slots st1 (cld_slot cp k x)) = OwnerTma mfl q /\
                     (forall y, y <> cld_slot cp k x -> es_slots st1 y = es_slots st y) /\
                     (exists mb1, es_mbars st1 mfl = Some mb1 /\
                       mb_init_arrivals mb1 = mb_init_arrivals mbl0 /\ mb_phase mb1 = q /\
                       mb_arrived mb1 = mb_arrived mbl0 /\ mb_pending_tx mb1 = mb_pending_tx mbl0 /\
                       mb_issued_tmas mb1 = S (mb_issued_tmas mbl0) /\ mb_completed_tmas mb1 = mb_completed_tmas mbl0 /\
                       (forall y, In y (mb_phase_slots mb1) <-> In y (mb_phase_slots mbl0) \/ y = cld_slot cp k x)) /\
                     (forall m, m <> mfl -> es_mbars st1 m = es_mbars st m)).
      { unfold epoch_step in Hs1; destruct (act_wf st a1); [|discriminate]; unfold a1 in Hs1; cbn [epoch_step_core] in Hs1.
        rewrite Embl0 in Hs1; destruct (mbar_visible_to _ _ _ && _); [|discriminate]; injection Hs1 as <-.
        cbn [fold_left upd_slot upd_mbar es_n_roles es_role_threads es_roles es_mbars es_slots].
        split_and; try reflexivity;
          [intro y; destruct (Nat.eqb_spec y (cld_slot cp k x)) as [-> |]; cbn; auto
          |rewrite Nat.eqb_refl, Ephl0; reflexivity
          |intros y Hy; rewrite (proj2 (Nat.eqb_neq _ _) Hy); reflexivity
          |eexists; rewrite Nat.eqb_refl; split_and; try reflexivity; try exact Ephl0; intro y; cbn [mb_phase_slots]; rewrite nat_list_union_in; cbn [In]; intuition congruence
          |intros m Hm; rewrite (proj2 (Nat.eqb_neq _ _) Hm); reflexivity]. }
      destruct Hst1 as (A1 & A2 & Aown & Asl & Aowx & Aowo & (mbl1 & Embl1 & ML1 & ML2 & ML3 & ML4 & ML5 & ML6 & ML7) & Ambo1).
      (* Step 2: peer leg *)
      set (p1 := set_prog p pr (a2 :: restp)).
      assert (Hpr1 : p1 pr = a2 :: restp) by (unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd2 : cluster_ready st1 p1 a2 (set_prog p1 pr restp)) by (eapply CReadyRole; [exact Hpr1 | reflexivity]).
      destruct (cld_step_preserves cp P Hwf Hpok st1 p1 a2 _ Hnext1 Hrd2) as [Hne2 Hnext2].
      destruct (non_trywait_step_some st1 a2 I Hne2) as [st2 Hs2].
      specialize (Hnext2 st2 Hs2).
      assert (Embp1 : es_mbars st1 mfp = Some mbp0) by (rewrite Ambo1; [exact Embp0 | congruence]).
      assert (Hnm2 : cluster_needs_met st1 ks1 a2 = true).
      { unfold a2, ks1, a1, cluster_needs_met, needs_met.
        destruct (Hmfk (1 - k) ltac:(lia)) as [Hkm Hphk];
          destruct (Hslk (1 - k) x ltac:(lia) (proj2 (Hsub x (or_introl eq_refl)))) as (Hw & Hr & Hsf & Hrf);
          destruct (Asl (cld_slot cp (1 - k) x)) as (Sw & Sr).
        cbn [forallb]; unfold phase_of, knows_mbar, knows_writer, knows_readers, knows_store_fence, knows_read_fences, role_env in *;
          unfold pr, mfl, mfp in *;
          rewrite Embp1, Ephp0, A1, Sw, Sr; cbn [cluster_teach_mc set_kn kn_lead kn_env kn_px kn_init kn_rf];
          rewrite Hkm, Hphk, Nat.eqb_refl, Hw, Hr, Hsf, Hrf; reflexivity. }
      set (ks2 := cluster_teach_mc st1 st2 ks1 a2).
      assert (Hks2 : ks_ok st2 ks2) by (exact (ks_ok_step st1 a2 st2 ks1 Hs2 Hks1)).
      assert (Hst2 : es_n_roles st2 = es_n_roles st1 /\ es_role_threads st2 = es_role_threads st1 /\
                     (forall r0, own_epoch st2 r0 = own_epoch st1 r0) /\
                     (forall y, sl_writer (es_slots st2 y) = sl_writer (es_slots st1 y) /\
                                sl_readers (es_slots st2 y) = sl_readers (es_slots st1 y)) /\
                     sl_owner (es_slots st2 (cld_slot cp (1 - k) x)) = OwnerTma mfp q /\
                     (forall y, y <> cld_slot cp (1 - k) x -> es_slots st2 y = es_slots st1 y) /\
                     (exists mb2, es_mbars st2 mfp = Some mb2 /\
                       mb_init_arrivals mb2 = mb_init_arrivals mbp0 /\ mb_phase mb2 = q /\
                       mb_arrived mb2 = mb_arrived mbp0 /\ mb_pending_tx mb2 = mb_pending_tx mbp0 /\
                       mb_issued_tmas mb2 = S (mb_issued_tmas mbp0) /\ mb_completed_tmas mb2 = mb_completed_tmas mbp0 /\
                       (forall y, In y (mb_phase_slots mb2) <-> In y (mb_phase_slots mbp0) \/ y = cld_slot cp (1 - k) x)) /\
                     (forall m, m <> mfp -> es_mbars st2 m = es_mbars st1 m)).
      { unfold epoch_step in Hs2; destruct (act_wf st1 a2); [|discriminate]; unfold a2 in Hs2; cbn [epoch_step_core] in Hs2.
        rewrite Embp1 in Hs2; destruct (mbar_visible_to _ _ _ && _); [|discriminate]; injection Hs2 as <-.
        cbn [fold_left upd_slot upd_mbar es_n_roles es_role_threads es_roles es_mbars es_slots].
        split_and; try reflexivity;
          [intro y; destruct (_ =? _) eqn:Ey; [apply Nat.eqb_eq in Ey; subst y |]; cbn; auto
          |rewrite Nat.eqb_refl, Ephp0; reflexivity
          |intros y Hy; destruct (_ =? _) eqn:Ey; [apply Nat.eqb_eq in Ey; exfalso; apply Hy; exact Ey | reflexivity]
          |eexists; rewrite Nat.eqb_refl; split_and; try reflexivity; try exact Ephp0; intro y; cbn [mb_phase_slots]; rewrite nat_list_union_in; cbn [In]; split; [intros [H | [<- | []]]; [left; exact H | right; reflexivity] | intros [H | ->]; [left; exact H | right; left; reflexivity]]
          |intros m Hm; destruct (_ =? _) eqn:Em; [apply Nat.eqb_eq in Em; exfalso; apply Hm; exact Em | reflexivity]]. }
      destruct Hst2 as (B1 & B2 & Bown & Bsl & Bowx & Bowo & (mbp1 & Embp1' & MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7) & Ambo2).
      assert (Htr2 : prod_tma_ready k s q st2 ks2).
      { unfold prod_tma_ready, ks2, ks1, a2, a1; split_and; try assumption; try congruence.
        intros k0 x0 Hk0 Hx0; destruct (Hslk k0 x0 Hk0 Hx0) as (Hw & Hr & Hsf & Hrf);
          destruct (Bsl (cld_slot cp k0 x0)) as (Sw2 & Sr2); destruct (Asl (cld_slot cp k0 x0)) as (Sw1 & Sr1).
        unfold knows_writer, knows_readers, knows_store_fence, knows_read_fences, role_env in *;
          rewrite B1, A1, Sw2, Sr2, Sw1, Sr1; cbn [cluster_teach_mc set_kn kn_lead kn_env kn_px kn_rf]; auto. }
      assert (Embl2 : es_mbars st2 mfl = Some mbl1) by (rewrite Ambo2; [exact Embl1 | exact Hm_neq]).
      assert (Hpr2 : set_prog p1 pr restp pr = restp) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st2 ks2 (set_prog p1 pr restp) tail Hk Hs (fun z Hz => Hsub z (or_intror Hz)) Hnext2 Htr2
                  (ex_intro _ mbl1 (conj Embl2 ML2)) (ex_intro _ mbp1 (conj Embp1' MP2)) Hpr2)
        as (tr3 & st3 & ks3 & p3 & Hck3 & Hinv3 & Htr3 & Hp3 & Csq & Cown & Csl & Cowr & Cowo & Cmb & Cmbo & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & Know & _).
      exists ((a1, cluster_act_phase st a1) :: (a2, cluster_act_phase st1 a2) :: tr3), st3, ks3, p3.
      split_and; try assumption.
      + econstructor; [exact Hrd1 | exact Hs1 | exact Hnm1 |]; econstructor; [exact Hrd2 | exact Hs2 | exact Hnm2 | exact Hck3].
      + intro r0; rewrite Hp3; unfold p1, set_prog; destruct (r0 =? pr); reflexivity.
      + eapply same_queues_trans; [eapply step_same_queues; [| exact Hs1]; exact I|];
          eapply same_queues_trans; [eapply step_same_queues; [| exact Hs2]; exact I | exact Csq].
      + intro r0; rewrite Cown, Bown, Aown; reflexivity.
      + intro y; destruct (Csl y) as (X1 & X2); destruct (Bsl y) as (Y1 & Y2); destruct (Asl y) as (Z1 & Z2); split_and; congruence.
      + intros k0 x0 Hk0 [<- | Hx0]; [|exact (Cowr k0 x0 Hk0 Hx0)].
        destruct (In_dec Nat.eq_dec x rest) as [Hin | Hni]; [exact (Cowr k0 x Hk0 Hin)|].
        rewrite Cowo by (intros k1 x1 Hk1 Hx1 Heq; apply Hni;
          assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k s Hk Hs)); exact (proj1 (Hsub x (or_introl eq_refl))));
          assert (Hx1_b : x1 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k s Hk Hs)); exact (proj1 (Hsub x1 (or_intror Hx1))));
          assert (x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); subst; exact Hx1).
        destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [rewrite Bowo by exact Hsl_neq; exact Aowx | replace k0 with (1 - k) by lia; exact Bowx].
      + intros y Hy; rewrite Cowo by (intros k0 x0 Hk0 Hx0; apply Hy; [exact Hk0 | right; exact Hx0]);
          rewrite Bowo by (apply Hy; [lia | left; reflexivity]); apply Aowo; apply Hy; [exact Hk | left; reflexivity].
      + intros k0 Hk0; destruct (Cmb k0 Hk0) as (mb_a & mb_b & Ea & Eb & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
        destruct (Nat.eqb_spec k0 k) as [-> | Hne].
        * unfold mfl in Embl2; rewrite Embl2 in Ea; injection Ea as <-; exists mbl0, mb_b; split_and; try assumption; try congruence; [cbn [length]; lia|].
          intro y; rewrite Q7, ML7; cbn [In]; split;
            [intros [[H | ->] | (x0 & Hx0 & ->)]; [left; exact H | right; exists x; auto | right; exists x0; auto]
            |intros [H | (x0 & [<- | Hx0] & ->)]; [left; left; exact H | left; right; reflexivity | right; exists x0; auto]].
        * replace k0 with (1 - k) in * by lia; unfold mfp in Embp1'; rewrite Embp1' in Ea; injection Ea as <-; exists mbp0, mb_b; split_and; try assumption; try congruence; [cbn [length]; lia|].
          intro y; rewrite Q7, MP7; cbn [In]; split;
            [intros [[H | ->] | (x0 & Hx0 & ->)]; [left; exact H | right; exists x; auto | right; exists x0; auto]
            |intros [H | (x0 & [<- | Hx0] & ->)]; [left; left; exact H | left; right; reflexivity | right; exists x0; auto]].
      + intros m Hm0 Hm1; rewrite Cmbo by assumption;
          assert (Hml : m <> mfl) by (unfold mfl; destruct k as [|[|?]]; [exact Hm0 | exact Hm1 | lia]);
          assert (Hmp : m <> mfp) by (unfold mfp; destruct k as [|[|?]]; [exact Hm1 | exact Hm0 | lia]);
          rewrite Ambo2, Ambo1 by assumption; reflexivity.
      + intros m f; eapply Nat.le_trans; [|apply Know]; unfold ks2, ks1, a2, a1; cbn [cluster_teach_mc set_kn kn_now];
          unfold upd; destruct (Nat.eqb_spec m mfp) as [-> |];
          [eapply Nat.le_trans; [|apply count_of_join_ge_r]; destruct (Nat.eqb_spec mfp mfl); [congruence | lia]
          |destruct (Nat.eqb_spec m mfl) as [-> |]; [apply count_of_join_ge_r | lia]].
      + intros _ f; eapply Nat.le_trans; [|apply (Know mfp f)]; unfold ks2, a2; cbn [cluster_teach_mc set_kn kn_now];
          unfold upd; rewrite Nat.eqb_refl; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold ks1, a1; cbn [cluster_teach_mc set_kn kn_lead]; lia.
  Qed.

  (** Complete [cnt] TMA legs on mbarrier [m]; on the last leg ([mb_pending_tx = 1]), closes the phase. *)
  Lemma cksched_tma_completes : forall m cnt st ks p mb0,
    1 <= cnt ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_mbars st m = Some mb0 ->
    mb_init_arrivals mb0 = 1 ->
    mb_arrived mb0 = 1 ->
    mb_pending_tx mb0 = cnt ->
    mb_completed_tmas mb0 + cnt = mb_issued_tmas mb0 ->
    exists tr st' ks',
      cksched st ks p tr st' ks' p /\
      cld_inv cp P st' p /\
      ks_ok st' ks' /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      same_queues st st' /\
      (forall r0, r0 <> role_env st -> own_epoch st' r0 = own_epoch st r0) /\
      own_epoch st' (role_env st) = S (own_epoch st (role_env st)) /\
      (exists mb', es_mbars st' m = Some mb' /\
        mb_init_arrivals mb' = 1 /\ mb_phase mb' = S (mb_phase mb0) /\
        mb_arrived mb' = 0 /\ mb_pending_tx mb' = 0 /\ mb_issued_tmas mb' = 0 /\
        mb_completed_tmas mb' = 0 /\ mb_phase_slots mb' = []) /\
      (forall m', m' <> m -> es_mbars st' m' = es_mbars st m') /\
      (forall y,
        (In y (mb_phase_slots mb0) /\ sl_owner (es_slots st y) = OwnerTma m (mb_phase mb0) ->
           es_slots st' y = mk_slot_record (Some (role_env st, S (own_epoch st (role_env st)))) [] VisBoth OwnerNone) /\
        (~ (In y (mb_phase_slots mb0) /\ sl_owner (es_slots st y) = OwnerTma m (mb_phase mb0)) ->
           es_slots st' y = es_slots st y)) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      kn_done ks' m = learn (FPhase m) (S (mb_phase mb0)) (kn_now ks m) /\
      (forall m', m' <> m -> kn_done ks' m' = kn_done ks m') /\
      (forall m', m' <> m -> kn_now ks' m' = kn_now ks m') /\
      kn_env ks' = (S (own_epoch st (role_env st)), (m, S (mb_phase mb0))) :: kn_env ks.
  Proof.
    intros m cnt; induction cnt as [|cnt IH]; intros st ks p mb0 Hpos Hinv Hks Emb Hia Harr Htx Hiss; [lia|].
    set (a := ActMbarTmaComplete m).
    assert (Hrd : cluster_ready st p a p) by (eapply CReadyTma; [exact Emb | lia | lia]).
    destruct (cld_step_preserves cp P Hwf Hpok st p a p Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    assert (Hks1 : ks_ok st1 (cluster_teach_mc st st1 ks a)) by (exact (ks_ok_step st a st1 ks Hs1 Hks)).
    destruct cnt as [|cnt'].
    - (* Base case: cnt = 1, last TMA completes phase! *)
      assert (Hstep : st1 = mbar_maybe_complete st m (mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0)
                                (mb_init_vc mb0) (mb_fenced_init mb0) (mb_phase mb0) (mb_arrived mb0) 0
                                (mb_issued_tmas mb0) (S (mb_completed_tmas mb0)) (mb_phase_vc mb0) (mb_phase_slots mb0) (mb_completed_vcs mb0))).
      { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
        rewrite Emb, Htx in Hs1; rewrite (proj2 (Nat.ltb_lt (mb_completed_tmas mb0) (mb_issued_tmas mb0)) ltac:(lia)) in Hs1; injection Hs1 as <-; reflexivity. }
      set (mb1 := mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0)
                    (mb_phase mb0) (mb_arrived mb0) 0 (mb_issued_tmas mb0) (S (mb_completed_tmas mb0))
                    (mb_phase_vc mb0) (mb_phase_slots mb0) (mb_completed_vcs mb0)) in *.
      assert (Hcond : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) && (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
            rewrite Harr, Hia, Nat.eqb_refl, (proj2 (Nat.eqb_eq (S (mb_completed_tmas mb0)) (mb_issued_tmas mb0)) ltac:(lia)); reflexivity).
      assert (Hfl : forall (l : list slot_id) (stx : epoch_state) (e_env : nat),
        let f acc s0 :=
          let sl := es_slots acc s0 in
          match sl_owner sl with
          | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb0)
                              then upd_slot acc s0 (mk_slot_record (Some (role_env st, e_env)) [] VisBoth OwnerNone) else acc
          | _ => acc
          end in
        es_n_roles (fold_left f l stx) = es_n_roles stx /\
        es_role_threads (fold_left f l stx) = es_role_threads stx /\
        es_roles (fold_left f l stx) = es_roles stx /\
        es_mbars (fold_left f l stx) = es_mbars stx /\
        (forall y,
          (In y l /\ sl_owner (es_slots stx y) = OwnerTma m (mb_phase mb0) ->
             es_slots (fold_left f l stx) y = mk_slot_record (Some (role_env st, e_env)) [] VisBoth OwnerNone) /\
          (~ (In y l /\ sl_owner (es_slots stx y) = OwnerTma m (mb_phase mb0)) ->
             es_slots (fold_left f l stx) y = es_slots stx y))).
      { intros l; induction l as [|s0 ls IHl]; intros stx e_env; cbn [fold_left].
        - split_and; try reflexivity; intro y; split; [intros [[] _] | intros _; reflexivity].
        - set (stx1 := match sl_owner (es_slots stx s0) with
                       | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb0)
                                           then upd_slot stx s0 (mk_slot_record (Some (role_env st, e_env)) [] VisBoth OwnerNone) else stx
                       | _ => stx end).
          cbv zeta; fold stx1.
          destruct (IHl stx1 e_env) as (R1 & R2 & R3 & R4 & R5).
          assert (Hstx1_meta : es_n_roles stx1 = es_n_roles stx /\ es_role_threads stx1 = es_role_threads stx /\
                               es_roles stx1 = es_roles stx /\ es_mbars stx1 = es_mbars stx).
          { unfold stx1; destruct (sl_owner (es_slots stx s0)) as [| |m0 ph0| | |];
              [..]; try (destruct ((m0 =? m) && (ph0 =? mb_phase mb0))); repeat split; reflexivity. }
          destruct Hstx1_meta as (Q1 & Q2 & Q3 & Q4); split_and;
            [etransitivity; [exact R1 | exact Q1] | etransitivity; [exact R2 | exact Q2] | etransitivity; [exact R3 | exact Q3] | etransitivity; [exact R4 | exact Q4] |].
          intro y; destruct (R5 y) as [Ry1 Ry2]; split.
          + intros [[<- | Hin] How].
            * assert (Hstx1_y : es_slots stx1 s0 = mk_slot_record (Some (role_env st, e_env)) [] VisBoth OwnerNone)
                by (unfold stx1; rewrite How, !Nat.eqb_refl; cbn [andb es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity).
              etransitivity; [apply Ry2; intros [_ Hc]; rewrite Hstx1_y in Hc; discriminate | exact Hstx1_y].
            * destruct (Nat.eqb_spec y s0) as [-> | Hney].
              -- assert (Hstx1_s : es_slots stx1 s0 = mk_slot_record (Some (role_env st, e_env)) [] VisBoth OwnerNone)
                   by (unfold stx1; rewrite How, !Nat.eqb_refl; cbn [andb es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity).
                 etransitivity; [apply Ry2; intros [_ Hc]; rewrite Hstx1_s in Hc; discriminate | exact Hstx1_s].
              -- assert (Hstx1_y : es_slots stx1 y = es_slots stx y).
                 { unfold stx1; destruct (sl_owner (es_slots stx s0)) as [| |m0 ph0| | |]; try reflexivity;
                     destruct ((m0 =? m) && (ph0 =? mb_phase mb0)); [cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq _ _) Hney) |]; reflexivity. }
                 apply Ry1; rewrite Hstx1_y; auto.
          + intros Hn; destruct (Nat.eqb_spec y s0) as [-> | Hney].
            * assert (Hnotow : sl_owner (es_slots stx s0) <> OwnerTma m (mb_phase mb0)) by (intro Hc; apply Hn; split; [left; reflexivity | exact Hc]).
              assert (Hstx1_s : es_slots stx1 s0 = es_slots stx s0).
              { unfold stx1; destruct (sl_owner (es_slots stx s0)) as [| | m' p' | | | ] eqn:Eo; try reflexivity.
                destruct (Nat.eqb_spec m' m) as [-> |]; [destruct (Nat.eqb_spec p' (mb_phase mb0)) as [-> |]; [contradiction | reflexivity] | reflexivity]. }
              etransitivity; [apply Ry2; intros [_ Hc]; rewrite Hstx1_s in Hc; contradiction | exact Hstx1_s].
            * assert (Hstx1_y : es_slots stx1 y = es_slots stx y).
              { unfold stx1; destruct (sl_owner (es_slots stx s0)) as [| |m0 ph0| | |]; try reflexivity;
                  destruct ((m0 =? m) && (ph0 =? mb_phase mb0)); [cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq _ _) Hney) |]; reflexivity. }
              etransitivity; [apply Ry2; intros [Hin Hc]; rewrite Hstx1_y in Hc; apply Hn; split; [right; exact Hin | exact Hc] | exact Hstx1_y]. }
      unfold mbar_maybe_complete in Hstep; rewrite Hcond in Hstep.
      set (st1_base := upd_mbar (upd_role st (role_env st) (set_role_vc (es_roles st (role_env st))
                         (vc_set (role_env st) (S (rs_vc (es_roles st (role_env st)) (role_env st))) (rs_vc (es_roles st (role_env st)))))) m
                         (mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                           (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                           (fun p' => if p' =? mb_phase mb1 then Some (vc_set (role_env st) (S (rs_vc (es_roles st (role_env st)) (role_env st))) (mb_phase_vc mb1))
                                      else mb_completed_vcs mb1 p'))) in *.
      destruct (Hfl (mb_phase_slots mb0) st1_base (S (own_epoch st (role_env st)))) as (F1 & F2 & F3 & F4 & F5).
      assert (Hst1_eq : st1 = fold_left (fun acc s0 =>
          let sl := es_slots acc s0 in
          match sl_owner sl with
          | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb0)
                              then upd_slot acc s0 (mk_slot_record (Some (role_env st, S (own_epoch st (role_env st)))) [] VisBoth OwnerNone) else acc
          | _ => acc end) (mb_phase_slots mb0) st1_base) by exact Hstep.
      assert (Hph_st : phase_of st m = mb_phase mb0) by (unfold phase_of; rewrite Emb; reflexivity).
      assert (Hph_st1 : phase_of st1 m = S (mb_phase mb0))
        by (unfold phase_of; rewrite Hst1_eq, F4; unfold st1_base; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity).
      assert (Hown_env1 : own_epoch st1 (role_env st1) = S (own_epoch st (role_env st))).
      { unfold own_epoch, role_env; rewrite Hst1_eq, F1, F3; unfold st1_base, upd_mbar, upd_role, set_role_vc, vc_set, role_env; cbn [es_n_roles es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity. }
      exists [(a, cluster_act_phase st a)], st1, (cluster_teach_mc st st1 ks a).
      split_and; try assumption.
      + apply cksched_one; [exact Hrd | exact Hs1 | reflexivity].
      + rewrite Hst1_eq, F1; reflexivity.
      + rewrite Hst1_eq, F2; reflexivity.
      + eapply step_same_queues; [| exact Hs1]; exact I.
      + intros r0 Hr0; unfold own_epoch; rewrite Hst1_eq, F3; unfold st1_base, upd_mbar, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hr0); reflexivity.
      + unfold own_epoch; rewrite Hst1_eq, F3; unfold st1_base, upd_mbar, upd_role, set_role_vc, vc_set; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity.
      + eexists; rewrite Hst1_eq, F4; unfold st1_base; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; split_and; try reflexivity; exact Hia.
      + intros m' Hm'; rewrite Hst1_eq, F4; unfold st1_base; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity.
      + intro y; rewrite Hst1_eq; exact (F5 y).
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl; reflexivity.
      + intros m' Hm'; unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); cbn [kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity.
      + intros m' Hm'; unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); cbn [kn_now]; unfold upd; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity.
      + unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase; rewrite Hph_st, Hph_st1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia)); cbn [kn_env]; rewrite Hown_env1; reflexivity.
    - (* Inductive case: cnt = S (S cnt'), pending_tx becomes S cnt' > 0, no phase close *)
      set (mb1 := mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0)
                    (mb_phase mb0) (mb_arrived mb0) (S cnt') (mb_issued_tmas mb0) (S (mb_completed_tmas mb0))
                    (mb_phase_vc mb0) (mb_phase_slots mb0) (mb_completed_vcs mb0)).
      assert (Hstep : st1 = upd_mbar st m mb1).
      { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
        rewrite Emb, Htx in Hs1; rewrite (proj2 (Nat.ltb_lt (mb_completed_tmas mb0) (mb_issued_tmas mb0)) ltac:(lia)) in Hs1; injection Hs1 as <-.
        unfold mbar_maybe_complete; cbn [mb_pending_tx]; rewrite andb_false_r; reflexivity. }
      assert (Hks1_eq : cluster_teach_mc st st1 ks a = ks).
      { unfold a; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase, phase_of;
          rewrite Hstep, Emb; cbn [es_mbars upd_mbar mb_phase]; rewrite !Nat.eqb_refl; reflexivity. }
      rewrite Hks1_eq in Hks1.
      assert (Emb1 : es_mbars st1 m = Some mb1) by (rewrite Hstep; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st1 ks p mb1 ltac:(lia) Hnext Hks1 Emb1 Hia Harr eq_refl ltac:(cbn; lia))
        as (tr2 & st2 & ks2 & Hck2 & Hinv2 & Hks2 & B1 & B2 & Bsq & Bown & Benv & Bmb & Bmbo & Bsl & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10).
      exists ((a, cluster_act_phase st a) :: tr2), st2, ks2.
      split_and; try assumption; try (rewrite B1, Hstep; reflexivity); try (rewrite B2, Hstep; reflexivity).
      + econstructor; [exact Hrd | exact Hs1 | reflexivity | rewrite Hks1_eq; exact Hck2].
      + eapply same_queues_trans; [eapply step_same_queues; [| exact Hs1]; exact I | exact Bsq].
      + intros r0 Hr0; rewrite Bown; [rewrite Hstep; reflexivity | rewrite Hstep; exact Hr0].
      + rewrite Hstep in Benv; exact Benv.
      + intros m' Hm'; rewrite Bmbo, Hstep; [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity | exact Hm'].
      + intro y; rewrite Hstep in Bsl; exact (Bsl y).
      + rewrite Hstep in K10; exact K10.
  Qed.

  (** Run one producer's chunk actions [cld_prod_chunk_acts cp P k t ck]. *)
  Lemma cksched_prod_one : forall k t ck st ks p tail,
    k < 2 -> t < T -> ck < C ->
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    let pr := cld_prod cp k in
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_n_roles st = 2 * n ->
    es_role_threads st = cld_threads ->
    all_mbars_known ks (kn_lead ks pr) ->
    (exists mbl, es_mbars st (cld_mfull cp k s) = Some mbl /\
      mb_init_arrivals mbl = 1 /\ mb_phase mbl = q /\ mb_arrived mbl = 0 /\ mb_pending_tx mbl = 0) ->
    (exists mbp, es_mbars st (cld_mfull cp (1 - k) s) = Some mbp /\ mb_phase mbp = q) ->
    (exists mbe, es_mbars st (cld_mempty cp k s) = Some mbe /\
      mb_phase mbe = q /\
      (forall p', q = S p' ->
        S p' <= count_of (kn_done ks (cld_mempty cp k s)) (FPhase (cld_mempty cp k s)) /\
        S p' <= count_of (kn_done ks (cld_mempty cp k s)) (FPhase (cld_mfull cp k s)) /\
        S p' <= count_of (kn_done ks (cld_mempty cp k s)) (FPhase (cld_mfull cp (1 - k) s)) /\
        (forall x, In x (cld_stage_slots cp k s) ->
          knows_readers st (kn_done ks (cld_mempty cp k s)) (cld_slot cp k x) = true) /\
        (forall x, In x (cld_stage_slots cp (1 - k) s) ->
          knows_readers st (kn_done ks (cld_mempty cp k s)) (cld_slot cp (1 - k) x) = true))) ->
    q <= S (count_of (kn_lead ks pr) (FPhase (cld_mempty cp k s))) ->
    (forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s) ->
      let sl := es_slots st (cld_slot cp k0 x) in
      kn_rf ks (cld_slot cp k0 x) = [] /\
      match q with
      | 0 => sl_writer sl = None /\ sl_readers sl = []
      | S p' => exists e, sl_writer sl = Some (env_r, e) /\
                  find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k0 s, S p'))
      end) ->
    p pr = cld_prod_chunk_acts cp P k t ck ++ tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall r0, p' r0 = set_prog p pr tail r0) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      same_queues st st' /\
      (forall r0, r0 <> pr -> own_epoch st' r0 = own_epoch st r0) /\
      own_epoch st pr <= own_epoch st' pr /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots st' y) = sl_readers (es_slots st y)) /\
      (forall x, In x (cld_local_slots cp k s) -> sl_owner (es_slots st' (cld_slot cp k x)) = OwnerTma (cld_mfull cp k s) q) /\
      (forall k0 x, k0 < 2 -> In x (cld_mc_slots cp k s) -> sl_owner (es_slots st' (cld_slot cp k0 x)) = OwnerTma (cld_mfull cp k0 s) q) /\
      (forall y, (forall x, In x (cld_local_slots cp k s) -> y <> cld_slot cp k x) ->
                 (forall k0 x, k0 < 2 -> In x (cld_mc_slots cp k s) -> y <> cld_slot cp k0 x) ->
                 es_slots st' y = es_slots st y) /\
      (exists mbl mbl', es_mbars st (cld_mfull cp k s) = Some mbl /\ es_mbars st' (cld_mfull cp k s) = Some mbl' /\
        mb_init_arrivals mbl' = 1 /\ mb_phase mbl' = q /\ mb_arrived mbl' = 1 /\
        mb_pending_tx mbl' = cld_total_legs cp k s /\
        mb_issued_tmas mbl' = mb_issued_tmas mbl + length (cld_local_slots cp k s) + length (cld_mc_slots cp k s) /\
        mb_completed_tmas mbl' = mb_completed_tmas mbl /\
        (forall y, In y (mb_phase_slots mbl') <->
          In y (mb_phase_slots mbl) \/
          (exists x, In x (cld_local_slots cp k s) /\ y = cld_slot cp k x) \/
          (exists x, In x (cld_mc_slots cp k s) /\ y = cld_slot cp k x))) /\
      (exists mbp mbp', es_mbars st (cld_mfull cp (1 - k) s) = Some mbp /\ es_mbars st' (cld_mfull cp (1 - k) s) = Some mbp' /\
        mb_init_arrivals mbp' = mb_init_arrivals mbp /\ mb_phase mbp' = q /\
        mb_arrived mbp' = mb_arrived mbp /\ mb_pending_tx mbp' = mb_pending_tx mbp /\
        mb_issued_tmas mbp' = mb_issued_tmas mbp + length (cld_mc_slots cp k s) /\
        mb_completed_tmas mbp' = mb_completed_tmas mbp /\
        (forall y, In y (mb_phase_slots mbp') <->
          In y (mb_phase_slots mbp) \/ (exists x, In x (cld_mc_slots cp k s) /\ y = cld_slot cp (1 - k) x))) /\
      (forall m, m <> cld_mfull cp 0 s -> m <> cld_mfull cp 1 s -> es_mbars st' m = es_mbars st m) /\
      kn_all ks' = kn_all ks /\ kn_fence ks' = kn_fence ks /\ kn_done ks' = kn_done ks /\
      kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall r0, r0 <> pr -> kn_lead ks' r0 = kn_lead ks r0) /\
      (forall f, count_of (kn_lead ks pr) f <= count_of (kn_lead ks' pr) f) /\
      q <= count_of (kn_lead ks' pr) (FPhase (cld_mempty cp k s)) /\
      (forall m f, count_of (kn_now ks m) f <= count_of (kn_now ks' m) f) /\
      q <= count_of (kn_now ks' (cld_mfull cp k s)) (FPhase (cld_mempty cp k s)) /\
      q <= count_of (kn_now ks' (cld_mfull cp (1 - k) s)) (FPhase (cld_mempty cp k s)).
  Proof.
    intros k t ck st ks p tail Hk Ht Hck g s q pr Hinv Hks Hnr Hrt Hmbar
           (mbl0 & Embl0 & Hia_l & Eph_l & Harr_l & Htx_l)
           (mbp0 & Embp0 & Eph_p)
           (mbe0 & Embe0 & Eph_e & Hdone_e) Hpk Hstg Hpr.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Htl_pos : 0 < cld_total_legs cp k s) by (apply cld_total_legs_pos; assumption).
    assert (Hm_neq : cld_mfull cp k s <> cld_mfull cp (1 - k) s)
      by (unfold cld_mfull, cld_n_mbars_cta; fold R; nia).
    assert (Hme_neq : cld_mempty cp k s <> cld_mfull cp k s /\ cld_mempty cp k s <> cld_mfull cp (1 - k) s)
      by (split; unfold cld_mempty, cld_mfull, cld_n_mbars_cta; fold R; nia).
    unfold cld_prod_chunk_acts in Hpr; fold C R g s q pr in Hpr.
    repeat rewrite <- app_assoc in Hpr.
    (* 1. prod_chunk_pre *)
    destruct (cksched_sc_list pr (cldp_prod_chunk_pre P k t ck) st ks p _ Hinv (cldp_Hprod_chunk_pre cp P Hpok k t ck Hk Ht Hck) Hpr)
      as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hp1 & A1 & _ & A3 & A4 & A5 & _ & _ & Asq & Aown).
    assert (Hks1 : ks_ok st1 ks) by (apply (ks_ok_lift_state st st1 ks); [intro r0; rewrite Aown; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* 2. ActMbarTryWait pr (mempty k s) (negb (Nat.odd q)) true *)
    set (aw := ActMbarTryWait pr (cld_mempty cp k s) (negb (Nat.odd q)) true).
    set (tail2 := cldp_prod_chunk_mid P k t ck ++ ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true :: cld_prod_tma_acts cp k s ++ cldp_prod_chunk_post P k t ck ++ tail).
    assert (Hp1_pr : p1 pr = aw :: tail2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : cluster_ready st1 p1 aw (set_prog p1 pr tail2)) by (eapply CReadyRole; [exact Hp1_pr | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st1 p1 aw _ Hinv1 Hrd2) as [Hne2 Hnext2].
    assert (Embe1 : es_mbars st1 (cld_mempty cp k s) = Some mbe0) by (rewrite A5; exact Embe0).
    assert (Hpar2 : Nat.odd (mb_phase mbe0) <> negb (Nat.odd q)) by (rewrite Eph_e; destruct (Nat.odd q); discriminate).
    destruct (trywait_step_some st1 pr (cld_mempty cp k s) (negb (Nat.odd q)) true mbe0 Embe1 Hpar2 Hne2) as [st2 Hs2].
    specialize (Hnext2 st2 Hs2).
    assert (Hnm2 : cluster_needs_met st1 ks aw = true).
    { unfold aw, cluster_needs_met, needs_met; unfold phase_of; rewrite Embe1, Eph_e.
      rewrite (proj2 (Hmbar k s Hk Hs)), (proj2 (Nat.leb_le _ _) Hpk); reflexivity. }
    set (ks2 := cluster_teach_mc st1 st2 ks aw).
    assert (Hks2 : ks_ok st2 ks2) by (exact (ks_ok_step st1 aw st2 ks Hs2 Hks1)).
    assert (Hst2 : es_n_roles st2 = es_n_roles st1 /\ es_role_threads st2 = es_role_threads st1 /\
                   es_slots st2 = es_slots st1 /\ es_mbars st2 = es_mbars st1 /\
                   (forall r0, r0 <> pr -> own_epoch st2 r0 = own_epoch st1 r0) /\ own_epoch st1 pr <= own_epoch st2 pr).
    { pose proof (epoch_step_own_epoch_mono st1 aw st2 pr Hs2) as Hm.
      fold aw in Hs2; unfold epoch_step in Hs2; destruct (act_wf st1 aw); [|discriminate]; unfold aw in Hs2; cbn [epoch_step_core] in Hs2.
      rewrite Embe1 in Hs2;
        repeat match type of Hs2 with (if ?b then _ else _) = _ => destruct b; try discriminate end.
      destruct (mb_phase mbe0) as [|pv]; [injection Hs2 as <-; split_and; try reflexivity; lia|].
      destruct (mb_completed_vcs mbe0 pv); [|discriminate]; injection Hs2 as <-; split_and; try reflexivity; try exact Hm.
      intros r0 Hr0; unfold own_epoch, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hr0); reflexivity. }
    destruct Hst2 as (B1 & B3 & B4 & B5 & Bown_o & Bown_p).
    assert (Hks2_q : q <= count_of (kn_lead ks2 pr) (FPhase (cld_mempty cp k s)) /\
                     q <= count_of (kn_lead ks2 pr) (FPhase (cld_mfull cp k s)) /\
                     q <= count_of (kn_lead ks2 pr) (FPhase (cld_mfull cp (1 - k) s))).
    { destruct q as [|q'] eqn:Eq; [repeat split; lia|].
      destruct (Hdone_e q' eq_refl) as (D1 & D2 & D3 & _ & _).
      unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl.
      repeat split; (eapply Nat.le_trans; [|apply count_of_join_ge_l]); assumption. }
    destruct Hks2_q as (Hq_me & Hq_mfl & Hq_mfp).
    (* 3. prod_chunk_mid *)
    set (p2 := set_prog p1 pr tail2).
    assert (Hp2_pr : p2 pr = cldp_prod_chunk_mid P k t ck ++ (ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true :: cld_prod_tma_acts cp k s ++ cldp_prod_chunk_post P k t ck ++ tail))
      by (unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (cksched_sc_list pr (cldp_prod_chunk_mid P k t ck) st2 ks2 p2 _ Hnext2 (cldp_Hprod_chunk_mid cp P Hpok k t ck Hk Ht Hck) Hp2_pr)
      as (tr3 & st3 & p3 & Hck3 & Hinv3 & Hp3 & C1 & _ & C3 & C4 & C5 & _ & _ & Csq & Cown).
    assert (Hks3 : ks_ok st3 ks2) by (apply (ks_ok_lift_state st2 st3 ks2); [intro r0; rewrite Cown; lia | intro m; unfold phase_of; rewrite C5; lia | exact C1 | exact Hks2]).
    (* 4. ActMbarExpectTx pr (mfull k s) (cld_total_legs cp k s) true *)
    set (ae := ActMbarExpectTx pr (cld_mfull cp k s) (cld_total_legs cp k s) true).
    set (tail4 := cld_prod_tma_acts cp k s ++ cldp_prod_chunk_post P k t ck ++ tail).
    assert (Hp3_pr : p3 pr = ae :: tail4) by (rewrite Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd4 : cluster_ready st3 p3 ae (set_prog p3 pr tail4)) by (eapply CReadyRole; [exact Hp3_pr | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st3 p3 ae _ Hinv3 Hrd4) as [Hne4 Hnext4].
    destruct (non_trywait_step_some st3 ae I Hne4) as [st4 Hs4].
    specialize (Hnext4 st4 Hs4).
    assert (Embl3 : es_mbars st3 (cld_mfull cp k s) = Some mbl0) by (rewrite C5, B5, A5; exact Embl0).
    assert (Embp3 : es_mbars st3 (cld_mfull cp (1 - k) s) = Some mbp0) by (rewrite C5, B5, A5; exact Embp0).
    assert (Hph_eq_l : count_of (kn_lead ks2 pr) (FPhase (cld_mfull cp k s)) = q).
    { destruct Hks3 as (_ & Hld & _); pose proof (know_le_count _ _ (FPhase (cld_mfull cp k s)) (Hld pr)) as Hub.
      cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Embl3, Eph_l in Hub; lia. }
    assert (Hph_eq_p : count_of (kn_lead ks2 pr) (FPhase (cld_mfull cp (1 - k) s)) = q).
    { destruct Hks3 as (_ & Hld & _); pose proof (know_le_count _ _ (FPhase (cld_mfull cp (1 - k) s)) (Hld pr)) as Hub.
      cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Embp3, Eph_p in Hub; lia. }
    assert (Hmbar2 : all_mbars_known ks2 (kn_lead ks2 pr)).
    { eapply all_mbars_known_mono; [intros k0 s0 _ _; unfold ks2, aw; split; reflexivity | | exact Hmbar].
      intro f; unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r. }
    assert (Hnm4 : cluster_needs_met st3 ks2 ae = true).
    { unfold ae, cluster_needs_met, needs_met; unfold phase_of; rewrite Embl3, Eph_l, (proj1 (Hmbar2 k s Hk Hs)), Hph_eq_l, Nat.eqb_refl; reflexivity. }
    set (ks4 := cluster_teach_mc st3 st4 ks2 ae).
    assert (Hks4 : ks_ok st4 ks4) by (exact (ks_ok_step st3 ae st4 ks2 Hs4 Hks3)).
    set (mbl1 := mk_mbar_record (mb_init_arrivals mbl0) (mb_init_role mbl0) (mb_init_vc mbl0) (mb_fenced_init mbl0)
                   (mb_phase mbl0) (S (mb_arrived mbl0)) (mb_pending_tx mbl0 + cld_total_legs cp k s)
                   (mb_issued_tmas mbl0) (mb_completed_tmas mbl0)
                   (vc_join (mb_phase_vc mbl0) (rs_vc (es_roles st3 pr)))
                   (mb_phase_slots mbl0) (mb_completed_vcs mbl0)).
    assert (Hst4 : st4 = upd_mbar st3 (cld_mfull cp k s) mbl1).
    { unfold epoch_step in Hs4; destruct (act_wf st3 ae); [|discriminate]; unfold ae in Hs4; cbn [epoch_step_core] in Hs4.
      rewrite Embl3 in Hs4; destruct (_ && _); [|discriminate]; injection Hs4 as <-.
      unfold mbar_maybe_complete; cbn [mb_pending_tx]; replace (mb_pending_tx mbl0 + cld_total_legs cp k s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia);
        rewrite andb_false_r; unfold mbl1; replace (mb_arrived mbl0 + 1) with (S (mb_arrived mbl0)) by lia; reflexivity. }
    assert (Hks4_eq : ks4 = set_kn ks2 (kn_all ks2) (kn_lead ks2) (upd (kn_now ks2) (cld_mfull cp k s) (know_join (kn_lead ks2 pr) (kn_now ks2 (cld_mfull cp k s))))).
    { unfold ks4, ae; cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase, phase_of;
        rewrite Hst4, Embl3; cbn [es_mbars upd_mbar mb_phase]; rewrite !Nat.eqb_refl; reflexivity. }
    (* Build prod_tma_ready for step 5 & 6 *)
    assert (Htr4 : prod_tma_ready k s q st4 ks4).
    { unfold prod_tma_ready; split_and; try exact Hks4; try (rewrite Hst4; cbn [es_n_roles es_role_threads upd_mbar]; congruence).
      - intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [-> | Hne];
          [rewrite Hks4_eq; split; [exact (proj1 (Hmbar2 k s Hk Hs)) | exact Hph_eq_l]
          |replace k0 with (1 - k) by lia; rewrite Hks4_eq; split; [exact (proj1 (Hmbar2 (1 - k) s ltac:(lia) Hs)) | exact Hph_eq_p]].
      - intros k0 x Hk0 Hx; destruct (Hstg k0 x Hk0 Hx) as [Hrf Hsl];
          assert (Hsl4 : es_slots st4 (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)) by (rewrite Hst4; cbn [es_slots upd_mbar]; rewrite C4, B4, A4; reflexivity).
        rewrite Hks4_eq; unfold knows_writer, knows_readers, knows_store_fence, knows_read_fences, role_env;
          rewrite Hsl4, Hst4; cbn [es_n_roles upd_mbar set_kn kn_lead kn_env kn_px kn_rf]; rewrite C1, B1, A1, Hnr.
        unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead kn_env kn_px kn_rf]; unfold upd; rewrite Nat.eqb_refl, Hrf.
        destruct q as [|q'] eqn:Eq.
        + destruct Hsl as [Hw Hr]; rewrite Hw, Hr; repeat split; reflexivity.
        + destruct Hsl as (e & Hw & Hfind); destruct (Hdone_e q' eq_refl) as (_ & _ & _ & Hr_l & Hr_p); rewrite Hw; fold env_r; rewrite Nat.eqb_refl, Hfind; repeat split; try reflexivity.
          * unfold knows; apply Nat.leb_le; destruct (Nat.eqb_spec k0 k) as [-> |];
              [eapply Nat.le_trans; [|apply count_of_join_ge_l]; exact (proj1 (proj2 (Hdone_e q' eq_refl)))
              |replace k0 with (1 - k) by lia; eapply Nat.le_trans; [|apply count_of_join_ge_l]; exact (proj1 (proj2 (proj2 (Hdone_e q' eq_refl))))].
          * assert (Hrd_st : knows_readers st (kn_done ks (cld_mempty cp k s)) (cld_slot cp k0 x) = true)
              by (destruct (Nat.eqb_spec k0 k) as [-> |]; [apply Hr_l; exact Hx | replace k0 with (1 - k) in * by lia; apply Hr_p; exact Hx]).
            unfold knows_readers in Hrd_st; eapply (knows_readers_mono st (kn_done ks (cld_mempty cp k s))); [intro f; apply count_of_join_ge_l | exact Hrd_st]. }
    (* 5. Local TMA issues *)
    set (p4 := set_prog p3 pr tail4).
    assert (Hp4_pr : p4 pr = map (fun x => ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x]) (cld_local_slots cp k s) ++
                             (flat_map (fun x => [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x];
                                                  ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) (cld_mc_slots cp k s) ++
                              cldp_prod_chunk_post P k t ck ++ tail)).
    { unfold p4, set_prog; rewrite Nat.eqb_refl; unfold tail4, cld_prod_tma_acts; fold pr; rewrite <- app_assoc; reflexivity. }
    assert (Hsub_loc : forall x, In x (cld_local_slots cp k s) -> In x (cld_stage_slots cp k s))
      by (intros x Hx; unfold cld_stage_slots; apply in_or_app; left; exact Hx).
    assert (Embl4 : es_mbars st4 (cld_mfull cp k s) = Some mbl1) by (rewrite Hst4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity).
    destruct (cksched_prod_tma_local k s q (cld_local_slots cp k s) st4 ks4 p4 _ Hk Hs Hsub_loc Hnext4 Htr4 (ex_intro _ mbl1 (conj Embl4 Eph_l)) Hp4_pr)
      as (tr5 & st5 & ks5 & p5 & Hck5 & Hinv5 & Htr5 & Hp5 & S5sq & S5own & S5sl & S5owx & S5owo & (mbl1' & mbl2 & Embl1' & Embl2 & L1 & L2 & L3 & L4 & L5 & L6 & L7) & S5mbo & K5a & K5l & K5f & K5d & K5e & K5px & K5i & K5rf & K5now).
    rewrite Embl4 in Embl1'; injection Embl1' as <-.
    (* 6. Multicast TMA issues *)
    assert (Hsub_mc : forall x, In x (cld_mc_slots cp k s) -> In x (cld_stage_slots cp k s) /\ In x (cld_stage_slots cp (1 - k) s)).
    { intros x Hx; split; unfold cld_stage_slots; apply in_or_app; right; apply in_or_app;
        destruct k as [|[|?]]; try lia; [left; exact Hx | right; exact Hx | left; exact Hx | right; exact Hx]. }
    assert (Embp5 : es_mbars st5 (cld_mfull cp (1 - k) s) = Some mbp0).
    { rewrite S5mbo by congruence; rewrite Hst4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hm_neq)); exact Embp3. }
    assert (Hp5_pr : p5 pr = flat_map (fun x => [ActMbarTmaIssue pr (cld_mfull cp k s) [cld_slot cp k x];
                                                 ActMbarTmaIssue pr (cld_mfull cp (1 - k) s) [cld_slot cp (1 - k) x]]) (cld_mc_slots cp k s) ++
                             (cldp_prod_chunk_post P k t ck ++ tail))
      by (rewrite Hp5; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (cksched_prod_tma_mc k s q (cld_mc_slots cp k s) st5 ks5 p5 _ Hk Hs Hsub_mc Hinv5 Htr5
                (ex_intro _ mbl2 (conj Embl2 (eq_trans L2 Eph_l))) (ex_intro _ mbp0 (conj Embp5 Eph_p)) Hp5_pr)
      as (tr6 & st6 & ks6 & p6 & Hck6 & Hinv6 & Htr6 & Hp6 & S6sq & S6own & S6sl & S6owx & S6owo & S6mb & S6mbo & K6a & K6l & K6f & K6d & K6e & K6px & K6i & K6rf & K6now & K6mc).
    (* 7. prod_chunk_post *)
    assert (Hp6_pr : p6 pr = cldp_prod_chunk_post P k t ck ++ tail) by (rewrite Hp6; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (cksched_sc_list pr (cldp_prod_chunk_post P k t ck) st6 ks6 p6 tail Hinv6 (cldp_Hprod_chunk_post cp P Hpok k t ck Hk Ht Hck) Hp6_pr)
      as (tr7 & st7 & p7 & Hck7 & Hinv7 & Hp7 & P7nr & _ & P7rt & P7sl & P7mb & _ & _ & S7sq & P7own).
    destruct Htr6 as (Hks6 & S6nr & S6rt & _).
    assert (Hks7 : ks_ok st7 ks6) by (apply (ks_ok_lift_state st6 st7 ks6); [intro r0; rewrite P7own; lia | intro m; unfold phase_of; rewrite P7mb; lia | exact P7nr | exact Hks6]).
    assert (Hmc_ne : cld_mc_slots cp k s <> []) by (apply cld_Hmc_nonempty; assumption).
    exists (tr1 ++ [(aw, cluster_act_phase st1 aw)] ++ tr3 ++ [(ae, cluster_act_phase st3 ae)] ++ tr5 ++ tr6 ++ tr7), st7, ks6, p7.
    split_and; try assumption.
    - eapply cksched_trans; [exact Hck1|]; eapply cksched_trans; [apply cksched_one; [exact Hrd2 | exact Hs2 | exact Hnm2]|].
      eapply cksched_trans; [exact Hck3|]; eapply cksched_trans; [apply cksched_one; [exact Hrd4 | exact Hs4 | exact Hnm4]|].
      eapply cksched_trans; [exact Hck5|]; eapply cksched_trans; [exact Hck6 | exact Hck7].
    - intro r0; unfold pr in *; rewrite Hp7; unfold set_prog; destruct (Nat.eqb_spec r0 (cld_prod cp k)) as [-> | Hne]; [reflexivity|];
        rewrite Hp6; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp5; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _) Hne); unfold p4, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp3;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); unfold p2, set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
    - rewrite P7nr, S6nr, Hnr; reflexivity.
    - rewrite P7rt, S6rt, Hrt; reflexivity.
    - eapply same_queues_trans; [exact Asq|]; eapply same_queues_trans; [eapply step_same_queues; [| exact Hs2]; exact I|];
        eapply same_queues_trans; [exact Csq|]; eapply same_queues_trans; [eapply step_same_queues; [| exact Hs4]; exact I|];
        eapply same_queues_trans; [exact S5sq|]; eapply same_queues_trans; [exact S6sq | exact S7sq].
    - intros r0 Hr0; rewrite P7own, S6own, S5own, Hst4; unfold own_epoch in *; cbn [es_roles upd_mbar]; rewrite Cown, Bown_o, Aown; [reflexivity | exact Hr0].
    - rewrite P7own, S6own, S5own, Hst4; unfold own_epoch in *; cbn [es_roles upd_mbar]; rewrite Cown, <- Aown; exact Bown_p.
    - intro y; rewrite P7sl; destruct (S6sl y) as [X1 X2]; destruct (S5sl y) as [Y1 Y2]; rewrite X1, X2, Y1, Y2, Hst4; cbn [es_slots upd_mbar]; rewrite C4, B4, A4; split; reflexivity.
    - intros x Hx; rewrite P7sl.
      destruct (In_dec Nat.eq_dec x (cld_mc_slots cp k s)) as [Hin | Hni]; [apply S6owx; assumption|].
      rewrite S6owo; [exact (S5owx x Hx)|].
      intros k0 x0 Hk0 Hx0 Heq; apply Hni.
      assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k s Hk Hs)); exact (Hsub_loc x Hx)).
      assert (Hx0_b : x0 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s Hk0 Hs));
        destruct (Nat.eqb_spec k0 k) as [-> |]; [exact (proj1 (Hsub_mc x0 Hx0)) | replace k0 with (1 - k) by lia; exact (proj2 (Hsub_mc x0 Hx0))]).
      assert (x = x0) by (unfold cld_slot in Heq; destruct k as [|[|?]]; destruct k0 as [|[|?]]; lia); subst; exact Hx0.
    - intros k0 x Hk0 Hx; rewrite P7sl; apply S6owx; assumption.
    - intros y Hnl Hnm; rewrite P7sl, S6owo by exact Hnm; rewrite S5owo by exact Hnl; rewrite Hst4; cbn [es_slots upd_mbar]; rewrite C4, B4, A4; reflexivity.
    - destruct (S6mb k Hk) as (ma & mb' & Ea & Eb & R1 & R2 & R3 & R4 & R5 & R6 & R7).
      rewrite Embl2 in Ea; injection Ea as <-.
      exists mbl0, mb'; rewrite P7mb; split_and; try assumption; try (rewrite R1, L1; exact Hia_l);
        try (rewrite R2, L2; exact Eph_l); try (rewrite R3, L3; cbn; lia);
        try (rewrite R4, L4; cbn; lia); try (rewrite R5, L5; cbn; lia); try (rewrite R6, L6; reflexivity).
      intro y; rewrite R7, L7; cbn [mb_phase_slots]; tauto.
    - destruct (S6mb (1 - k) ltac:(lia)) as (ma & mb' & Ea & Eb & R1 & R2 & R3 & R4 & R5 & R6 & R7).
      rewrite Embp5 in Ea; injection Ea as <-.
      exists mbp0, mb'; rewrite P7mb; split_and; try assumption; try congruence.
    - intros m Hm0 Hm1; rewrite P7mb, S6mbo by assumption;
        assert (Hml : m <> cld_mfull cp k s) by (destruct k as [|[|?]]; [exact Hm0 | exact Hm1 | lia]);
        rewrite S5mbo by exact Hml; rewrite Hst4; cbn [es_mbars upd_mbar];
        rewrite (proj2 (Nat.eqb_neq _ _) Hml), C5, B5, A5; reflexivity.
    - rewrite K6a, K5a, Hks4_eq; reflexivity.
    - rewrite K6f, K5f, Hks4_eq; reflexivity.
    - rewrite K6d, K5d, Hks4_eq; reflexivity.
    - rewrite K6e, K5e, Hks4_eq; reflexivity.
    - rewrite K6px, K5px, Hks4_eq; reflexivity.
    - rewrite K6i, K5i, Hks4_eq; reflexivity.
    - rewrite K6rf, K5rf, Hks4_eq; reflexivity.
    - intros r0 Hr0; rewrite K6l, K5l, Hks4_eq; unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead]; unfold upd;
        rewrite (proj2 (Nat.eqb_neq _ _) Hr0); reflexivity.
    - intro f; rewrite K6l, K5l, Hks4_eq; unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead]; unfold upd;
        rewrite Nat.eqb_refl; apply count_of_join_ge_r.
    - rewrite K6l, K5l, Hks4_eq; exact Hq_me.
    - intros m f; eapply Nat.le_trans; [|apply K6now]; eapply Nat.le_trans; [|apply K5now];
        rewrite Hks4_eq; cbn [set_kn kn_now]; unfold upd; destruct (Nat.eqb_spec m (cld_mfull cp k s)) as [-> |];
        [unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_now]; apply count_of_join_ge_r
        |unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_now]; lia].
    - eapply Nat.le_trans; [|apply K6now]; eapply Nat.le_trans; [|apply K5now];
        rewrite Hks4_eq; cbn [set_kn kn_now]; unfold upd; rewrite Nat.eqb_refl;
        eapply Nat.le_trans; [|apply count_of_join_ge_l]; exact Hq_me.
    - eapply Nat.le_trans; [|apply (K6mc Hmc_ne)]; rewrite K5l, Hks4_eq; exact Hq_me.
  Qed.

  (** Intermediate invariant after both producers & TMAs of chunk [(t, ck)] have completed
      (so [mfull] and [stage_env_ok] are at [S g], while [mempty], [cons_know], and [queues] are still at [g]). *)
  Record mid_k_inv (g : nat) (dr : bool) (clean : nat -> nat -> slot_id -> bool)
      (st : epoch_state) (ks : kstate) : Prop := {
    mk_ks_ok : ks_ok st ks;
    mk_meta : es_n_roles st = 2 * n /\ es_role_threads st = cld_threads;
    mk_env_bound : forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r;
    mk_inits : cld_mbar_inits_ok ks;
    mk_all_mbar : forall r, r < 2 * n -> all_mbars_known ks (kn_all ks r) /\ all_mbars_known ks (kn_lead ks r);
    mk_full_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      exists mb, es_mbars st (cld_mfull cp k0 s0) = Some mb /\
        mb_init_arrivals mb = 1 /\
        mb_phase mb = rev_of R (S g) s0 /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', rev_of R (S g) s0 = S p' ->
          S p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    mk_empty_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      let pe := rev_of R (if dr then g else g - 1) s0 in
      exists mb, es_mbars st (cld_mempty cp k0 s0) = Some mb /\
        mb_init_arrivals mb = cld_empty_arrivals cp /\
        mb_phase mb = pe /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', pe = S p' ->
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp (1 - k0) s0)) /\
          (forall x, In x (cld_stage_slots cp k0 s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp k0 x) = true) /\
          (forall x, In x (cld_stage_slots cp (1 - k0) s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp (1 - k0) x) = true));
    mk_prod_know : forall k0 s0, k0 < 2 -> s0 < R ->
      rev_of R (S g) s0 <= S (count_of (kn_lead ks (cld_prod cp k0)) (FPhase (cld_mempty cp k0 s0)));
    mk_cons_know : forall k0 c0 s0, k0 < 2 -> c0 < cld_n_cons cp -> s0 < R ->
      let pf := rev_of R g s0 in
      pf <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s0)) /\
      (forall p', pf = S p' ->
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s0)) /\
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    mk_stage : stage_env_ok (S g) st ks;
    mk_queues : cld_queues_ok g dr st;
    mk_priv_owner : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp ->
      (In x (cld_bulk_slots cp c0) \/ In x (cld_carry_slots cp c0)) ->
      let r := cld_role cp k0 c0 in
      let sl := es_slots st (cld_slot cp k0 x) in
      (match sl_writer sl with None => True | Some (q, e) => q = r /\ e <= own_epoch st r end) /\
      (forall q e, In (q, e) (sl_readers sl) -> q = r /\ e <= own_epoch st r);
    mk_bulk_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true;
    mk_carry_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_carry_slots cp c0) ->
      clean k0 c0 x = true ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true
  }.

  Lemma cksched_both_prods_and_tmas : forall t ck clean st ks p tail0 tail1,
    t < T -> ck < C ->
    let g := t * C + ck in
    let dr := (ck =? 0) in
    cld_inv cp P st p ->
    lock_k_inv g dr clean st ks ->
    p (cld_prod cp 0) = cld_prod_chunk_acts cp P 0 t ck ++ tail0 ->
    p (cld_prod cp 1) = cld_prod_chunk_acts cp P 1 t ck ++ tail1 ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      mid_k_inv g dr clean st' ks' /\
      p' (cld_prod cp 0) = tail0 /\
      p' (cld_prod cp 1) = tail1 /\
      (forall r0, r0 <> cld_prod cp 0 -> r0 <> cld_prod cp 1 -> p' r0 = p r0).
  Proof.
    intros t ck clean st ks p tail0 tail1 Ht Hck g dr Hinv Hlk Hp0 Hp1.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    set (s := g mod R).
    set (q := g / R).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hrev_g : rev_of R g s = q) by (unfold s, q; apply rev_of_at_mod).
    assert (Hrev_S : rev_of R (S g) s = S q) by (unfold s, q; rewrite rev_of_step_same, rev_of_at_mod; reflexivity).
    assert (Hrev_e : rev_of R (if dr then g else g - 1) s = q).
    { unfold dr; destruct (Nat.eqb_spec ck 0) as [-> | Hne]; [exact Hrev_g|].
      assert (Hg_pos : 0 < g) by (unfold g; lia).
      unfold s, q; rewrite rev_of_pred_same by exact Hg_pos; apply rev_of_at_mod. }
    assert (Henv_eq : role_env st = env_r) by (unfold role_env; exact (proj1 (lk_meta _ _ _ _ _ Hlk))).
    assert (Hpr_neq : cld_prod cp 0 <> cld_prod cp 1) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia).
    assert (Hpr_lt : cld_prod cp 0 < 2 * n /\ cld_prod cp 1 < 2 * n) by (unfold cld_prod, cld_role, n, cld_n_roles_cta; lia).
    assert (Hm_neq : cld_mfull cp 0 s <> cld_mfull cp 1 s) by (unfold cld_mfull, cld_n_mbars_cta; fold R; lia).
    (* Helper to extract stage s slot spec for cksched_prod_one *)
    assert (Hstg0 : forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s) ->
      let sl := es_slots st (cld_slot cp k0 x) in
      kn_rf ks (cld_slot cp k0 x) = [] /\
      match q with
      | 0 => sl_writer sl = None /\ sl_readers sl = []
      | S p' => exists e, sl_writer sl = Some (env_r, e) /\
                  find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k0 s, S p'))
      end).
    { intros k0 x Hk0 Hx; pose proof (lk_stage _ _ _ _ _ Hlk k0 s x Hk0 Hs Hx) as [Hrf Hrest].
      rewrite Hrev_g in Hrest; split; [exact Hrf | destruct q; [exact Hrest | exact (proj1 Hrest)]]. }
    (* 1. Producer 0 *)
    destruct (lk_full_ph _ _ _ _ _ Hlk 0 s ltac:(lia) Hs) as (mf0_0 & Emf0_0 & Hia0 & Eph0 & Harr0 & Htx0 & Hiss0 & Hcmp0 & Hps0 & _).
    destruct (lk_full_ph _ _ _ _ _ Hlk 1 s ltac:(lia) Hs) as (mf1_0 & Emf1_0 & Hia1 & Eph1 & Harr1 & Htx1 & Hiss1 & Hcmp1 & Hps1 & _).
    destruct (lk_empty_ph _ _ _ _ _ Hlk 0 s ltac:(lia) Hs) as (me0_0 & Eme0_0 & _ & Ephe0 & _ & _ & _ & _ & _ & Hde0).
    destruct (lk_empty_ph _ _ _ _ _ Hlk 1 s ltac:(lia) Hs) as (me1_0 & Eme1_0 & _ & Ephe1 & _ & _ & _ & _ & _ & Hde1).
    rewrite Hrev_g in Eph0, Eph1; rewrite Hrev_e in Ephe0, Ephe1, Hde0, Hde1.
    assert (Hpk0 : q <= S (count_of (kn_lead ks (cld_prod cp 0)) (FPhase (cld_mempty cp 0 s))))
      by (pose proof (lk_prod_know _ _ _ _ _ Hlk 0 s ltac:(lia) Hs); rewrite Hrev_g in H; exact H).
    assert (Hpk1 : q <= S (count_of (kn_lead ks (cld_prod cp 1)) (FPhase (cld_mempty cp 1 s))))
      by (pose proof (lk_prod_know _ _ _ _ _ Hlk 1 s ltac:(lia) Hs); rewrite Hrev_g in H; exact H).
    destruct (cksched_prod_one 0 t ck st ks p tail0 ltac:(lia) Ht Hck Hinv (lk_ks_ok _ _ _ _ _ Hlk)
                (proj1 (lk_meta _ _ _ _ _ Hlk)) (proj2 (lk_meta _ _ _ _ _ Hlk))
                (proj2 (lk_all_mbar _ _ _ _ _ Hlk (cld_prod cp 0) (proj1 Hpr_lt)))
                (ex_intro _ mf0_0 (conj Emf0_0 (conj Hia0 (conj Eph0 (conj Harr0 Htx0)))))
                (ex_intro _ mf1_0 (conj Emf1_0 Eph1))
                (ex_intro _ me0_0 (conj Eme0_0 (conj Ephe0 Hde0)))
                Hpk0 Hstg0 Hp0)
      as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1_eq & A1 & A2 & Asq & Aown_o & Aown_p & Asl & Aowl & Aowm & Aslo & (mf0_a & mf0_1 & Emf0a & Emf0_1 & F0_1 & F0_2 & F0_3 & F0_4 & F0_5 & F0_6 & F0_7) & (mf1_a & mf1_1 & Emf1a & Emf1_1 & F1_1 & F1_2 & F1_3 & F1_4 & F1_5 & F1_6 & F1_7) & Ambo1 & K1a & K1f & K1d & K1e & K1px & K1i & K1rf & K1lo & K1lp & K1q & K1nm & K1n0 & K1n1).
    assert (Hg_eq : t * C + ck = g) by reflexivity; assert (Hs_eq : g mod R = s) by reflexivity; assert (Hq_eq : g / R = q) by reflexivity.
    rewrite ?Hg_eq, ?Hs_eq, ?Hq_eq in *; cbn [Nat.sub] in Emf1a, Emf1_1, F1_7, K1n1.
    rewrite Emf0_0 in Emf0a; injection Emf0a as <-; rewrite Emf1_0 in Emf1a; injection Emf1a as <-.
    (* 2. Producer 1 *)
    assert (Hp1_1 : p1 (cld_prod cp 1) = cld_prod_chunk_acts cp P 1 t ck ++ tail1)
      by (rewrite Hp1_eq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hpr_neq)); exact Hp1).
    assert (Hmbar1 : all_mbars_known ks1 (kn_lead ks1 (cld_prod cp 1))).
    { rewrite (K1lo (cld_prod cp 1) (not_eq_sym Hpr_neq)); eapply all_mbars_known_mono with (ks1 := ks) (k1 := kn_lead ks (cld_prod cp 1));
        [intros k0 s0 _ _; rewrite K1i; split; reflexivity | intro; lia | exact (proj2 (lk_all_mbar _ _ _ _ _ Hlk (cld_prod cp 1) (proj2 Hpr_lt)))]. }
    assert (Eme1_1 : es_mbars st1 (cld_mempty cp 1 s) = Some me1_0)
      by (rewrite Ambo1; [exact Eme1_0 | unfold cld_mempty, cld_mfull, cld_n_mbars_cta; fold R; lia | unfold cld_mempty, cld_mfull, cld_n_mbars_cta; fold R; lia]).
    assert (Hde1_1 : forall p', q = S p' ->
        S p' <= count_of (kn_done ks1 (cld_mempty cp 1 s)) (FPhase (cld_mempty cp 1 s)) /\
        S p' <= count_of (kn_done ks1 (cld_mempty cp 1 s)) (FPhase (cld_mfull cp 1 s)) /\
        S p' <= count_of (kn_done ks1 (cld_mempty cp 1 s)) (FPhase (cld_mfull cp 0 s)) /\
        (forall x, In x (cld_stage_slots cp 1 s) -> knows_readers st1 (kn_done ks1 (cld_mempty cp 1 s)) (cld_slot cp 1 x) = true) /\
        (forall x, In x (cld_stage_slots cp 0 s) -> knows_readers st1 (kn_done ks1 (cld_mempty cp 1 s)) (cld_slot cp 0 x) = true)).
    { intros p' Ep'; rewrite K1d; destruct (Hde1 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
        intros x Hx; unfold knows_readers in *; rewrite (proj2 (Asl _)); [apply X4; exact Hx | apply X5; exact Hx]. }
    assert (Hstg1 : forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s) ->
      let sl := es_slots st1 (cld_slot cp k0 x) in
      kn_rf ks1 (cld_slot cp k0 x) = [] /\
      match q with
      | 0 => sl_writer sl = None /\ sl_readers sl = []
      | S p' => exists e, sl_writer sl = Some (env_r, e) /\
                  find (fun z => fst z =? e) (kn_env ks1) = Some (e, (cld_mfull cp k0 s, S p'))
      end).
    { intros k0 x Hk0 Hx; cbv zeta; destruct (Hstg0 k0 x Hk0 Hx) as [Hr Hrest]; destruct (Asl (cld_slot cp k0 x)) as [Sw Sr];
        rewrite K1rf, K1e; split; [exact Hr | destruct q; [rewrite Sw, Sr; exact Hrest | destruct Hrest as (e & He1 & He2); exists e; rewrite Sw; split; assumption]]. }
    assert (Hpk1_1 : q <= S (count_of (kn_lead ks1 (cld_prod cp 1)) (FPhase (cld_mempty cp 1 s))))
      by (rewrite (K1lo (cld_prod cp 1) (not_eq_sym Hpr_neq)); exact Hpk1).
    destruct (cksched_prod_one 1 t ck st1 ks1 p1 tail1 ltac:(lia) Ht Hck Hinv1 Hks1
                (eq_trans A1 (proj1 (lk_meta _ _ _ _ _ Hlk))) (eq_trans A2 (proj2 (lk_meta _ _ _ _ _ Hlk)))
                Hmbar1
                (ex_intro _ mf1_1 (conj Emf1_1 (conj (eq_trans F1_1 Hia1) (conj F1_2 (conj (eq_trans F1_3 Harr1) (eq_trans F1_4 Htx1))))))
                (ex_intro _ mf0_1 (conj Emf0_1 F0_2))
                (ex_intro _ me1_0 (conj Eme1_1 (conj Ephe1 Hde1_1)))
                Hpk1_1 Hstg1 Hp1_1)
      as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2_eq & B1 & B2 & Bsq & Bown_o & Bown_p & Bsl & Bowl & Bowm & Bslo & (mf1_b & mf1_2 & Emf1b & Emf1_2 & G1_1 & G1_2 & G1_3 & G1_4 & G1_5 & G1_6 & G1_7) & (mf0_b & mf0_2 & Emf0b & Emf0_2 & G0_1 & G0_2 & G0_3 & G0_4 & G0_5 & G0_6 & G0_7) & Ambo2 & K2a & K2f & K2d & K2e & K2px & K2i & K2rf & K2lo & K2lp & K2q & K2nm & K2n1 & K2n0).
    rewrite ?Hg_eq, ?Hs_eq, ?Hq_eq in *; cbn [Nat.sub] in Emf0b, Emf0_2, G0_7, K2n0.
    rewrite Emf1_1 in Emf1b; injection Emf1b as <-; rewrite Emf0_1 in Emf0b; injection Emf0b as <-.
    (* 3. TMA completes on mfull 0 s *)
    assert (Htl0_pos : 1 <= cld_total_legs cp 0 s) by (pose proof (cld_total_legs_pos 0 s ltac:(lia) Hs); lia).
    assert (Htl1_pos : 1 <= cld_total_legs cp 1 s) by (pose proof (cld_total_legs_pos 1 s ltac:(lia) Hs); lia).
    assert (Hiss0_eq : mb_completed_tmas mf0_2 + cld_total_legs cp 0 s = mb_issued_tmas mf0_2)
      by (unfold cld_total_legs; lia).
    assert (Hiss1_eq : mb_completed_tmas mf1_2 + cld_total_legs cp 1 s = mb_issued_tmas mf1_2)
      by (unfold cld_total_legs; lia).
    destruct (cksched_tma_completes (cld_mfull cp 0 s) (cld_total_legs cp 0 s) st2 ks2 p2 mf0_2
                Htl0_pos Hinv2 Hks2 Emf0_2 (eq_trans G0_1 F0_1) (eq_trans G0_3 F0_3) (eq_trans G0_4 F0_4) Hiss0_eq)
      as (tr3 & st3 & ks3 & Hck3 & Hinv3 & Hks3 & C1 & C2 & Csq & Cown_o & Cown_e & (mf0_3 & Emf0_3 & Cia0 & Cph0 & Carr0 & Ctx0 & Ciss0 & Ccmp0 & Cps0) & Cmbo3 & Csl & K3a & K3l & K3f & K3px & K3i & K3rf & K3d0 & K3do & K3no & K3env).
    (* 4. TMA completes on mfull 1 s *)
    assert (Emf1_3 : es_mbars st3 (cld_mfull cp 1 s) = Some mf1_2) by (rewrite Cmbo3; [exact Emf1_2 | congruence]).
    destruct (cksched_tma_completes (cld_mfull cp 1 s) (cld_total_legs cp 1 s) st3 ks3 p2 mf1_2
                Htl1_pos Hinv3 Hks3 Emf1_3 G1_1 G1_3 G1_4 Hiss1_eq)
      as (tr4 & st4 & ks4 & Hck4 & Hinv4 & Hks4 & D1 & D2 & Dsq & Down_o & Down_e & (mf1_4 & Emf1_4 & Dia1 & Dph1 & Darr1 & Dtx1 & Diss1 & Dcmp1 & Dps1) & Dmbo4 & Dsl & K4a & K4l & K4f & K4px & K4i & K4rf & K4d1 & K4do & K4no & K4env).
    (* Characterize mb_phase_slots and sl_owner of mf0_2 and mf1_2 *)
    assert (Hps_char : forall k0 y, k0 < 2 ->
      (In y (mb_phase_slots (if k0 =? 0 then mf0_2 else mf1_2)) <->
       exists x, In x (cld_stage_slots cp k0 s) /\ y = cld_slot cp k0 x)).
    { intros k0 y Hk0; destruct k0 as [|[|?]]; try lia; cbn [Nat.eqb]; unfold cld_stage_slots.
      - rewrite G0_7, F0_7, Hps0; cbn [In]; split;
          [intros [[[] | [(x & Hx & ->) | (x & Hx & ->)]] | (x & Hx & ->)]; exists x; split; try reflexivity; apply in_or_app; [left; exact Hx | right; apply in_or_app; left; exact Hx | right; apply in_or_app; right; exact Hx]
          |intros (x & Hx & ->); apply in_app_iff in Hx as [Hx | Hx]; [left; right; left; exists x; auto | apply in_app_iff in Hx as [Hx | Hx]; [left; right; right; exists x; auto | right; exists x; auto]]].
      - rewrite G1_7, F1_7, Hps1; cbn [In]; split;
          [intros [[[] | (x & Hx & ->)] | [(x & Hx & ->) | (x & Hx & ->)]]; exists x; split; try reflexivity; apply in_or_app; [right; apply in_or_app; left; exact Hx | left; exact Hx | right; apply in_or_app; right; exact Hx]
          |intros (x & Hx & ->); apply in_app_iff in Hx as [Hx | Hx]; [right; left; exists x; auto | apply in_app_iff in Hx as [Hx | Hx]; [left; right; exists x; auto | right; right; exists x; auto]]]. }
    assert (How_char : forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s) ->
      sl_owner (es_slots st2 (cld_slot cp k0 x)) = OwnerTma (cld_mfull cp k0 s) q).
    { intros k0 x Hk0 Hx; unfold cld_stage_slots in Hx; apply in_app_iff in Hx as [Hloc | Hmc].
      - destruct k0 as [|[|?]]; try lia; [|apply Bowl; exact Hloc].
        destruct (In_dec Nat.eq_dec x (cld_mc_slots cp 1 s)) as [Hin | Hni]; [apply Bowm; [lia | exact Hin]|].
        rewrite Bslo; [apply Aowl; exact Hloc | intros x0 Hx0 Heq; pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs) x ltac:(unfold cld_stage_slots; apply in_or_app; left; exact Hloc)) as Hxb; cbn beta in Hxb; unfold cld_slot in Heq; lia
                                               | intros k1 x1 Hk1 Hx1 Heq; apply Hni;
                                                 assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs)); unfold cld_stage_slots; apply in_or_app; left; exact Hloc);
                                                 assert (Hx1_b : x1 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; right; exact Hx1);
                                                 assert (x = x1) by (unfold cld_slot in Heq; destruct k1 as [|[|?]]; lia); subst; exact Hx1].
      - apply in_app_iff in Hmc as [Hmc0 | Hmc1]; [|apply Bowm; assumption].
        destruct (In_dec Nat.eq_dec x (cld_mc_slots cp 1 s)) as [Hin | Hni]; [apply Bowm; [exact Hk0 | exact Hin]|].
        destruct (In_dec Nat.eq_dec x (cld_local_slots cp 1 s)) as [Hinl | Hnil];
          [destruct k0 as [|[|?]]; try lia; [|apply Bowl; exact Hinl]|].
        + rewrite Bslo; [apply Aowm; [lia | exact Hmc0]
                        |intros x0 Hx0 Heq; assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; left; exact Hmc0); unfold cld_slot in Heq; lia
                        |intros k1 x1 Hk1 Hx1 Heq; apply Hni;
                         assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; left; exact Hmc0);
                         assert (Hx1_b : x1 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; right; exact Hx1);
                         assert (x = x1) by (unfold cld_slot in Heq; destruct k1 as [|[|?]]; lia); subst; exact Hx1].
        + rewrite Bslo; [apply Aowm; [exact Hk0 | exact Hmc0]
                        |intros x0 Hx0 Heq; apply Hnil;
                         assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s Hk0 Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; left; exact Hmc0);
                         assert (Hx0_b : x0 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 1 s ltac:(lia) Hs)); unfold cld_stage_slots; apply in_or_app; left; exact Hx0);
                         assert (x = x0) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; lia); subst; exact Hx0
                        |intros k1 x1 Hk1 Hx1 Heq; apply Hni;
                         assert (Hx_b : x < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s Hk0 Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; left; exact Hmc0);
                         assert (Hx1_b : x1 < cld_S cp) by (eapply (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs)); unfold cld_stage_slots; apply in_or_app; right; apply in_or_app; right; exact Hx1);
                         assert (x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); subst; exact Hx1]. }
    (* Disjointness of CTA 0 and CTA 1 stage s slots *)
    assert (Hslot_cta_disj : forall x0 x1, In x0 (cld_stage_slots cp 0 s) -> In x1 (cld_stage_slots cp 1 s) -> cld_slot cp 0 x0 <> cld_slot cp 1 x1).
    { intros x0 x1 Hx0 Hx1; pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs) x0 Hx0) as Hxb; cbn beta in Hxb; unfold cld_slot; lia. }
    assert (Henv2_eq : role_env st2 = env_r /\ role_env st3 = env_r)
      by (unfold role_env; rewrite C1, B1, A1, (proj1 (lk_meta _ _ _ _ _ Hlk)); split; reflexivity).
    destruct Henv2_eq as [Hre2 Hre3].
    assert (Henv_own : own_epoch st2 env_r = own_epoch st env_r /\
                       own_epoch st3 env_r = S (own_epoch st env_r) /\
                       own_epoch st4 env_r = S (S (own_epoch st env_r))).
    { assert (Hne0 : env_r <> cld_prod cp 0) by (unfold env_r, cld_prod, cld_role, n, cld_n_roles_cta; lia).
      assert (Hne1 : env_r <> cld_prod cp 1) by (unfold env_r, cld_prod, cld_role, n, cld_n_roles_cta; lia).
      assert (He2 : own_epoch st2 env_r = own_epoch st env_r) by (rewrite Bown_o by exact Hne1; apply Aown_o; exact Hne0).
      rewrite Hre2 in Cown_e; rewrite Hre3 in Down_e; split_and; [exact He2 | congruence | congruence]. }
    destruct Henv_own as (He_st2 & He_st3 & He_st4).
    assert (Henv_old_lt3 : forall e0 v0, In (e0, v0) (kn_env ks) -> e0 < S (own_epoch st env_r))
      by (intros e0 v0 Hin; pose proof (lk_env_bound _ _ _ _ _ Hlk e0 v0 Hin); lia).
    assert (Henv_old_lt4 : forall e0 v0, In (e0, v0) (kn_env ks3) -> e0 < S (S (own_epoch st env_r))).
    { intros e0 v0 Hin; rewrite K3env, K2e, K1e, Hre2, He_st2 in Hin; destruct Hin as [Heq | Hin];
        [injection Heq as <- _; lia | pose proof (Henv_old_lt3 e0 v0 Hin); lia]. }
    assert (Hfind_pres : forall e v, find (fun z => fst z =? e) (kn_env ks) = Some (e, v) ->
                                     find (fun z => fst z =? e) (kn_env ks4) = Some (e, v)).
    { intros e v Hf; rewrite K4env; apply find_env_cons_old;
        [intros e0 v0 Hin; rewrite Hre3, He_st3; exact (Henv_old_lt4 e0 v0 Hin)|].
      rewrite K3env, K2e, K1e; apply find_env_cons_old;
        [intros e0 v0 Hin; rewrite Hre2, He_st2; exact (Henv_old_lt3 e0 v0 Hin) | exact Hf]. }
    assert (Hsq04 : same_queues st st4)
      by (eapply same_queues_trans; [exact Asq|]; eapply same_queues_trans; [exact Bsq|]; eapply same_queues_trans; [exact Csq | exact Dsq]).
    (* Assemble final result *)
    exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p2.
    split_and; try assumption.
    - eapply cksched_trans; [exact Hck1|]; eapply cksched_trans; [exact Hck2|]; eapply cksched_trans; [exact Hck3 | exact Hck4].
    - constructor; try exact Hks4.
      + (* mk_meta *)
        split; [rewrite D1, C1, B1, A1; exact (proj1 (lk_meta _ _ _ _ _ Hlk))
               |rewrite D2, C2, B2, A2; exact (proj2 (lk_meta _ _ _ _ _ Hlk))].
      + (* mk_env_bound *)
        intros e v Hin; rewrite K4env, Hre3, He_st3 in Hin; rewrite He_st4;
          destruct Hin as [Heq | Hin]; [injection Heq as <- _; lia | pose proof (Henv_old_lt4 e v Hin); lia].
      + (* mk_inits *)
        unfold cld_mbar_inits_ok; rewrite K4i, K3i, K2i, K1i; exact (lk_inits _ _ _ _ _ Hlk).
      + (* mk_all_mbar *)
        intros r Hr; destruct (lk_all_mbar _ _ _ _ _ Hlk r Hr) as [Ha Hl]; split.
        * rewrite K4a, K3a, K2a, K1a; eapply all_mbars_known_mono with (ks1 := ks) (k1 := kn_all ks r);
            [intros k0 s0 _ _; rewrite K4i, K3i, K2i, K1i; split; reflexivity | intro; lia | exact Ha].
        * rewrite K4l, K3l; eapply all_mbars_known_mono with (ks1 := ks) (k1 := kn_lead ks r);
            [intros k0 s0 _ _; rewrite K4i, K3i, K2i, K1i; split; reflexivity | | exact Hl].
          intro f; destruct (Nat.eqb_spec r (cld_prod cp 1)) as [-> | Hne1];
            [eapply Nat.le_trans; [|apply K2lp]; rewrite K1lo by (intro Hc; apply Hpr_neq; symmetry; exact Hc); lia
            |rewrite K2lo by exact Hne1; destruct (Nat.eqb_spec r (cld_prod cp 0)) as [-> | Hne0]; [apply K1lp | rewrite K1lo by exact Hne0; lia]].
      + (* mk_full_ph *)
        intros k0 s0 Hk0 Hs0; destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
        * rewrite Hrev_S.
          destruct k0 as [|[|?]]; try lia.
          -- exists mf0_3; rewrite Dmbo4 by exact Hm_neq; split_and; try assumption; [rewrite Cph0, G0_2; reflexivity|].
             intros p' Hp'; injection Hp' as <-.
             rewrite K4do by exact Hm_neq; rewrite K3d0, G0_2; split_and.
             ++ rewrite count_of_learn_same; lia.
             ++ rewrite count_of_learn_other by (intro Hc; injection Hc; unfold cld_mfull, cld_mempty, cld_n_mbars_cta; fold R; lia); eapply Nat.le_trans; [exact K1n0 | apply K2nm].
             ++ rewrite count_of_learn_other by (intro Hc; injection Hc; unfold cld_mfull, cld_mempty, cld_n_mbars_cta; fold R; lia); exact K2n0.
          -- exists mf1_4; split_and; try assumption; [rewrite Dph1, G1_2; reflexivity|].
             intros p' Hp'; injection Hp' as <-.
             rewrite K4d1, G1_2, K3no by (intro Hc; apply Hm_neq; symmetry; exact Hc); split_and.
             ++ rewrite count_of_learn_same; lia.
             ++ rewrite count_of_learn_other by (intro Hc; injection Hc; unfold cld_mfull, cld_mempty, cld_n_mbars_cta; fold R; lia); exact K2n1.
             ++ rewrite count_of_learn_other by (intro Hc; injection Hc; unfold cld_mfull, cld_mempty, cld_n_mbars_cta; fold R; lia); eapply Nat.le_trans; [exact K1n1 | apply K2nm].
        * rewrite (rev_of_step_other g s0 Hs0 Hnes).
          assert (Hne0 : cld_mfull cp k0 s0 <> cld_mfull cp 0 s) by (unfold cld_mfull, cld_n_mbars_cta; destruct k0 as [|[|?]]; fold R; lia).
          assert (Hne1 : cld_mfull cp k0 s0 <> cld_mfull cp 1 s) by (unfold cld_mfull, cld_n_mbars_cta; destruct k0 as [|[|?]]; fold R; lia).
          destruct (lk_full_ph _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
          exists mb; rewrite Dmbo4, Cmbo3, Ambo2, Ambo1 by assumption;
            rewrite K4do, K3do, K2d, K1d by assumption; split_and; assumption.
      + (* mk_empty_ph *)
        intros k0 s0 Hk0 Hs0; set (pe := rev_of R (if dr then g else g - 1) s0).
        assert (Hne0 : cld_mempty cp k0 s0 <> cld_mfull cp 0 s) by (unfold cld_mempty, cld_mfull, cld_n_mbars_cta; destruct k0 as [|[|?]]; fold R; lia).
        assert (Hne1 : cld_mempty cp k0 s0 <> cld_mfull cp 1 s) by (unfold cld_mempty, cld_mfull, cld_n_mbars_cta; destruct k0 as [|[|?]]; fold R; lia).
        destruct (lk_empty_ph _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8); fold pe in M2, M8.
        exists mb; rewrite Dmbo4, Cmbo3, Ambo2, Ambo1 by assumption; rewrite K4do, K3do, K2d, K1d by assumption; split_and; try assumption.
        intros p' Ep'; destruct (M8 p' Ep') as (E1 & E2 & E3 & E4 & E5); split_and; try assumption;
          intros x Hx; destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
        * (* s0 = s: readers became [] after TMA complete! *)
          unfold knows_readers; destruct k0 as [|[|?]]; try lia.
          -- destruct (Dsl (cld_slot cp 0 x)) as [_ Dno]; rewrite Dno;
               [destruct (Csl (cld_slot cp 0 x)) as [Cy _]; rewrite Cy; [reflexivity | split; [apply (proj2 (Hps_char 0 _ ltac:(lia))); exists x; auto | rewrite G0_2; apply How_char; [lia | exact Hx]]]
               |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hslot_cta_disj x x1 Hx Hx1 Heq)].
          -- destruct (Dsl (cld_slot cp 1 x)) as [Dy _]; rewrite Dy;
               [reflexivity
               |split; [apply (proj2 (Hps_char 1 _ ltac:(lia))); exists x; auto
                       |destruct (Csl (cld_slot cp 1 x)) as [_ Cno]; rewrite Cno;
                        [rewrite G1_2; apply How_char; [lia | exact Hx]
                        |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hslot_cta_disj x0 x Hx0 Hx (eq_sym Heq))]]].
        * (* s0 <> s: stage s0 slots completely untouched! *)
          assert (Hnt : sl_readers (es_slots st4 (cld_slot cp k0 x)) = sl_readers (es_slots st (cld_slot cp k0 x))).
          { destruct (Dsl (cld_slot cp k0 x)) as [_ Dno]; rewrite Dno;
              [destruct (Csl (cld_slot cp k0 x)) as [_ Cno]; rewrite Cno;
               [rewrite (proj2 (Bsl _)), (proj2 (Asl _)); reflexivity
               |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq);
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s0 Hk0 Hs0) x Hx) as Hxb;
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs) x0 Hx0) as Hx0b; cbn beta in Hxb, Hx0b;
                destruct k0 as [|[|?]]; unfold cld_slot in Heq; try lia; assert (x = x0) by lia; subst x0; exact (cld_Hstage_disj cp Hwf 0 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx0)]
              |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq);
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s0 Hk0 Hs0) x Hx) as Hxb;
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 1 s ltac:(lia) Hs) x1 Hx1) as Hx1b; cbn beta in Hxb, Hx1b;
               destruct k0 as [|[|?]]; unfold cld_slot in Heq; try lia; assert (x = x1) by lia; subst x1; exact (cld_Hstage_disj cp Hwf 1 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx1)]. }
          unfold knows_readers; rewrite Hnt; apply E4; exact Hx.
        * (* peer CTA (1 - k0), s0 = s *)
          unfold knows_readers; destruct k0 as [|[|?]]; try lia; cbn [Nat.sub].
          -- destruct (Dsl (cld_slot cp 1 x)) as [Dy _]; rewrite Dy;
               [reflexivity
               |split; [apply (proj2 (Hps_char 1 _ ltac:(lia))); exists x; auto
                       |destruct (Csl (cld_slot cp 1 x)) as [_ Cno]; rewrite Cno;
                        [rewrite G1_2; apply How_char; [lia | exact Hx]
                        |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hslot_cta_disj x0 x Hx0 Hx (eq_sym Heq))]]].
          -- destruct (Dsl (cld_slot cp 0 x)) as [_ Dno]; rewrite Dno;
               [destruct (Csl (cld_slot cp 0 x)) as [Cy _]; rewrite Cy; [reflexivity | split; [apply (proj2 (Hps_char 0 _ ltac:(lia))); exists x; auto | rewrite G0_2; apply How_char; [lia | exact Hx]]]
               |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hslot_cta_disj x x1 Hx Hx1 Heq)].
        * (* peer CTA (1 - k0), s0 <> s *)
          assert (Hnt : sl_readers (es_slots st4 (cld_slot cp (1 - k0) x)) = sl_readers (es_slots st (cld_slot cp (1 - k0) x))).
          { destruct (Dsl (cld_slot cp (1 - k0) x)) as [_ Dno]; rewrite Dno;
              [destruct (Csl (cld_slot cp (1 - k0) x)) as [_ Cno]; rewrite Cno;
               [rewrite (proj2 (Bsl _)), (proj2 (Asl _)); reflexivity
               |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq);
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf (1 - k0) s0 ltac:(lia) Hs0) x Hx) as Hxb;
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs) x0 Hx0) as Hx0b; cbn beta in Hxb, Hx0b;
                destruct k0 as [|[|?]]; unfold cld_slot in Heq; cbn [Nat.sub] in *; try lia; assert (x = x0) by lia; subst x0; exact (cld_Hstage_disj cp Hwf 0 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx0)]
              |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq);
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf (1 - k0) s0 ltac:(lia) Hs0) x Hx) as Hxb;
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 1 s ltac:(lia) Hs) x1 Hx1) as Hx1b; cbn beta in Hxb, Hx1b;
               destruct k0 as [|[|?]]; unfold cld_slot in Heq; cbn [Nat.sub] in *; try lia; assert (x = x1) by lia; subst x1; exact (cld_Hstage_disj cp Hwf 1 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx1)]. }
          unfold knows_readers; rewrite Hnt; apply E5; exact Hx.
      + (* mk_prod_know *)
        intros k0 s0 Hk0 Hs0; rewrite K4l, K3l; destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
        * rewrite Hrev_S.
          destruct k0 as [|[|?]]; [rewrite K2lo by exact Hpr_neq; lia | lia | lia].
        * rewrite (rev_of_step_other g s0 Hs0 Hnes).
          pose proof (lk_prod_know _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as Hpk_old.
          destruct k0 as [|[|?]];
            [rewrite K2lo by exact Hpr_neq; pose proof (K1lp (FPhase (cld_mempty cp 0 s0))); lia
            |pose proof (K2lp (FPhase (cld_mempty cp 1 s0))); rewrite K1lo in H by (intro Hc; apply Hpr_neq; symmetry; exact Hc); lia
            |lia].
      + (* mk_cons_know *)
        intros k0 c0 s0 Hk0 Hc0 Hs0; rewrite K4a, K3a, K2a, K1a; exact (lk_cons_know _ _ _ _ _ Hlk k0 c0 s0 Hk0 Hc0 Hs0).
      + (* mk_stage *)
        intros k0 s0 x Hk0 Hs0 Hx; rewrite K4rf, K3rf, K2rf, K1rf.
        destruct (lk_stage _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest].
        split; [exact Hrf|].
        destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
        * rewrite Hrev_S.
          destruct k0 as [|[|?]]; try lia.
          -- assert (Hsl4 : es_slots st4 (cld_slot cp 0 x) = mk_slot_record (Some (env_r, S (own_epoch st env_r))) [] VisBoth OwnerNone).
             { destruct (Dsl (cld_slot cp 0 x)) as [_ Dno]; rewrite Dno;
                 [destruct (Csl (cld_slot cp 0 x)) as [Cy _]; rewrite Cy; [rewrite Hre2, He_st2; reflexivity | split; [apply (proj2 (Hps_char 0 _ ltac:(lia))); exists x; auto | rewrite G0_2; apply How_char; [lia | exact Hx]]]
                 |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hslot_cta_disj x x1 Hx Hx1 Heq)]. }
             rewrite Hsl4; split; [|intros ? ? []].
             exists (S (own_epoch st env_r)); split; [reflexivity|].
             rewrite K4env; apply find_env_cons_old;
               [intros e0 v0 Hin; rewrite Hre3, He_st3; exact (Henv_old_lt4 e0 v0 Hin)|].
             rewrite K3env, Hre2, He_st2, G0_2; cbn [find fst]; rewrite Nat.eqb_refl; reflexivity.
          -- assert (Hsl4 : es_slots st4 (cld_slot cp 1 x) = mk_slot_record (Some (env_r, S (S (own_epoch st env_r)))) [] VisBoth OwnerNone).
             { destruct (Dsl (cld_slot cp 1 x)) as [Dy _]; rewrite Dy;
                 [rewrite Hre3, He_st3; reflexivity
                 |split; [apply (proj2 (Hps_char 1 _ ltac:(lia))); exists x; auto
                         |destruct (Csl (cld_slot cp 1 x)) as [_ Cno]; rewrite Cno;
                          [rewrite G1_2; apply How_char; [lia | exact Hx]
                          |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hslot_cta_disj x0 x Hx0 Hx (eq_sym Heq))]]]. }
             rewrite Hsl4; split; [|intros ? ? []].
             exists (S (S (own_epoch st env_r))); split; [reflexivity|].
             rewrite K4env, Hre3, He_st3, G1_2; cbn [find fst]; rewrite Nat.eqb_refl; reflexivity.
        * rewrite (rev_of_step_other g s0 Hs0 Hnes).
          assert (Hsl_eq : sl_writer (es_slots st4 (cld_slot cp k0 x)) = sl_writer (es_slots st (cld_slot cp k0 x)) /\
                           sl_readers (es_slots st4 (cld_slot cp k0 x)) = sl_readers (es_slots st (cld_slot cp k0 x))).
          { destruct (Dsl (cld_slot cp k0 x)) as [_ Dno]; rewrite Dno;
              [destruct (Csl (cld_slot cp k0 x)) as [_ Cno]; rewrite Cno;
               [destruct (Bsl (cld_slot cp k0 x)) as [Bw Br]; destruct (Asl (cld_slot cp k0 x)) as [Aw Ar]; split; congruence
               |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq);
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s0 Hk0 Hs0) x Hx) as Hxb;
                pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 0 s ltac:(lia) Hs) x0 Hx0) as Hx0b; cbn beta in Hxb, Hx0b;
                destruct k0 as [|[|?]]; unfold cld_slot in Heq; try lia; assert (x = x0) by lia; subst x0; exact (cld_Hstage_disj cp Hwf 0 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx0)]
              |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq);
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k0 s0 Hk0 Hs0) x Hx) as Hxb;
               pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf 1 s ltac:(lia) Hs) x1 Hx1) as Hx1b; cbn beta in Hxb, Hx1b;
               destruct k0 as [|[|?]]; unfold cld_slot in Heq; try lia; assert (x = x1) by lia; subst x1; exact (cld_Hstage_disj cp Hwf 1 s0 s x ltac:(lia) Hs0 Hs Hnes Hx Hx1)]. }
          destruct Hsl_eq as [Hsw Hsr]; rewrite Hsw, Hsr; destruct (rev_of R g s0) as [|p']; [exact Hrest|].
          destruct Hrest as [(e & Hw & Hf) Hrd]; split; [exists e; split; [exact Hw | apply Hfind_pres; exact Hf]|].
          intros rr re Hin; destruct (Hrd rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity.
          assert (Hr_ne : cld_role cp k0 c0 <> env_r /\ cld_role cp k0 c0 <> cld_prod cp 0 /\ cld_role cp k0 c0 <> cld_prod cp 1)
            by (unfold env_r, cld_prod, cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia).
          destruct Hr_ne as (Hr1 & Hr2 & Hr3); rewrite Down_o, Cown_o, Bown_o, Aown_o; try assumption; try congruence.
      + (* mk_queues *)
        intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Hsq04 (cld_role cp k0 c0)) as (Q1 & Q2 & Q3 & Q4);
          rewrite <- Q1, <- Q2, <- Q3, <- Q4; exact (lk_queues _ _ _ _ _ Hlk k0 c0 Hk0 Hc0).
      + (* mk_priv_owner *)
        intros k0 c0 x Hk0 Hc0 Hx; cbv zeta.
        assert (Hpriv_ne_stg : forall k1 x1, k1 < 2 -> In x1 (cld_stage_slots cp k1 s) -> cld_slot cp k0 x <> cld_slot cp k1 x1).
        { intros k1 x1 Hk1 Hx1 Heq; pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs) x1 Hx1) as Hx1b; cbn beta in Hx1b;
            destruct Hx as [Hb | Hc];
            [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hbb & Hbd); pose proof (proj1 (Forall_forall _ _) Hbb x Hb) as Hxb; cbn beta in Hxb;
             assert (k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); destruct H as [-> ->]; exact (proj1 (Hbd x1 Hb) k1 s Hk1 Hs Hx1)
            |destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hcb & Hcd); pose proof (proj1 (Forall_forall _ _) Hcb x Hc) as Hxb; cbn beta in Hxb;
             assert (k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); destruct H as [-> ->]; exact (proj1 (Hcd x1 Hc) k1 s Hk1 Hs Hx1)]. }
        assert (Hsl_eq : sl_writer (es_slots st4 (cld_slot cp k0 x)) = sl_writer (es_slots st (cld_slot cp k0 x)) /\
                         sl_readers (es_slots st4 (cld_slot cp k0 x)) = sl_readers (es_slots st (cld_slot cp k0 x))).
        { destruct (Dsl (cld_slot cp k0 x)) as [_ Dno]; rewrite Dno;
            [destruct (Csl (cld_slot cp k0 x)) as [_ Cno]; rewrite Cno;
             [destruct (Bsl (cld_slot cp k0 x)) as [Bw Br]; destruct (Asl (cld_slot cp k0 x)) as [Aw Ar]; split; congruence
             |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hpriv_ne_stg 0 x0 ltac:(lia) Hx0 Heq)]
            |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hpriv_ne_stg 1 x1 ltac:(lia) Hx1 Heq)]. }
        assert (Hown_eq : own_epoch st4 (cld_role cp k0 c0) = own_epoch st (cld_role cp k0 c0)).
        { assert (Hr_ne : cld_role cp k0 c0 <> env_r /\ cld_role cp k0 c0 <> cld_prod cp 0 /\ cld_role cp k0 c0 <> cld_prod cp 1)
            by (unfold env_r, cld_prod, cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia).
          destruct Hr_ne as (Hr1 & Hr2 & Hr3); rewrite Down_o, Cown_o, Bown_o, Aown_o; try assumption; try congruence. }
        destruct Hsl_eq as [Hsw Hsr]; rewrite Hsw, Hsr, Hown_eq; exact (lk_priv_owner _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx).
      + (* mk_bulk_clean *)
        intros k0 c0 x Hk0 Hc0 Hx; destruct (lk_bulk_clean _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr].
        assert (Hpriv_ne_stg : forall k1 x1, k1 < 2 -> In x1 (cld_stage_slots cp k1 s) -> cld_slot cp k0 x <> cld_slot cp k1 x1).
        { intros k1 x1 Hk1 Hx1 Heq; pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs) x1 Hx1) as Hx1b;
            destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hbb & Hbd); pose proof (proj1 (Forall_forall _ _) Hbb x Hx) as Hxb; cbn beta in Hx1b, Hxb;
            assert (k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); destruct H as [-> ->]; exact (proj1 (Hbd x1 Hx) k1 s Hk1 Hs Hx1). }
        assert (Hsl_eq : sl_writer (es_slots st4 (cld_slot cp k0 x)) = sl_writer (es_slots st (cld_slot cp k0 x)) /\
                         sl_readers (es_slots st4 (cld_slot cp k0 x)) = sl_readers (es_slots st (cld_slot cp k0 x))).
        { destruct (Dsl (cld_slot cp k0 x)) as [_ Dno]; rewrite Dno;
            [destruct (Csl (cld_slot cp k0 x)) as [_ Cno]; rewrite Cno;
             [destruct (Bsl (cld_slot cp k0 x)) as [Bw Br]; destruct (Asl (cld_slot cp k0 x)) as [Aw Ar]; split; congruence
             |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hpriv_ne_stg 0 x0 ltac:(lia) Hx0 Heq)]
            |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hpriv_ne_stg 1 x1 ltac:(lia) Hx1 Heq)]. }
        destruct Hsl_eq as [Hsw Hsr]; split;
          [unfold knows_writer, role_env in *; rewrite K4a, K3a, K2a, K1a, Hsw, D1, C1, B1, A1;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           destruct (q0 =? es_n_roles st); [|exact Hw];
           destruct (find (fun z => fst z =? e0) (kn_env ks)) as [[e' [m' ph']]|] eqn:Ef; [|discriminate];
           assert (He' : e' = e0) by (apply find_some in Ef as [_ Heq]; cbn in Heq; apply Nat.eqb_eq in Heq; exact Heq);
           subst e'; rewrite (Hfind_pres e0 (m', ph') Ef); exact Hw
          |unfold knows_readers in *; rewrite K4a, K3a, K2a, K1a, Hsr; exact Hr].
      + (* mk_carry_clean *)
        intros k0 c0 x Hk0 Hc0 Hx Hcl; destruct (lk_carry_clean _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr].
        assert (Hpriv_ne_stg : forall k1 x1, k1 < 2 -> In x1 (cld_stage_slots cp k1 s) -> cld_slot cp k0 x <> cld_slot cp k1 x1).
        { intros k1 x1 Hk1 Hx1 Heq; pose proof (proj1 (Forall_forall _ _) (cld_Hstage_bound cp Hwf k1 s Hk1 Hs) x1 Hx1) as Hx1b;
            destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hcb & Hcd); pose proof (proj1 (Forall_forall _ _) Hcb x Hx) as Hxb; cbn beta in Hx1b, Hxb;
            assert (k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); destruct H as [-> ->]; exact (proj1 (Hcd x1 Hx) k1 s Hk1 Hs Hx1). }
        assert (Hsl_eq : sl_writer (es_slots st4 (cld_slot cp k0 x)) = sl_writer (es_slots st (cld_slot cp k0 x)) /\
                         sl_readers (es_slots st4 (cld_slot cp k0 x)) = sl_readers (es_slots st (cld_slot cp k0 x))).
        { destruct (Dsl (cld_slot cp k0 x)) as [_ Dno]; rewrite Dno;
            [destruct (Csl (cld_slot cp k0 x)) as [_ Cno]; rewrite Cno;
             [destruct (Bsl (cld_slot cp k0 x)) as [Bw Br]; destruct (Asl (cld_slot cp k0 x)) as [Aw Ar]; split; congruence
             |intros [Hin _]; apply (proj1 (Hps_char 0 _ ltac:(lia))) in Hin as (x0 & Hx0 & Heq); exact (Hpriv_ne_stg 0 x0 ltac:(lia) Hx0 Heq)]
            |intros [Hin _]; apply (proj1 (Hps_char 1 _ ltac:(lia))) in Hin as (x1 & Hx1 & Heq); exact (Hpriv_ne_stg 1 x1 ltac:(lia) Hx1 Heq)]. }
        destruct Hsl_eq as [Hsw Hsr]; split;
          [unfold knows_writer, role_env in *; rewrite K4a, K3a, K2a, K1a, Hsw, D1, C1, B1, A1;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           destruct (q0 =? es_n_roles st); [|exact Hw];
           destruct (find (fun z => fst z =? e0) (kn_env ks)) as [[e' [m' ph']]|] eqn:Ef; [|discriminate];
           assert (He' : e' = e0) by (apply find_some in Ef as [_ Heq]; cbn in Heq; apply Nat.eqb_eq in Heq; exact Heq);
           subst e'; rewrite (Hfind_pres e0 (m', ph') Ef); exact Hw
          |unfold knows_readers in *; rewrite K4a, K3a, K2a, K1a, Hsr; exact Hr].
    - rewrite Hp2_eq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hpr_neq), Hp1_eq; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hp2_eq; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - intros r0 Hr0 Hr1; rewrite Hp2_eq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr1), Hp1_eq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr0); reflexivity.
  Qed.

End CldKnow.


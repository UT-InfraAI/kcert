(** * Parameterized S3 multi-role producer/consumer ring definitions and helpers (KCert #1706 Wave 3)

    Shared foundation for [PhasedSafe.v] ([bridge_safe]) and [PhasedKnow.v] ([thread_phased]):
    - Vector-clock, knowledge ([PtxMbarPhases]), ring-index ([rev_of]), and [OwnerWgmma]
      reference-counting lemmas;
    - Parameterized multi-role ring layout: [n_cons >= 1] consumers at roles [0 .. n_cons - 1]
      (128 threads each, satisfying [role_wg_okb]) and 1 producer at role [n_cons] with any
      positive warp-aligned [prod_threads] (32, 64, 128);
    - Abstract chunked program [pc_program] supporting SS mode ([read_mode = false]),
      RS / generic-read Option A mode ([read_mode = true]), pipelined [wait_group 1] + tile-end
      [wait_group 0] drain, and optional trailing full-CTA barrier (producer drain). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** Part 1: Generic helper lemmas *)

Lemma vc_join_ge_l : forall a b r, a r <= vc_join a b r.
Proof. intros; unfold vc_join; lia. Qed.

Lemma vc_join_ge_r : forall a b r, b r <= vc_join a b r.
Proof. intros; unfold vc_join; lia. Qed.

Lemma vc_join_lub : forall a b c r, a r <= c r -> b r <= c r -> vc_join a b r <= c r.
Proof. intros; unfold vc_join; lia. Qed.

Lemma vc_inc_ge : forall r vc q, vc q <= vc_inc r vc q.
Proof. intros r vc q; unfold vc_inc; destruct (Nat.eqb_spec q r) as [->|]; lia. Qed.

Lemma vc_happens_after_iff : forall vc r e, vc_happens_after vc r e = true <-> e <= vc r.
Proof. intros; unfold vc_happens_after; apply Nat.leb_le. Qed.

Lemma nodupb_of_NoDup : forall l, NoDup l -> nodupb l = true.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  inversion H as [|? ? Hn H']; subst. cbn [nodupb].
  rewrite (IH H'), andb_true_r. destruct (nat_in_list x l) eqn:E; [|reflexivity].
  apply nat_in_list_true_iff in E. contradiction.
Qed.

Lemma nat_list_add_in : forall x y l, In y (nat_list_add x l) <-> y = x \/ In y l.
Proof.
  intros x y l; unfold nat_list_add; destruct (nat_in_list x l) eqn:E.
  - apply nat_in_list_true_iff in E; intuition (subst; auto).
  - cbn; intuition (subst; auto).
Qed.

Lemma nat_list_add_id : forall x l, In x l -> nat_list_add x l = l.
Proof.
  intros x l Hin; unfold nat_list_add; rewrite (proj2 (nat_in_list_true_iff x l) Hin); reflexivity.
Qed.

Lemma nat_list_union_in : forall a b x, In x (nat_list_union a b) <-> In x a \/ In x b.
Proof.
  induction a as [|y a IH]; intros b x; cbn.
  - tauto.
  - rewrite nat_list_add_in, IH. intuition (subst; auto).
Qed.

Lemma epoch_pair_add_in : forall r e l r' e',
  In (r', e') (epoch_pair_add r e l) -> (r' = r /\ e' = e) \/ In (r', e') l.
Proof.
  intros r e l r' e'. unfold epoch_pair_add.
  induction l as [|[q k] l IH]; cbn; intros H.
  - destruct H as [H|[]]; injection H as <- <-; left; auto.
  - destruct (Nat.eqb_spec q r) as [->|Hne]; cbn in H.
    + destruct H as [H|H].
      * injection H as <- <-. destruct (Nat.max_dec e k) as [Hm|Hm]; rewrite Hm; [left; auto|right; left; reflexivity].
      * right; right; exact H.
    + destruct H as [H|H]; [right; left; exact H|].
      destruct (IH H) as [H1|H2]; [left; exact H1|right; right; exact H2].
Qed.

Lemma unfenced_clear_in : forall r l q s,
  In (q, s) (unfenced_clear r l) <-> In (q, s) l /\ q <> r.
Proof.
  intros r l q s. unfold unfenced_clear. rewrite filter_In. cbn [fst].
  rewrite negb_true_iff, Nat.eqb_neq. tauto.
Qed.

Lemma unfenced_add_in : forall r s l q x,
  In (q, x) (unfenced_add r s l) -> (q = r /\ x = s) \/ In (q, x) l.
Proof.
  intros r s l q x H. unfold unfenced_add in H.
  destruct (existsb (fun '(r', s') => (r' =? r) && (s' =? s)) l); [right; exact H|].
  destruct H as [H|H]; [injection H as <- <-; left; auto|right; exact H].
Qed.

Lemma fact_eqb_refl : forall f, fact_eqb f f = true.
Proof. destruct f; cbn; apply Nat.eqb_refl. Qed.

Lemma fact_eqb_eq : forall a b, fact_eqb a b = true <-> a = b.
Proof.
  intros [x|x|x] [y|y|y]; cbn; split; intro H; try discriminate;
    try (apply Nat.eqb_eq in H; subst; reflexivity);
    try (injection H as ->; apply Nat.eqb_refl).
Qed.

Lemma count_of_learn_same : forall f n k, count_of (learn f n k) f = Nat.max (count_of k f) n.
Proof.
  intros f n k. induction k as [|[g x] rest IH].
  - unfold count_of; cbn [learn find fst snd]. rewrite fact_eqb_refl. cbn. lia.
  - cbn [learn]. destruct (fact_eqb g f) eqn:Eg; unfold count_of; cbn [find fst snd]; rewrite Eg.
    + cbn. reflexivity.
    + exact IH.
Qed.

Lemma count_of_learn_other : forall f g n k, g <> f -> count_of (learn f n k) g = count_of k g.
Proof.
  intros f g n k Hne. induction k as [|[h x] rest IH].
  - unfold count_of; cbn [learn find fst snd].
    destruct (fact_eqb f g) eqn:E; [apply fact_eqb_eq in E; congruence|reflexivity].
  - cbn [learn]. destruct (fact_eqb h f) eqn:Ehf; unfold count_of; cbn [find fst snd].
    + apply fact_eqb_eq in Ehf. subst h.
      destruct (fact_eqb f g) eqn:Efg; [apply fact_eqb_eq in Efg; congruence|reflexivity].
    + destruct (fact_eqb h g) eqn:Ehg; [reflexivity|exact IH].
Qed.

Lemma count_of_learn : forall f n k g,
  count_of (learn f n k) g = if fact_eqb f g then Nat.max (count_of k g) n else count_of k g.
Proof.
  intros f n k g. destruct (fact_eqb f g) eqn:E.
  - apply fact_eqb_eq in E; subst; apply count_of_learn_same.
  - apply count_of_learn_other. intro H; subst; rewrite fact_eqb_refl in E; discriminate.
Qed.

Lemma count_of_learn_ge : forall f n k g, count_of k g <= count_of (learn f n k) g.
Proof. intros f n k g; rewrite count_of_learn; destruct (fact_eqb f g); lia. Qed.

Lemma count_of_join_ge_r : forall a b g, count_of b g <= count_of (know_join a b) g.
Proof.
  intros a. induction a as [|[f n] a IH]; intros b g; [cbn [know_join fold_left]; lia|].
  cbn [know_join fold_left fst snd].
  eapply Nat.le_trans; [|apply IH]. apply count_of_learn_ge.
Qed.

Lemma count_of_join_ge_l : forall a b g, count_of a g <= count_of (know_join a b) g.
Proof.
  intros a. induction a as [|[f n] a IH]; intros b g; [cbn; lia|].
  cbn [know_join fold_left fst snd].
  unfold count_of at 1; cbn [find fst snd].
  destruct (fact_eqb f g) eqn:E.
  - apply fact_eqb_eq in E; subst g. cbn [snd].
    eapply Nat.le_trans; [|apply count_of_join_ge_r]. rewrite count_of_learn_same. lia.
  - exact (IH (learn f n b) g).
Qed.

Definition kbound (B : fact -> nat) (k : know) : Prop :=
  forall f n, In (f, n) k -> n <= B f.

Lemma kbound_nil : forall B, kbound B [].
Proof. intros B f n []. Qed.

Lemma kbound_learn : forall B f n k, kbound B k -> n <= B f -> kbound B (learn f n k).
Proof.
  intros B f n k Hk Hn. induction k as [|[g x] rest IH]; intros f0 n0 Hin.
  - cbn in Hin; destruct Hin as [H|[]]; injection H as <- <-; exact Hn.
  - cbn [learn] in Hin. destruct (fact_eqb g f) eqn:Eg.
    + apply fact_eqb_eq in Eg; subst g. destruct Hin as [H|Hin].
      * injection H as <- <-. pose proof (Hk f x (or_introl eq_refl)). lia.
      * apply Hk; right; exact Hin.
    + destruct Hin as [H|Hin]; [injection H as <- <-; apply Hk; left; reflexivity|].
      apply IH; [intros f1 n1 Hi; apply Hk; right; exact Hi|exact Hin].
Qed.

Lemma kbound_join : forall B a b, kbound B a -> kbound B b -> kbound B (know_join a b).
Proof.
  intros B a. induction a as [|[f n] a IH]; intros b Ha Hb; [exact Hb|].
  cbn [know_join fold_left fst snd]. apply IH.
  - intros f0 n0 Hi; apply Ha; right; exact Hi.
  - apply kbound_learn; [exact Hb|apply Ha; left; reflexivity].
Qed.

Lemma kbound_count_le : forall B k f, kbound B k -> count_of k f <= B f.
Proof.
  intros B k f Hk. unfold count_of. destruct (find _ k) as [[g n]|] eqn:Ef; [|lia].
  apply find_some in Ef as [Hin Heq]. cbn [fst] in Heq. apply fact_eqb_eq in Heq; subst g.
  exact (Hk f n Hin).
Qed.

Lemma kbound_mono : forall B1 B2 k, (forall f, B1 f <= B2 f) -> kbound B1 k -> kbound B2 k.
Proof. intros B1 B2 k Hle Hk f n Hi; eapply Nat.le_trans; [exact (Hk f n Hi)|apply Hle]. Qed.

Lemma knows_iff : forall k f n, knows k f n = true <-> n <= count_of k f.
Proof. intros; unfold knows; apply Nat.leb_le. Qed.

Lemma upd_same : forall A (f : nat -> A) i v, upd f i v i = v.
Proof. intros; unfold upd; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma upd_other : forall A (f : nat -> A) i j v, j <> i -> upd f i v j = f j.
Proof. intros A f i j v H; unfold upd; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.

Lemma learn_in_iff : forall f n k g m,
  In (g, m) (learn f n k) -> (g = f /\ m <= Nat.max (count_of k f) n) \/ In (g, m) k.
Proof.
  intros f n k. induction k as [|[h x] rest IH]; intros g m Hin; cbn [learn] in Hin.
  - destruct Hin as [H|[]]; injection H as <- <-; left; split; [reflexivity|cbn; lia].
  - destruct (fact_eqb h f) eqn:Eh.
    + apply fact_eqb_eq in Eh; subst h. destruct Hin as [H|Hin].
      * injection H as <- <-; left; split; [reflexivity|unfold count_of; cbn [find fst snd]; rewrite fact_eqb_refl; cbn; lia].
      * right; right; exact Hin.
    + destruct Hin as [H|Hin]; [right; left; exact H|].
      destruct (IH g m Hin) as [[-> Hle]|Hr].
      * left; split; [reflexivity|unfold count_of; cbn [find fst snd]; rewrite Eh; exact Hle].
      * right; right; exact Hr.
Qed.

Lemma div_mod_step : forall R g, 2 <= R ->
  let s := g mod R in let q := g / R in
  (S g) / R = (if S s =? R then S q else q) /\
  (S g) mod R = (if S s =? R then 0 else S s).
Proof.
  intros R g HR s q.
  pose proof (Nat.div_mod g R ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hmb.
  fold s q in Hdm, Hmb.
  destruct (Nat.eqb_spec (S s) R) as [Heq|Hne].
  - assert (E : S g = R * S q + 0) by lia.
    split.
    + rewrite E, Nat.add_0_r, Nat.mul_comm, Nat.div_mul by lia. reflexivity.
    + rewrite E, Nat.add_0_r, Nat.mul_comm, Nat.Div0.mod_mul. reflexivity.
  - assert (E : S g = R * q + S s) by lia.
    split.
    + symmetry. apply Nat.div_unique with (r := S s); lia.
    + symmetry. apply Nat.mod_unique with (q := q); lia.
Qed.

Definition rev_of (R g s : nat) : nat := g / R + (if s <? g mod R then 1 else 0).

Lemma rev_of_0 : forall R s, 2 <= R -> rev_of R 0 s = 0.
Proof. intros R s HR; unfold rev_of; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l; reflexivity. Qed.

Lemma rev_of_at : forall R g, 2 <= R -> rev_of R g (g mod R) = g / R.
Proof. intros R g HR; unfold rev_of; rewrite Nat.ltb_irrefl; lia. Qed.

Lemma rev_of_succ : forall R g s, 2 <= R -> s < R ->
  rev_of R (S g) s = (if s =? g mod R then S (rev_of R g s) else rev_of R g s).
Proof.
  intros R g s HR Hs. unfold rev_of.
  destruct (div_mod_step R g HR) as [Hd Hm].
  rewrite Hd, Hm.
  pose proof (Nat.mod_upper_bound g R ltac:(lia)).
  destruct (Nat.eqb_spec (S (g mod R)) R) as [Heq|Hne];
    destruct (Nat.eqb_spec s (g mod R)) as [Es|Ns];
    destruct (Nat.ltb_spec s (g mod R));
    destruct (Nat.ltb_spec s 0);
    destruct (Nat.ltb_spec s (S (g mod R))); lia.
Qed.

Lemma prev_stage_neq : forall R g, 2 <= R -> 0 < g -> (g - 1) mod R <> g mod R.
Proof.
  intros R g HR Hg. destruct g as [|g']; [lia|].
  replace (S g' - 1) with g' by lia.
  destruct (div_mod_step R g' HR) as [_ Hm]. rewrite Hm.
  pose proof (Nat.mod_upper_bound g' R ltac:(lia)).
  destruct (Nat.eqb_spec (S (g' mod R)) R); lia.
Qed.

Lemma rev_of_prev : forall R g, 2 <= R -> 0 < g ->
  rev_of R g ((g - 1) mod R) = S ((g - 1) / R).
Proof.
  intros R g HR Hg. destruct g as [|g']; [lia|].
  replace (S g' - 1) with g' by lia.
  pose proof (Nat.mod_upper_bound g' R ltac:(lia)) as Hb.
  rewrite rev_of_succ by lia. rewrite Nat.eqb_refl, rev_of_at by lia. reflexivity.
Qed.

Lemma rev_of_mono : forall R g1 g2 s, 2 <= R -> s < R -> g1 <= g2 -> rev_of R g1 s <= rev_of R g2 s.
Proof.
  intros R g1 g2 s HR Hs Hle. induction Hle as [|g2 Hle IH]; [lia|].
  rewrite rev_of_succ by assumption. destruct (s =? g2 mod R); lia.
Qed.

Lemma odd_succ_negb : forall n, Nat.odd (S n) = negb (Nat.odd n).
Proof. intros n; rewrite Nat.odd_succ, <- Nat.negb_odd; reflexivity. Qed.

Lemma fold_left_mbars : forall A (f : epoch_state -> A -> epoch_state) xs st,
  (forall acc x, es_mbars (f acc x) = es_mbars acc /\ es_mbar_ids (f acc x) = es_mbar_ids acc /\
                 es_n_roles (f acc x) = es_n_roles acc /\ es_n_slots (f acc x) = es_n_slots acc /\
                 es_role_threads (f acc x) = es_role_threads acc /\ es_roles (f acc x) = es_roles acc /\
                 es_bars (f acc x) = es_bars acc /\ es_unfenced (f acc x) = es_unfenced acc) ->
  es_mbars (fold_left f xs st) = es_mbars st /\ es_mbar_ids (fold_left f xs st) = es_mbar_ids st /\
  es_n_roles (fold_left f xs st) = es_n_roles st /\ es_n_slots (fold_left f xs st) = es_n_slots st /\
  es_role_threads (fold_left f xs st) = es_role_threads st /\ es_roles (fold_left f xs st) = es_roles st /\
  es_bars (fold_left f xs st) = es_bars st /\ es_unfenced (fold_left f xs st) = es_unfenced st.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros st H; cbn; [repeat split|].
  destruct (IH (f st x) H) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  destruct (H st x) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  rewrite H1, H2, H3, H4, H5, H6, H7, H8; auto 10.
Qed.

Lemma fold_left_slots_other : forall A (f : epoch_state -> A -> epoch_state) (P : slot_id -> Prop) xs st s,
  (forall acc x, In x xs -> P s -> es_slots (f acc x) s = es_slots acc s) ->
  P s -> es_slots (fold_left f xs st) s = es_slots st s.
Proof.
  intros A f P xs. induction xs as [|x xs IH]; intros st s H Hp; [reflexivity|].
  cbn. rewrite IH; [apply H; [left; reflexivity|exact Hp]|intros acc y Hy; apply H; right; exact Hy|exact Hp].
Qed.

Lemma bar_sync_vc_ge_any : forall st ps r q x,
  In r ps -> In q ps ->
  rs_vc (es_roles st q) x <= rs_vc (es_roles (bar_sync_apply st ps) r) x.
Proof.
  intros st ps r q x Hr Hq. unfold bar_sync_apply. cbv zeta.
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p)))))
                ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  assert (H1 : forall l st0, rs_vc (es_roles st0 q) x <=
    rs_vc (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) l st0) q) x).
  { induction l as [|y l IH]; intros st0; [cbn; lia|cbn [fold_left]].
    eapply Nat.le_trans; [|apply IH]. cbn.
    destruct (Nat.eqb_spec q y) as [->|]; [apply vc_inc_ge|lia]. }
  assert (Hm : forall l acc p, In p l ->
    rs_vc (es_roles st1 p) x <= fold_left (fun acc0 p0 => vc_join acc0 (rs_vc (es_roles st1 p0))) l acc x).
  { induction l as [|y l IH]; intros acc p Hp; [destruct Hp|cbn [fold_left]].
    destruct Hp as [<-|Hp].
    - assert (Hge : forall l0 a, a x <= fold_left (fun acc0 p0 => vc_join acc0 (rs_vc (es_roles st1 p0))) l0 a x).
      { induction l0 as [|z l0 IHl]; intros a; [cbn; lia|cbn; eapply Nat.le_trans; [apply vc_join_ge_l|apply IHl]]. }
      eapply Nat.le_trans; [apply vc_join_ge_r|apply Hge].
    - apply IH; exact Hp. }
  assert (Hf : forall l st0, In r l ->
    rs_vc (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) merged)) l st0) r) x =
    merged x).
  { intros l. induction l as [|y l IH]; intros st0 Hin; [destruct Hin|cbn [fold_left]].
    destruct (in_dec Nat.eq_dec r l) as [Hrl|Hnrl]; [exact (IH _ Hrl)|].
    destruct Hin as [->|Hin]; [|contradiction].
    assert (Hpres : forall l' stx, ~ In r l' ->
      rs_vc (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) merged)) l' stx) r) =
      rs_vc (es_roles stx r)).
    { induction l' as [|z l' IHl]; intros stx Hni; [reflexivity|].
      cbn [fold_left]. rewrite IHl; [|intro H; apply Hni; right; exact H].
      cbn; rewrite (proj2 (Nat.eqb_neq _ _) (ltac:(intro E; apply Hni; left; symmetry; exact E) : r <> z)); reflexivity. }
    rewrite Hpres by exact Hnrl; cbn; rewrite Nat.eqb_refl; reflexivity. }
  rewrite (Hf ps st1 Hr). eapply Nat.le_trans; [|apply (Hm ps vc_empty q Hq)].
  exact (H1 ps (log_sync st ps)).
Qed.

Lemma bar_sync_vc_ge : forall st ps r q,
  In r ps -> In q ps ->
  rs_vc (es_roles st q) q <= rs_vc (es_roles (bar_sync_apply st ps) r) q.
Proof. intros st ps r q Hr Hq; apply bar_sync_vc_ge_any; assumption. Qed.

Lemma bar_sync_vc_mono : forall st ps r x,
  In r ps -> rs_vc (es_roles st r) x <= rs_vc (es_roles (bar_sync_apply st ps) r) x.
Proof. intros st ps r x Hr; apply bar_sync_vc_ge_any; assumption. Qed.

Lemma bar_sync_keeps_queues : forall st ps r,
  rs_wgmma_queue (es_roles (bar_sync_apply st ps) r) = rs_wgmma_queue (es_roles st r) /\
  rs_wgmma_pending_smem (es_roles (bar_sync_apply st ps) r) = rs_wgmma_pending_smem (es_roles st r) /\
  rs_wgmma_pending_regs (es_roles (bar_sync_apply st ps) r) = rs_wgmma_pending_regs (es_roles st r) /\
  es_slots (bar_sync_apply st ps) = es_slots st /\
  es_mbars (bar_sync_apply st ps) = es_mbars st /\
  es_mbar_ids (bar_sync_apply st ps) = es_mbar_ids st /\
  es_bars (bar_sync_apply st ps) = es_bars st /\
  es_unfenced (bar_sync_apply st ps) = es_unfenced st /\
  es_n_roles (bar_sync_apply st ps) = es_n_roles st /\
  es_n_slots (bar_sync_apply st ps) = es_n_slots st /\
  es_role_threads (bar_sync_apply st ps) = es_role_threads st.
Proof.
  intros st ps r. unfold bar_sync_apply. cbv zeta.
  assert (Hf : forall (fv : role_state -> role_id -> vclock) l st0,
    let st' := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (fv (es_roles acc p) p))) l st0 in
    rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st0 r) /\
    rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st0 r) /\
    rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st0 r) /\
    es_slots st' = es_slots st0 /\ es_mbars st' = es_mbars st0 /\ es_mbar_ids st' = es_mbar_ids st0 /\
    es_bars st' = es_bars st0 /\ es_unfenced st' = es_unfenced st0 /\
    es_n_roles st' = es_n_roles st0 /\ es_n_slots st' = es_n_slots st0 /\ es_role_threads st' = es_role_threads st0).
  { intros fv l. induction l as [|y l IH]; intros st0; cbn [fold_left]; [repeat split|].
    specialize (IH (upd_role st0 y (set_role_vc (es_roles st0 y) (fv (es_roles st0 y) y)))).
    destruct IH as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    cbn in H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11.
    destruct (Nat.eqb_spec r y) as [->|Hne]; repeat split; assumption. }
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p)))))
                ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  destruct (Hf (fun _ _ => merged) ps st1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
  destruct (Hf (fun rs p => vc_inc p (rs_vc rs)) ps (log_sync st ps)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  fold st1 in B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11.
  rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11.
  repeat split.
Qed.

Lemma bar_sync_keeps_bulk_syncs : forall st ps r,
  rs_bulk_queue (es_roles (bar_sync_apply st ps) r) = rs_bulk_queue (es_roles st r) /\
  rs_bulk_pending (es_roles (bar_sync_apply st ps) r) = rs_bulk_pending (es_roles st r) /\
  es_syncs (bar_sync_apply st ps) = ps :: es_syncs st.
Proof.
  intros st ps r. unfold bar_sync_apply. cbv zeta.
  assert (Hf : forall (fv : role_state -> role_id -> vclock) l st0,
    let st' := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (fv (es_roles acc p) p))) l st0 in
    rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st0 r) /\
    rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st0 r) /\
    es_syncs st' = es_syncs st0).
  { intros fv l. induction l as [|y l IH]; intros st0; cbn [fold_left]; [repeat split|].
    destruct (IH (upd_role st0 y (set_role_vc (es_roles st0 y) (fv (es_roles st0 y) y)))) as (H1 & H2 & H3).
    cbn in H1, H2, H3; destruct (Nat.eqb_spec r y) as [->|]; repeat split; assumption. }
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  destruct (Hf (fun _ _ => merged) ps st1) as (A1 & A2 & A3).
  destruct (Hf (fun rs p => vc_inc p (rs_vc rs)) ps (log_sync st ps)) as (B1 & B2 & B3).
  fold st1 in B1, B2, B3. rewrite A1, A2, A3, B1, B2, B3; repeat split.
Qed.

Lemma bar_sync_single_roles : forall st r q,
  (q <> r -> es_roles (bar_sync_apply st [r]) q = es_roles st q) /\
  (forall k, rs_vc (es_roles (bar_sync_apply st [r]) r) k = vc_inc r (rs_vc (es_roles st r)) k).
Proof.
  intros st r q; unfold bar_sync_apply, log_sync; cbn.
  split.
  - intros Hne; rewrite !(proj2 (Nat.eqb_neq q r) Hne); reflexivity.
  - intros k; rewrite !Nat.eqb_refl; cbn; unfold vc_join, vc_empty; lia.
Qed.

Lemma fold_know_join_ge : forall (f : role_id -> know) ps acc r g,
  (In r ps -> count_of (f r) g <= count_of (fold_left (fun k q => know_join (f q) k) ps acc) g) /\
  count_of acc g <= count_of (fold_left (fun k q => know_join (f q) k) ps acc) g.
Proof.
  intros f ps. induction ps as [|x ps IH]; intros acc r g; cbn [fold_left].
  - split; [intros []|lia].
  - split.
    + intros [->|Hr].
      * eapply Nat.le_trans; [apply count_of_join_ge_l|apply (proj2 (IH (know_join (f r) acc) r g))].
      * apply (proj1 (IH (know_join (f x) acc) r g) Hr).
    + eapply Nat.le_trans; [apply count_of_join_ge_r|apply (proj2 (IH (know_join (f x) acc) r g))].
Qed.

Lemma fold_know_join_kbound : forall B (f : role_id -> know) ps acc,
  kbound B acc -> (forall r, In r ps -> kbound B (f r)) ->
  kbound B (fold_left (fun k q => know_join (f q) k) ps acc).
Proof.
  intros B f ps. induction ps as [|x ps IH]; intros acc Ha Hf; [exact Ha|].
  cbn [fold_left]. apply IH; [apply kbound_join; [apply Hf; left; reflexivity|exact Ha]|intros r Hr; apply Hf; right; exact Hr].
Qed.

(** ** Part 2: Parameterized Multi-Role Ring Specification *)

Lemma synced_since_cons_mono : forall ps log k a b,
  k <= length log ->
  synced_since log k a b = true ->
  synced_since (ps :: log) k a b = true.
Proof.
  intros ps log k a b Hk H. unfold synced_since in *.
  cbn [length]. replace (S (length log) - k) with (S (length log - k)) by lia.
  cbn [firstn existsb]. rewrite H, orb_true_r. reflexivity.
Qed.

Lemma synced_since_cons_here : forall ps log k a b,
  k <= length log ->
  In a ps -> In b ps ->
  synced_since (ps :: log) k a b = true.
Proof.
  intros ps log k a b Hk Ha Hb. unfold synced_since.
  cbn [length]. replace (S (length log) - k) with (S (length log - k)) by lia.
  cbn [firstn existsb].
  rewrite (proj2 (nat_in_list_true_iff a ps) Ha), (proj2 (nat_in_list_true_iff b ps) Hb).
  reflexivity.
Qed.

Record pc_ring_params : Type := mk_pc_ring_params {
  pcr_n_cons : nat;
  pcr_prod_threads : nat;
  pcr_R : nat;
  pcr_n_slots : nat;
  pcr_stage_slots : nat -> list slot_id;
  pcr_init_role : role_id;
  pcr_AR : list reg_id;
  pcr_read_mode : bool;
  pcr_trailing_bar : bool;
  pcr_vote_slot : role_id -> option slot_id;
  pcr_bulk_slots : role_id -> list slot_id;
  pcr_conv_mode : bool;
  pcr_raw_slots : nat -> list slot_id
}.

Record pc_ring_wf (rp : pc_ring_params) : Prop := {
  pcr_Hcons : 1 <= pcr_n_cons rp;
  pcr_Hprod_pos : 0 < pcr_prod_threads rp;
  pcr_Hprod_warp : pcr_prod_threads rp mod 32 = 0;
  pcr_HR : 2 <= pcr_R rp;
  pcr_Hinit_role : pcr_init_role rp <= pcr_n_cons rp;
  pcr_Hslots_ok : forall s, s < pcr_R rp ->
    pcr_stage_slots rp s <> [] /\ NoDup (pcr_stage_slots rp s) /\
    Forall (fun x => x < pcr_n_slots rp) (pcr_stage_slots rp s);
  pcr_Hslots_disj : forall s1 s2 x, s1 < pcr_R rp -> s2 < pcr_R rp -> s1 <> s2 ->
    In x (pcr_stage_slots rp s1) -> ~ In x (pcr_stage_slots rp s2);
  pcr_Hpriv_bars : (exists c, c < pcr_n_cons rp /\ (pcr_vote_slot rp c <> None \/ pcr_bulk_slots rp c <> [])) ->
    2 + pcr_n_cons rp <= 16;
  pcr_Hvote_ok : forall c vs, c < pcr_n_cons rp -> pcr_vote_slot rp c = Some vs ->
    vs < pcr_n_slots rp /\
    (forall s, s < pcr_R rp -> ~ In vs (pcr_stage_slots rp s)) /\
    (forall c', c' < pcr_n_cons rp -> c' <> c -> pcr_vote_slot rp c' <> Some vs) /\
    (forall c', c' < pcr_n_cons rp -> ~ In vs (pcr_bulk_slots rp c'));
  pcr_Hbulk_ok : forall c, c < pcr_n_cons rp ->
    NoDup (pcr_bulk_slots rp c) /\
    Forall (fun x => x < pcr_n_slots rp) (pcr_bulk_slots rp c) /\
    (forall x, In x (pcr_bulk_slots rp c) ->
      (forall s, s < pcr_R rp -> ~ In x (pcr_stage_slots rp s)) /\
      (forall c', c' < pcr_n_cons rp -> c' <> c -> ~ In x (pcr_bulk_slots rp c')));
  pcr_Hconv_ok : pcr_conv_mode rp = true ->
    2 + pcr_n_cons rp < 16 /\
    forall s, s < pcr_R rp ->
      pcr_raw_slots rp s <> [] /\ NoDup (pcr_raw_slots rp s) /\
      Forall (fun x => In x (pcr_stage_slots rp s)) (pcr_raw_slots rp s)
}.

Definition prod_role (rp : pc_ring_params) : role_id := pcr_n_cons rp.
Definition n_roles (rp : pc_ring_params) : nat := S (pcr_n_cons rp).
Definition env_role (rp : pc_ring_params) : role_id := n_roles rp.
Definition all_roles (rp : pc_ring_params) : list role_id := seq 0 (n_roles rp).
Definition pc_threads (rp : pc_ring_params) (r : role_id) : nat :=
  if r <? pcr_n_cons rp then 128 else pcr_prod_threads rp.
Definition total_threads (rp : pc_ring_params) : nat :=
  pcr_n_cons rp * 128 + pcr_prod_threads rp.
Definition pc_st0 (rp : pc_ring_params) : epoch_state :=
  init_epoch_state (n_roles rp) (pcr_n_slots rp) (pc_threads rp).
Definition m_full (s : nat) : mbar_id := s.
Definition m_empty (rp : pc_ring_params) (s : nat) : mbar_id := pcr_R rp + s.
Definition m_raw (rp : pc_ring_params) (s : nat) : mbar_id := 2 * pcr_R rp + s.
Definition m_full_arrivals (rp : pc_ring_params) : nat :=
  if pcr_conv_mode rp then pcr_prod_threads rp else 1.
Definition cons_bar (c : role_id) : bar_id := 2 + c.
Definition prod_bar (rp : pc_ring_params) : bar_id := 2 + pcr_n_cons rp.
Definition pc_bar0 (rp : pc_ring_params) : epoch_action :=
  ActBarSync 0 (all_roles rp) (total_threads rp).

Definition is_sc_r (r : role_id) (a : epoch_action) : bool :=
  match a with
  | ActScalarRegRead q _ | ActScalarRegWrite q _ => q =? r
  | _ => false
  end.

Definition is_scx_r (AR : list reg_id) (r : role_id) (a : epoch_action) : bool :=
  match a with
  | ActScalarRegRead q reg | ActScalarRegWrite q reg => (q =? r) && negb (nat_in_list reg AR)
  | _ => false
  end.

Definition is_rd_r (rp : pc_ring_params) (c : role_id) (s : nat) (a : epoch_action) : bool :=
  is_scx_r (pcr_AR rp) c a ||
  match a with
  | ActGenericRead q x => (q =? c) && nat_in_list x (pcr_stage_slots rp s)
  | _ => false
  end.

Definition is_iss_r (rp : pc_ring_params) (c : role_id) (s : nat) (a : epoch_action) : bool :=
  is_scx_r (pcr_AR rp) c a ||
  match a with
  | ActWgmmaIssue q ss regs =>
      (q =? c) && negb (match ss with [] => true | _ => false end) && nodupb ss &&
      forallb (fun x => nat_in_list x (pcr_stage_slots rp s)) ss &&
      forallb (fun rg => nat_in_list rg (pcr_AR rp)) regs
  | _ => false
  end.

(** Consumer-private epilogue items (scalar ops, private 4-warp vote, private folded TMA store). *)
Inductive pc_epi_item : Type :=
| EpiSc (acts : list epoch_action)
| EpiVote (vs : slot_id) (gen : nat)
| EpiBulk (writes : list (list epoch_action * slot_id)) (post_sc : list epoch_action)
| EpiScratch (s : slot_id) (pre_sc : list epoch_action) (rds : list (list epoch_action)) (mid_sc post_sc : list epoch_action).

Definition epi_item_acts (c : role_id) (it : pc_epi_item) : list epoch_action :=
  match it with
  | EpiSc acts => acts
  | EpiVote vs gen =>
      [ActVoteStore c vs 4 gen false;
       ActBarSync (cons_bar c) [c] 128;
       ActVoteRead c vs 4 gen;
       ActBarSync (cons_bar c) [c] 128]
  | EpiBulk writes post_sc =>
      flat_map (fun p => fst p ++ [ActGenericWrite c (snd p)]) writes ++
      [ActFenceProxyAsync c false;
       ActBarSync (cons_bar c) [c] 128;
       ActBulkStoreIssue c (map snd writes);
       ActBulkCommit c;
       ActBulkWait c 0;
       ActBarSync (cons_bar c) [c] 128] ++
      post_sc
  | EpiScratch s pre_sc rds mid_sc post_sc =>
      pre_sc ++
      [ActGenericWrite c s;
       ActBarSync (cons_bar c) [c] 128] ++
      flat_map (fun sc => sc ++ [ActGenericRead c s]) rds ++
      mid_sc ++
      [ActFenceProxyAsync c false;
       ActBarSync (cons_bar c) [c] 128] ++
      post_sc
  end.

Definition epi_item_ok (rp : pc_ring_params) (c : role_id) (it : pc_epi_item) : Prop :=
  match it with
  | EpiSc acts => forallb (is_sc_r c) acts = true
  | EpiVote vs _ => pcr_vote_slot rp c = Some vs
  | EpiBulk writes post_sc =>
      writes <> [] /\
      NoDup (map snd writes) /\
      Forall (fun p => forallb (is_sc_r c) (fst p) = true /\ In (snd p) (pcr_bulk_slots rp c)) writes /\
      forallb (is_sc_r c) post_sc = true
  | EpiScratch s pre_sc rds mid_sc post_sc =>
      In s (pcr_bulk_slots rp c) /\
      forallb (is_sc_r c) pre_sc = true /\
      Forall (fun sc => forallb (is_sc_r c) sc = true) rds /\
      forallb (is_sc_r c) mid_sc = true /\
      forallb (is_sc_r c) post_sc = true
  end.

Definition epi_vote_count (items : list pc_epi_item) : nat :=
  length (filter (fun it => match it with EpiVote _ _ => true | _ => false end) items).

(** Producer converter steps (when [pcr_conv_mode rp = true]). *)
Inductive pc_conv_step : Type :=
| ConvSc (acts : list epoch_action)
| ConvRead (x : slot_id)
| ConvWrite (x : slot_id)
| ConvBar.

Definition conv_step_acts (rp : pc_ring_params) (st : pc_conv_step) : list epoch_action :=
  match st with
  | ConvSc acts => acts
  | ConvRead x => [ActGenericRead (prod_role rp) x]
  | ConvWrite x => [ActGenericWrite (prod_role rp) x]
  | ConvBar => [ActBarSync (prod_bar rp) [prod_role rp] (pcr_prod_threads rp)]
  end.

Fixpoint conv_steps_ok (rp : pc_ring_params) (s : nat)
    (vis dr dw wr : list slot_id) (steps : list pc_conv_step) : Prop :=
  match steps with
  | [] => forall x, In x (pcr_stage_slots rp s) -> In x wr
  | ConvSc acts :: rest =>
      forallb (is_sc_r (prod_role rp)) acts = true /\ conv_steps_ok rp s vis dr dw wr rest
  | ConvRead x :: rest =>
      In x (pcr_stage_slots rp s) /\ In x vis /\ ~ In x dw /\
      conv_steps_ok rp s vis (x :: dr) dw (remove Nat.eq_dec x wr) rest
  | ConvWrite x :: rest =>
      In x (pcr_stage_slots rp s) /\ ~ In x dr /\ ~ In x dw /\
      conv_steps_ok rp s vis dr (x :: dw) (x :: wr) rest
  | ConvBar :: rest =>
      conv_steps_ok rp s (dw ++ vis) [] [] wr rest
  end.

Record pc_prod_chunk : Type := mk_pc_prod_chunk {
  ppc_pre : list epoch_action;
  ppc_mid : list epoch_action;
  ppc_tma : list (list epoch_action * slot_id);
  ppc_conv : list pc_conv_step;
  ppc_post : list epoch_action
}.

Record pc_cons_chunk : Type := mk_pc_cons_chunk {
  pcc_pre : list epoch_action;
  pcc_rd : list epoch_action;
  pcc_iss : list epoch_action;
  pcc_mid : list epoch_action;
  pcc_epi : list pc_epi_item
}.

Definition pcc_epi_acts (c : role_id) (ch : pc_cons_chunk) : list epoch_action :=
  flat_map (epi_item_acts c) (pcc_epi ch).

Definition prod_chunk_ok (rp : pc_ring_params) (g : nat) (ch : pc_prod_chunk) : Prop :=
  let s := g mod pcr_R rp in
  let tma_slots := if pcr_conv_mode rp then pcr_raw_slots rp s else pcr_stage_slots rp s in
  forallb (is_sc_r (prod_role rp)) (ppc_pre ch) = true /\
  forallb (is_sc_r (prod_role rp)) (ppc_mid ch) = true /\
  map snd (ppc_tma ch) = tma_slots /\
  Forall (fun p => forallb (is_sc_r (prod_role rp)) (fst p) = true) (ppc_tma ch) /\
  (if pcr_conv_mode rp then conv_steps_ok rp s (pcr_raw_slots rp s) [] [] [] (ppc_conv ch) else ppc_conv ch = []) /\
  forallb (is_sc_r (prod_role rp)) (ppc_post ch) = true.

Definition cons_chunk_ok (rp : pc_ring_params) (c g : nat) (has_prev drain : bool) (ch : pc_cons_chunk) : Prop :=
  forallb (if has_prev then is_scx_r (pcr_AR rp) c else is_sc_r c) (pcc_pre ch) = true /\
  forallb (if pcr_read_mode rp then is_rd_r rp c (g mod pcr_R rp) else is_scx_r (pcr_AR rp) c) (pcc_rd ch) = true /\
  forallb (is_iss_r rp c (g mod pcr_R rp)) (pcc_iss ch) = true /\
  forallb (is_scx_r (pcr_AR rp) c) (pcc_mid ch) = true /\
  (if drain then Forall (epi_item_ok rp c) (pcc_epi ch) /\ epi_vote_count (pcc_epi ch) <= 1 else pcc_epi ch = []).

Definition prod_chunk_acts (rp : pc_ring_params) (g : nat) (ch : pc_prod_chunk) : list epoch_action :=
  let s := g mod pcr_R rp in
  let q := g / pcr_R rp in
  let m_tma := if pcr_conv_mode rp then m_raw rp s else m_full s in
  let tma_slots := if pcr_conv_mode rp then pcr_raw_slots rp s else pcr_stage_slots rp s in
  ppc_pre ch ++
  [ActMbarTryWait (prod_role rp) (m_empty rp s) (negb (Nat.odd q)) true] ++
  ppc_mid ch ++
  [ActMbarExpectTx (prod_role rp) m_tma (length tma_slots) true] ++
  flat_map (fun p => fst p ++ [ActMbarTmaIssue (prod_role rp) m_tma [snd p]]) (ppc_tma ch) ++
  (if pcr_conv_mode rp then
     [ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false] ++
     flat_map (conv_step_acts rp) (ppc_conv ch) ++
     [ActFenceProxyAsync (prod_role rp) false;
      ActMbarArrive (prod_role rp) (m_full s) 1 false]
   else []) ++
  ppc_post ch.

Definition cons_chunk_acts (rp : pc_ring_params) (c g : nat) (has_prev drain : bool) (ch : pc_cons_chunk) : list epoch_action :=
  let s := g mod pcr_R rp in
  let q := g / pcr_R rp in
  pcc_pre ch ++
  [ActMbarTryWait c (m_full s) (Nat.odd q) false] ++
  pcc_rd ch ++
  [ActWgmmaFence c] ++
  pcc_iss ch ++
  [ActWgmmaCommit c] ++
  (if pcr_read_mode rp then [ActFenceProxyAsync c false] else []) ++
  pcc_mid ch ++
  (if has_prev then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
  (if drain then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []).

Definition mbar_init_acts (rp : pc_ring_params) : list epoch_action :=
  flat_map (fun s =>
    [ActMbarInit (pcr_init_role rp) (m_full s) (m_full_arrivals rp);
     ActMbarInit (pcr_init_role rp) (m_empty rp s) (128 * pcr_n_cons rp)] ++
    (if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp s) 1] else [])) (seq 0 (pcr_R rp)) ++
  [ActFenceMbarInit (pcr_init_role rp)].

Record pc_program : Type := mk_pc_program {
  pcp_total : nat;
  pcp_drain : nat -> bool;
  pcp_init_pre : role_id -> list epoch_action;
  pcp_prod : nat -> pc_prod_chunk;
  pcp_cons : role_id -> nat -> pc_cons_chunk;
  pcp_tail_pre : role_id -> list epoch_action;
  pcp_tail_post : role_id -> list epoch_action
}.

Definition has_prev_of (drain : nat -> bool) (g : nat) : bool :=
  negb (g =? 0) && negb (drain (g - 1)).

Definition pc_program_ok (rp : pc_ring_params) (P : pc_program) : Prop :=
  (0 < pcp_total P -> pcp_drain P (pcp_total P - 1) = true) /\
  (forall r, r < n_roles rp -> forallb (is_sc_r r) (pcp_init_pre P r) = true) /\
  (forall g, g < pcp_total P -> prod_chunk_ok rp g (pcp_prod P g)) /\
  (forall c g, c < pcr_n_cons rp -> g < pcp_total P ->
    cons_chunk_ok rp c g (has_prev_of (pcp_drain P) g) (pcp_drain P g) (pcp_cons P c g)) /\
  (forall c g1 g2 vs gen1 gen2, c < pcr_n_cons rp -> g1 < g2 -> g2 < pcp_total P ->
    In (EpiVote vs gen1) (pcc_epi (pcp_cons P c g1)) ->
    In (EpiVote vs gen2) (pcc_epi (pcp_cons P c g2)) ->
    gen1 < gen2) /\
  (forall r, r < n_roles rp -> forallb (is_sc_r r) (pcp_tail_pre P r) = true) /\
  (forall r, r < n_roles rp -> forallb (is_sc_r r) (pcp_tail_post P r) = true).

Definition role_main_acts (rp : pc_ring_params) (P : pc_program) (r : role_id) : list epoch_action :=
  (if r <? pcr_n_cons rp then
     flat_map (fun g => cons_chunk_acts rp r g (has_prev_of (pcp_drain P) g) (pcp_drain P g) (pcp_cons P r g))
              (seq 0 (pcp_total P))
   else
     flat_map (fun g => prod_chunk_acts rp g (pcp_prod P g)) (seq 0 (pcp_total P))) ++
  pcp_tail_pre P r ++
  (if pcr_trailing_bar rp then [pc_bar0 rp] else []) ++
  pcp_tail_post P r.

Definition pc_progs (rp : pc_ring_params) (P : pc_program) : role_progs :=
  fun r =>
    if r <? n_roles rp then
      pcp_init_pre P r ++
      (if r =? pcr_init_role rp then mbar_init_acts rp else []) ++
      [pc_bar0 rp] ++
      role_main_acts rp P r
    else [].

(** ** Layout, well-formedness, and [OwnerWgmma] helpers *)

Section RingHelpers.
  Variable rp : pc_ring_params.
  Hypothesis Hwf : pc_ring_wf rp.

  Lemma layout_ok_pc : layout_okb (n_roles rp) (pc_threads rp) = true.
  Proof.
    destruct Hwf. unfold layout_okb, n_roles, pc_threads.
    apply forallb_forall. intros r Hr. apply in_seq in Hr.
    destruct (Nat.ltb_spec r (pcr_n_cons rp)); [reflexivity|].
    apply andb_true_intro; split; [apply negb_true_iff, Nat.eqb_neq; lia|apply Nat.eqb_eq; assumption].
  Qed.

  Lemma role_threads_sum_seq : forall k, k <= pcr_n_cons rp ->
    role_threads_sum (pc_st0 rp) (seq 0 k) = k * 128.
  Proof.
    induction k as [|k IH]; intros Hk; [reflexivity|].
    rewrite seq_S, Nat.add_0_l. unfold role_threads_sum. rewrite fold_right_app. cbn [fold_right].
    assert (Hkth : es_role_threads (pc_st0 rp) k = 128)
      by (cbn; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt k (pcr_n_cons rp)) ltac:(lia)); reflexivity).
    rewrite Hkth, Nat.add_0_r.
    assert (H : forall l a, fold_right (fun r acc => es_role_threads (pc_st0 rp) r + acc) a l =
                            role_threads_sum (pc_st0 rp) l + a).
    { clear; induction l as [|x l IHl]; intros a; unfold role_threads_sum; cbn [fold_right]; [lia|fold (role_threads_sum (pc_st0 rp) l); rewrite IHl; lia]. }
    rewrite H, IH by lia. lia.
  Qed.

  Lemma role_threads_sum_all : role_threads_sum (pc_st0 rp) (all_roles rp) = total_threads rp.
  Proof.
    unfold all_roles, n_roles, total_threads. rewrite seq_S, Nat.add_0_l.
    unfold role_threads_sum. rewrite fold_right_app. cbn [fold_right].
    assert (Hpth : es_role_threads (pc_st0 rp) (pcr_n_cons rp) = pcr_prod_threads rp)
      by (cbn; unfold pc_threads; rewrite Nat.ltb_irrefl; reflexivity).
    rewrite Hpth, Nat.add_0_r.
    assert (H : forall l a, fold_right (fun r acc => es_role_threads (pc_st0 rp) r + acc) a l =
                            role_threads_sum (pc_st0 rp) l + a).
    { clear; induction l as [|x l IH]; intros a; unfold role_threads_sum; cbn [fold_right]; [lia|fold (role_threads_sum (pc_st0 rp) l); rewrite IH; lia]. }
    rewrite H, role_threads_sum_seq by lia. reflexivity.
  Qed.

  Lemma role_wg_ok_cons : forall st c,
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp -> c < pcr_n_cons rp ->
    role_wg_okb st c = true.
  Proof.
    intros st c Hnr Hth Hc. unfold role_wg_okb, role_start.
    assert (Hs : role_threads_sum st (seq 0 c) = role_threads_sum (pc_st0 rp) (seq 0 c))
      by (unfold role_threads_sum; rewrite Hth; reflexivity).
    rewrite Hth, Hs, role_threads_sum_seq by lia.
    unfold pc_threads. rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc).
    rewrite Nat.Div0.mod_mul. reflexivity.
  Qed.

  Lemma all_roles_nodup : nodupb (all_roles rp) = true.
  Proof. apply nodupb_of_NoDup, seq_NoDup. Qed.

  Lemma act_wf_bar0 : forall st,
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp ->
    act_wf st (pc_bar0 rp) = true.
  Proof.
    intros st Hnr Hth. unfold act_wf, roles_layout_ok, act_shape_ok, pc_bar0.
    rewrite Hnr, Hth, layout_ok_pc, all_roles_nodup.
    unfold all_roles, n_roles. cbn [seq negb].
    assert (Hok : forallb (role_ok st) (0 :: seq 1 (pcr_n_cons rp)) = true).
    { apply forallb_forall. intros r Hr. unfold role_ok. rewrite Hnr.
      change (0 :: seq 1 (pcr_n_cons rp)) with (seq 0 (S (pcr_n_cons rp))) in Hr.
      apply in_seq in Hr. apply Nat.ltb_lt. unfold n_roles; lia. }
    rewrite Hok.
    assert (Hs : role_threads_sum st (0 :: seq 1 (pcr_n_cons rp)) = total_threads rp)
      by (unfold role_threads_sum; rewrite Hth; exact role_threads_sum_all).
    rewrite Hs, Nat.eqb_refl. reflexivity.
  Qed.

  Lemma act_wf_sc : forall st r a,
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp ->
    r < n_roles rp -> is_sc_r r a = true -> act_wf st a = true.
  Proof.
    intros st r a Hnr Hth Hr Hsc.
    destruct a; try discriminate; cbn in Hsc; apply Nat.eqb_eq in Hsc; subst;
    unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc;
    apply Nat.ltb_lt; exact Hr.
  Qed.

  Lemma is_scx_imp_sc : forall r a, is_scx_r (pcr_AR rp) r a = true -> is_sc_r r a = true.
  Proof. intros r a H; destruct a; try discriminate; cbn in *; apply andb_prop in H; tauto. Qed.

  Definition wgq_of (rs : role_state) : list slot_id :=
    concat (map wg_smem_slots (rs_wgmma_queue rs)) ++ rs_wgmma_pending_smem rs.

  Definition occ (l : list slot_id) (s : slot_id) : nat := count_occ Nat.eq_dec l s.

  Definition owner_eq_wgmma (st : epoch_state) (s : slot_id) (o : async_owner) : Prop :=
    match o with
    | OwnerNone => forall c, c < pcr_n_cons rp -> occ (wgq_of (es_roles st c)) s = 0
    | OwnerWgmma rds =>
        (exists c, c < pcr_n_cons rp /\ occ (wgq_of (es_roles st c)) s > 0) /\
        NoDup (map fst rds) /\
        (forall r k, In (r, k) rds -> r < pcr_n_cons rp /\ k > 0 /\ k = occ (wgq_of (es_roles st r)) s) /\
        (forall c, c < pcr_n_cons rp -> occ (wgq_of (es_roles st c)) s > 0 -> In (c, occ (wgq_of (es_roles st c)) s) rds)
    | _ => False
    end.

  Lemma inc_wgmma_reader_spec : forall r rds,
    NoDup (map fst rds) ->
    (forall q k, In (q, k) rds -> q < pcr_n_cons rp /\ k > 0) ->
    r < pcr_n_cons rp ->
    NoDup (map fst (inc_wgmma_reader r rds)) /\
    (forall q k, In (q, k) (inc_wgmma_reader r rds) ->
      q < pcr_n_cons rp /\ k > 0 /\
      ((q = r /\ ((k = 1 /\ ~ In r (map fst rds)) \/ (exists k0, k = S k0 /\ In (r, k0) rds))) \/
       (q <> r /\ In (q, k) rds))) /\
    (forall q k, q <> r -> In (q, k) rds -> In (q, k) (inc_wgmma_reader r rds)) /\
    (forall k0, In (r, k0) rds -> In (r, S k0) (inc_wgmma_reader r rds)) /\
    (~ In r (map fst rds) -> In (r, 1) (inc_wgmma_reader r rds)).
  Proof.
    intros r rds. induction rds as [|[r' n] rest IH]; intros Hnd Hall Hr.
    - cbn. split; [|split; [|split; [|split]]].
      + constructor; [intros []|constructor].
      + intros q k [H|[]]; injection H as <- <-; split; [exact Hr|split; [lia|left; auto]].
      + intros q k _ [].
      + intros k0 [].
      + intros _; left; reflexivity.
    - cbn [map] in Hnd; inversion Hnd as [|? ? Hni Hnd']; subst.
      assert (Hall' : forall q k, In (q, k) rest -> q < pcr_n_cons rp /\ k > 0) by (intros q k Hi; apply Hall; right; exact Hi).
      cbn [inc_wgmma_reader]. destruct (Nat.eqb_spec r' r) as [->|Hne].
      + cbn [map fst]. split; [|split; [|split; [|split]]].
        * constructor; assumption.
        * intros q k [H|Hin].
          -- injection H as <- <-. split; [exact Hr|split; [lia|]]. left; split; [reflexivity|right; exists n; split; [reflexivity|left; reflexivity]].
          -- destruct (Hall' q k Hin) as [Hq Hk]. split; [exact Hq|split; [exact Hk|]].
             right; split; [intro E; subst q; apply Hni; apply in_map_iff; exists (r, k); auto|right; exact Hin].
        * intros q k Hqr [H|Hin]; [injection H as <- <-; contradiction|right; exact Hin].
        * intros k0 [H|Hin]; [injection H as <-; left; reflexivity|exfalso; apply Hni; apply in_map_iff; exists (r, k0); auto].
        * intros Hnr; exfalso; apply Hnr; left; reflexivity.
      + destruct (IH Hnd' Hall' Hr) as (I1 & I2 & I3 & I4 & I5).
        cbn [map fst]. split; [|split; [|split; [|split]]].
        * constructor; [|exact I1]. intro Hin. apply in_map_iff in Hin as ([q k] & <- & Hin).
          destruct (I2 q k Hin) as (_ & _ & [[-> _]|[_ Hr0]]).
          -- contradiction.
          -- apply Hni. apply in_map_iff. exists (q, k); auto.
        * intros q k [H|Hin].
          -- injection H as <- <-. destruct (Hall r' n (or_introl eq_refl)). split; [lia|split; [lia|]].
             right; split; [exact Hne|left; reflexivity].
          -- destruct (I2 q k Hin) as (Hq & Hk & [[-> [[-> Hnr]|[k0 [-> Hrk]]]]|[Hqr Hqk]]).
             ++ split; [exact Hr|split; [lia|]]. left; split; [reflexivity|left; split; [reflexivity|intros [E|E]; [congruence|exact (Hnr E)]]].
             ++ split; [exact Hr|split; [lia|]]. left; split; [reflexivity|right; exists k0; split; [reflexivity|right; exact Hrk]].
             ++ split; [exact Hq|split; [exact Hk|]]. right; split; [exact Hqr|right; exact Hqk].
        * intros q k Hqr [H|Hin]; [injection H as <- <-; left; reflexivity|right; exact (I3 q k Hqr Hin)].
        * intros k0 [H|Hin]; [injection H as <-; congruence|right; exact (I4 k0 Hin)].
        * intros Hnr; right; apply I5; intro E; apply Hnr; right; exact E.
  Qed.

  Lemma dec_wgmma_reader_spec : forall r rds,
    NoDup (map fst rds) ->
    (forall q k, In (q, k) rds -> q < pcr_n_cons rp /\ k > 0) ->
    r < pcr_n_cons rp ->
    NoDup (map fst (dec_wgmma_reader r rds)) /\
    (forall q k, In (q, k) (dec_wgmma_reader r rds) ->
      q < pcr_n_cons rp /\ k > 0 /\
      ((q = r /\ In (r, S k) rds) \/ (q <> r /\ In (q, k) rds))) /\
    (forall q k, q <> r -> In (q, k) rds -> In (q, k) (dec_wgmma_reader r rds)) /\
    (forall k0, k0 > 0 -> In (r, S k0) rds -> In (r, k0) (dec_wgmma_reader r rds)).
  Proof.
    intros r rds. induction rds as [|[r' n] rest IH]; intros Hnd Hall Hr.
    - cbn; split; [constructor|split; [intros q k []|split; [intros q k _ []|intros k0 _ []]]].
    - cbn [map] in Hnd; inversion Hnd as [|? ? Hni Hnd']; subst.
      assert (Hall' : forall q k, In (q, k) rest -> q < pcr_n_cons rp /\ k > 0) by (intros q k Hi; apply Hall; right; exact Hi).
      cbn [dec_wgmma_reader]. destruct (Nat.eqb_spec r' r) as [->|Hne].
      + destruct n as [|[|k']]; cbn [map fst].
        * destruct (Hall r 0 (or_introl eq_refl)); lia.
        * split; [exact Hnd'|split; [|split]].
          -- intros q k Hin. destruct (Hall' q k Hin) as [Hq Hk]. split; [exact Hq|split; [exact Hk|]].
             right; split; [intro E; subst q; apply Hni; apply in_map_iff; exists (r, k); auto|right; exact Hin].
          -- intros q k Hqr [H|Hin]; [injection H as <- <-; contradiction|exact Hin].
          -- intros k0 Hk0 [H|Hin]; [injection H as E; lia|exfalso; apply Hni; apply in_map_iff; exists (r, S k0); auto].
        * split; [constructor; assumption|split; [|split]].
          -- intros q k [H|Hin].
             ++ injection H as <- <-. split; [exact Hr|split; [lia|left; split; [reflexivity|left; reflexivity]]].
             ++ destruct (Hall' q k Hin) as [Hq Hk]. split; [exact Hq|split; [exact Hk|]].
                right; split; [intro E; subst q; apply Hni; apply in_map_iff; exists (r, k); auto|right; exact Hin].
          -- intros q k Hqr [H|Hin]; [injection H as <- <-; contradiction|right; exact Hin].
          -- intros k0 Hk0 [H|Hin]; [injection H as ->; left; reflexivity|exfalso; apply Hni; apply in_map_iff; exists (r, S k0); auto].
      + destruct (IH Hnd' Hall' Hr) as (I1 & I2 & I3 & I4).
        cbn [map fst]. split; [|split; [|split]].
        * constructor; [|exact I1]. intro Hin. apply in_map_iff in Hin as ([q k] & <- & Hin).
          destruct (I2 q k Hin) as (_ & _ & [[-> _]|[_ Hr0]]); [contradiction|apply Hni; apply in_map_iff; exists (q, k); auto].
        * intros q k [H|Hin].
          -- injection H as <- <-. destruct (Hall r' n (or_introl eq_refl)). split; [lia|split; [lia|right; split; [exact Hne|left; reflexivity]]].
          -- destruct (I2 q k Hin) as (Hq & Hk & [[-> Hrk]|[Hqr Hqk]]).
             ++ split; [exact Hr|split; [exact Hk|left; split; [reflexivity|right; exact Hrk]]].
             ++ split; [exact Hq|split; [exact Hk|right; split; [exact Hqr|right; exact Hqk]]].
        * intros q k Hqr [H|Hin]; [injection H as <- <-; left; reflexivity|right; exact (I3 q k Hqr Hin)].
        * intros k0 Hk0 [H|Hin]; [injection H as <-; congruence|right; exact (I4 k0 Hk0 Hin)].
  Qed.

  Lemma owner_wgmma_allows : forall st s o, owner_eq_wgmma st s o -> slot_owner_allows_wgmma o = true.
  Proof. intros st s o H; destruct o; try contradiction; reflexivity. Qed.

  Lemma owner_wgmma_allows_read : forall st s o, owner_eq_wgmma st s o -> slot_owner_allows_generic_read o = true.
  Proof. intros st s o H; destruct o; try contradiction; reflexivity. Qed.

  Lemma owner_wgmma_none_of_zero : forall st s o,
    owner_eq_wgmma st s o -> (forall c, c < pcr_n_cons rp -> occ (wgq_of (es_roles st c)) s = 0) -> o = OwnerNone.
  Proof.
    intros st s o Ho Hz. destruct o; try contradiction; [reflexivity|].
    destruct Ho as ((c & Hc & Hpos) & _). specialize (Hz c Hc). lia.
  Qed.

  Lemma owner_eq_wgmma_add : forall st1 st2 c x,
    c < pcr_n_cons rp ->
    (forall q, q <> c -> wgq_of (es_roles st2 q) = wgq_of (es_roles st1 q)) ->
    occ (wgq_of (es_roles st2 c)) x = S (occ (wgq_of (es_roles st1 c)) x) ->
    owner_eq_wgmma st1 x (sl_owner (es_slots st1 x)) ->
    owner_eq_wgmma st2 x (add_wgmma_owner c (sl_owner (es_slots st1 x))).
  Proof.
    intros st1 st2 c x Hc Hother Hinc Ho.
    destruct (sl_owner (es_slots st1 x)) as [|?|? ?|l|?|?] eqn:Eo; try contradiction; cbn [add_wgmma_owner owner_eq_wgmma] in *.
    - split; [|split; [|split]].
      + exists c; split; [exact Hc|lia].
      + constructor; [intros []|constructor].
      + intros r k [H|[]]; injection H as <- <-. rewrite Hinc, (Ho c Hc). lia.
      + intros q Hq Hpos. destruct (Nat.eq_dec q c) as [->|Hne].
        * left. rewrite Hinc, (Ho c Hc). reflexivity.
        * rewrite Hother, (Ho q Hq) in Hpos by assumption. lia.
    - destruct Ho as (_ & Hnd & H1 & H2).
      assert (Hall : forall q k, In (q, k) l -> q < pcr_n_cons rp /\ k > 0) by (intros q k Hi; destruct (H1 q k Hi); lia).
      destruct (inc_wgmma_reader_spec c l Hnd Hall Hc) as (I1 & I2 & I3 & I4 & I5).
      split; [|split; [|split]].
      + exists c; split; [exact Hc|lia].
      + exact I1.
      + intros r k Hin. destruct (I2 r k Hin) as (Hr & Hk & [[-> [[-> Hnr]|[k0 [-> Hrk]]]]|[Hrc Hrk]]).
        * split; [exact Hc|split; [lia|]].
          assert (Hz : occ (wgq_of (es_roles st1 c)) x = 0).
          { destruct (occ (wgq_of (es_roles st1 c)) x) eqn:Ez; [reflexivity|].
            exfalso. apply Hnr. apply in_map_iff. exists (c, S n). split; [reflexivity|rewrite <- Ez; apply H2; [exact Hc|lia]]. }
          lia.
        * destruct (H1 c k0 Hrk) as (_ & _ & Ek). lia.
        * destruct (H1 r k Hrk) as (Hr0 & Hk0 & Ek). rewrite Hother by assumption. auto.
      + intros q Hq Hpos. destruct (Nat.eq_dec q c) as [->|Hne].
        * rewrite Hinc. destruct (occ (wgq_of (es_roles st1 c)) x) eqn:Ez.
          -- apply I5. intro Hin. apply in_map_iff in Hin as ([q0 k0] & Heq & Hqk).
             cbn [fst] in Heq; subst q0. destruct (H1 c k0 Hqk) as (_ & Hk0 & Ek0). lia.
          -- apply I4; rewrite <- Ez; apply H2; [exact Hc|lia].
        * rewrite Hother in Hpos |- * by assumption. apply I3; [exact Hne|apply H2; assumption].
  Qed.

  Lemma owner_eq_wgmma_dec : forall st1 st2 c x,
    c < pcr_n_cons rp ->
    (forall q, q <> c -> wgq_of (es_roles st2 q) = wgq_of (es_roles st1 q)) ->
    occ (wgq_of (es_roles st1 c)) x = S (occ (wgq_of (es_roles st2 c)) x) ->
    owner_eq_wgmma st1 x (sl_owner (es_slots st1 x)) ->
    owner_eq_wgmma st2 x (release_wgmma_owner c (sl_owner (es_slots st1 x))).
  Proof.
    intros st1 st2 c x Hc Hother Hdec Ho.
    destruct (sl_owner (es_slots st1 x)) as [|?|? ?|l|?|?] eqn:Eo; try contradiction; cbn [release_wgmma_owner owner_eq_wgmma] in *.
    - pose proof (Ho c Hc). lia.
    - destruct Ho as (_ & Hnd & H1 & H2).
      assert (Hall : forall q k, In (q, k) l -> q < pcr_n_cons rp /\ k > 0) by (intros q k Hi; destruct (H1 q k Hi); lia).
      destruct (dec_wgmma_reader_spec c l Hnd Hall Hc) as (I1 & I2 & I3 & I4).
      destruct (dec_wgmma_reader c l) as [|[r0 k0] rest] eqn:Ed.
      + cbn [owner_eq_wgmma]. intros q Hq. destruct (Nat.eq_dec q c) as [->|Hne].
        * destruct (occ (wgq_of (es_roles st2 c)) x) eqn:Ez; [reflexivity|].
          exfalso. apply (I4 (S n)); [lia|rewrite <- Hdec; apply H2; [exact Hc|lia]].
        * rewrite Hother by assumption. destruct (occ (wgq_of (es_roles st1 q)) x) eqn:Ez; [reflexivity|].
          exfalso. apply (I3 q (S n)); [exact Hne|rewrite <- Ez; apply H2; [exact Hq|lia]].
      + cbn [owner_eq_wgmma].
        assert (Hpair : forall r k, In (r, k) ((r0, k0) :: rest) -> r < pcr_n_cons rp /\ k > 0 /\ k = occ (wgq_of (es_roles st2 r)) x).
        { intros r k Hin. destruct (I2 r k Hin) as (Hr & Hk & [[-> Hrk]|[Hrc Hrk]]).
          - destruct (H1 c (S k) Hrk) as (_ & _ & Ek). lia.
          - destruct (H1 r k Hrk) as (_ & _ & Ek). rewrite Hother by assumption. auto. }
        split; [|split; [|split]].
        * destruct (Hpair r0 k0 (or_introl eq_refl)) as (Hr0 & Hk0 & Ek0). exists r0; lia.
        * exact I1.
        * exact Hpair.
        * intros q Hq Hpos. destruct (Nat.eq_dec q c) as [->|Hne].
          -- apply I4; [exact Hpos|rewrite <- Hdec; apply H2; [exact Hc|lia]].
          -- rewrite Hother in Hpos |- * by assumption. apply I3; [exact Hne|apply H2; assumption].
  Qed.

  Lemma owner_eq_wgmma_ext : forall st1 st2 x o,
    (forall c, c < pcr_n_cons rp -> occ (wgq_of (es_roles st2 c)) x = occ (wgq_of (es_roles st1 c)) x) ->
    owner_eq_wgmma st1 x o -> owner_eq_wgmma st2 x o.
  Proof.
    intros st1 st2 x o Heq Ho. destruct o; try contradiction; cbn [owner_eq_wgmma] in *.
    - intros c Hc; rewrite Heq; auto.
    - destruct Ho as ((c0 & Hc0 & Hpos) & Hnd & H1 & H2). split; [|split; [|split]].
      + exists c0; rewrite Heq by assumption; auto.
      + exact Hnd.
      + intros r k Hin; destruct (H1 r k Hin) as (Hr & Hk & Ek); rewrite Heq by assumption; auto.
      + intros c Hc Hp; rewrite Heq in Hp |- * by assumption; apply H2; assumption.
  Qed.

  Lemma reg_in_flight_nil : forall rs rg,
    rs_wgmma_pending_regs rs = [] -> rs_wgmma_queue rs = [] -> reg_in_flight rs rg = false.
  Proof. intros rs rg H1 H2; unfold reg_in_flight; rewrite H1, H2; reflexivity. Qed.

  Lemma reg_in_flight_AR : forall rs rg,
    Forall (fun r0 => In r0 (pcr_AR rp)) (rs_wgmma_pending_regs rs) ->
    Forall (fun grp => Forall (fun r0 => In r0 (pcr_AR rp)) (wg_regs grp)) (rs_wgmma_queue rs) ->
    reg_in_flight rs rg = true -> In rg (pcr_AR rp).
  Proof.
    intros rs rg Hp Hq H. unfold reg_in_flight in H; apply orb_true_iff in H as [H|H].
    - apply nat_in_list_true_iff in H; rewrite Forall_forall in Hp; exact (Hp rg H).
    - unfold reg_in_wgmma_queue in H; apply existsb_exists in H as (grp & Hgin & Hrin).
      apply nat_in_list_true_iff in Hrin; rewrite Forall_forall in Hq.
      specialize (Hq grp Hgin); rewrite Forall_forall in Hq; exact (Hq rg Hrin).
  Qed.

  Lemma occ_app : forall l1 l2 x, occ (l1 ++ l2) x = occ l1 x + occ l2 x.
  Proof. intros; unfold occ; apply count_occ_app. Qed.

  Lemma occ_zero_notin : forall l x, ~ In x l -> occ l x = 0.
  Proof. intros; unfold occ; apply count_occ_not_In; assumption. Qed.

  Lemma fold_wgmma_add : forall ss c st0,
    c < pcr_n_cons rp ->
    (forall s, In s ss -> owner_eq_wgmma st0 s (sl_owner (es_slots st0 s))) ->
    (forall s, ~ In s ss -> owner_eq_wgmma st0 s (sl_owner (es_slots st0 s)) -> owner_eq_wgmma st0 s (sl_owner (es_slots st0 s))) ->
    forall rs_new st1,
      rs_new = mk_role_state (rs_vc (es_roles st0 c)) (rs_cp_queue (es_roles st0 c)) (rs_cp_pending (es_roles st0 c))
                 (rs_wgmma_queue (es_roles st0 c)) (ss ++ rs_wgmma_pending_smem (es_roles st0 c))
                 (rs_wgmma_pending_regs (es_roles st0 c)) (rs_wgmma_touched_regs (es_roles st0 c))
                 (rs_bulk_queue (es_roles st0 c)) (rs_bulk_pending (es_roles st0 c)) ->
      st1 = fold_left (fun acc s => let sl := es_slots acc s in
                upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
              ss (upd_role st0 c rs_new) ->
      (forall s, owner_eq_wgmma st0 s (sl_owner (es_slots st0 s)) -> owner_eq_wgmma st1 s (sl_owner (es_slots st1 s))) /\
      (forall s, sl_writer (es_slots st1 s) = sl_writer (es_slots st0 s) /\
                 sl_readers (es_slots st1 s) = sl_readers (es_slots st0 s) /\
                 sl_proxy (es_slots st1 s) = sl_proxy (es_slots st0 s)).
  Proof.
    intros ss c st0 Hc _ _.
    (* Generalize over the prefix added to pending_smem by induction on ss *)
    assert (Gen : forall l st,
      (forall s, owner_eq_wgmma st s (sl_owner (es_slots st s)) ->
        let st' := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                     upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                   l (upd_role st c (mk_role_state (rs_vc (es_roles st c)) (rs_cp_queue (es_roles st c)) (rs_cp_pending (es_roles st c))
                                       (rs_wgmma_queue (es_roles st c)) (l ++ rs_wgmma_pending_smem (es_roles st c))
                                       (rs_wgmma_pending_regs (es_roles st c)) (rs_wgmma_touched_regs (es_roles st c))
                                       (rs_bulk_queue (es_roles st c)) (rs_bulk_pending (es_roles st c)))) in
        owner_eq_wgmma st' s (sl_owner (es_slots st' s))) /\
      (forall s,
        let st' := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                     upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                   l st in
        sl_writer (es_slots st' s) = sl_writer (es_slots st s) /\
        sl_readers (es_slots st' s) = sl_readers (es_slots st s) /\
        sl_proxy (es_slots st' s) = sl_proxy (es_slots st s))).
    { induction l as [|x l IH]; intros st.
      - split.
        + intros s Hs. cbn. eapply owner_eq_wgmma_ext; [|exact Hs].
          intros q Hq; cbn; destruct (Nat.eqb_spec q c) as [->|]; [unfold wgq_of; cbn; reflexivity|reflexivity].
        + intros s; cbn; auto.
      - set (st_step := upd_slot (upd_role st c
                          (mk_role_state (rs_vc (es_roles st c)) (rs_cp_queue (es_roles st c)) (rs_cp_pending (es_roles st c))
                             (rs_wgmma_queue (es_roles st c)) (x :: rs_wgmma_pending_smem (es_roles st c))
                             (rs_wgmma_pending_regs (es_roles st c)) (rs_wgmma_touched_regs (es_roles st c))
                             (rs_bulk_queue (es_roles st c)) (rs_bulk_pending (es_roles st c))))
                          x (mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x))
                               (sl_proxy (es_slots st x)) (add_wgmma_owner c (sl_owner (es_slots st x))))).
        assert (Hocc_step : forall s, owner_eq_wgmma st s (sl_owner (es_slots st s)) ->
                                      owner_eq_wgmma st_step s (sl_owner (es_slots st_step s))).
        { intros s Hs. unfold st_step; cbn [es_slots upd_slot upd_role].
          destruct (Nat.eqb_spec s x) as [->|Hne].
          - cbn [sl_owner]. apply owner_eq_wgmma_add with (st1 := st); [exact Hc| | |exact Hs].
            + intros q Hq; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hq); reflexivity.
            + cbn; rewrite Nat.eqb_refl; unfold wgq_of; cbn. rewrite !occ_app; unfold occ; cbn; destruct (Nat.eq_dec x x); [lia|congruence].
          - eapply owner_eq_wgmma_ext; [|exact Hs].
            intros q Hq; cbn; destruct (Nat.eqb_spec q c) as [->|]; [|reflexivity].
            unfold wgq_of; cbn; rewrite !occ_app; unfold occ; cbn.
            destruct (Nat.eq_dec x s); [congruence|reflexivity]. }
        split.
        + intros s Hs. cbv zeta.
          (* Notice fold_left over (x::l) only permutes pending_smem by x :: l ++ p vs l ++ x :: p, same occ! *)
          set (lhs := fold_left _ (x :: l) _).
          set (rhs := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                        upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                        l (upd_role st_step c (mk_role_state (rs_vc (es_roles st_step c)) (rs_cp_queue (es_roles st_step c)) (rs_cp_pending (es_roles st_step c))
                             (rs_wgmma_queue (es_roles st_step c)) (l ++ rs_wgmma_pending_smem (es_roles st_step c))
                             (rs_wgmma_pending_regs (es_roles st_step c)) (rs_wgmma_touched_regs (es_roles st_step c))
                             (rs_bulk_queue (es_roles st_step c)) (rs_bulk_pending (es_roles st_step c))))).
          assert (Hsl_eq : es_slots lhs = es_slots rhs).
          { unfold lhs, rhs, st_step; cbn [fold_left].
            assert (Hf : forall l0 a b, es_slots a = es_slots b ->
              es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in
                upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 a) =
              es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in
                upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 b)).
            { clear; induction l0 as [|z l0 IHl]; intros a b E; [exact E|cbn; apply IHl; cbn; rewrite E; reflexivity]. }
            apply Hf; cbn; reflexivity. }
          pose proof (proj1 (IH st_step) s (Hocc_step s Hs)) as Hih.
          cbv zeta in Hih.
          rewrite Hsl_eq. eapply owner_eq_wgmma_ext; [|exact Hih].
          intros q Hq.
          assert (Hroles_f : forall l0 stx,
            es_roles (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (add_wgmma_owner c (sl_owner (es_slots acc s0))))) l0 stx) =
            es_roles stx).
          { clear; induction l0 as [|z l0 IHl]; intros stx; [reflexivity|cbn; rewrite IHl; reflexivity]. }
          unfold lhs; rewrite !Hroles_f; unfold st_step; cbn.
          destruct (Nat.eqb_spec q c) as [->|]; [|reflexivity].
          rewrite Nat.eqb_refl; unfold wgq_of; cbn [rs_wgmma_queue rs_wgmma_pending_smem app].
          unfold occ; rewrite !count_occ_app; cbn [count_occ]; rewrite !count_occ_app; cbn [count_occ]; destruct (Nat.eq_dec x s); lia.
        + intros s. cbv zeta. cbn [fold_left].
          destruct (proj2 (IH (upd_slot st x (mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x))
                                (sl_proxy (es_slots st x)) (add_wgmma_owner c (sl_owner (es_slots st x)))))) s) as (W & Rd & Pr).
          cbv zeta in W, Rd, Pr; rewrite W, Rd, Pr; cbn; destruct (Nat.eqb_spec s x) as [->|]; auto. }
    intros rs_new st1 Hrs ->. split; [rewrite Hrs; exact (proj1 (Gen ss st0))|].
    intros s; destruct (proj2 (Gen ss (upd_role st0 c rs_new)) s) as (W & Rd & Pr); cbn in W, Rd, Pr; auto.
  Qed.

  Lemma fold_wgmma_dec : forall ss c vc' st0 st1,
    c < pcr_n_cons rp ->
    (forall s, In s ss -> occ (wgq_of (es_roles st0 c)) s >= occ ss s) ->
    (forall q, q <> c -> wgq_of (es_roles st1 q) = wgq_of (es_roles st0 q)) ->
    (forall s, occ (wgq_of (es_roles st0 c)) s = occ ss s + occ (wgq_of (es_roles st1 c)) s) ->
    es_slots st1 = es_slots st0 ->
    let st2 := fold_left (fun acc s => let sl := es_slots acc s in
                 upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl))
                                   (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) ss st1 in
    (forall s, owner_eq_wgmma st0 s (sl_owner (es_slots st0 s)) -> owner_eq_wgmma st2 s (sl_owner (es_slots st2 s))) /\
    (forall s, sl_writer (es_slots st2 s) = sl_writer (es_slots st0 s) /\
               sl_proxy (es_slots st2 s) = sl_proxy (es_slots st0 s) /\
               (forall rr re, In (rr, re) (sl_readers (es_slots st2 s)) ->
                 (In s ss /\ rr = c /\ re = vc' c) \/ In (rr, re) (sl_readers (es_slots st0 s)))).
  Proof.
    intros ss c vc'. induction ss as [|x ss IH]; intros st0 st1 Hc Hge Hother Hsplit Hsl.
    - cbn. split.
      + intros s Hs. rewrite Hsl. eapply owner_eq_wgmma_ext; [|exact Hs].
        intros q Hq. destruct (Nat.eq_dec q c) as [->|Hne]; [specialize (Hsplit s); cbn in Hsplit; lia|rewrite Hother by exact Hne; reflexivity].
      + intros s; rewrite Hsl; repeat split; intros rr re Hi; right; exact Hi.
    - cbn [fold_left].
      (* Build intermediate state st_mid with occ = occ ss + occ st1 *)
      set (st_mid_roles := fun q => if q =? c then
        mk_role_state (rs_vc (es_roles st1 c)) (rs_cp_queue (es_roles st1 c)) (rs_cp_pending (es_roles st1 c))
          (rs_wgmma_queue (es_roles st1 c)) (ss ++ rs_wgmma_pending_smem (es_roles st1 c))
          (rs_wgmma_pending_regs (es_roles st1 c)) (rs_wgmma_touched_regs (es_roles st1 c))
          (rs_bulk_queue (es_roles st1 c)) (rs_bulk_pending (es_roles st1 c))
        else es_roles st1 q).
      set (st_mid := upd_slot
        (mk_epoch_state (es_n_roles st1) (es_n_slots st1) (es_role_threads st1) st_mid_roles
           (es_slots st1) (es_mbars st1) (es_mbar_ids st1) (es_bars st1) (es_syncs st1) (es_unfenced st1))
        x (mk_slot_record (sl_writer (es_slots st1 x)) (epoch_pair_add c (vc' c) (sl_readers (es_slots st1 x)))
             (sl_proxy (es_slots st1 x)) (release_wgmma_owner c (sl_owner (es_slots st1 x))))).
      set (st1' := upd_slot st1 x
        (mk_slot_record (sl_writer (es_slots st1 x)) (epoch_pair_add c (vc' c) (sl_readers (es_slots st1 x)))
           (sl_proxy (es_slots st1 x)) (release_wgmma_owner c (sl_owner (es_slots st1 x))))).
      assert (Hmid_occ : forall s, occ (wgq_of (es_roles st_mid c)) s = occ ss s + occ (wgq_of (es_roles st1 c)) s).
      { intros s; unfold st_mid, st_mid_roles; cbn; rewrite Nat.eqb_refl; unfold wgq_of; cbn; rewrite !occ_app; lia. }
      assert (Hstep_own : forall s, owner_eq_wgmma st0 s (sl_owner (es_slots st0 s)) ->
                                    owner_eq_wgmma st_mid s (sl_owner (es_slots st_mid s))).
      { intros s Hs.
        assert (Hmsl : es_slots st_mid s =
          if s =? x then mk_slot_record (sl_writer (es_slots st0 x)) (epoch_pair_add c (vc' c) (sl_readers (es_slots st0 x)))
                           (sl_proxy (es_slots st0 x)) (release_wgmma_owner c (sl_owner (es_slots st0 x)))
          else es_slots st0 s)
          by (unfold st_mid; cbn [es_slots upd_slot]; rewrite Hsl; reflexivity).
        rewrite Hmsl. destruct (Nat.eqb_spec s x) as [->|Hne].
        - cbn [sl_owner]. apply owner_eq_wgmma_dec with (st1 := st0); [exact Hc| | |exact Hs].
          + intros q Hq; unfold st_mid, st_mid_roles; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hq); apply Hother; exact Hq.
          + pose proof (Hmid_occ x) as Hm. pose proof (Hsplit x) as Hp.
            unfold occ in *; cbn [count_occ] in Hp; destruct (Nat.eq_dec x x); [lia|congruence].
        - eapply owner_eq_wgmma_ext; [|exact Hs].
          intros q Hq; destruct (Nat.eq_dec q c) as [->|Hqc].
          + pose proof (Hmid_occ s) as Hm. pose proof (Hsplit s) as Hp.
            unfold occ in *; cbn [count_occ] in Hp. destruct (Nat.eq_dec x s); [congruence|lia].
          + unfold st_mid, st_mid_roles; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hqc); rewrite Hother by exact Hqc; reflexivity. }
      assert (Hih : (forall s, owner_eq_wgmma st_mid s (sl_owner (es_slots st_mid s)) ->
                       owner_eq_wgmma (fold_left (fun acc s => let sl := es_slots acc s in
                         upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl))
                                           (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) ss st1') s
                         (sl_owner (es_slots (fold_left (fun acc s => let sl := es_slots acc s in
                           upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl))
                                             (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) ss st1') s))) /\
                    (forall s,
                       let st2' := fold_left (fun acc s => let sl := es_slots acc s in
                         upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl))
                                           (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) ss st1' in
                       sl_writer (es_slots st2' s) = sl_writer (es_slots st_mid s) /\
                       sl_proxy (es_slots st2' s) = sl_proxy (es_slots st_mid s) /\
                       (forall rr re, In (rr, re) (sl_readers (es_slots st2' s)) ->
                         (In s ss /\ rr = c /\ re = vc' c) \/ In (rr, re) (sl_readers (es_slots st_mid s))))).
      { apply (IH st_mid st1' Hc).
        - intros s Hs; rewrite Hmid_occ; lia.
        - intros q Hq; unfold st1', st_mid, st_mid_roles; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hq); reflexivity.
        - intros s; rewrite Hmid_occ; unfold st1'; cbn; reflexivity.
        - unfold st1', st_mid; cbn; reflexivity. }
      destruct Hih as [Hown2 Hmeta2].
      split.
      + intros s Hs; exact (Hown2 s (Hstep_own s Hs)).
      + intros s; destruct (Hmeta2 s) as (W & Pr & Rds).
        unfold st_mid in W, Pr, Rds; cbn in W, Pr, Rds; rewrite Hsl in W, Pr, Rds.
        destruct (Nat.eqb_spec s x) as [Esx|Hne]; [subst s|]; cbn in W, Pr, Rds.
        * split; [exact W|split; [exact Pr|]]. intros rr re Hin.
          destruct (Rds rr re Hin) as [(His & -> & ->)|Hin0]; [left; split; [right; exact His|auto]|].
          destruct (epoch_pair_add_in _ _ _ _ _ Hin0) as [[-> ->]|Hr]; [left; split; [left; reflexivity|auto]|right; exact Hr].
        * split; [exact W|split; [exact Pr|]]. intros rr re Hin.
          destruct (Rds rr re Hin) as [(His & -> & ->)|Hin0]; [left; split; [right; exact His|auto]|right; exact Hin0].
  Qed.

  (** ** Helper lemmas for [ActFenceProxyAsync], [ActBulkStoreIssue], [ActBulkWait] *)

  Lemma fold_fence_proxy_slot_gen : forall r vc l st x,
    NoDup l ->
    es_slots (fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr r && vc_happens_after vc wr we then
            upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end) l st) x =
    if nat_in_list x l then
      let sl := es_slots st x in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr r && vc_happens_after vc wr we then
            mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
          else sl
      | _, _ => sl
      end
    else es_slots st x.
  Proof.
    intros r vc l. induction l as [|y l IH]; intros st x Hnd; [reflexivity|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    cbn [fold_left].
    assert (Hinl : nat_in_list x (y :: l) = (y =? x) || nat_in_list x l) by (unfold nat_in_list; cbn; rewrite Nat.eqb_sym; reflexivity).
    rewrite IH, Hinl by exact Hnd'.
    destruct (Nat.eqb_spec y x) as [->|Hne].
    - assert (Hnin : nat_in_list x l = false) by (destruct (nat_in_list x l) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]).
      rewrite Hnin; cbn [orb].
      destruct (sl_proxy (es_slots st x)) eqn:Ep; try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|] eqn:Ew; try reflexivity.
      destruct (Nat.eqb wr r && vc_happens_after vc wr we) eqn:Ec; [cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity|reflexivity].
    - cbn [orb].
      assert (Hupd : forall sl', es_slots (upd_slot st y sl') x = es_slots st x)
        by (intros sl'; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia)); reflexivity).
      destruct (sl_proxy (es_slots st y)); try reflexivity.
      destruct (sl_writer (es_slots st y)) as [[wr we]|]; try reflexivity.
      destruct (Nat.eqb wr r && vc_happens_after vc wr we); [rewrite !Hupd; reflexivity|reflexivity].
  Qed.

  Lemma fold_fence_proxy_meta_gen : forall r vc l st,
    let st' := fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr r && vc_happens_after vc wr we then
            upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end) l st in
    es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st.
  Proof.
    intros r vc l. induction l as [|y l IH]; intros st; [repeat split|].
    cbn [fold_left].
    destruct (sl_proxy (es_slots st y)); try exact (IH st).
    destruct (sl_writer (es_slots st y)) as [[wr we]|]; try exact (IH st).
    destruct (Nat.eqb wr r && vc_happens_after vc wr we); [|exact (IH st)].
    exact (IH _).
  Qed.

  Lemma fold_bulk_issue_slot : forall r l st x,
    NoDup l ->
    es_slots (fold_left (fun acc s =>
      let sl := es_slots acc s in
      upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r))) l st) x =
    if nat_in_list x l then
      let sl := es_slots st x in
      mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r)
    else es_slots st x.
  Proof.
    intros r l. induction l as [|y l IH]; intros st x Hnd; [reflexivity|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    cbn [fold_left].
    assert (Hinl : nat_in_list x (y :: l) = (y =? x) || nat_in_list x l) by (unfold nat_in_list; cbn; rewrite Nat.eqb_sym; reflexivity).
    rewrite IH, Hinl by exact Hnd'.
    destruct (Nat.eqb_spec y x) as [->|Hne].
    - assert (Hnin : nat_in_list x l = false) by (destruct (nat_in_list x l) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]).
      rewrite Hnin; cbn [orb es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity.
    - cbn [orb].
      assert (Hupd : es_slots (upd_slot st y (mk_slot_record (sl_writer (es_slots st y)) (sl_readers (es_slots st y))
                                 (sl_proxy (es_slots st y)) (OwnerBulkStore r))) x = es_slots st x)
        by (cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia)); reflexivity).
      rewrite !Hupd; reflexivity.
  Qed.

  Lemma fold_bulk_issue_meta : forall r l st,
    let st' := fold_left (fun acc s =>
      let sl := es_slots acc s in
      upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore r))) l st in
    es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st.
  Proof.
    intros r l; induction l as [|y l IH]; intros st; [repeat split|cbn [fold_left]; exact (IH _)].
  Qed.

  Lemma fold_bulk_wait_slot : forall r vc' l st x,
    NoDup l ->
    es_slots (fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_owner sl with
      | OwnerBulkStore r' =>
          if Nat.eqb r' r
          then upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) OwnerNone)
          else acc
      | _ => acc
      end) l st) x =
    if nat_in_list x l then
      let sl := es_slots st x in
      match sl_owner sl with
      | OwnerBulkStore r' =>
          if Nat.eqb r' r
          then mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) OwnerNone
          else sl
      | _ => sl
      end
    else es_slots st x.
  Proof.
    intros r vc' l. induction l as [|y l IH]; intros st x Hnd; [reflexivity|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    cbn [fold_left].
    assert (Hinl : nat_in_list x (y :: l) = (y =? x) || nat_in_list x l) by (unfold nat_in_list; cbn; rewrite Nat.eqb_sym; reflexivity).
    rewrite IH, Hinl by exact Hnd'.
    destruct (Nat.eqb_spec y x) as [->|Hne].
    - assert (Hnin : nat_in_list x l = false) by (destruct (nat_in_list x l) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]).
      rewrite Hnin; cbn [orb].
      destruct (sl_owner (es_slots st x)); try reflexivity.
      destruct (Nat.eqb r0 r); [cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity|reflexivity].
    - cbn [orb].
      assert (Hupd : forall sl', es_slots (upd_slot st y sl') x = es_slots st x)
        by (intros sl'; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia)); reflexivity).
      destruct (sl_owner (es_slots st y)); try reflexivity.
      destruct (Nat.eqb r0 r); [rewrite !Hupd; reflexivity|reflexivity].
  Qed.

  Lemma fold_bulk_wait_meta : forall r vc' l st,
    let st' := fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_owner sl with
      | OwnerBulkStore r' =>
          if Nat.eqb r' r
          then upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc' r) (sl_readers sl)) (sl_proxy sl) OwnerNone)
          else acc
      | _ => acc
      end) l st in
    es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st.
  Proof.
    intros r vc' l; induction l as [|y l IH]; intros st; [repeat split|cbn [fold_left]].
    destruct (sl_owner (es_slots st y)); try exact (IH st).
    destruct (Nat.eqb r0 r); [exact (IH _)|exact (IH st)].
  Qed.
End RingHelpers.

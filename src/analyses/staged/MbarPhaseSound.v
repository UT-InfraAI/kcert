(** * Mbarrier phases: the soundness of [thread_phased] (KCert #1697)

    [phase_sound_holds]: the property [phase_sound] of spec/target/PtxMbarPhases.v. Take a launch with a phased run
    ([phased_run]) and let its threads run on their own ([tstep]: each thread of a role does its list, the elected one
    also its elected actions, a [bar.sync] releases all its participants at once, a TMA lands when it is in flight).
    Then in every reachable state, a thread that is at an arrival, [expect_tx] or TMA issue on an mbarrier finds the
    mbarrier at the phase the run gave that action, and a thread whose wait passes passes no earlier.

    The proof. The run is a log ([lrun], newest entry first). [books_hold]: the arrivals, tokens and TMAs each phase of an
    mbarrier got in the run. [inv]: a thread machine state is a partial execution of the log, with every phase it
    completed complete in the run, and the open phase holding exactly what the threads that ran its entries gave
    ([i_arr], [i_fly]). [knowledge]: what the check says a thread knows is true in such a state. [lands]: hence the
    action a thread is at lands where the run put it. [inv_step]: [inv] is kept by every step. [point] puts it together.

    [search_phased]: when the executable check ([search]) says yes, the launch is phased. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases.
Import ListNotations.

(** ** What a monitor step does to the mbarriers *)
Definition mview (st : epoch_state) (m : mbar_id) : option (nat * nat * nat * nat * nat * nat) :=
  match es_mbars st m with
  | Some mb => Some (mb_init_arrivals mb, mb_phase mb, mb_arrived mb, mb_pending_tx mb, mb_issued_tmas mb, mb_completed_tmas mb)
  | None => None
  end.
Definition mfin (c ph ar tx is cp : nat) : option (nat * nat * nat * nat * nat * nat) :=
  if (ar =? c) && (tx =? 0) && (cp =? is) then Some (c, S ph, 0, 0, 0, 0) else Some (c, ph, ar, tx, is, cp).
(** Same mbarriers outside [m]; [m] keeps its place in the id list. *)
Definition mkeep (st st' : epoch_state) (m : mbar_id) : Prop :=
  (forall m', m' <> m -> mview st' m' = mview st m') /\ es_mbar_ids st' = nat_list_add m (es_mbar_ids st).

Lemma fold_mbars : forall A (f : epoch_state -> A -> epoch_state) xs st,
  (forall acc x, es_mbars (f acc x) = es_mbars acc /\ es_mbar_ids (f acc x) = es_mbar_ids acc) ->
  es_mbars (fold_left f xs st) = es_mbars st /\ es_mbar_ids (fold_left f xs st) = es_mbar_ids st.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros st H; cbn; [split; reflexivity|].
  destruct (IH (f st x) H) as [-> ->]. apply H.
Qed.
Ltac fold_mb := apply fold_mbars; intros ? ?;
  repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ?e with _ => _ end] => destruct e end;
  split; reflexivity.

Lemma maybe_view : forall st m mb,
  mkeep st (mbar_maybe_complete st m mb) m /\
  mview (mbar_maybe_complete st m mb) m =
    mfin (mb_init_arrivals mb) (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb).
Proof.
  intros st m mb. unfold mkeep, mview, mfin, mbar_maybe_complete.
  destruct (_ && _ && _).
  - match goal with |- context [fold_left ?f ?xs ?s] =>
      assert (H : es_mbars (fold_left f xs s) = es_mbars s /\ es_mbar_ids (fold_left f xs s) = es_mbar_ids s) by fold_mb;
      destruct H as [-> ->] end.
    cbn. rewrite Nat.eqb_refl. repeat split. intros m' H. apply Nat.eqb_neq in H. rewrite H. reflexivity.
  - cbn. rewrite Nat.eqb_refl. repeat split. intros m' H. apply Nat.eqb_neq in H. rewrite H. reflexivity.
Qed.

Definition delta_of (th : role_id -> nat) (r : role_id) (c : nat) (el : bool) : nat := if el then c else th r * c.
Definition step_view (st : epoch_state) (a : epoch_action) (st' : epoch_state) : Prop :=
  match a with
  | ActMbarInit _ m n => mkeep st st' m /\ mview st m = None /\ mview st' m = Some (n, 0, 0, 0, 0, 0)
  | ActMbarExpectTx r m tk el => mkeep st st' m /\ exists c ph ar tx is cp, mview st m = Some (c, ph, ar, tx, is, cp) /\
      let d := delta_of (es_role_threads st) r 1 el in
      d <> 0 /\ ar + d <= c /\ mview st' m = mfin c ph (ar + d) (tx + tk) is cp
  | ActMbarArrive r m n el => mkeep st st' m /\ exists c ph ar tx is cp, mview st m = Some (c, ph, ar, tx, is, cp) /\
      let d := delta_of (es_role_threads st) r n el in
      d <> 0 /\ ar + d <= c /\ mview st' m = mfin c ph (ar + d) tx is cp
  | ActMbarArriveWarps r m => mkeep st st' m /\ exists c ph ar tx is cp, mview st m = Some (c, ph, ar, tx, is, cp) /\
      let d := es_role_threads st r / 32 in
      d <> 0 /\ ar + d <= c /\ mview st' m = mfin c ph (ar + d) tx is cp
  | ActMbarTmaIssue _ m _ => mkeep st st' m /\ exists c ph ar tx is cp, mview st m = Some (c, ph, ar, tx, is, cp) /\
      mview st' m = Some (c, ph, ar, tx, S is, cp)
  | ActMbarTmaComplete m => mkeep st st' m /\ exists c ph ar tx is cp, mview st m = Some (c, ph, ar, S tx, is, cp) /\
      mview st' m = mfin c ph ar tx is (S cp)
  | ActMbarTryWait _ m _ _ => mview st m <> None /\ (forall m', mview st' m' = mview st m') /\ es_mbar_ids st' = es_mbar_ids st
  | _ => (forall m, mview st' m = mview st m) /\ es_mbar_ids st' = es_mbar_ids st
  end.

Lemma bar_mbars : forall st ps, es_mbars (bar_sync_apply st ps) = es_mbars st /\ es_mbar_ids (bar_sync_apply st ps) = es_mbar_ids st.
Proof.
  intros st ps. unfold bar_sync_apply.
  repeat match goal with |- context [fold_left ?f ?xs ?s] =>
      let H := fresh in assert (H : es_mbars (fold_left f xs s) = es_mbars s /\ es_mbar_ids (fold_left f xs s) = es_mbar_ids s)
        by fold_mb; destruct H as [-> ->] end. split; reflexivity.
Qed.

Lemma epoch_step_view : forall st a st', epoch_step st a = Some st' -> step_view st a st'.
Proof.
  intros st a st' H. unfold epoch_step in H. destruct (act_wf st a); [|discriminate].
  assert (Same : forall x, es_mbars x = es_mbars st -> (forall m, mview x m = mview st m))
    by (intros x E m; unfold mview; rewrite E; reflexivity).
  destruct a; cbn [epoch_step_core step_view] in *;
    repeat match goal with
    | H : match es_mbars ?s ?m with Some _ => _ | None => _ end = Some _ |- _ => let E := fresh "M" in destruct (es_mbars s m) as [mb|] eqn:E; try discriminate
    | H : match mb_pending_tx ?x with 0 => _ | S _ => _ end = Some _ |- _ => let E := fresh "T" in destruct (mb_pending_tx x) eqn:E; try discriminate
    | H : match ?x with Some _ => _ | None => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match ?x with [] => _ | _ :: _ => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match ?x with 0 => _ | S _ => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match sl_owner ?x with _ => _ end = Some _ |- _ => destruct (sl_owner x); try discriminate
    | H : (if ?c then _ else _) = Some _ |- _ => let E := fresh "G" in destruct c eqn:E; try discriminate
    end; injection H as <-.
  all: try unfold set_unfenced.
  all: try (split; [apply Same|]; first [reflexivity | (match goal with |- context [fold_left ?f ?xs ?s] =>
      let H := fresh in assert (H : es_mbars (fold_left f xs s) = es_mbars s /\ es_mbar_ids (fold_left f xs s) = es_mbar_ids s)
        by fold_mb; destruct H as [A B]; rewrite ?A, ?B; reflexivity end)]; fail).
  - (* bar *) split; [apply Same|]; match goal with |- context [bar_sync_apply ?x ?ps] => destruct (bar_mbars x ps) as [A B] end;
      first [rewrite A | rewrite B]; unfold bar_bind; destruct (es_bars st b); reflexivity.
  - (* init *) unfold mkeep, mview. cbn. rewrite M, Nat.eqb_refl. repeat split.
    intros m' N. apply Nat.eqb_neq in N. rewrite N. reflexivity.
  - (* init fence *) split; [|reflexivity]. intros m. unfold mview. cbn. destruct (es_mbars st m) as [mb|]; [|reflexivity].
    destruct (_ =? _); reflexivity.
  - (* expect *) apply andb_prop in G as [G L]. apply andb_prop in G as [Z _]. apply Nat.leb_le in L. apply negb_true_iff, Nat.eqb_neq in Z.
    match goal with |- context [mbar_maybe_complete st m ?x] => destruct (maybe_view st m x) as [K E] end.
    split; [exact K|]. unfold mview at 1. rewrite M. do 6 eexists. split; [reflexivity|]. rewrite E. cbn [mb_init_arrivals mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas].
    unfold delta_of. destruct elected; rewrite ?Nat.mul_1_r; auto.
  - (* issue *) match goal with |- context [fold_left ?f ?xs ?s] =>
      assert (Q : es_mbars (fold_left f xs s) = es_mbars s /\ es_mbar_ids (fold_left f xs s) = es_mbar_ids s) by fold_mb end.
    destruct Q as [A B]. unfold mkeep, mview. rewrite A, B, M. cbn. rewrite Nat.eqb_refl. split.
    + split; [|reflexivity]. intros m' N. apply Nat.eqb_neq in N. rewrite N. reflexivity.
    + do 6 eexists. split; reflexivity.
  - (* complete *) match goal with |- context [mbar_maybe_complete st m ?x] => destruct (maybe_view st m x) as [K E] end.
    split; [exact K|]. unfold mview at 1. rewrite M, T. do 6 eexists. split; [reflexivity|]. rewrite E. reflexivity.
  - (* arrive *) apply andb_prop in G as [G L]. apply andb_prop in G as [Z _]. apply Nat.leb_le in L. apply negb_true_iff, Nat.eqb_neq in Z.
    match goal with |- context [mbar_maybe_complete st m ?x] => destruct (maybe_view st m x) as [K E] end.
    split; [exact K|]. unfold mview at 1. rewrite M. do 6 eexists. split; [reflexivity|]. rewrite E. auto.
  - split; [unfold mview; rewrite M; discriminate|]. split; reflexivity.
  - split; [unfold mview; rewrite M; discriminate|]. split; reflexivity.
  - (* warp-lead arrive *) apply andb_prop in G as [G L]. apply andb_prop in G as [Z _]. apply Nat.leb_le in L. apply negb_true_iff, Nat.eqb_neq in Z.
    match goal with |- context [mbar_maybe_complete st m ?x] => destruct (maybe_view st m x) as [K E] end.
    split; [exact K|]. unfold mview at 1. rewrite M. do 6 eexists. split; [reflexivity|]. rewrite E. auto.
  - (* cluster sync *) destruct (bar_mbars st (r :: participants)) as [A B]. split; [apply Same; exact A|exact B].
Qed.

(** ** The run as a log, newest entry first *)
(** [e_pos r]: how many actions of [r]'s list ran before this one. *)
Record ent := mk_ent { e_act : epoch_action; e_phase : nat; e_pos : role_id -> nat }.
Definition bump (pos : role_id -> nat) (a : epoch_action) : role_id -> nat := fun r => if in_list_of r a then S (pos r) else pos r.

Section Run.
Variables (st0 : epoch_state).
Hypothesis fresh0 : forall m, es_mbars st0 m = None.
Inductive lrun : list ent -> epoch_state -> kstate -> (role_id -> nat) -> Prop :=
| LNil : lrun [] st0 kstate0 (fun _ => 0)
| LCons : forall L st ks pos a st', lrun L st ks pos -> epoch_step st a = Some st' -> needs_met st ks a = true ->
    lrun (mk_ent a (act_phase st a) pos :: L) st' (teach st st' ks a) (bump pos a).

Lemma role_in_list : forall a r, act_role a = Some r -> in_list_of r a = true.
Proof. intros a r H. destruct a; cbn in *; try discriminate; injection H as ->; apply Nat.eqb_refl. Qed.

Lemma pos_lt : forall L st ks pos, lrun L st ks pos -> forall x r, In x L -> in_list_of r (e_act x) = true -> e_pos x r < pos r.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros x r I H; [destruct I|]. unfold bump.
  destruct I as [<-|I]; cbn in *; [rewrite H; lia|]. specialize (IH x r I H). destruct (in_list_of r a); lia.
Qed.

(** The [k]-th action of [r] is one entry of the log. *)
Lemma split_at : forall L st ks pos, lrun L st ks pos -> forall r k, k < pos r ->
  exists L1 x L2, L = L1 ++ x :: L2 /\ in_list_of r (e_act x) = true /\ e_pos x r = k /\
    forall y, In y (L1 ++ L2) -> in_list_of r (e_act y) = true -> e_pos y r <> k.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros r k K; [cbn in K; lia|]. unfold bump in K.
  destruct (in_list_of r a) eqn:E; [destruct (Nat.eq_dec k (pos r)) as [->|N]|].
  - exists [], (mk_ent a (act_phase st a) pos), L. repeat split; [exact E|].
    intros y I H. pose proof (pos_lt _ _ _ _ HL y r I H). lia.
  - destruct (IH r k ltac:(lia)) as (L1 & x & L2 & -> & A & B & C).
    exists (mk_ent a (act_phase st a) pos :: L1), x, L2. repeat split; auto. intros y [<-|I] H; cbn; [lia|auto].
  - destruct (IH r k K) as (L1 & x & L2 & -> & A & B & C).
    exists (mk_ent a (act_phase st a) pos :: L1), x, L2. repeat split; auto.
    intros y [<-|I] H; cbn in *; [congruence|auto].
Qed.

(** Two entries that share two roles come in the same order in both lists. *)
Lemma pos_mono : forall L st ks pos, lrun L st ks pos -> forall x y r q, In x L -> In y L ->
  in_list_of r (e_act x) = true -> in_list_of q (e_act x) = true -> in_list_of r (e_act y) = true -> in_list_of q (e_act y) = true ->
  e_pos x q < e_pos y q -> e_pos x r < e_pos y r.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros x y r q Ix Iy Xr Xq Yr Yq Lt; [destruct Ix|].
  destruct Ix as [<-|Ix], Iy as [<-|Iy]; cbn in *.
  - lia.
  - pose proof (pos_lt _ _ _ _ HL y q Iy Yq). lia.
  - exact (pos_lt _ _ _ _ HL x r Ix Xr).
  - eapply IH; eauto.
Qed.

Lemma lrun_threads : forall L st ks pos, lrun L st ks pos -> es_role_threads st = es_role_threads st0.
Proof. induction 1; [reflexivity|]. destruct (epoch_step_shape _ _ _ H0) as (_ & _ & ->). assumption. Qed.

(** ** Accounting *)
(** What one thread's execution adds to the mbarrier: arrivals, tokens, TMAs. *)
Definition w_arr (a : epoch_action) : nat := match a with ActMbarArrive _ _ c _ => c | ActMbarExpectTx _ _ _ _ => 1 | _ => 0 end.
Definition w_tok (a : epoch_action) : nat := match a with ActMbarExpectTx _ _ tk _ => tk | _ => 0 end.
Definition w_iss (a : epoch_action) : nat := match a with ActMbarTmaIssue _ _ _ => 1 | _ => 0 end.
Definition sel (m : mbar_id) (P : nat) (x : ent) : bool :=
  match act_mbar (e_act x) with Some m' => (m' =? m) && (e_phase x =? P) | None => false end.
Fixpoint sum (w : epoch_action -> nat) (m : mbar_id) (P : nat) (d : ent -> nat) (L : list ent) : nat :=
  match L with [] => 0 | x :: L' => (if sel m P x then w (e_act x) * d x else 0) + sum w m P d L' end.

(** How many threads run the action. *)
Definition full (x : ent) : nat :=
  if lead_only (e_act x) then 1 else match act_role (e_act x) with Some r => es_role_threads st0 r | None => 0 end.

(** [m] after the run: the phases before the open one are complete, the open one is under way, the later ones are empty. *)
Definition books (L : list ent) (st : epoch_state) (m : mbar_id) : Prop :=
  match mview st m with
  | None => (forall w P, sum w m P full L = 0) /\ forall x r n, In x L -> e_act x <> ActMbarInit r m n
  | Some (c, ph, ar, tx, is, cp) =>
      In m (es_mbar_ids st) /\ (forall x r n, In x L -> e_act x = ActMbarInit r m n -> n = c) /\
      (forall P, P < ph -> sum w_arr m P full L = c /\ sum w_iss m P full L <= sum w_tok m P full L) /\
      (sum w_arr m ph full L = ar /\ ar <= c /\ tx + cp <= sum w_tok m ph full L /\ sum w_iss m ph full L = is) /\
      (forall w P, ph < P -> sum w m P full L = 0)
  end.

Lemma add_in : forall x y xs, In y (nat_list_add x xs) <-> y = x \/ In y xs.
Proof.
  intros. unfold nat_list_add. destruct (nat_in_list x xs) eqn:E; cbn; [|intuition].
  apply nat_in_list_true_iff in E. intuition (subst; auto).
Qed.
Lemma phase_view : forall st m c ph ar tx is cp, mview st m = Some (c, ph, ar, tx, is, cp) -> phase_of st m = ph.
Proof. unfold mview, phase_of. intros. destruct (es_mbars st m); [congruence|discriminate]. Qed.


(** [x] adds to the open phase only. *)
Lemma books_move : forall L st st' m x c ph ar tx is cp ar' tx' is' cp',
  let e w := if sel m ph x then w (e_act x) * full x else 0 in
  books L st m -> mview st m = Some (c, ph, ar, tx, is, cp) -> (In m (es_mbar_ids st) -> In m (es_mbar_ids st')) ->
  (forall r n, e_act x <> ActMbarInit r m n) -> (forall P, P <> ph -> sel m P x = false) ->
  ar' = ar + e w_arr -> is' = is + e w_iss -> tx' + cp' <= tx + cp + e w_tok -> ar' <= c ->
  mview st' m = mfin c ph ar' tx' is' cp' \/ mview st' m = Some (c, ph, ar', tx', is', cp') -> books (x :: L) st' m.
Proof.
  intros L st st' m x c ph ar tx is cp ar' tx' is' cp' e B V I N S Ea Ei Et Le V'.
  unfold books in B. rewrite V in B. destruct B as (B1 & B2 & B3 & (B4 & B5 & B6 & B7) & B8).
  assert (Su : forall w P, P <> ph -> sum w m P full (x :: L) = sum w m P full L) by (intros; cbn; rewrite S by assumption; reflexivity).
  assert (Sp : forall w, sum w m ph full (x :: L) = e w + sum w m ph full L) by reflexivity.
  assert (B2' : forall y r n, In y (x :: L) -> e_act y = ActMbarInit r m n -> n = c)
    by (intros y r n [<-|Iy] A; [destruct (N r n A)|eauto]).
  assert (Open : mview st' m = Some (c, ph, ar', tx', is', cp') -> books (x :: L) st' m).
  { intros V0. unfold books. rewrite V0. split; [auto|]. split; [exact B2'|]. rewrite !Sp. repeat split; try lia.
    - rewrite Su by lia. apply B3. assumption.
    - rewrite !Su by lia. apply B3. assumption.
    - intros w P L'. rewrite Su by lia. auto. }
  destruct V' as [V'|V']; [|auto]. unfold mfin in V'. destruct (_ && _ && _) eqn:G; [|auto].
  apply andb_prop in G as [G C]. apply andb_prop in G as [A T]. apply Nat.eqb_eq in A, T, C.
  unfold books. rewrite V'. split; [auto|]. split; [exact B2'|]. split; [|split].
  - intros P L'. destruct (Nat.eq_dec P ph) as [->|Ne]; [rewrite !Sp; lia|]. rewrite !Su by lia. apply B3. lia.
  - rewrite !Su by lia. rewrite !B8 by lia. lia.
  - intros w P L'. rewrite Su by lia. apply B8. lia.
Qed.
Lemma books_none : forall L st st' m x, books L st m -> mview st m = None -> mview st' m = None ->
  (forall r n, e_act x <> ActMbarInit r m n) -> (forall P, sel m P x = false) -> books (x :: L) st' m.
Proof.
  intros L st st' m x B V V' N S. unfold books in *. rewrite V in B. rewrite V'. destruct B as [B1 B2].
  split; [intros w P; cbn; rewrite S; apply B1|]. intros y r n [<-|Iy]; auto.
Qed.
(** An action that does not touch [m]. *)
Lemma books_same : forall L st st' m x, books L st m -> mview st' m = mview st m -> (In m (es_mbar_ids st) -> In m (es_mbar_ids st')) ->
  (forall r n, e_act x <> ActMbarInit r m n) -> (forall P, sel m P x = false) -> books (x :: L) st' m.
Proof.
  intros L st st' m x B E I N S. destruct (mview st m) as [[[[[[c ph] ar] tx] is] cp]|] eqn:V.
  - assert (ar <= c) by (unfold books in B; rewrite V in B; lia).
    apply (books_move L st st' m x c ph ar tx is cp ar tx is cp); auto; rewrite ?S; lia.
  - eapply books_none; eauto.
Qed.

Lemma books_hold : forall L st ks pos, lrun L st ks pos -> forall m, books L st m.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros m.
  { unfold books, mview. rewrite fresh0. split; [reflexivity|intros x r n []]. }
  specialize (IH m). pose proof (lrun_threads _ _ _ _ HL) as Th. pose proof (epoch_step_view _ _ _ Hs) as V.
  set (x := mk_ent a (act_phase st a) pos).
  assert (K : forall m0, mkeep st st' m0 -> m <> m0 -> act_mbar a = Some m0 \/ act_mbar a = None ->
    (forall r n, a <> ActMbarInit r m n) -> books (x :: L) st' m).
  { intros m0 [K1 K2] Ne A N. apply (books_same L st); auto.
    - rewrite K2. rewrite add_in. auto.
    - intros P. unfold sel. cbn [e_act x]. destruct A as [-> | ->]; [|reflexivity]. destruct (Nat.eqb_spec m0 m); [congruence|reflexivity]. }
  assert (Se : forall c ph ar tx is cp P, mview st m = Some (c, ph, ar, tx, is, cp) -> act_mbar a = Some m -> sel m P x = (ph =? P)).
  { intros c ph ar tx iu cp P Vi A. unfold sel. cbn [e_act e_phase x]. rewrite A, Nat.eqb_refl. unfold act_phase. rewrite A.
    rewrite (phase_view _ _ _ _ _ _ _ _ Vi). reflexivity. }
  assert (Ma : forall m0, mkeep st st' m0 -> In m (es_mbar_ids st) -> In m (es_mbar_ids st'))
    by (intros m0 [_ ->] I; apply add_in; auto).
  destruct a; cbn [step_view] in V;
    try (destruct V as [V1 V2]; apply (books_same L st);
      [exact IH|apply V1|rewrite V2; exact (fun h => h)|discriminate|reflexivity]; fail).
  (* the warp-lead arrive is outside the one-CTA machine: [needs_met] refuses it *)
  all: try (cbn [needs_met] in Hn; discriminate Hn).
  - destruct V as (V1 & V2 & V3). destruct (Nat.eq_dec m m0) as [<-|Ne];
      [|apply (K m0); auto; intros ? ? Q; injection Q; congruence].
    unfold books in *. rewrite V2 in IH. rewrite V3. destruct IH as [I1 I2]. cbn [sum].
    split; [destruct V1 as [_ ->]; apply add_in; auto|]. split; [intros y r0 n [<-|Iy] A; [injection A; auto|destruct (I2 _ _ _ Iy A)]|].
    split; [lia|]. unfold sel. cbn. rewrite !I1. split; [lia|]. intros; apply I1.
  - destruct V as (V1 & c & ph & ar & tx & iu & cp & V2 & V3 & V4 & V5). destruct (Nat.eq_dec m m0) as [<-|Ne];
      [|apply (K m0); auto; discriminate].
    assert (Sp : forall P, sel m P x = (ph =? P)) by (intros; eapply Se; [exact V2|reflexivity]).
    eapply (books_move L st); [exact IH|exact V2|eauto|discriminate|intros P N; rewrite Sp; apply Nat.eqb_neq; auto| | | | |left; exact V5];
      rewrite ?Sp, ?Nat.eqb_refl; unfold full, delta_of in *; rewrite ?Th in *; cbn in *; destruct elected; cbn in *; nia.
  - destruct V as (V1 & c & ph & ar & tx & iu & cp & V2 & V3). destruct (Nat.eq_dec m m0) as [<-|Ne];
      [|apply (K m0); auto; discriminate].
    assert (Sp : forall P, sel m P x = (ph =? P)) by (intros; eapply Se; [exact V2|reflexivity]).
    assert (ar <= c) by (unfold books in IH; rewrite V2 in IH; lia).
    eapply (books_move L st); [exact IH|exact V2|eauto|discriminate|intros P N; rewrite Sp; apply Nat.eqb_neq; auto| | | | |right; exact V3];
      rewrite ?Sp, ?Nat.eqb_refl; cbn; lia.
  - destruct V as (V1 & c & ph & ar & tx & iu & cp & V2 & V3). destruct (Nat.eq_dec m m0) as [<-|Ne];
      [|apply (K m0); auto; discriminate].
    assert (ar <= c) by (unfold books in IH; rewrite V2 in IH; lia).
    eapply (books_move L st); [exact IH|exact V2|eauto|discriminate|reflexivity| | | | |left; exact V3]; cbn; lia.
  - destruct V as (V1 & c & ph & ar & tx & iu & cp & V2 & V3 & V4 & V5). destruct (Nat.eq_dec m m0) as [<-|Ne];
      [|apply (K m0); auto; discriminate].
    assert (Sp : forall P, sel m P x = (ph =? P)) by (intros; eapply Se; [exact V2|reflexivity]).
    eapply (books_move L st); [exact IH|exact V2|eauto|discriminate|intros P N; rewrite Sp; apply Nat.eqb_neq; auto| | | | |left; exact V5];
      rewrite ?Sp, ?Nat.eqb_refl; unfold full, delta_of in *; rewrite ?Th in *; cbn in *; destruct elected; cbn in *; nia.
  - destruct V as (V1 & V2 & V3). destruct (Nat.eq_dec m m0) as [<-|Ne].
    + destruct (mview st m) as [[[[[[c ph] ar] tx] iu] cp]|] eqn:Vm; [|congruence].
      assert (Sp : forall P, sel m P x = (ph =? P)) by (intros; eapply Se; reflexivity).
      assert (ar <= c) by (unfold books in IH; rewrite Vm in IH; lia).
      eapply (books_move L st); [exact IH|exact Vm|rewrite V3; auto|discriminate|intros P N; rewrite Sp; apply Nat.eqb_neq; auto| | | |
        |right; rewrite V2; exact Vm]; rewrite ?Sp, ?Nat.eqb_refl; cbn; lia.
    + apply (books_same L st); [exact IH|apply V2|rewrite V3; auto|discriminate|].
      intros P. unfold sel. cbn. destruct (Nat.eqb_spec m0 m); [congruence|reflexivity].
Qed.
End Run.

(** ** Knowledge that is true *)
Definition holds (f : mbar_id -> nat) (k : know) : Prop := forall m, count_of k (FPhase m) <= f m.
Lemma fact_eqb_eq : forall a b, fact_eqb a b = true <-> a = b.
Proof.
  intros [x|x|x] [y|y|y]; cbn; try (split; discriminate);
    rewrite Nat.eqb_eq; split; [intros ->; reflexivity|intros H; injection H; auto|intros ->; reflexivity
      |intros H; injection H; auto|intros ->; reflexivity|intros H; injection H; auto].
Qed.
Lemma count_cons : forall g x k f, count_of ((g, x) :: k) f = if fact_eqb g f then x else count_of k f.
Proof. intros. unfold count_of. cbn. destruct (fact_eqb g f); reflexivity. Qed.
Lemma count_learn : forall k f n g, count_of (learn f n k) g = if fact_eqb f g then Nat.max (count_of k g) n else count_of k g.
Proof.
  induction k as [|[h x] k IH]; intros f n g; cbn [learn].
  { rewrite count_cons. destruct (fact_eqb f g); reflexivity. }
  destruct (fact_eqb h f) eqn:E.
  - apply fact_eqb_eq in E as ->. rewrite !count_cons. destruct (fact_eqb f g); reflexivity.
  - rewrite !count_cons, IH. destruct (fact_eqb h g) eqn:G; [|reflexivity]. apply fact_eqb_eq in G as ->.
    destruct (fact_eqb f g) eqn:F; [|reflexivity]. apply fact_eqb_eq in F as ->.
    assert (fact_eqb g g = true) by (apply fact_eqb_eq; reflexivity). congruence.
Qed.
Lemma holds_learn : forall f g n k, holds f k -> (forall m, g = FPhase m -> n <= f m) -> holds f (learn g n k).
Proof.
  intros f g n k H N m. rewrite count_learn. specialize (H m). destruct (fact_eqb g (FPhase m)) eqn:E; [|exact H].
  apply fact_eqb_eq in E. specialize (N m E). lia.
Qed.
Lemma holds_tail : forall f g x k, holds f ((g, x) :: k) -> (forall m, g = FPhase m -> x <= f m).
Proof.
  intros f g x k H m ->. specialize (H m). rewrite count_cons in H. cbn in H. rewrite Nat.eqb_refl in H. exact H.
Qed.
(** A list may repeat a fact, and [know_join] reads every entry. *)
Definition holds_all (f : mbar_id -> nat) (k : know) : Prop := forall m n, In (FPhase m, n) k -> n <= f m.
Lemma all_holds : forall f k, holds_all f k -> holds f k.
Proof.
  intros f k H m. unfold count_of. destruct (find _ k) as [[g n]|] eqn:E; [|lia].
  apply find_some in E as [I E]. apply fact_eqb_eq in E. cbn in *. subst g. apply H, I.
Qed.
Lemma all_learn : forall f g n k, holds_all f k -> (forall m, g = FPhase m -> n <= f m) -> holds_all f (learn g n k).
Proof.
  intros f g n k. induction k as [|[h x] k IH]; intros H N m j I; cbn [learn] in I.
  { destruct I as [I|[]]. injection I as -> ->. auto. }
  destruct (fact_eqb h g) eqn:E.
  - destruct I as [I|I]; [|apply (H m j); right; exact I]. injection I as -> <-. apply fact_eqb_eq in E. symmetry in E.
    specialize (H m x (or_introl eq_refl)). specialize (N m E). lia.
  - destruct I as [I|I]; [apply H; left; exact I|]. apply IH; auto. intros m' j' I'. apply H. right. exact I'.
Qed.
Lemma all_join : forall f a b, holds_all f a -> holds_all f b -> holds_all f (know_join a b).
Proof.
  intros f a. unfold know_join. induction a as [|[g x] a IH]; intros b A B; cbn; [exact B|].
  apply IH; [intros m n I; apply A; right; exact I|]. apply all_learn; [exact B|]. intros m ->. apply A. left. reflexivity.
Qed.
Lemma all_nil : forall f, holds_all f []. Proof. intros f m n []. Qed.

(** ** Counting threads *)
Fixpoint cnt (f : nat -> bool) (n : nat) : nat := match n with 0 => 0 | S k => (if f k then 1 else 0) + cnt f k end.
Lemma cnt_le : forall f n, cnt f n <= n. Proof. induction n; cbn; [lia|destruct (f n); lia]. Qed.
Lemma cnt_full : forall f n, cnt f n = n -> forall i, i < n -> f i = true.
Proof.
  induction n; intros H i I; [lia|]. cbn in H. pose proof (cnt_le f n). destruct (f n) eqn:E; [|lia].
  destruct (Nat.eq_dec i n) as [->|]; [exact E|]. apply IHn; lia.
Qed.
Lemma cnt_some : forall f n, cnt f n <> 0 -> exists i, i < n /\ f i = true.
Proof.
  induction n; intros H; [cbn in H; lia|]. cbn in H. destruct (f n) eqn:E; [exists n; auto|].
  destruct IHn as (i & I & F); [lia|]. exists i. auto.
Qed.
Lemma cnt_ext : forall f g n, (forall i, i < n -> f i = g i) -> cnt f n = cnt g n.
Proof. induction n; intros H; cbn; [reflexivity|]. rewrite H, IHn; auto. Qed.
Lemma cnt_one : forall f g n i, i < n -> f i = false -> g i = true -> (forall j, j < n -> j <> i -> f j = g j) -> cnt g n = S (cnt f n).
Proof.
  induction n; intros i I F G H; [lia|]. cbn. destruct (Nat.eq_dec i n) as [->|N].
  - rewrite F, G. rewrite (cnt_ext f g n); [lia|]. intros; apply H; lia.
  - rewrite (H n), (IHn i); auto; lia.
Qed.

Section Threads.
Variables (st0 stF : epoch_state) (ksF : kstate) (posF : role_id -> nat) (LF : list ent) (p : role_progs).
Hypothesis fresh0 : forall m, es_mbars st0 m = None.
Hypothesis run : lrun st0 LF stF ksF posF.
Hypothesis in_prog : forall x r, In x LF -> in_list_of r (e_act x) = true -> nth_error (p r) (e_pos x r) = Some (e_act x).
Hypothesis done_prog : forall r k a, nth_error (p r) k = Some a -> k < posF r.
Hypothesis quietF : quiet stF = true.
Notation th := (es_role_threads st0).

(** Every entry's roles have threads. *)
Lemma role_lt : forall L st ks pos, lrun st0 L st ks pos -> forall x r, In x L -> in_list_of r (e_act x) = true -> 0 < th r.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros x r I H; [destruct I|]. destruct I as [<-|I]; [|eauto].
  cbn in H. pose proof (epoch_step_wf _ _ _ Hs) as W. apply act_wf_split in W as [W1 W2].
  assert (R : role_ok st r = true).
  { destruct a; cbn in H, W2; repeat (apply andb_prop in W2 as [W2 ?]); try discriminate;
      try (apply Nat.eqb_eq in H; subst; assumption).
    match goal with A : forallb (role_ok st) _ = true |- _ => rewrite forallb_forall in A; apply A end.
    apply nat_in_list_true_iff, H. }
  unfold role_ok in R. apply Nat.ltb_lt in R. unfold roles_layout_ok in W1. rewrite (lrun_threads _ _ _ _ _ HL) in W1.
  destruct (layout_okb_role _ _ _ W1 R). lia.
Qed.

(** ** The invariant *)
Definition actor (a : epoch_action) (i : nat) : Prop := lead_only a = false \/ i = 0.
(** How many threads have run the entry. *)
Definition dn (t : tstate) (x : ent) : nat :=
  match act_role (e_act x) with
  | Some r => if lead_only (e_act x) then (if e_pos x r <? tm_pc t r 0 then 1 else 0) else cnt (fun i => e_pos x r <? tm_pc t r i) (th r)
  | None => 0
  end.
Lemma dn_le : forall t x, dn t x <= full st0 x.
Proof. intros. unfold dn, full. destruct (act_role _); [|lia]. destruct (lead_only _); [destruct (_ <? _); lia|apply cnt_le]. Qed.

Record inv (t : tstate) : Prop := mk_inv {
  i_past : forall x r i m, In x LF -> act_role (e_act x) = Some r -> act_mbar (e_act x) = Some m -> actor (e_act x) i -> i < th r ->
    e_pos x r < tm_pc t r i -> e_phase x <= tm_phase t m;
  i_full : forall x m, In x LF -> act_mbar (e_act x) = Some m -> w_arr (e_act x) + w_iss (e_act x) <> 0 ->
    e_phase x < tm_phase t m -> dn t x = full st0 x;
  i_bar : forall x r q i j, In x LF -> act_role (e_act x) = None -> in_list_of r (e_act x) = true -> in_list_of q (e_act x) = true ->
    i < th r -> j < th q -> e_pos x r < tm_pc t r i -> e_pos x q < tm_pc t q j;
  i_arr : forall m, sum w_arr m (tm_phase t m) (dn t) LF = tm_arr t m;
  i_fly : forall m, exists l, tm_tx t m + l = sum w_tok m (tm_phase t m) (dn t) LF /\ tm_fly t m + l = sum w_iss m (tm_phase t m) (dn t) LF;
  i_cnt : forall m, tm_count t m = 0 \/ exists x r, In x LF /\ e_act x = ActMbarInit r m (tm_count t m) }.

(** A thread that is as far as a prefix of the run knows only true things. *)
Definition known (t : tstate) (st : epoch_state) (ks : kstate) (pos : role_id -> nat) : Prop :=
  (forall r i, i < th r -> pos r <= tm_pc t r i -> holds_all (tm_phase t) (kn_all ks r)) /\
  (forall r, 0 < th r -> pos r <= tm_pc t r 0 -> holds_all (tm_phase t) (kn_lead ks r)) /\
  (forall m, phase_of st m <= tm_phase t m -> holds_all (tm_phase t) (kn_done ks m)) /\
  (forall m, phase_of st m < tm_phase t m -> holds_all (tm_phase t) (kn_now ks m)).

Definition closes (a : epoch_action) (m : mbar_id) : Prop :=
  match a with ActMbarExpectTx _ m' _ _ | ActMbarArrive _ m' _ _ | ActMbarTmaComplete m' | ActMbarArriveWarps _ m' => m' = m | _ => False end.
Lemma phase_step : forall st a st' m, epoch_step st a = Some st' ->
  phase_of st' m = phase_of st m \/ (phase_of st' m = S (phase_of st m) /\ closes a m).
Proof.
  intros st a st' m H. apply epoch_step_view in H.
  assert (E : forall s, phase_of s m = match mview s m with Some (_, ph, _, _, _, _) => ph | None => 0 end)
    by (intros; unfold phase_of, mview; destruct (es_mbars s m); reflexivity).
  assert (F : forall m0, mkeep st st' m0 -> m0 <> m -> phase_of st' m = phase_of st m) by (intros m0 [K _] N; rewrite !E, K; auto).
  destruct a; cbn [step_view closes] in *; try (left; rewrite !E, (proj1 H); reflexivity);
    try (destruct H as [K H]; destruct (Nat.eq_dec m0 m) as [->|N]; [|left; eapply F; eauto; fail]).
  - left. rewrite !E. destruct H as [-> ->]. reflexivity.
  - destruct H as (c & ph & ar & tx & iu & cp & V & _ & _ & V'). rewrite !E, V, V'. unfold mfin. destruct (_ && _ && _); auto.
  - destruct H as (c & ph & ar & tx & iu & cp & V & V'). rewrite !E, V, V'. auto.
  - destruct H as (c & ph & ar & tx & iu & cp & V & V'). rewrite !E, V, V'. unfold mfin. destruct (_ && _ && _); auto.
  - destruct H as (c & ph & ar & tx & iu & cp & V & _ & _ & V'). rewrite !E, V, V'. unfold mfin. destruct (_ && _ && _); auto.
  - left. rewrite !E. destruct H as (_ & H & _). rewrite H. reflexivity.
  - destruct H as (c & ph & ar & tx & iu & cp & V & _ & _ & V'). rewrite !E, V, V'. unfold mfin. destruct (_ && _ && _); auto.
Qed.

Lemma known_close : forall t st a st' m ks pos, epoch_step st a = Some st' -> (forall m', closes a m' -> m' = m) ->
  known t st ks pos -> known t st' (close_phase st st' m ks) pos.
Proof.
  intros t st a st' m ks pos Hs C (A & B & D & N). unfold close_phase.
  assert (O : forall m', m' <> m -> phase_of st' m' = phase_of st m').
  { intros m' Ne. destruct (phase_step st a st' m' Hs) as [E|[_ E]]; [exact E|]. destruct (Ne (C _ E)). }
  destruct (Nat.eqb_spec (phase_of st m) (phase_of st' m)) as [E|E].
  - split; [exact A|]. split; [exact B|].
    split; intros m' L; (destruct (Nat.eq_dec m' m) as [->|Ne]; [rewrite <- E in L|rewrite O in L by exact Ne]); auto.
  - assert (E' : phase_of st' m = S (phase_of st m)) by (destruct (phase_step st a st' m Hs) as [|[]]; congruence).
    split; [exact A|]. split; [exact B|]. cbn. unfold upd. split; intros m' L; destruct (Nat.eqb_spec m' m) as [->|Ne].
    + apply all_learn; [apply N; lia|]. intros x Q. injection Q as <-. exact L.
    + rewrite O in L by exact Ne. auto.
    + apply all_nil.
    + rewrite O in L by exact Ne. auto.
Qed.

Lemma gives_all : forall f st ks r, holds_all f (kn_lead ks r) -> holds_all f (role_gives st ks r).
Proof. intros. unfold role_gives. apply all_learn; [apply all_learn; [assumption|]|]; discriminate. Qed.

Lemma knowledge : forall t, inv t -> forall L st ks pos, lrun st0 L st ks pos -> incl L LF -> known t st ks pos.
Proof.
  intros t I. induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros Sub.
  { repeat split; intros; apply all_nil. }
  assert (K : known t st ks pos) by (apply IH; intros x Ix; apply Sub; right; exact Ix). clear IH.
  set (x := mk_ent a (act_phase st a) pos) in *. assert (Ix : In x LF) by (apply Sub; left; reflexivity).
  pose proof (role_lt _ _ _ _ (LCons st0 _ _ _ _ _ _ HL Hs Hn) x) as Pos. specialize (fun r => Pos r (or_introl eq_refl)).
  destruct K as (A & B & D & N).
  assert (W : forall ks', kn_all ks' = kn_all ks -> kn_lead ks' = kn_lead ks -> kn_done ks' = kn_done ks -> kn_now ks' = kn_now ks ->
    known t st ks' (bump pos a)).
  { intros ks' E1 E2 E3 E4. unfold known. rewrite E1, E2, E3, E4. unfold bump.
    split; [|split; [|split; assumption]]; intros r; [intros i|]; intros T Le; [apply (A r i T)|apply (B r T)]; destruct (in_list_of r a); lia. }
  assert (Same : forall ks', (forall m, ~ closes a m) -> known t st ks' (bump pos a) -> known t st' ks' (bump pos a)).
  { intros ks' C (A' & B' & D' & N'). split; [exact A'|]. split; [exact B'|].
    split; intros m L'; (destruct (phase_step st a st' m Hs) as [E|[_ E]]; [rewrite E in L'; auto|destruct (C m E)]). }
  assert (Arr : forall r m el, act_role a = Some r -> act_mbar a = Some m -> w_arr a <> 0 -> full st0 x <> 0 -> lead_only a = el ->
    known t st (set_kn ks (kn_all ks) (kn_lead ks)
      (upd (kn_now ks) m (know_join (if el then kn_lead ks r else role_gives st ks r) (kn_now ks m)))) (bump pos a)).
  { intros r m el R M Wa Fu El. destruct (W ks eq_refl eq_refl eq_refl eq_refl) as (A' & B' & _ & _).
    split; [exact A'|]. split; [exact B'|]. split; [exact D|]. cbn. unfold upd. intros m' L'.
    destruct (Nat.eqb_spec m' m) as [->|]; [|auto].
    assert (Ph : e_phase x = phase_of st m) by (cbn; unfold act_phase; rewrite M; reflexivity).
    assert (Dn : dn t x = full st0 x) by (apply (i_full t I x m); auto; [cbn; lia|lia]).
    assert (R0 : 0 < th r) by (apply Pos, role_in_list, R).
    assert (Le : pos r < tm_pc t r 0).
    { unfold dn, full in *. cbn [e_act e_pos x] in *. rewrite R in *. destruct (lead_only a).
      - destruct (Nat.ltb_spec (pos r) (tm_pc t r 0)); [assumption|discriminate].
      - apply Nat.ltb_lt. exact (cnt_full _ _ Dn 0 R0). }
    apply all_join; [|auto]. destruct el; [|apply gives_all]; apply B; lia. }
  destruct a; cbn [teach];
    try (apply Same; [intros m' []|]; apply W; reflexivity).
  all: try (cbn [needs_met] in Hn; discriminate Hn).
  - apply Same; [intros m' []|]. apply W; destruct elected; reflexivity.
  - apply Same; [intros m' []|]. destruct (W ks eq_refl eq_refl eq_refl eq_refl) as (A' & B' & _ & _).
    assert (J : forall r i, nat_in_list r participants = true -> i < th r -> S (pos r) <= tm_pc t r i ->
      forall l k, incl l participants -> holds_all (tm_phase t) k ->
      holds_all (tm_phase t) (fold_left (fun k r => know_join (role_gives st ks r) k) l k)).
    { intros r i Ir T Le l. induction l as [|q l IHl]; intros k Sl H; cbn; [exact H|].
      apply IHl; [intros y Iy; apply Sl; right; exact Iy|]. apply all_join; [|exact H]. apply gives_all.
      assert (Iq : nat_in_list q participants = true) by (apply nat_in_list_true_iff, Sl; left; reflexivity).
      assert (T0 : 0 < th q) by (apply Pos; exact Iq).
      apply B; [exact T0|]. pose proof (i_bar t I x r q i 0 Ix eq_refl Ir Iq T T0 Le). cbn in H0. lia. }
    unfold bump in *. cbn [in_list_of] in *.
    split; [|split; [|split; [exact D|exact N]]]; cbn [set_kn kn_all kn_lead]; intros r; [intros i|]; intros T Le;
      destruct (nat_in_list r participants) eqn:Ir; eauto using all_nil, incl_refl.
  - apply (known_close t st (ActMbarExpectTx r m tokens elected)); [exact Hs|intros m' E; symmetry; exact E|].
    pose proof (epoch_step_view _ _ _ Hs) as (_ & c & ph & ar & tx & iu & cp & _ & V & _). rewrite (lrun_threads _ _ _ _ _ HL) in V.
    apply (Arr r m elected); try reflexivity; [discriminate|]. unfold full, delta_of in *. cbn. destruct elected; lia.
  - apply (known_close t st (ActMbarTmaComplete m)); [exact Hs|intros m' E; symmetry; exact E|]. apply W; reflexivity.
  - apply (known_close t st (ActMbarArrive r m count elected)); [exact Hs|intros m' E; symmetry; exact E|].
    pose proof (epoch_step_view _ _ _ Hs) as (_ & c & ph & ar & tx & iu & cp & _ & V & _). rewrite (lrun_threads _ _ _ _ _ HL) in V.
    apply (Arr r m elected); try reflexivity; unfold full, delta_of in *; cbn; destruct elected; lia.
  - apply Same; [intros m' []|]. destruct (W ks eq_refl eq_refl eq_refl eq_refl) as (A' & B' & _ & _).
    assert (J : forall i, i < th r -> actor (ActMbarTryWait r m parity elected) i -> S (pos r) <= tm_pc t r i ->
      holds_all (tm_phase t) (kn_done ks m)).
    { intros i T Ac Le. apply D. exact (i_past t I x r i m Ix eq_refl eq_refl Ac T Le). }
    assert (E : in_list_of r (ActMbarTryWait r m parity elected) = true) by apply Nat.eqb_refl.
    assert (Nx : forall i, bump pos (ActMbarTryWait r m parity elected) r <= i -> S (pos r) <= i) by (unfold bump; rewrite E; auto).
    split; [|split; [|split; [exact D|exact N]]]; cbn [set_kn kn_all kn_lead].
    + destruct elected; [exact A'|]. unfold upd. intros q i T Le. destruct (Nat.eqb_spec q r) as [->|]; [|eauto].
      apply all_join; [apply (J i T); [left; reflexivity|auto]|eauto].
    + unfold upd. intros q T Le. destruct (Nat.eqb_spec q r) as [->|]; [|eauto].
      apply all_join; [apply (J 0 T); [right; reflexivity|auto]|eauto].
Qed.

(** ** Sums *)
Lemma sum_ext : forall w m P d e L, (forall x, In x L -> sel m P x = true -> w (e_act x) * d x = w (e_act x) * e x) ->
  sum w m P d L = sum w m P e L.
Proof.
  induction L as [|x L IH]; intros H; cbn; [reflexivity|]. rewrite IH by (intros; apply H; [right|]; assumption).
  destruct (sel m P x) eqn:E; [|reflexivity]. rewrite (H x (or_introl eq_refl) E). reflexivity.
Qed.
Lemma sum_le : forall w m P d e L, (forall x, d x <= e x) -> sum w m P d L <= sum w m P e L.
Proof.
  induction L as [|x L IH]; intros H; cbn; [lia|]. specialize (IH H). specialize (H x). destruct (sel m P x); nia.
Qed.
Lemma sum_eq : forall w m P d e L, (forall x, d x <= e x) -> sum w m P e L <= sum w m P d L ->
  forall x, In x L -> sel m P x = true -> w (e_act x) <> 0 -> d x = e x.
Proof.
  induction L as [|y L IH]; intros H E x I S W; [destruct I|]. cbn in E. pose proof (sum_le w m P d e L H). pose proof (H y).
  destruct I as [->|I].
  - rewrite S in E. nia.
  - apply IH; auto. destruct (sel m P y); nia.
Qed.
Lemma sum_zero : forall w m P d L, (forall x, In x L -> sel m P x = true -> w (e_act x) <> 0 -> d x = 0) -> sum w m P d L = 0.
Proof.
  induction L as [|y L IH]; intros H; [reflexivity|]. cbn. rewrite IH by (intros; apply H; auto; right; assumption).
  destruct (sel m P y) eqn:S; [|reflexivity]. destruct (Nat.eq_dec (w (e_act y)) 0) as [->|W]; [reflexivity|].
  rewrite (H y (or_introl eq_refl) S W). lia.
Qed.
Lemma sum_app : forall w m P d A B, sum w m P d (A ++ B) = sum w m P d A + sum w m P d B.
Proof. induction A as [|x A IH]; intros B; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma sel_iff : forall m P x, sel m P x = true <-> act_mbar (e_act x) = Some m /\ e_phase x = P.
Proof.
  intros. unfold sel. destruct (act_mbar (e_act x)) as [m'|]; [|split; [discriminate|intros []; discriminate]].
  rewrite andb_true_iff, !Nat.eqb_eq. split; intros [A B]; [subst; auto|injection A; auto].
Qed.

(** ** The whole run *)
Lemma whole : forall r m n x, In x LF -> e_act x = ActMbarInit r m n ->
  forall P, sum w_arr m P (full st0) LF <= n /\ sum w_iss m P (full st0) LF <= sum w_tok m P (full st0) LF.
Proof.
  intros r m n x I E P. pose proof (books_hold st0 fresh0 _ _ _ _ run m) as B. unfold books in B.
  destruct (mview stF m) as [[[[[[c ph] ar] tx] iu] cp]|] eqn:V; [|destruct (proj2 B _ _ _ I E)].
  destruct B as (B1 & B2 & B3 & B4 & B5). rewrite (B2 _ _ _ I E) in *.
  assert (Q : cp = iu).
  { unfold quiet, tma_quiet in quietF. rewrite forallb_forall in quietF. specialize (quietF m B1). unfold mview in V.
    destruct (es_mbars stF m); [|discriminate]. injection V as <- <- <- <- <- <-. apply Nat.eqb_eq, quietF. }
  destruct (Nat.lt_trichotomy P ph) as [L|[->|L]].
  - destruct (B3 P L). lia.
  - lia.
  - rewrite !B5 by exact L. lia.
Qed.
Lemma at_entry : forall L st ks pos, lrun st0 L st ks pos -> forall x, In x L -> exists L' s k s',
  lrun st0 L' s k (e_pos x) /\ incl L' L /\ epoch_step s (e_act x) = Some s' /\ needs_met s k (e_act x) = true /\ e_phase x = act_phase s (e_act x).
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros x I; [destruct I|]. destruct I as [<-|I].
  - exists L, st, ks, st'. repeat split; auto. apply incl_tl, incl_refl.
  - destruct (IH x I) as (L' & s & k & s' & A & B & C). exists L', s, k, s'. split; [exact A|]. split; [apply incl_tl, B|exact C].
Qed.
Lemma the_entry : forall r k a, nth_error (p r) k = Some a -> exists L1 x L2, LF = L1 ++ x :: L2 /\ e_act x = a /\ in_list_of r a = true /\
  e_pos x r = k /\ forall y, In y (L1 ++ L2) -> in_list_of r (e_act y) = true -> e_pos y r <> k.
Proof.
  intros r k a H. destruct (split_at _ _ _ _ _ run r k (done_prog r k a H)) as (L1 & x & L2 & E & I & K & U).
  assert (X : In x LF) by (rewrite E; apply in_elt). pose proof (in_prog x r X I) as N. rewrite K, H in N. injection N as ->.
  exists L1, x, L2. auto.
Qed.
Lemma in_role : forall r a, in_list_of r a = true -> act_role a <> None -> act_role a = Some r.
Proof. intros r a H N. destruct a; cbn in *; try congruence; apply Nat.eqb_eq in H; subst; reflexivity. Qed.

(** ** Where an action lands *)
Lemma lands : forall t x r i m, inv t -> In x LF -> act_role (e_act x) = Some r -> act_mbar (e_act x) = Some m -> actor (e_act x) i ->
  i < th r -> e_pos x r = tm_pc t r i ->
  match e_act x with
  | ActMbarTryWait _ _ q _ => Bool.eqb (Nat.odd (tm_phase t m)) q = false -> e_phase x <= tm_phase t m
  | _ => tm_phase t m = e_phase x /\ (w_arr (e_act x) + w_iss (e_act x) <> 0)
  end.
Proof.
  intros t x r i m I X R M Ac T E. destruct (at_entry _ _ _ _ run x X) as (L & s & k & s' & HL & Sub & Hs & Hn & Ph).
  destruct (knowledge t I _ _ _ _ HL Sub) as (A & B & _ & _).
  assert (T0 : 0 < th r) by lia.
  assert (NotDone : dn t x <> full st0 x).
  { unfold dn, full. rewrite R. unfold actor in Ac. destruct (lead_only (e_act x)) eqn:El.
    - destruct Ac as [Ac | ->]; [discriminate|]. rewrite E, Nat.ltb_irrefl. discriminate.
    - intros C. pose proof (cnt_full _ _ C i T) as D. cbn in D. apply Nat.ltb_lt in D. lia. }
  assert (Eq : w_arr (e_act x) + w_iss (e_act x) <> 0 -> e_phase x <= tm_phase t m -> tm_phase t m = e_phase x).
  { intros W Le. destruct (Nat.eq_dec (tm_phase t m) (e_phase x)); [assumption|]. destruct NotDone. apply (i_full t I x m X M W). lia. }
  assert (Kn : forall el, lead_only (e_act x) = el ->
    count_of (if el then kn_lead k r else kn_all k r) (FPhase m) <= tm_phase t m).
  { intros el El. apply all_holds. destruct el; [|apply (A r i T); lia]. destruct Ac as [Ac | ->]; [congruence|]. apply B; [exact T0|lia]. }
  pose proof (epoch_step_view _ _ _ Hs) as V. unfold act_phase in Ph. rewrite M in Ph.
  destruct (e_act x); try discriminate; cbn in R, M; injection R as ->; injection M as ->; cbn [needs_met lead_only w_arr w_iss] in *.
  - specialize (Kn _ eq_refl). apply andb_prop in Hn as [_ Hn]. apply Nat.eqb_eq in Hn. split; [|lia]. apply Eq; lia.
  - specialize (Kn _ eq_refl). cbn in Kn. apply andb_prop in Hn as [Hn _]. apply andb_prop in Hn as [_ Hn]. apply Nat.eqb_eq in Hn.
    split; [|lia]. apply Eq; lia.
  - specialize (Kn _ eq_refl). apply andb_prop in Hn as [_ Hn]. apply Nat.eqb_eq in Hn.
    destruct V as (_ & c & ph & ar & tx & iu & cp & _ & V & _). assert (count <> 0) by (unfold delta_of in V; destruct elected; nia).
    split; [|lia]. apply Eq; lia.
  - specialize (Kn _ eq_refl). apply andb_prop in Hn as [_ Hn]. apply Nat.leb_le in Hn. intros Pa.
    assert (Pr : Bool.eqb (Nat.odd (phase_of s m)) parity = false).
    { unfold epoch_step in Hs. destruct (act_wf _ _); [|discriminate]. cbn in Hs. unfold phase_of. destruct (es_mbars s m); [|discriminate].
      destruct (mbar_visible_to _ _ _); [|discriminate]. destruct (Bool.eqb _ _); [discriminate|reflexivity]. }
    destruct (Nat.eq_dec (phase_of s m) (S (tm_phase t m))) as [C|]; [|lia].
    rewrite C, Nat.odd_succ, <- Nat.negb_odd in Pr. destruct (Nat.odd (tm_phase t m)), parity; discriminate.
Qed.

(** ** The invariant is kept *)
Lemma inv0 : inv tstate0.
Proof.
  assert (Z : forall w m P, sum w m P (dn tstate0) LF = 0).
  { intros. apply sum_zero. intros x _ _ _. unfold dn. cbn. destruct (act_role _); [|reflexivity]. destruct (lead_only _); [reflexivity|].
    induction (th r); cbn; auto. }
  split; cbn; intros; try lia.
  - rewrite Z. reflexivity.
  - exists 0. rewrite !Z. auto.
Qed.

Definition b_of (a : epoch_action) (i : nat) : nat := if lead_only a then (if i =? 0 then 1 else 0) else 1.
Lemma actor_b : forall a i, actor a i <-> b_of a i = 1.
Proof.
  intros. unfold actor, b_of. destruct (lead_only a); [|intuition]. destruct (Nat.eqb_spec i 0); intuition (congruence || lia).
Qed.

(** Thread [(r, i)] passes the entry [x0], which is not a barrier. *)
Lemma advance : forall t t' r i a, inv t -> nth_error (p r) (tm_pc t r i) = Some a -> act_role a = Some r -> i < th r ->
  tm_pc t' = next_pc t r i -> tm_phase t' = tm_phase t ->
  let e w m := match act_mbar a with Some m' => if m' =? m then w a * b_of a i else 0 | None => 0 end in
  (actor a i -> match a with ActMbarTryWait _ m q _ => Bool.eqb (Nat.odd (tm_phase t m)) q = false | _ => True end) ->
  (forall m, tm_count t' m = tm_count t m \/ a = ActMbarInit r m (tm_count t' m)) ->
  (forall m, tm_arr t' m = tm_arr t m + e w_arr m) -> (forall m, tm_tx t' m = tm_tx t m + e w_tok m) ->
  (forall m, tm_fly t' m = tm_fly t m + e w_iss m) -> inv t'.
Proof.
  intros t t' r i a I Na Ra T Epc Eph e Pass Cnt Arr Tx Fly.
  destruct (the_entry _ _ _ Na) as (L1 & x0 & L2 & E & Ea & Ia & Ex & U). assert (X0 : In x0 LF) by (rewrite E; apply in_elt).
  assert (Sub : forall y, In y (L1 ++ L2) -> In y LF)
    by (intros y; rewrite E, !in_app_iff; cbn; tauto).
  assert (Two : forall y, In y LF -> y = x0 \/ In y (L1 ++ L2)) by (intros y; rewrite E, !in_app_iff; cbn; intuition).
  assert (Pc : forall q j, tm_pc t' q j = if (q =? r) && (j =? i) then S (tm_pc t r i) else tm_pc t q j).
  { intros. rewrite Epc. unfold next_pc, upd. destruct (Nat.eqb_spec q r) as [->|]; [|reflexivity]. destruct (j =? i); reflexivity. }
  (* [before]: passing an entry other than [x0] is not new *)
  assert (Old : forall y q j, In y (L1 ++ L2) -> in_list_of q (e_act y) = true -> (e_pos y q <? tm_pc t' q j) = (e_pos y q <? tm_pc t q j)).
  { intros y q j Y Q. rewrite Pc. destruct (Nat.eqb_spec q r) as [->|]; [|reflexivity]. destruct (Nat.eqb_spec j i) as [->|]; [|reflexivity].
    cbn [andb]. specialize (U y Y Q). destruct (Nat.ltb_spec (e_pos y r) (S (tm_pc t r i))), (Nat.ltb_spec (e_pos y r) (tm_pc t r i)); auto; lia. }
  assert (DnO : forall y, In y (L1 ++ L2) -> dn t' y = dn t y).
  { intros y Y. unfold dn. destruct (act_role (e_act y)) as [q|] eqn:Q; [|reflexivity]. apply role_in_list in Q.
    rewrite Old by assumption. destruct (lead_only _); [reflexivity|]. apply cnt_ext. intros. apply Old; assumption. }
  assert (DnS : dn t' x0 = dn t x0 + b_of a i).
  { unfold dn, b_of. rewrite Ea, Ra, Ex. destruct (lead_only a).
    - rewrite Pc. destruct (Nat.eqb_spec r r); [|congruence]. destruct (Nat.eqb_spec 0 i), (Nat.eqb_spec i 0); cbn [andb];
        try lia; repeat match goal with |- context [?u <? ?v] => destruct (Nat.ltb_spec u v) end; subst; lia.
    - rewrite Nat.add_1_r. apply (cnt_one _ _ _ i T).
      + apply Nat.ltb_irrefl.
      + rewrite Pc, !Nat.eqb_refl. apply Nat.ltb_lt. cbn. lia.
      + intros j _ Ne. rewrite Pc, Nat.eqb_refl. destruct (Nat.eqb_spec j i); [congruence|]. reflexivity. }
  assert (Land : forall m, act_mbar a = Some m -> actor a i -> e_phase x0 <= tm_phase t m /\
     ((forall q q' x y, a <> ActMbarTryWait q x q' y) -> tm_phase t m = e_phase x0)).
  { intros m M Ac. rewrite <- Ea in M, Ac, Ra. pose proof (lands t x0 r i m I X0 Ra M Ac T Ex) as La. rewrite Ea in *.
    specialize (Pass Ac). destruct a; try discriminate; try (destruct La; split; intros; lia).
    injection M as ->. split; [auto|]. intros N. destruct (N _ _ _ _ eq_refl). }
  assert (Su : forall w m, In w [w_arr; w_tok; w_iss] -> sum w m (tm_phase t m) (dn t') LF = sum w m (tm_phase t m) (dn t) LF + e w m).
  { intros w m W. rewrite E, !sum_app. cbn [sum].
    rewrite (sum_ext w m _ (dn t') (dn t) L1) by (intros; rewrite DnO by (apply in_app_iff; auto); reflexivity).
    rewrite (sum_ext w m _ (dn t') (dn t) L2) by (intros; rewrite DnO by (apply in_app_iff; auto); reflexivity).
    rewrite DnS, Ea. subst e. cbn beta. unfold sel. rewrite Ea. destruct (act_mbar a) as [m'|] eqn:M; [|lia].
    destruct (Nat.eqb_spec m' m) as [->|]; [|cbn; lia]. cbn [andb].
    destruct (Nat.eq_dec (b_of a i) 0) as [B0|B0]; [rewrite B0; destruct (_ =? _); lia|].
    assert (Ac : actor a i) by (apply actor_b; unfold b_of in *; destruct (lead_only a), (i =? 0); lia).
    destruct (Land m eq_refl Ac) as [_ Eq].
    destruct (Nat.eqb_spec (e_phase x0) (tm_phase t m)) as [|Ne]; [lia|].
    assert (w a = 0); [|nia].
    destruct a; try (destruct Ne; symmetry; apply Eq; discriminate). destruct W as [<-|[<-|[<-|[]]]]; reflexivity. }
  split.
  - intros x q j m X Q M Ac Tj Lt. rewrite Eph. destruct (Two x X) as [-> | Y].
    + rewrite Ea in *. rewrite Ra in Q. injection Q as <-. destruct (Nat.eq_dec j i) as [->|Ne]; [apply (Land m M Ac)|].
      rewrite Pc in Lt. destruct (Nat.eqb_spec j i); [congruence|]. rewrite andb_false_r in Lt.
      apply (i_past t I x0 r j m X0); rewrite ?Ea; auto.
    + apply Nat.ltb_lt in Lt. rewrite Old in Lt by (auto; apply role_in_list, Q). apply Nat.ltb_lt in Lt. eapply (i_past t I x q j m); eauto.
  - intros x m X M W Lt. rewrite Eph in Lt. pose proof (i_full t I x m X M W Lt) as F. pose proof (dn_le t' x).
    destruct (Two x X) as [-> | Y]; [lia|]. rewrite DnO; assumption.
  - intros x q q' j j' X N Q Q' Tj Tj' Lt. destruct (Two x X) as [-> | Y]; [rewrite Ea in N; congruence|].
    apply Nat.ltb_lt. rewrite Old by assumption. apply Nat.ltb_lt in Lt. rewrite Old in Lt by assumption. apply Nat.ltb_lt in Lt.
    apply Nat.ltb_lt. eapply (i_bar t I x q q'); eauto.
  - intros m. rewrite Eph, Su, Arr, (i_arr t I m) by (cbn; auto). reflexivity.
  - intros m. destruct (i_fly t I m) as (l & A & B). exists l. rewrite Eph, !Su, Tx, Fly by (cbn; auto). lia.
  - intros m. destruct (Cnt m) as [C|C]; [rewrite C; apply (i_cnt t I m)|]. right. exists x0, r. rewrite <- C. auto.
Qed.

(** The open phase of [m] completes. *)
Lemma complete : forall t t' m, inv t -> tm_arr t m = tm_count t m -> tm_tx t m = 0 -> tm_fly t m = 0 ->
  tm_arr t m <> 0 \/ sum w_tok m (tm_phase t m) (dn t) LF <> 0 ->
  tm_pc t' = tm_pc t -> tm_count t' = tm_count t -> tm_phase t' m = S (tm_phase t m) -> tm_arr t' m = 0 -> tm_tx t' m = 0 -> tm_fly t' m = 0 ->
  (forall m', m' <> m -> tm_phase t' m' = tm_phase t m' /\ tm_arr t' m' = tm_arr t m' /\ tm_tx t' m' = tm_tx t m' /\ tm_fly t' m' = tm_fly t m') ->
  inv t'.
Proof.
  intros t t' m I Ar Tx Fl Some' Epc Ec Ep A0 T0 F0 O.
  assert (Dn : forall x, dn t' x = dn t x) by (intros; unfold dn; rewrite Epc; reflexivity).
  assert (Dns : forall w m P, sum w m P (dn t') LF = sum w m P (dn t) LF) by (intros; apply sum_ext; intros; rewrite Dn; reflexivity).
  assert (Le : forall m', tm_phase t m' <= tm_phase t' m') by (intros m'; destruct (Nat.eq_dec m' m) as [->|N]; [lia|rewrite (proj1 (O m' N)); lia]).
  destruct (i_fly t I m) as (l & L1 & L2). pose proof (i_arr t I m) as L3.
  assert (A1 : tm_arr t m <> 0).
  { destruct Some' as [|S']; [assumption|]. intros Z. apply S', sum_zero. intros x X Se W. rewrite Z in L3.
    assert (Wa : w_arr (e_act x) <> 0) by (destruct (e_act x); cbn in *; lia).
    symmetry. apply (sum_eq w_arr m (tm_phase t m) (fun _ => 0) (dn t) LF) with (x := x); auto; [intros; lia|lia]. }
  destruct (i_cnt t I m) as [C|(y & r & Y & Ey)]; [lia|]. destruct (whole _ _ _ _ Y Ey (tm_phase t m)) as [W1 W2].
  assert (Fa : forall x, In x LF -> sel m (tm_phase t m) x = true -> w_arr (e_act x) <> 0 -> dn t x = full st0 x)
    by (apply sum_eq; [apply dn_le|lia]).
  assert (Ft : sum w_tok m (tm_phase t m) (dn t) LF = sum w_tok m (tm_phase t m) (full st0) LF).
  { apply sum_ext. intros x X Se. destruct (Nat.eq_dec (w_tok (e_act x)) 0) as [->|W]; [reflexivity|].
    rewrite (Fa x X Se); [reflexivity|]. destruct (e_act x); cbn in *; lia. }
  assert (Fi : forall x, In x LF -> sel m (tm_phase t m) x = true -> w_iss (e_act x) <> 0 -> dn t x = full st0 x)
    by (apply sum_eq; [apply dn_le|lia]).
  assert (Z : forall w, sum w m (S (tm_phase t m)) (dn t) LF = 0).
  { intros w. apply sum_zero. intros x X Se _. apply sel_iff in Se as [M Ph].
    destruct (Nat.eq_dec (dn t x) 0) as [|N]; [assumption|]. exfalso. unfold dn in N. destruct (act_role (e_act x)) as [q|] eqn:Q; [|lia].
    assert (H : exists i, i < th q /\ actor (e_act x) i /\ e_pos x q < tm_pc t q i).
    { destruct (lead_only (e_act x)) eqn:El.
      - exists 0. destruct (Nat.ltb_spec (e_pos x q) (tm_pc t q 0)); [|lia].
        split; [exact (role_lt _ _ _ _ run x q X (role_in_list _ _ Q))|]. split; [right; reflexivity|assumption].
      - apply cnt_some in N as (i & Ti & Li). apply Nat.ltb_lt in Li. exists i. split; [exact Ti|]. split; [left; exact El|exact Li]. }
    destruct H as (i & Ti & Ac & Li). pose proof (i_past t I x q i m X Q M Ac Ti Li). lia. }
  split.
  - intros x q i m' X Q M Ac Ti Lt. rewrite Epc in Lt. specialize (Le m'). pose proof (i_past t I x q i m' X Q M Ac Ti Lt). lia.
  - intros x m' X M W Lt. rewrite Dn. destruct (Nat.eq_dec m' m) as [->|N]; [|rewrite (proj1 (O m' N)) in Lt; eapply (i_full t I); eauto].
    destruct (Nat.eq_dec (e_phase x) (tm_phase t m)) as [Eq|Ne]; [|apply (i_full t I x m X M W); lia].
    assert (Se : sel m (tm_phase t m) x = true) by (apply sel_iff; auto).
    destruct (Nat.eq_dec (w_arr (e_act x)) 0); [apply Fi|apply Fa]; auto; lia.
  - intros x q q' i j. rewrite Epc. apply (i_bar t I).
  - intros m'. rewrite Dns. destruct (Nat.eq_dec m' m) as [->|N]; [rewrite Ep, Z, A0; reflexivity|].
    destruct (O m' N) as (-> & -> & _). apply (i_arr t I).
  - intros m'. rewrite !Dns. destruct (Nat.eq_dec m' m) as [->|N]; [exists 0; rewrite Ep, !Z, T0, F0; auto|].
    destruct (O m' N) as (-> & _ & -> & ->). apply (i_fly t I).
  - intros m'. rewrite Ec. apply (i_cnt t I).
Qed.

(** [tput] with the new counts of [m]: enough to look at the state that has not completed yet. *)
Definition topen (t : tstate) (pc : role_id -> nat -> nat) (m : mbar_id) (arr tx fly : nat) : tstate :=
  mk_tstate pc (tm_count t) (tm_phase t) (upd (tm_arr t) m arr) (upd (tm_tx t) m tx) (upd (tm_fly t) m fly).
Lemma put : forall t pc m arr tx fly, inv (topen t pc m arr tx fly) ->
  arr <> 0 \/ sum w_tok m (tm_phase t m) (dn (topen t pc m arr tx fly)) LF <> 0 -> inv (tput t pc m arr tx fly).
Proof.
  intros t pc m arr tx fly I N. unfold tput. destruct (_ && _ && _) eqn:G; [|exact I].
  apply andb_prop in G as [G F]. apply andb_prop in G as [A T]. apply Nat.eqb_eq in A, T, F.
  apply (complete _ _ m I); cbn; unfold upd; rewrite ?Nat.eqb_refl; auto.
  intros m' Ne. apply Nat.eqb_neq in Ne. rewrite Ne. auto.
Qed.

Lemma inv_step : forall t t', inv t -> tstep th p t t' -> inv t'.
Proof.
  intros t t' I H. destruct H as [t r i a t' T Na Ra Ac Ta | t r i a T Na Le Ni | t b ps n Ne H | t m k x Fk Tx].
  - assert (Rb : b_of a i = 1) by (apply actor_b; exact Ac).
    assert (Sp : forall t1 arr tx fly m, act_mbar a = Some m -> (forall q q' x y, a <> ActMbarTryWait q x q' y) ->
      arr = tm_arr t m + w_arr a -> tx = tm_tx t m + w_tok a -> fly = tm_fly t m + w_iss a ->
      t1 = topen t (next_pc t r i) m arr tx fly -> inv t1).
    { intros t1 arr tx fly m M Nw E1 E2 E3 ->. eapply (advance t _ r i a); eauto; try reflexivity.
      - intros _. destruct a; auto. destruct (Nw _ _ _ _ eq_refl).
      - intros m'. cbn. unfold upd. rewrite M, Rb. destruct (Nat.eqb_spec m' m) as [->|]; [rewrite Nat.eqb_refl; lia|].
        destruct (Nat.eqb_spec m m'); [congruence|lia].
      - intros m'. cbn. unfold upd. rewrite M, Rb. destruct (Nat.eqb_spec m' m) as [->|]; [rewrite Nat.eqb_refl; lia|].
        destruct (Nat.eqb_spec m m'); [congruence|lia].
      - intros m'. cbn. unfold upd. rewrite M, Rb. destruct (Nat.eqb_spec m' m) as [->|]; [rewrite Nat.eqb_refl; lia|].
        destruct (Nat.eqb_spec m m'); [congruence|lia]. }
    destruct a; try discriminate; cbn [tact] in Ta;
      try (injection Ta as <-; eapply (advance t _ r i _ I Na Ra T); [reflexivity|reflexivity|..]; cbn; auto; fail).
    + (* init *) injection Ta as <-. cbn in Ra. injection Ra as ->.
      eapply (advance t _ r i _ I Na eq_refl T); [reflexivity|reflexivity|..]; cbn; auto. intros m'. unfold upd.
      destruct (Nat.eqb_spec m' m) as [->|]; auto.
    + injection Ta as <-. apply put; [|left; lia]. eapply (Sp _ _ _ _ m); try reflexivity; cbn; try lia; first [intros; discriminate | f_equal; lia].
    + injection Ta as <-. destruct Ac as [Ac| ->]; [discriminate|].
      eapply (advance t _ r 0 _ I Na Ra T); [reflexivity|reflexivity|..]; cbn; auto; intros m'; rewrite Nat.eqb_sym; unfold upd;
        destruct (Nat.eqb_spec m' m) as [->|]; lia.
    + injection Ta as <-. apply put; [eapply (Sp _ _ _ _ m); try reflexivity; cbn; try lia; first [intros; discriminate | f_equal; lia]|]. left.
      destruct (the_entry _ _ _ Na) as (L1 & x0 & L2 & E & Ea & Ia & Ex & U). assert (X0 : In x0 LF) by (rewrite E; apply in_elt).
      pose proof (lands t x0 r i m I X0) as La. rewrite Ea in La. destruct (La Ra eq_refl Ac T Ex) as [_ W]. cbn in W. lia.
    + destruct (Bool.eqb _ _) eqn:P; [discriminate|]. injection Ta as <-.
      eapply (advance t _ r i _ I Na Ra T); [reflexivity|reflexivity|..]; cbn; auto; intros m'; destruct (_ =? _); lia.
  - destruct (the_entry _ _ _ Na) as (_ & _ & _ & _ & _ & Ia & _).
    assert (Ra : act_role a = Some r) by (apply in_role; [exact Ia|destruct a; discriminate]).
    assert (B : b_of a i = 0) by (unfold b_of; rewrite Le; destruct (Nat.eqb_spec i 0); [contradiction|reflexivity]).
    eapply (advance t _ r i a I Na Ra T); [reflexivity|reflexivity|..]; cbn; auto.
    + intros Ac. apply actor_b in Ac. lia.
    + intros m. rewrite B. destruct (act_mbar a); [destruct (_ =? _)|]; lia.
    + intros m. rewrite B. destruct (act_mbar a); [destruct (_ =? _)|]; lia.
    + intros m. rewrite B. destruct (act_mbar a); [destruct (_ =? _)|]; lia.
  - set (t' := with_pc _ _).
    assert (At : forall x q i, In x LF -> In q ps -> i < th q -> in_list_of q (e_act x) = true -> e_pos x q = tm_pc t q i -> e_act x = ActBarSync b ps n).
    { intros x q i X Q Ti Iq E. pose proof (in_prog x q X Iq) as Nx. rewrite E, (H q i Q Ti) in Nx. congruence. }
    assert (Pc : forall q i, tm_pc t' q i = if nat_in_list q ps then S (tm_pc t q i) else tm_pc t q i) by reflexivity.
    assert (Old : forall x q i, In x LF -> act_role (e_act x) = Some q -> i < th q -> (e_pos x q <? tm_pc t' q i) = (e_pos x q <? tm_pc t q i)).
    { intros x q i X Q Ti. rewrite Pc. destruct (nat_in_list q ps) eqn:Iq; [|reflexivity]. apply nat_in_list_true_iff in Iq.
      destruct (Nat.eq_dec (e_pos x q) (tm_pc t q i)) as [E|].
      - rewrite (At x q i X Iq Ti (role_in_list _ _ Q) E) in Q. discriminate.
      - destruct (Nat.ltb_spec (e_pos x q) (S (tm_pc t q i))), (Nat.ltb_spec (e_pos x q) (tm_pc t q i)); auto; lia. }
    assert (Dn : forall x, In x LF -> dn t' x = dn t x).
    { intros x X. unfold dn. destruct (act_role (e_act x)) as [q|] eqn:Q; [|reflexivity].
      rewrite (Old x q 0 X Q (role_lt _ _ _ _ run x q X (role_in_list _ _ Q))). destruct (lead_only _); [reflexivity|].
      apply cnt_ext. intros. apply Old; auto. }
    assert (Su : forall w m P, sum w m P (dn t') LF = sum w m P (dn t) LF) by (intros; apply sum_ext; intros; rewrite Dn; auto).
    split.
    + intros x q i m X Q M Ac Ti Lt. apply Nat.ltb_lt in Lt. rewrite Old in Lt by assumption. apply Nat.ltb_lt in Lt. eapply (i_past t I); eauto.
    + intros x m X. rewrite Dn by exact X. apply (i_full t I x m X).
    + intros x r q i j X N Ir Iq Ti Tj Lt. assert (Ge : tm_pc t q j <= tm_pc t' q j) by (rewrite Pc; destruct (nat_in_list q ps); lia).
      destruct (Nat.lt_ge_cases (e_pos x r) (tm_pc t r i)) as [L|G]; [pose proof (i_bar t I x r q i j X N Ir Iq Ti Tj L); lia|].
      rewrite Pc in Lt. destruct (nat_in_list r ps) eqn:Ps; [|lia]. apply nat_in_list_true_iff in Ps.
      assert (Er : e_pos x r = tm_pc t r i) by lia. pose proof (At x r i X Ps Ti Ir Er) as Ex. rewrite Ex in Iq. cbn in Iq. rewrite Pc, Iq.
      destruct (Nat.lt_ge_cases (tm_pc t q j) (e_pos x q)) as [L|]; [exfalso|lia].
      apply nat_in_list_true_iff in Iq as Iq'. destruct (the_entry _ _ _ (H q j Iq' Tj)) as (L1 & z & L2 & E & Ez & _ & Pz & _).
      assert (Z : In z LF) by (rewrite E; apply in_elt).
      assert (Zr : in_list_of r (e_act z) = true) by (rewrite Ez; apply nat_in_list_true_iff, Ps).
      assert (Zq : in_list_of q (e_act z) = true) by (rewrite Ez; exact Iq).
      assert (Xq : in_list_of q (e_act x) = true) by (rewrite Ex; exact Iq).
      assert (Lt' : e_pos z r < e_pos x r) by (apply (pos_mono _ _ _ _ _ run z x r q); auto; lia).
      assert (Nz : act_role (e_act z) = None) by (rewrite Ez; reflexivity).
      pose proof (i_bar t I z r q i j Z Nz Zr Zq Ti Tj ltac:(lia)). lia.
    + intros m. rewrite Su. apply (i_arr t I).
    + intros m. rewrite !Su. apply (i_fly t I).
    + apply (i_cnt t I).
  - destruct (i_fly t I m) as (l & A & B).
    apply put; [|right; change (dn (topen _ _ _ _ _ _)) with (dn t); lia].
    destruct I as [I1 I2 I3 I4 I5 I6]. split; cbn; auto; unfold upd; intros m'; destruct (Nat.eqb_spec m' m) as [->|]; auto.
    exists (S l). change (dn (topen _ _ _ _ _ _)) with (dn t). lia.
Qed.
Lemma reach_inv : forall t, treach th p t -> inv t.
Proof. induction 1 as [|t t' _ IH H]; [exact inv0|exact (inv_step t t' IH H)]. Qed.

(** What [phase_sound] says, for the run [LF]: the action a thread is at is an entry of the run, and lands there. *)
Lemma point : forall t r i a m, treach th p t -> i < th r -> nth_error (p r) (tm_pc t r i) = Some a -> actor a i ->
  act_mbar a = Some m -> tact t r i a <> None ->
  exists x, In x LF /\ e_act x = a /\ in_list_of r a = true /\ e_pos x r = tm_pc t r i /\
    match a with ActMbarTryWait _ _ _ _ => e_phase x <= tm_phase t m | _ => tm_phase t m = e_phase x end.
Proof.
  intros t r i a m Tr T Na Ac M Ta. pose proof (reach_inv t Tr) as I.
  destruct (the_entry _ _ _ Na) as (L1 & x & L2 & E & Ea & Ia & Ex & _). assert (X : In x LF) by (rewrite E; apply in_elt).
  assert (Ra : act_role a = Some r) by (apply in_role; [exact Ia|destruct a; discriminate]). subst a.
  pose proof (lands t x r i m I X Ra M Ac T Ex) as La.
  exists x. split; [exact X|]. split; [reflexivity|]. split; [exact Ia|]. split; [exact Ex|].
  destruct (e_act x); try discriminate; try (destruct La; assumption).
  apply La. cbn in M. injection M as ->. cbn in Ta. destruct (Bool.eqb _ _); [congruence|reflexivity].
Qed.
End Threads.

(** ** A run of the check is a log *)
Lemma skipn_cons : forall A (l : list A) k a rest, skipn k l = a :: rest -> nth_error l k = Some a /\ skipn (S k) l = rest.
Proof.
  intros A l. induction l as [|b l IH]; intros [|k] a rest H; cbn in *; try discriminate.
  - injection H as -> ->. auto.
  - apply IH. exact H.
Qed.
Lemma skipn_nil_len : forall A (l : list A) k, skipn k l = [] -> length l <= k.
Proof. intros A l. induction l as [|b l IH]; intros [|k] H; cbn in *; try discriminate; [lia|lia|]. specialize (IH k H). lia. Qed.
Lemma in_list_role : forall a r q, act_role a = Some r -> in_list_of q a = Nat.eqb r q.
Proof. intros a r q H. destruct a; cbn in *; try discriminate; injection H as ->; reflexivity. Qed.

Section Conv.
Variables (st0 : epoch_state) (p0 : role_progs).
Definition rest_ok (p : role_progs) (pos : role_id -> nat) : Prop := forall r, p r = skipn (pos r) (p0 r).
Definition prog_ok (L : list ent) : Prop :=
  forall x r, In x L -> in_list_of r (e_act x) = true -> nth_error (p0 r) (e_pos x r) = Some (e_act x).

Lemma ready_step : forall st p a p1 pos, bridge_ready st p a p1 -> rest_ok p pos ->
  rest_ok p1 (bump pos a) /\ forall r, in_list_of r a = true -> nth_error (p0 r) (pos r) = Some a.
Proof.
  intros st p a p1 pos H R. destruct H as [r a rest Hp Ra | b ps n Ne Hps | ps n Ne Hps | m mb M Lt].
  - rewrite R in Hp. apply skipn_cons in Hp as [N S].
    split.
    + intros q. unfold set_prog, bump. rewrite (in_list_role a r q Ra). destruct (Nat.eqb_spec q r) as [->|Ne].
      * rewrite Nat.eqb_refl. symmetry. exact S.
      * destruct (Nat.eqb_spec r q); [congruence|]. apply R.
    + intros q Hq. rewrite (in_list_role a r q Ra) in Hq. apply Nat.eqb_eq in Hq. subst q. exact N.
  - split.
    + intros q. unfold pass_barrier, bump. cbn [in_list_of]. destruct (nat_in_list q ps) eqn:Q; [|apply R].
      apply nat_in_list_true_iff in Q. destruct (Hps q Q) as [rest Hq]. rewrite Hq. cbn [tl]. rewrite R in Hq.
      apply skipn_cons in Hq as [_ S]. symmetry. exact S.
    + intros q Iq. cbn [in_list_of] in Iq. apply nat_in_list_true_iff in Iq. destruct (Hps q Iq) as [rest Hq]. rewrite R in Hq.
      apply skipn_cons in Hq as [N _]. exact N.
  - split.
    + intros q. unfold pass_barrier, bump. cbn [in_list_of]. destruct (nat_in_list q ps) eqn:Q; [|apply R].
      apply nat_in_list_true_iff in Q. destruct (Hps q Q) as [rest Hq]. rewrite Hq. cbn [tl]. rewrite R in Hq.
      apply skipn_cons in Hq as [_ S]. symmetry. exact S.
    + intros q Iq. cbn [in_list_of] in Iq. apply nat_in_list_true_iff in Iq. destruct (Hps q Iq) as [rest Hq]. rewrite R in Hq.
      apply skipn_cons in Hq as [N _]. exact N.
  - split; [exact R|]. discriminate.
Qed.

Definition tr_of (L : list ent) : list (epoch_action * nat) := map (fun x => (e_act x, e_phase x)) (rev L).

Lemma sched_lrun : forall st ks p tr st2 p2, know_sched st ks p tr st2 p2 -> forall L pos, lrun st0 L st ks pos ->
  rest_ok p pos -> prog_ok L ->
  exists L' ks2 pos2, lrun st0 (L' ++ L) st2 ks2 pos2 /\ rest_ok p2 pos2 /\ prog_ok (L' ++ L) /\ tr = tr_of L'.
Proof.
  induction 1 as [st ks p | st ks p a st1 p1 tr st2 p2 Hr Hs Hn K IH]; intros L pos HL R P.
  - exists [], ks, pos. auto.
  - destruct (ready_step _ _ _ _ _ Hr R) as [R1 N].
    assert (P1 : prog_ok (mk_ent a (act_phase st a) pos :: L)) by (intros x r [<-|I] H; [apply N; exact H|apply P; auto]).
    destruct (IH _ _ (LCons st0 _ _ _ _ _ _ HL Hs Hn) R1 P1) as (L' & ks2 & pos2 & A & B & C & D).
    exists (L' ++ [mk_ent a (act_phase st a) pos]), ks2, pos2. rewrite <- app_assoc. cbn [app].
    split; [exact A|]. split; [exact B|]. split; [exact C|]. unfold tr_of. rewrite rev_app_distr. cbn. rewrite D. reflexivity.
Qed.

(** The phases the trace gives role [r]'s actions, in order. *)
Definition phases_of (L : list ent) (r : role_id) : list nat :=
  map snd (filter (fun z => in_list_of r (fst z)) (tr_of L)).
Lemma phases_cons : forall x L r, phases_of (x :: L) r = phases_of L r ++ (if in_list_of r (e_act x) then [e_phase x] else []).
Proof.
  intros. unfold phases_of, tr_of. cbn [rev]. rewrite map_app, filter_app, map_app. cbn. destruct (in_list_of r (e_act x)); reflexivity.
Qed.
Lemma phases_len : forall L st ks pos, lrun st0 L st ks pos -> forall r, length (phases_of L r) = pos r.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros r; [reflexivity|]. rewrite phases_cons, length_app, IH.
  unfold bump. cbn [e_act]. destruct (in_list_of r a); cbn; lia.
Qed.
Lemma phases_at : forall L st ks pos, lrun st0 L st ks pos -> forall r x, In x L -> in_list_of r (e_act x) = true ->
  run_phase (tr_of L) r (e_pos x r) = e_phase x.
Proof.
  induction 1 as [|L st ks pos a st' HL IH Hs Hn]; intros r x I H; [destruct I|]. unfold run_phase in *.
  change (map snd (filter (fun z => in_list_of r (fst z)) (tr_of ?L))) with (phases_of L r) in *. rewrite phases_cons.
  destruct I as [<-|I].
  - cbn in *. rewrite H. rewrite app_nth2 by (rewrite (phases_len _ _ _ _ HL); lia). rewrite (phases_len _ _ _ _ HL), Nat.sub_diag.
    reflexivity.
  - rewrite app_nth1 by (rewrite (phases_len _ _ _ _ HL); exact (pos_lt st0 _ _ _ _ HL x r I H)). apply IH; assumption.
Qed.
End Conv.

(** ** The key lemma *)
Theorem phase_sound_holds : phase_sound.
Proof.
  unfold phase_sound. intros n slots threads p tr PR. set (st0 := init_epoch_state n slots threads) in PR. destruct PR as (stF & pF & K & Done & Q). intros t r i a m Tr T Na Ac M Ta.
  destruct (sched_lrun st0 p _ _ _ _ _ _ K [] (fun _ => 0) (LNil st0) (fun r => eq_refl) (fun x r I => match I with end))
    as (L & ksF & posF & HL & R & P & ->). rewrite app_nil_r in HL, P.
  assert (D : forall r k a, nth_error (p r) k = Some a -> k < posF r).
  { intros q k b E. pose proof (R q) as Rq. rewrite Done in Rq. symmetry in Rq. apply skipn_nil_len in Rq.
    assert (k < length (p q)) by (apply nth_error_Some; congruence). lia. }
  destruct (point st0 stF ksF posF L p (fun _ => eq_refl) HL P D Q t r i a m Tr T Na Ac M Ta) as (x & X & Ea & Ia & Ex & H).
  rewrite <- Ex. rewrite <- Ea in Ia. rewrite (phases_at st0 _ _ _ _ HL r x X Ia). subst a. exact H.
Qed.

(** ** The executable check finds a phased run *)
Definition progs_of_lists (ls : list (list epoch_action)) : role_progs := fun r => nth r ls [].

Lemma ready_ext : forall st p a p1 q, bridge_ready st p a p1 -> (forall r, p r = q r) ->
  exists q1, bridge_ready st q a q1 /\ forall r, p1 r = q1 r.
Proof.
  intros st p a p1 q H E. destruct H as [r a rest Hp Ra | b ps n Ne Hps | ps n Ne Hps | m mb M Lt].
  - exists (set_prog q r rest). split; [apply ReadyRole; [rewrite <- E; exact Hp|exact Ra]|].
    intros x. unfold set_prog. destruct (x =? r); auto.
  - exists (pass_barrier q ps). split; [apply ReadyBar; [exact Ne|intros x I; rewrite <- E; auto]|].
    intros x. unfold pass_barrier. rewrite E. reflexivity.
  - exists (pass_barrier q ps). split; [apply ReadyCluster; [exact Ne|intros x I; rewrite <- E; auto]|].
    intros x. unfold pass_barrier. rewrite E. reflexivity.
  - exists q. split; [eapply ReadyTma; eauto|exact E].
Qed.

Lemma sched_ext : forall st ks p tr st2 p2, know_sched st ks p tr st2 p2 -> forall q, (forall r, p r = q r) ->
  exists q2, know_sched st ks q tr st2 q2 /\ forall r, p2 r = q2 r.
Proof.
  induction 1 as [st ks p | st ks p a st1 p1 tr st2 p2 Hr Hs Hn K IH]; intros q E.
  - exists q. split; [constructor|exact E].
  - destruct (ready_ext _ _ _ _ _ Hr E) as (q1 & R1 & E1). destruct (IH q1 E1) as (q2 & K2 & E2).
    exists q2. split; [econstructor; eauto|exact E2].
Qed.

Lemma nth_map_lt : forall A B (f : A -> B) l d d0 q, q < length l -> nth q (map f l) d = f (nth q l d0).
Proof. intros A B f l. induction l as [|x l IH]; intros d d0 [|q] L; cbn in *; try lia; auto. apply IH. lia. Qed.
Lemma nth_drop : forall ps ls q, nth q (drop_heads ps ls) [] = if nat_in_list q ps then tl (nth q ls []) else nth q ls [].
Proof.
  intros ps ls q. unfold drop_heads. destruct (Nat.lt_ge_cases q (length ls)) as [L|L].
  - rewrite (nth_map_lt _ _ _ _ _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. reflexivity.
  - rewrite !nth_overflow by (rewrite ?length_map, ?length_seq; exact L). destruct (nat_in_list q ps); reflexivity.
Qed.

Lemma moves_ready : forall st ls a ls' st', In (a, ls') (moves st ls) -> epoch_step st a = Some st' ->
  exists p1, bridge_ready st (progs_of_lists ls) a p1 /\ forall r, p1 r = progs_of_lists ls' r.
Proof.
  intros st ls a ls' st' I Hs. unfold moves in I. apply in_app_iff in I as [I|I]; apply in_flat_map in I as (r & Ir & I).
  - destruct (nth r ls []) as [|a0 rest] eqn:E; [destruct I|].
    destruct a0;
      try (cbn [act_role] in I; match type of I with context [?x =? r] => destruct (Nat.eqb_spec x r) as [<-|] end;
           [|destruct I]; destruct I as [I|[]]; injection I as <- <-;
           eexists; split; [apply ReadyRole; [exact E|reflexivity]|];
           intros q; unfold set_prog, progs_of_lists; rewrite nth_drop; unfold nat_in_list; cbn [existsb];
           match goal with |- context [q =? ?x] => destruct (Nat.eqb_spec q x) as [->|] end;
           [rewrite E; reflexivity|reflexivity]; fail);
      try (destruct I; fail).
    (* the barrier *)
    destruct ((r =? hd 0 participants) && _) eqn:C; [|destruct I]. destruct I as [I|[]]. injection I as <- <-.
    apply andb_prop in C as [_ C]. rewrite forallb_forall in C.
    exists (pass_barrier (progs_of_lists ls) participants). split.
    + apply ReadyBar.
      * apply epoch_step_wf, act_wf_split in Hs as [_ W]. cbn in W. destruct participants; [discriminate|congruence].
      * intros q Q. specialize (C q Q). unfold progs_of_lists, at_bar in *. destruct (nth q ls []) as [|y rest'] eqn:Y; [discriminate|].
        destruct y; try discriminate. apply andb_prop in C as [C P]. apply andb_prop in C as [B N].
        apply Nat.eqb_eq in B, N. destruct (list_eq_dec Nat.eq_dec participants participants0); [|discriminate]. subst. eauto.
    + intros q. unfold pass_barrier, progs_of_lists. rewrite nth_drop. reflexivity.
  - destruct (es_mbars st r) as [mb|] eqn:M; [|destruct I]. destruct (_ <? _) eqn:L; [|destruct I].
    destruct I as [I|[]]. injection I as <- <-. apply Nat.ltb_lt in L.
    exists (progs_of_lists ls). split; [eapply ReadyTma; eauto|reflexivity].
Qed.

Lemma search_sound : forall fuel all st ks ls, search all fuel st ks ls = true ->
  exists tr st' p', know_sched st ks (progs_of_lists ls) tr st' p' /\ (forall r, p' r = []) /\ quiet st' = true.
Proof.
  induction fuel as [|k IH]; intros all st ks ls H; [discriminate|]. cbn [search] in H. apply orb_true_iff in H as [H|H].
  - apply andb_prop in H as [E Q]. exists [], st, (progs_of_lists ls). split; [constructor|]. split; [|exact Q].
    intros r. unfold progs_of_lists. destruct (Nat.lt_ge_cases r (length ls)) as [L|L]; [|apply nth_overflow; exact L].
    rewrite forallb_forall in E. specialize (E _ (nth_In ls [] L)). destruct (nth r ls []); [reflexivity|discriminate].
  - remember (moves st ls) as ms eqn:Em. assert (Sub : incl ms (moves st ls)) by (rewrite Em; apply incl_refl). clear Em.
    revert H Sub. induction ms as [|[a ls'] rest IHm]; intros H Sub; [discriminate|].
    assert (Sub' : incl rest (moves st ls)) by (intros y Y; apply Sub; right; exact Y).
    pose proof (fun G => IHm G Sub') as Go. clear IHm.
    destruct (needs_met st ks a) eqn:Nm; [destruct (epoch_step st a) as [st1|] eqn:Es|]; try (apply Go; exact H).
    destruct (search all k st1 (teach st st1 ks a) ls') eqn:S.
    + destruct (IH _ _ _ _ S) as (tr & st' & p' & K & Done & Q).
      destruct (moves_ready st ls a ls' st1 (Sub _ (or_introl eq_refl)) Es) as (p1 & R & E).
      destruct (sched_ext _ _ _ _ _ _ K p1 (fun r => eq_sym (E r))) as (q2 & K2 & E2).
      exists ((a, act_phase st a) :: tr), st', q2. split; [econstructor; eauto|]. split; [|exact Q].
      intros r. rewrite <- E2. apply Done.
    + destruct all; [apply Go; exact H|discriminate].
Qed.

Theorem search_phased : forall all fuel st0 ls, search all fuel st0 kstate0 ls = true -> thread_phased st0 (progs_of_lists ls).
Proof.
  intros all fuel st0 ls H. destruct (search_sound fuel all st0 kstate0 ls H) as (tr & st' & p' & K & D & Q).
  exists tr, st', p'. auto.
Qed.


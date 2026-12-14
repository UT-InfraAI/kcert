(** * Confluence of the grid machine under per-phase race freedom

    Every two finished runs of the grid machine ([spec/machine/GridRelease.v]) from a common state leave
    equivalent states (equal threads, sites and grid publications, byte-equivalent memory, equal block
    publications per block), provided every reachable state satisfies the collective machine's frontier
    condition ([frontier_nonconflicting] of [spec/machine/OperationalFork.v]): two threads whose next steps are
    both enabled make non-conflicting memory accesses.

    In the grid machine no two threads of different phases are ever both enabled: a grid release needs every
    thread of the launch waiting at one grid occurrence, and it is then the only enabled action. So the frontier
    condition on reachable grid states is per-phase race freedom; it never compares accesses across a grid
    release. Accordingly, the proof needs no phase reduction: the one-step diamond holds for every pair of
    enabled grid actions (two advances, an advance and a block release, two block releases; a grid release is
    alone), and confluence of finished runs follows by moving the first action of one run to the front of the
    other ([grid_bubble]). No progress certificate is needed: the theorem compares runs that finish, which is all
    the partial-correctness premise P1 ([spec/target/GridBarrier.v]) speaks about.

    The result is machine semantics only, with no premise. *)

From Stdlib Require Import Strings.String Lists.List NArith.NArith ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace
  Progress MemoryEquivalence OperationalMemory OperationalCommutation BlockCommutation BlockAdvance OperationalFork
  GridRelease.
Import ListNotations.
Open Scope list_scope.

(** ** Equivalent grid states *)
Definition grid_state_equiv (s o : grid_state) : Prop :=
  block_state_equiv (grid_collective s) (grid_collective o) /\ grid_sites s = grid_sites o /\
  grid_publications s = grid_publications o.
Lemma grid_state_equiv_refl : forall s, grid_state_equiv s s.
Proof. intros s. split; [apply block_state_equiv_refl|]. split; reflexivity. Qed.
Lemma grid_state_equiv_sym : forall s o, grid_state_equiv s o -> grid_state_equiv o s.
Proof. intros s o (Hb & Hs & Hp). split; [apply block_state_equiv_sym; exact Hb|]. split; congruence. Qed.
Lemma grid_state_equiv_trans : forall s o p, grid_state_equiv s o -> grid_state_equiv o p -> grid_state_equiv s p.
Proof.
  intros s o p (Hb & Hs & Hp) (Hb' & Hs' & Hp'). split; [eapply block_state_equiv_trans; eassumption|].
  split; congruence.
Qed.

Lemma collective_action_traced : forall action c next,
  collective_action action c = Returned next -> exists events, traced_action action c = Returned (next, events).
Proof.
  intros action c next H. destruct (action_events_exist action c next H) as [events E].
  exists events. unfold traced_action. rewrite H. cbn [bind_execution]. rewrite E. reflexivity.
Qed.
Lemma advance_collective_traced : forall index c next,
  advance_collective index c = Returned next -> exists events, traced_action (AdvanceThread index) c = Returned (next, events).
Proof. intros index c next H. exact (collective_action_traced (AdvanceThread index) c next H). Qed.
Lemma release_block_traced : forall index c next,
  release_block index c = Returned next -> exists events, traced_action (ReleaseBlock index) c = Returned (next, events).
Proof. intros index c next H. exact (collective_action_traced (ReleaseBlock index) c next H). Qed.
Lemma traced_collective : forall action c next events,
  traced_action action c = Returned (next, events) -> collective_action action c = Returned next.
Proof.
  intros action c next events H. rewrite <- traced_action_erasure. rewrite H. reflexivity.
Qed.
Lemma collective_action_block_equiv : forall action c o next, block_state_equiv c o ->
  collective_action action c = Returned next ->
  exists final, collective_action action o = Returned final /\ block_state_equiv next final.
Proof.
  intros action c o next He H.
  destruct (collective_action_traced action c next H) as [events Ht].
  destruct (traced_action_block_equiv _ _ _ _ _ He Ht) as [final [Ef Hf]].
  exists final. split; [exact (traced_collective _ _ _ _ Ef)|exact Hf].
Qed.

(** A grid step from an equivalent state succeeds with an equivalent result. *)
Theorem grid_step_equiv : forall action s o next, grid_state_equiv s o -> grid_step action s = Returned next ->
  exists final, grid_step action o = Returned final /\ grid_state_equiv next final.
Proof.
  intros action [c sites pubs] [c' sites' pubs'] next (Hb & Hs & Hp) H; cbn in Hs, Hp; subst sites' pubs'.
  cbn [grid_collective] in Hb. pose proof Hb as (Hset & Hcap & Hthr & Hmem & Hpub).
  destruct action as [index|index|]; cbn in H |- *.
  - unfold advance_grid in H |- *; cbn in H |- *. rewrite <- Hthr, <- Hset.
    destruct (nth_error (collective_threads c) index) as [t|] eqn:Et; [|discriminate].
    destruct (grid_arrive (collective_settings c) t) as [n|] eqn:Ea.
    + inversion H; subst next. eexists. split; [reflexivity|].
      split; [|split; reflexivity]. unfold with_grid_collective, with_collective; cbn.
      unfold block_state_equiv; cbn. repeat split; try assumption; congruence.
    + destruct (advance_collective index c) as [n|r| |r|r] eqn:Ec; cbn in H; try discriminate.
      inversion H; subst next.
      destruct (collective_action_block_equiv (AdvanceThread index) c c' n Hb Ec) as [final [Ef Hf]].
      cbn [collective_action] in Ef. rewrite Ef. cbn. eexists. split; [reflexivity|].
      split; [exact Hf|split; reflexivity].
  - unfold release_block_grid in H |- *; cbn in H |- *. rewrite <- Hthr.
    destruct (nth_error (collective_threads c) index) as [t|] eqn:Et; [|discriminate].
    destruct (grid_waitingb sites t); [discriminate|].
    destruct (release_block index c) as [n|r| |r|r] eqn:Ec; cbn in H; try discriminate.
    inversion H; subst next.
    destruct (collective_action_block_equiv (ReleaseBlock index) c c' n Hb Ec) as [final [Ef Hf]].
    cbn [collective_action] in Ef. rewrite Ef. cbn. eexists. split; [reflexivity|].
    split; [exact Hf|split; reflexivity].
  - unfold release_grid in H |- *; cbn in H |- *. rewrite <- Hthr.
    destruct (collective_threads c) as [|first rest]; [discriminate|].
    destruct (collective_wait first) as [w|]; [|discriminate].
    destruct (existsb _ sites); [|discriminate].
    destruct (forallb _ _); [|discriminate]. inversion H; subst next.
    eexists. split; [reflexivity|]. split; [|split; reflexivity]. cbn.
    unfold block_state_equiv, with_collective; cbn. repeat split; try assumption; congruence.
Qed.

Theorem run_grid_equiv : forall schedule s o next, grid_state_equiv s o -> run_grid_schedule schedule s = Returned next ->
  exists final, run_grid_schedule schedule o = Returned final /\ grid_state_equiv next final.
Proof.
  induction schedule as [|action rest IH]; intros s o next He H; cbn in H |- *.
  - inversion H; subst. exists o. split; [reflexivity|exact He].
  - destruct (grid_step action s) as [mid|r| |r|r] eqn:E; cbn in H; try discriminate.
    destruct (grid_step_equiv action s o mid He E) as [mid' [E' Hm]]. rewrite E'. cbn.
    exact (IH mid mid' next Hm H).
Qed.

Lemma grid_finished_equiv : forall s o, grid_state_equiv s o -> grid_finishedb s = grid_finishedb o.
Proof. intros s o (Hb & _ & _). destruct Hb as (_ & _ & Ht & _). unfold grid_finishedb. rewrite Ht. reflexivity. Qed.

(** A finished grid state has no enabled action. *)
Theorem grid_finished_no_step : forall s action next, grid_finishedb s = true -> grid_step action s <> Returned next.
Proof.
  intros s action next Hf H.
  assert (Hc : collective_finished (grid_collective s)).
  { apply collective_finishedb_spec. exact Hf. }
  pose proof Hc as Hall. unfold collective_finished in Hall. rewrite Forall_forall in Hall.
  destruct action as [index|index|]; cbn in H.
  - unfold advance_grid in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
    destruct (Hall t (nth_error_In _ _ Et)) as [Hfin Hwait].
    assert (Ea : grid_arrive (collective_settings (grid_collective s)) t = None).
    { unfold grid_arrive. rewrite Hwait, Hfin. reflexivity. }
    rewrite Ea in H. destruct (advance_collective index (grid_collective s)) as [n|r| |r|r] eqn:Ec; cbn in H; try discriminate.
    apply (collective_finished_no_action _ Hc). destruct (advance_collective_traced _ _ _ Ec) as [events Ev].
    exists (AdvanceThread index), n, events. exact Ev.
  - unfold release_block_grid in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
    destruct (grid_waitingb _ t); [discriminate|].
    destruct (release_block index (grid_collective s)) as [n|r| |r|r] eqn:Ec; cbn in H; try discriminate.
    apply (collective_finished_no_action _ Hc). destruct (release_block_traced _ _ _ Ec) as [events Ev].
    exists (ReleaseBlock index), n, events. exact Ev.
  - unfold release_grid in H. destruct (collective_threads (grid_collective s)) as [|first rest] eqn:Et; [discriminate|].
    destruct (Hall first (or_introl eq_refl)) as [_ Hwait]. rewrite Hwait in H. discriminate.
Qed.

(** ** Confluence from the one-step diamond *)
Definition grid_diamond (s : grid_state) : Prop := forall a b sa sb,
  grid_step a s = Returned sa -> grid_step b s = Returned sb ->
  grid_state_equiv sa sb \/
  exists x y, grid_step b sa = Returned x /\ grid_step a sb = Returned y /\ grid_state_equiv x y.

Lemma reachable_grid_step : forall initial s action next,
  reachable_grid initial s -> grid_step action s = Returned next -> reachable_grid initial next.
Proof.
  intros initial s action next [schedule E] H. exists (app schedule [action]).
  rewrite run_grid_schedule_app, E. cbn. rewrite H. reflexivity.
Qed.

(** The first action of one run can be moved to the front of any finished run. *)
Theorem grid_bubble : forall initial, (forall s, reachable_grid initial s -> grid_diamond s) ->
  forall schedule s final action after, reachable_grid initial s ->
  run_grid_schedule schedule s = Returned final -> grid_finishedb final = true ->
  grid_step action s = Returned after ->
  exists rest final', run_grid_schedule rest after = Returned final' /\ grid_finishedb final' = true /\
    grid_state_equiv final final'.
Proof.
  intros initial Hd schedule. induction schedule as [|b rest IH]; intros s final a sa Hr E Hf Ea; cbn in E.
  - inversion E; subst final. exfalso. exact (grid_finished_no_step s a sa Hf Ea).
  - destruct (grid_step b s) as [sb|r| |r|r] eqn:Eb; cbn in E; try discriminate.
    destruct (Hd s Hr a b sa sb Ea Eb) as [Heq|(x & y & Ex & Ey & Hxy)].
    + destruct (run_grid_equiv rest sb sa final (grid_state_equiv_sym _ _ Heq) E) as [final' [E' Hfe]].
      exists rest, final'. split; [exact E'|]. split; [rewrite <- (grid_finished_equiv _ _ Hfe); exact Hf|exact Hfe].
    + destruct (IH sb final a y (reachable_grid_step _ _ _ _ Hr Eb) E Hf Ey) as (rest' & f' & Ef' & Hff' & Hfe').
      destruct (run_grid_equiv rest' y x f' (grid_state_equiv_sym _ _ Hxy) Ef') as [f'' [Ef'' Hfe'']].
      exists (b :: rest'), f''. cbn. rewrite Ex. cbn. split; [exact Ef''|].
      split; [rewrite <- (grid_finished_equiv _ _ Hfe''); exact Hff'|eapply grid_state_equiv_trans; eassumption].
Qed.

(** Every two finished runs from a reachable state are equivalent. *)
Theorem grid_finished_runs_join : forall initial, (forall s, reachable_grid initial s -> grid_diamond s) ->
  forall left s right final_left final_right, reachable_grid initial s ->
  run_grid_schedule left s = Returned final_left -> grid_finishedb final_left = true ->
  run_grid_schedule right s = Returned final_right -> grid_finishedb final_right = true ->
  grid_state_equiv final_left final_right.
Proof.
  intros initial Hd left. induction left as [|a rest IH]; intros s right fl fr Hr El Hfl Er Hfr; cbn in El.
  - inversion El; subst fl. destruct right as [|b right]; cbn in Er.
    + inversion Er; subst. apply grid_state_equiv_refl.
    + destruct (grid_step b s) as [sb|r| |r|r] eqn:Eb; cbn in Er; try discriminate.
      exfalso. exact (grid_finished_no_step s b sb Hfl Eb).
  - destruct (grid_step a s) as [sa|r| |r|r] eqn:Ea; cbn in El; try discriminate.
    destruct (grid_bubble initial Hd right s fr a sa Hr Er Hfr Ea) as (rest' & f' & Ef' & Hff' & Hfe').
    pose proof (IH sa rest' fl f' (reachable_grid_step _ _ _ _ Hr Ea) El Hfl Ef' Hff') as Hleft.
    eapply grid_state_equiv_trans; [exact Hleft|apply grid_state_equiv_sym; exact Hfe'].
Qed.

(** ** The one-step diamond under per-phase race freedom *)
Lemma replace_collective_nth_same : forall threads index t next,
  nth_error threads index = Some t -> nth_error (replace_collective index next threads) index = Some next.
Proof. induction threads as [|u rest IH]; intros [|index] t next H; cbn in *; try discriminate; [reflexivity|eapply IH; exact H]. Qed.
Lemma replace_collective_map : forall (f : barrier_thread -> barrier_thread) threads index t next,
  nth_error threads index = Some t -> f next = next -> f t = t ->
  map f (replace_collective index next threads) = replace_collective index next (map f threads).
Proof.
  intros f threads. induction threads as [|u rest IH]; intros [|index] t next Ht Hn Hu; cbn in *; try discriminate.
  - inversion Ht; subst. rewrite Hn. reflexivity.
  - rewrite (IH index t next Ht Hn Hu). reflexivity.
Qed.
Lemma replace_collective_owners : forall threads index t next,
  nth_error threads index = Some t -> collective_thread next = collective_thread t ->
  collective_owners (replace_collective index next threads) = collective_owners threads.
Proof.
  intros threads index t next Ht Hn. unfold collective_owners. f_equal.
  revert index Ht. induction threads as [|u rest IH]; intros [|index] Ht; cbn in *; try discriminate.
  - inversion Ht; subst. rewrite Hn. reflexivity.
  - rewrite (IH index Ht). reflexivity.
Qed.
Lemma replace_collective_participants : forall threads index t next block,
  nth_error threads index = Some t -> block_of_thread next <> block -> block_of_thread t <> block ->
  block_participants block (replace_collective index next threads) = block_participants block threads.
Proof.
  intros threads. unfold block_participants. induction threads as [|u rest IH]; intros [|index] t next block Ht Hn Hu;
    cbn in *; try discriminate.
  - inversion Ht; subst. apply N.eqb_neq in Hn, Hu. rewrite Hn, Hu. reflexivity.
  - rewrite (IH index t next block Ht Hn Hu). reflexivity.
Qed.
Lemma release_thread_other : forall block t, block_of_thread t <> block -> release_thread block t = t.
Proof. intros block t H. unfold release_thread. apply N.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma map_release_nth : forall threads index t block,
  nth_error threads index = Some t -> nth_error (map (release_thread block) threads) index = Some (release_thread block t).
Proof. intros threads index t block H. rewrite nth_error_map, H. reflexivity. Qed.

Lemma grid_arrive_shape : forall settings t next, grid_arrive settings t = Some next ->
  collective_wait t = None /\ collective_thread next = collective_thread t /\ block_of_thread next = block_of_thread t.
Proof.
  intros settings t next H. unfold grid_arrive in H. destruct (collective_wait t) as [w|] eqn:Ew; [discriminate|].
  destruct (thread_state (collective_thread t)) as [expected types region env k|]; [|discriminate].
  destruct region as [kind ids|i following]; [discriminate|]. destruct i; try discriminate.
  match type of H with context [match ?l with nil => _ | cons _ _ => _ end] => destruct l; [|discriminate] end.
  match type of H with context [grid_barrier_declaration_check ?o] => destruct (grid_barrier_declaration_check o); [|discriminate] end.
  destruct (check_bound_launch_context _ _ _); try discriminate. inversion H; subst next.
  split; [reflexivity|]. split; reflexivity.
Qed.

Lemma advance_collective_origin : forall index c next, advance_collective index c = Returned next ->
  exists t after memory, nth_error (collective_threads c) index = Some t /\
    step_collective_thread (collective_settings c) (collective_capabilities c) t (collective_memory c) = Returned (after, memory) /\
    next = with_collective c (replace_collective index after (collective_threads c)) memory (collective_publications c).
Proof.
  intros index c next H. unfold advance_collective in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
  destruct (step_collective_thread _ _ t _) as [[after memory]|r| |r|r] eqn:Es; cbn in H; try discriminate.
  inversion H; subst next. exists t, after, memory. auto.
Qed.
Lemma advance_collective_construct : forall index c threads memory publications t after written,
  nth_error threads index = Some t ->
  step_collective_thread (collective_settings c) (collective_capabilities c) t memory = Returned (after, written) ->
  advance_collective index (with_collective c threads memory publications) =
    Returned (with_collective c (replace_collective index after threads) written publications).
Proof. intros. unfold advance_collective. cbn. rewrite H. cbn. rewrite H0. reflexivity. Qed.

Lemma release_block_origin_grid : forall index c next, release_block index c = Returned next ->
  exists t w, nth_error (collective_threads c) index = Some t /\ collective_wait t = Some w /\
    (barrier_capabilities_check (collective_capabilities c) &&
      block_completeb (settings_shape (collective_settings c)) (block_of_thread t) (collective_owners (collective_threads c))) = true /\
    forallb (waiting_matches (wait_occurrence w)) (block_participants (block_of_thread t) (collective_threads c)) = true /\
    next = with_collective c (map (release_thread (block_of_thread t)) (collective_threads c)) (collective_memory c)
      ({| publication_block := block_of_thread t; publication_occurrence := wait_occurrence w;
          publication_participants := collective_owners (block_participants (block_of_thread t) (collective_threads c)) |}
       :: collective_publications c).
Proof.
  intros index c next H. unfold release_block in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
  destruct (collective_wait t) as [w|] eqn:Ew; [|discriminate].
  destruct (_ && _) eqn:Ec; [|discriminate]. destruct (forallb _ _) eqn:Ef; [|discriminate].
  inversion H; subst next. exists t, w. auto.
Qed.
Lemma release_block_construct : forall index c threads memory publications t w,
  nth_error threads index = Some t -> collective_wait t = Some w ->
  (barrier_capabilities_check (collective_capabilities c) &&
    block_completeb (settings_shape (collective_settings c)) (block_of_thread t) (collective_owners threads)) = true ->
  forallb (waiting_matches (wait_occurrence w)) (block_participants (block_of_thread t) threads) = true ->
  release_block index (with_collective c threads memory publications) =
    Returned (with_collective c (map (release_thread (block_of_thread t)) threads) memory
      ({| publication_block := block_of_thread t; publication_occurrence := wait_occurrence w;
          publication_participants := collective_owners (block_participants (block_of_thread t) threads) |} :: publications)).
Proof.
  intros index c threads memory publications t w Et Ew Ec Ef. unfold release_block.
  cbn [with_collective collective_threads collective_capabilities collective_settings collective_memory collective_publications].
  rewrite Et, Ew, Ec, Ef. reflexivity.
Qed.
Lemma release_nonwaiting_other_block : forall index c next t other u,
  release_block index c = Returned next -> nth_error (collective_threads c) index = Some t ->
  nth_error (collective_threads c) other = Some u -> collective_wait u = None -> block_of_thread u <> block_of_thread t.
Proof.
  intros index c next t other u H Et Eu Hu Hb.
  destruct (release_block_origin_grid _ _ _ H) as (t' & w & Et' & Ew & Ec & Ef & En). rewrite Et in Et'. inversion Et'; subst t'.
  assert (Hin : In u (block_participants (block_of_thread t) (collective_threads c))).
  { unfold block_participants. apply filter_In. split; [eapply nth_error_In; exact Eu|apply N.eqb_eq; exact Hb]. }
  apply forallb_forall with (x := u) in Ef; [|exact Hin]. unfold waiting_matches in Ef. rewrite Hu in Ef. discriminate.
Qed.

Lemma advance_grid_cases : forall index s next, advance_grid index s = Returned next ->
  exists t, nth_error (collective_threads (grid_collective s)) index = Some t /\
    ((exists n, grid_arrive (collective_settings (grid_collective s)) t = Some n /\
       next = with_grid_collective s (with_collective (grid_collective s)
         (replace_collective index n (collective_threads (grid_collective s)))
         (collective_memory (grid_collective s)) (collective_publications (grid_collective s)))) \/
     (grid_arrive (collective_settings (grid_collective s)) t = None /\
       exists c, advance_collective index (grid_collective s) = Returned c /\ next = with_grid_collective s c)).
Proof.
  intros index s next H. unfold advance_grid in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
  exists t. split; [reflexivity|]. destruct (grid_arrive _ t) as [n|] eqn:Ea.
  - left. exists n. split; [reflexivity|]. inversion H. reflexivity.
  - right. split; [reflexivity|]. destruct (advance_collective _ _) as [c|r| |r|r]; cbn in H; try discriminate.
    inversion H. exists c. auto.
Qed.
Lemma release_block_grid_cases : forall index s next, release_block_grid index s = Returned next ->
  exists t c, nth_error (collective_threads (grid_collective s)) index = Some t /\ grid_waitingb (grid_sites s) t = false /\
    release_block index (grid_collective s) = Returned c /\ next = with_grid_collective s c.
Proof.
  intros index s next H. unfold release_block_grid in H. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
  destruct (grid_waitingb _ t) eqn:Ew; [discriminate|].
  destruct (release_block _ _) as [c|r| |r|r]; cbn in H; try discriminate. inversion H. exists t, c. auto.
Qed.

Definition grid_pair_join (s : grid_state) (a b : grid_action) : Prop := forall sa sb,
  grid_step a s = Returned sa -> grid_step b s = Returned sb ->
  grid_state_equiv sa sb \/
  exists x y, grid_step b sa = Returned x /\ grid_step a sb = Returned y /\ grid_state_equiv x y.
Lemma grid_pair_join_sym : forall s a b, grid_pair_join s a b -> grid_pair_join s b a.
Proof.
  intros s a b H sb sa Eb Ea. destruct (H sa sb Ea Eb) as [He|(x & y & Ex & Ey & He)].
  - left. apply grid_state_equiv_sym. exact He.
  - right. exists y, x. split; [exact Ey|]. split; [exact Ex|apply grid_state_equiv_sym; exact He].
Qed.
Lemma grid_pair_join_same : forall s a, grid_pair_join s a a.
Proof. intros s a sa sb Ea Eb. left. rewrite Ea in Eb. inversion Eb; subst. apply grid_state_equiv_refl. Qed.
Lemma grid_equal_equiv : forall x y, x = y -> grid_state_equiv x y.
Proof. intros x y ->. apply grid_state_equiv_refl. Qed.

(** Two advances of distinct threads. *)
Lemma grid_advance_advance_join : forall s i j, frontier_nonconflicting (grid_collective s) -> i <> j ->
  grid_pair_join s (GridAdvance i) (GridAdvance j).
Proof.
  intros [c sites pubs] i j Hfront Hij sa sb Ea Eb; cbn [grid_step grid_collective] in *.
  destruct (advance_grid_cases _ _ _ Ea) as (ti & Eti & [(ni & Eai & ->)|(Eai & ci & Eci & ->)]);
  destruct (advance_grid_cases _ _ _ Eb) as (tj & Etj & [(nj & Eaj & ->)|(Eaj & cj & Ecj & ->)]);
  cbn [grid_collective with_grid_collective grid_sites grid_publications] in *; right.
  - (* both arrive *)
    eexists; eexists; split; [|split].
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Etj, Eaj. reflexivity.
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Eti, Eai. reflexivity.
    + apply grid_equal_equiv. unfold with_grid_collective, with_collective; cbn. f_equal. f_equal.
      apply replace_collective_commute. exact Hij.
  - (* i arrives, j advances *)
    destruct (advance_collective_origin _ _ _ Ecj) as (tj' & after & m & Etj' & Sj & ->). rewrite Etj in Etj'. inversion Etj'; subst tj'.
    eexists; eexists; split; [|split].
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Etj, Eaj.
      rewrite (advance_collective_construct j c _ _ _ tj after m) by (try rewrite replace_collective_frame by congruence; assumption).
      reflexivity.
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Eti, Eai. reflexivity.
    + apply grid_equal_equiv. unfold with_grid_collective, with_collective; cbn. f_equal. f_equal.
      symmetry. apply replace_collective_commute. congruence.
  - (* i advances, j arrives *)
    destruct (advance_collective_origin _ _ _ Eci) as (ti' & after & m & Eti' & Si & ->). rewrite Eti in Eti'. inversion Eti'; subst ti'.
    eexists; eexists; split; [|split].
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Etj, Eaj. reflexivity.
    + unfold advance_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Eti, Eai.
      rewrite (advance_collective_construct i c _ _ _ ti after m) by (try rewrite replace_collective_frame by congruence; assumption).
      reflexivity.
    + apply grid_equal_equiv. unfold with_grid_collective, with_collective; cbn. f_equal. f_equal.
      apply replace_collective_commute. congruence.
  - (* both advance in the collective machine *)
    destruct (advance_collective_traced _ _ _ Eci) as [ei Ti]. destruct (advance_collective_traced _ _ _ Ecj) as [ej Tj].
    destruct (traced_advance_memory_fork _ _ _ _ _ _ _ Hij Ti Tj (Hfront _ _ _ _ _ _ Hij Ti Tj))
      as (after_left & after_right & Tl & Tr & He).
    destruct (advance_collective_origin _ _ _ Eci) as (ti' & ai & mi & Eti' & Si & Hci).
    destruct (advance_collective_origin _ _ _ Ecj) as (tj' & aj & mj & Etj' & Sj & Hcj).
    exists (with_grid_collective {| grid_collective := ci; grid_sites := sites; grid_publications := pubs |} after_left).
    exists (with_grid_collective {| grid_collective := cj; grid_sites := sites; grid_publications := pubs |} after_right).
    split; [|split].
    + unfold advance_grid; cbn [grid_collective with_grid_collective].
      assert (Nj : nth_error (collective_threads ci) j = Some tj)
        by (rewrite Hci; cbn; rewrite replace_collective_frame by congruence; exact Etj).
      assert (Sci : collective_settings ci = collective_settings c) by (rewrite Hci; reflexivity).
      pose proof (traced_collective _ _ _ _ Tl) as Al; cbn [collective_action] in Al.
      rewrite Nj, Sci, Eaj, Al. reflexivity.
    + unfold advance_grid; cbn [grid_collective with_grid_collective].
      assert (Ni : nth_error (collective_threads cj) i = Some ti)
        by (rewrite Hcj; cbn; rewrite replace_collective_frame by congruence; exact Eti).
      assert (Scj : collective_settings cj = collective_settings c) by (rewrite Hcj; reflexivity).
      pose proof (traced_collective _ _ _ _ Tr) as Ar; cbn [collective_action] in Ar.
      rewrite Ni, Scj, Eai, Ar. reflexivity.
    + split; [apply collective_state_equiv_block; exact He|split; reflexivity].
Qed.

(** An advance and a block release. *)
Lemma grid_advance_release_join : forall s i j, grid_pair_join s (GridAdvance i) (GridReleaseBlock j).
Proof.
  intros [c sites pubs] i j sa sb Ea Eb; cbn [grid_step grid_collective grid_sites] in *.
  destruct (release_block_grid_cases _ _ _ Eb) as (tj & cj & Etj & Hgw & Ecj & ->); cbn [grid_collective grid_sites] in *.
  destruct (release_block_origin_grid _ _ _ Ecj) as (tj' & w & Etj' & Ew & Ecap & Ewait & Hcj).
  rewrite Etj in Etj'. inversion Etj'; subst tj'.
  destruct (advance_grid_cases _ _ _ Ea) as (ti & Eti & [(ni & Eai & ->)|(Eai & ci & Eci & ->)]);
    cbn [grid_collective with_grid_collective grid_sites grid_publications] in *; right.
  - (* i arrives *)
    destruct (grid_arrive_shape _ _ _ Eai) as (Hwi & Hthr & Hblock).
    assert (Hb : block_of_thread ti <> block_of_thread tj) by exact (release_nonwaiting_other_block _ _ _ _ _ _ Ecj Etj Eti Hwi).
    assert (Hij : i <> j) by (intros ->; rewrite Eti in Etj; inversion Etj; subst; congruence).
    assert (Hpart : block_participants (block_of_thread tj) (replace_collective i ni (collective_threads c)) =
      block_participants (block_of_thread tj) (collective_threads c)) by (eapply replace_collective_participants; [exact Eti|rewrite Hblock; exact Hb|exact Hb]).
    assert (Howners : collective_owners (replace_collective i ni (collective_threads c)) = collective_owners (collective_threads c))
      by (eapply replace_collective_owners; [exact Eti|exact Hthr]).
    eexists; eexists; split; [|split].
    + unfold release_block_grid; cbn. rewrite replace_collective_frame by congruence. rewrite Etj, Hgw.
      rewrite (release_block_construct j c _ _ _ tj w) by
        (try rewrite replace_collective_frame by congruence; try rewrite Howners; try rewrite Hpart; assumption).
      rewrite Hpart. reflexivity.
    + unfold advance_grid. rewrite Hcj; cbn [grid_collective with_grid_collective with_collective collective_threads collective_settings]. rewrite (map_release_nth _ _ _ _ Eti). rewrite (release_thread_other (block_of_thread tj) ti Hb).
      rewrite Eai. reflexivity.
    + apply grid_equal_equiv. try rewrite Hcj. unfold with_grid_collective, with_collective; cbn. f_equal. f_equal.
      eapply replace_collective_map; [exact Eti|apply release_thread_other; rewrite Hblock; exact Hb|apply release_thread_other; exact Hb].
  - (* i advances in the collective machine *)
    destruct (advance_collective_traced _ _ _ Eci) as [ei Ti]. destruct (release_block_traced _ _ _ Ecj) as [ej Tj].
    pose proof (traced_release_advance_distinct_blocks _ _ _ _ _ _ _ _ _ Etj Eti Tj Ti) as Hb.
    destruct (traced_release_advance_fork _ _ _ _ _ _ _ _ _ Etj Eti Hb Tj Ti) as (left & right & Tl & Tr & He).
    destruct (advance_collective_origin _ _ _ Eci) as (ti' & ai & mi & Eti' & Si & Hci).
    rewrite Eti in Eti'. inversion Eti'; subst ti'.
    pose proof (step_collective_nonwaiting _ _ _ _ _ _ Si) as Hwi.
    assert (Hij : i <> j) by (intros ->; rewrite Eti in Etj; inversion Etj; subst; congruence).
    exists (with_grid_collective {| grid_collective := ci; grid_sites := sites; grid_publications := pubs |} right).
    exists (with_grid_collective {| grid_collective := cj; grid_sites := sites; grid_publications := pubs |} left).
    split; [|split].
    + unfold release_block_grid; cbn [grid_collective with_grid_collective grid_sites].
      assert (Nj : nth_error (collective_threads ci) j = Some tj)
        by (rewrite Hci; cbn; rewrite replace_collective_frame by congruence; exact Etj).
      pose proof (traced_collective _ _ _ _ Tr) as Ar; cbn [collective_action] in Ar.
      rewrite Nj, Hgw, Ar. reflexivity.
    + unfold advance_grid; cbn [grid_collective with_grid_collective].
      assert (Ni : nth_error (collective_threads cj) i = Some ti)
        by (rewrite Hcj; cbn [with_collective collective_threads]; rewrite (map_release_nth _ _ _ _ Eti);
            rewrite release_thread_other by (apply not_eq_sym; exact Hb); reflexivity).
      assert (Scj : collective_settings cj = collective_settings c) by (rewrite Hcj; reflexivity).
      pose proof (traced_collective _ _ _ _ Tl) as Al; cbn [collective_action] in Al.
      rewrite Ni, Scj, Eai, Al. reflexivity.
    + split; [apply block_state_equiv_sym; apply collective_state_equiv_block; exact He|split; reflexivity].
Qed.

(** Two block releases. *)
Lemma grid_release_release_join : forall s i j, grid_pair_join s (GridReleaseBlock i) (GridReleaseBlock j).
Proof.
  intros [c sites pubs] i j sa sb Ea Eb; cbn [grid_step grid_collective grid_sites] in *.
  destruct (release_block_grid_cases _ _ _ Ea) as (ti & ci & Eti & Hgi & Eci & ->).
  destruct (release_block_grid_cases _ _ _ Eb) as (tj & cj & Etj & Hgj & Ecj & ->).
  cbn [grid_collective grid_sites with_grid_collective grid_publications] in *.
  destruct (release_block_traced _ _ _ Eci) as [ei Ti]. destruct (release_block_traced _ _ _ Ecj) as [ej Tj].
  destruct (N.eq_dec (block_of_thread ti) (block_of_thread tj)) as [Hb|Hb].
  - left. destruct (traced_release_same_block _ _ _ _ _ _ _ _ _ Eti Etj Hb Ti Tj) as [-> _]. apply grid_state_equiv_refl.
  - right. destruct (traced_release_block_fork _ _ _ _ _ _ _ _ _ Eti Etj Hb Ti Tj) as (left & right & Tl & Tr & He).
    destruct (release_block_origin_grid _ _ _ Eci) as (ti' & wi & Eti' & _ & _ & _ & Hci).
    rewrite Eti in Eti'. inversion Eti'; subst ti'.
    destruct (release_block_origin_grid _ _ _ Ecj) as (tj' & wj & Etj' & _ & _ & _ & Hcj).
    rewrite Etj in Etj'. inversion Etj'; subst tj'.
    exists (with_grid_collective {| grid_collective := ci; grid_sites := sites; grid_publications := pubs |} left).
    exists (with_grid_collective {| grid_collective := cj; grid_sites := sites; grid_publications := pubs |} right).
    split; [|split].
    + unfold release_block_grid; cbn [grid_collective with_grid_collective grid_sites].
      assert (Nj : nth_error (collective_threads ci) j = Some tj)
        by (rewrite Hci; cbn [with_collective collective_threads]; rewrite (map_release_nth _ _ _ _ Etj);
            rewrite release_thread_other by (apply not_eq_sym; exact Hb); reflexivity).
      pose proof (traced_collective _ _ _ _ Tl) as Al; cbn [collective_action] in Al.
      rewrite Nj, Hgj, Al. reflexivity.
    + unfold release_block_grid; cbn [grid_collective with_grid_collective grid_sites].
      assert (Ni : nth_error (collective_threads cj) i = Some ti)
        by (rewrite Hcj; cbn [with_collective collective_threads]; rewrite (map_release_nth _ _ _ _ Eti);
            rewrite release_thread_other by exact Hb; reflexivity).
      pose proof (traced_collective _ _ _ _ Tr) as Ar; cbn [collective_action] in Ar.
      rewrite Ni, Hgi, Ar. reflexivity.
    + split; [exact He|split; reflexivity].
Qed.

(** A grid release is the only enabled action when it is enabled. *)
Lemma grid_release_alone : forall s action next sr, release_grid s = Returned sr -> grid_step action s = Returned next ->
  action = ReleaseGrid.
Proof.
  intros s action next sr Er Ea.
  destruct (release_grid_all_waiting s sr Er) as (token & Hsite & Hall & _).
  destruct action as [index|index|]; cbn in Ea; [exfalso..|reflexivity].
  - unfold advance_grid in Ea. destruct (nth_error _ index) as [t|] eqn:Et; [|discriminate].
    pose proof (Hall t (nth_error_In _ _ Et)) as Hw. destruct (waiting_matches_sound _ _ Hw) as (w & Ew & _).
    apply (advance_grid_waiting index s next t w Et Ew). unfold advance_grid. rewrite Et. exact Ea.
  - destruct (release_block_grid_cases _ _ _ Ea) as (t & c & Et & Hg & _).
    pose proof (Hall t (nth_error_In _ _ Et)) as Hw. destruct (waiting_matches_sound _ _ Hw) as (w & Ew & Eo & _).
    unfold grid_waitingb in Hg. rewrite Ew, Eo, Hsite in Hg. discriminate.
Qed.

(** The diamond holds in every grid state whose frontier is race free. *)
Theorem grid_frontier_diamond : forall s, frontier_nonconflicting (grid_collective s) -> grid_diamond s.
Proof.
  intros s Hfront a b. change (grid_pair_join s a b).
  destruct a as [i|i|], b as [j|j|].
  - destruct (Nat.eq_dec i j) as [->|Hij]; [apply grid_pair_join_same|exact (grid_advance_advance_join s i j Hfront Hij)].
  - apply grid_advance_release_join.
  - intros sa sb Ea Eb. pose proof (grid_release_alone s (GridAdvance i) sa sb Eb Ea). discriminate.
  - apply grid_pair_join_sym. apply grid_advance_release_join.
  - apply grid_release_release_join.
  - intros sa sb Ea Eb. pose proof (grid_release_alone s (GridReleaseBlock i) sa sb Eb Ea). discriminate.
  - intros sa sb Ea Eb. pose proof (grid_release_alone s (GridAdvance j) sb sa Ea Eb). discriminate.
  - intros sa sb Ea Eb. pose proof (grid_release_alone s (GridReleaseBlock j) sb sa Ea Eb). discriminate.
  - apply grid_pair_join_same.
Qed.

(** ** Confluence of finished grid runs *)
Definition grid_frontier_race_free (initial : grid_state) : Prop :=
  forall s, reachable_grid initial s -> frontier_nonconflicting (grid_collective s).

Theorem grid_race_free_runs_join : forall initial, grid_frontier_race_free initial ->
  forall left right final_left final_right,
  run_grid_schedule left initial = Returned final_left -> grid_finishedb final_left = true ->
  run_grid_schedule right initial = Returned final_right -> grid_finishedb final_right = true ->
  grid_state_equiv final_left final_right.
Proof.
  intros initial Hrf left right fl fr El Hfl Er Hfr.
  apply (grid_finished_runs_join initial (fun s Hr => grid_frontier_diamond s (Hrf s Hr)) left initial right fl fr);
    [exists []; reflexivity|exact El|exact Hfl|exact Er|exact Hfr].
Qed.

(** Every two finished grid executions of one launch leave byte-equivalent memories. *)
Theorem execute_grid_deterministic : forall settings capabilities body participants memory initial,
  initialize_grid settings capabilities body participants memory = Returned initial -> grid_frontier_race_free initial ->
  forall left right final_left final_right,
  execute_grid settings capabilities body participants memory left = Returned final_left ->
  execute_grid settings capabilities body participants memory right = Returned final_right ->
  byte_memory_equiv (collective_memory (grid_collective final_left)) (collective_memory (grid_collective final_right)).
Proof.
  intros settings capabilities body participants memory initial Ei Hrf left right fl fr El Er.
  unfold execute_grid in El, Er. rewrite Ei in El, Er. cbn in El, Er. unfold execute_grid_schedule in El, Er.
  destruct (run_grid_schedule left initial) as [l|r| |r|r] eqn:Rl; cbn in El; try discriminate.
  destruct (grid_finishedb l) eqn:Fl; [|discriminate]. inversion El; subst l.
  destruct (run_grid_schedule right initial) as [r|r'| |r'|r'] eqn:Rr; cbn in Er; try discriminate.
  destruct (grid_finishedb r) eqn:Fr; [|discriminate]. inversion Er; subst r.
  destruct (grid_race_free_runs_join initial Hrf left right fl fr Rl Fl Rr Fr) as ((_ & _ & _ & Hm & _) & _ & _).
  exact Hm.
Qed.

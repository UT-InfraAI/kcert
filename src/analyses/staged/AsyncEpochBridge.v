(** * The staged composites under the epoch bridge premise (KCert #1703)

    Consumers of [ptx_epoch_bridge] (spec/target/PtxEpochBridge.v). For each composite the premise's two
    hypotheses are proved for every ring depth and trip count: the monitor accepts every schedule (from the concurrent
    no-error theorems) and each role's list is settled between its threads ([thread_settled]). What is left is the
    premise itself and the observation that a launch ran these lists.

    Conclusion, for an execution of the printed role lists: every shared-memory word a role read (and, on Hopper,
    every word a [wgmma] or a bulk store fetched from the slots it names) is the word the ownership state assigns.

    Not claimed: that a launched kernel is such an execution (P1 to P6 and the launch glue), which bytes a [wgmma]
    descriptor covers beyond its start (P3b), anything about registers or arithmetic, or that the launch finishes. The
    composites are protocol skeletons (emit/AsyncCompositePrinter.v). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncProtocolChecker AsyncCpAsyncRing AsyncWgmmaTwoRingBase
  AsyncWgmmaProgram AsyncWgmmaFullProgram AsyncWgmmaEpilogue.
Import ListNotations.
Local Open Scope nat_scope.

(** ** Every schedule of the bridge is an interleaving of [conc_step] *)
Definition progs_of (pcs : role_pcs) : role_progs :=
  fun r => match lookup_pc r pcs with Some l => l | None => [] end.

Lemma progs_of_cons : forall pcs r a rest, progs_of pcs r = a :: rest -> lookup_pc r pcs = Some (a :: rest).
Proof. intros pcs r a rest H. unfold progs_of in H. destruct (lookup_pc r pcs); [congruence|discriminate]. Qed.

Lemma progs_of_update : forall r l pcs a rest, lookup_pc r pcs = Some (a :: rest) ->
  forall x, progs_of (update_pc r l pcs) x = set_prog (progs_of pcs) r l x.
Proof.
  intros r l pcs a rest. unfold progs_of, set_prog. induction pcs as [|[r' l'] pcs IH]; intros H x; [discriminate H|].
  cbn [lookup_pc update_pc] in *. destruct (Nat.eqb_spec r' r) as [->|Hne]; cbn [lookup_pc].
  - rewrite (Nat.eqb_sym r x). destruct (Nat.eqb x r); reflexivity.
  - destruct (Nat.eqb_spec r' x) as [->|]; [|exact (IH H x)]. destruct (Nat.eqb_spec x r); [contradiction|reflexivity].
Qed.

Lemma progs_of_advance : forall ps pcs x, progs_of (advance_barrier_pcs ps pcs) x = pass_barrier (progs_of pcs) ps x.
Proof.
  intros ps pcs x. unfold progs_of, pass_barrier. induction pcs as [|[r l] pcs IH]; cbn [lookup_pc advance_barrier_pcs].
  - destruct (nat_in_list x ps); reflexivity.
  - destruct (Nat.eqb_spec r x) as [->|]; [|exact IH]. destruct (nat_in_list x ps); destruct l; reflexivity.
Qed.

(** #1702 Part 2: [conc_step] is the one-CTA semantics and has no cluster barrier, so the correspondence is stated for
    role lists without [ActClusterSync]; a settled list never contains one ([settle_step] refuses it). *)
Definition cluster_free (p : role_progs) : Prop := forall r ps n, ~ In (ActClusterSync ps n) (p r).

Lemma settle_run_cluster_free : forall l t t', settle_run t l = Some t' -> forall ps n, ~ In (ActClusterSync ps n) l.
Proof.
  induction l as [|a l IH]; intros t t' E ps n Hin; [exact Hin|]. cbn [settle_run] in E.
  destruct (settle_step t a) as [t1|] eqn:S; [|discriminate E]. destruct Hin as [Ea|Hin]; [subst a|].
  - destruct t; cbn in S. discriminate S.
  - exact (IH _ _ E ps n Hin).
Qed.

Lemma lookup_pc_in : forall pcs r l, lookup_pc r pcs = Some l -> In (r, l) pcs.
Proof.
  induction pcs as [|[r' l'] pcs IH]; intros r l E; [discriminate E|]. cbn [lookup_pc] in E.
  destruct (Nat.eqb_spec r' r) as [->|]; [injection E as <-; left; reflexivity|right; exact (IH _ _ E)].
Qed.

Lemma cluster_free_of_settled : forall pcs, role_pcs_settled pcs -> cluster_free (progs_of pcs).
Proof.
  intros pcs H r ps n Hin. unfold progs_of in Hin. destruct (lookup_pc r pcs) as [l|] eqn:E; [|exact Hin].
  pose proof (H _ _ (lookup_pc_in _ _ _ E)) as Hs. unfold thread_settled in Hs.
  destruct (settle_run thread_sync0 l) eqn:R; [|congruence]. exact (settle_run_cluster_free _ _ _ R ps n Hin).
Qed.

Lemma cluster_free_ready : forall st p a p', bridge_ready st p a p' -> cluster_free p -> cluster_free p'.
Proof.
  intros st p a p' Rd H r ps n Hin. destruct Rd as [r0 a0 rest Hr Ha|b ps0 n0 Hne Hall|ps0 n0 Hne Hall|m mb Hm Hlt].
  - unfold set_prog in Hin. destruct (Nat.eqb_spec r r0) as [->|]; [|exact (H _ _ _ Hin)].
    apply (H r0 ps n). rewrite Hr. right. exact Hin.
  - unfold pass_barrier in Hin. destruct (nat_in_list r ps0); [|exact (H _ _ _ Hin)].
    apply (H r ps n). destruct (p r); [exact Hin|right; exact Hin].
  - unfold pass_barrier in Hin. destruct (nat_in_list r ps0); [|exact (H _ _ _ Hin)].
    apply (H r ps n). destruct (p r); [exact Hin|right; exact Hin].
  - exact (H _ _ _ Hin).
Qed.

Lemma bridge_ready_conc : forall st p pcs a p', (forall r, p r = progs_of pcs r) -> cluster_free p -> bridge_ready st p a p' ->
  (epoch_step_outcome st a = StepErr -> conc_step st pcs ConcErr) /\
  (forall st', epoch_step st a = Some st' ->
     exists pcs', conc_step st pcs (ConcOk st' pcs') /\ forall r, p' r = progs_of pcs' r).
Proof.
  intros st p pcs a p' Hp Hcf Rd.
  assert (Ok : forall b st', epoch_step st b = Some st' -> epoch_step_outcome st b = StepOk st').
  { intros b st' S. rewrite epoch_step_outcome_compat in S. destruct (epoch_step_outcome st b); congruence. }
  destruct Rd as [r a rest Hr Ha|b ps n Hne Hall|ps n Hne Hall|m mb Hm Hlt].
  - rewrite Hp in Hr. apply progs_of_cons in Hr.
    assert (L : is_local_action a = true) by (destruct a; first [reflexivity|discriminate Ha]).
    split; [intros E; eapply ConcStepLocalErr; eassumption|]. intros st' S. eexists.
    split; [eapply ConcStepLocalOk; [eassumption|exact L|exact (Ok _ _ S)]|].
    intros x. rewrite (progs_of_update _ _ _ _ _ Hr). unfold set_prog. rewrite Hp. reflexivity.
  - assert (At : all_at_barrier b ps n pcs).
    { intros r Hr. destruct (Hall r Hr) as [rest E]. rewrite Hp in E. exists rest. exact (progs_of_cons _ _ _ _ E). }
    split; [intros E; eapply ConcStepBarrierErr; eassumption|]. intros st' S. eexists.
    split; [eapply ConcStepBarrierOk; [exact Hne|exact At|exact (Ok _ _ S)]|].
    intros x. rewrite progs_of_advance. unfold pass_barrier. rewrite Hp. reflexivity.
  - exfalso. destruct ps as [|r0 ps']; [congruence|]. destruct (Hall r0 (or_introl eq_refl)) as [rest E].
    apply (Hcf r0 (r0 :: ps') n). rewrite E. left. reflexivity.
  - split; [intros E; eapply ConcStepEnvTmaErr; eassumption|]. intros st' S. exists pcs.
    split; [eapply ConcStepEnvTmaOk; [eassumption|eassumption|exact (Ok _ _ S)]|exact Hp].
Qed.

(** R6 (#1702 Part 2): the proof needs only that no list has a cluster barrier, not [role_pcs_settled], so phased
    one-CTA programs can use it too. *)
Theorem bridge_safe_of_concurrent : forall st pcs, cluster_free (progs_of pcs) ->
  (forall o, exec_concurrent st pcs o -> o <> ExecErr) -> bridge_safe st (progs_of pcs).
Proof.
  intros st0 pcs0 Cf0 Safe acts st p a p' Sch.
  remember (progs_of pcs0) as p0 eqn:E.
  assert (Hp : forall r, p0 r = progs_of pcs0 r) by (intros; subst; reflexivity). try rewrite <- E in Cf0. clear E.
  revert pcs0 Safe Hp.
  induction Sch as [st p|st p b st1 p1 acts st2 p2 R S _ IH]; intros pcs0 Safe Hp Rd.
  - intros E. apply (Safe ExecErr); [|reflexivity]. apply ExecConcStepErr. exact (proj1 (bridge_ready_conc _ _ _ _ _ Hp Cf0 Rd) E).
  - destruct (proj2 (bridge_ready_conc _ _ _ _ _ Hp Cf0 R) _ S) as (pcs1 & C & Hp1).
    apply (IH (cluster_free_ready _ _ _ _ R Cf0) pcs1); [|exact Hp1|exact Rd].
    intros o Ho. apply Safe. eapply ExecConcStepOk; eassumption.
Qed.

(** ** The composites' role lists are settled between their threads *)
(** The lists meet [bar.sync] at least once per iteration, so it is enough to know the state there: nothing unsettled,
    whatever the async groups in flight are. *)
Definition settled_at (t : thread_sync) : Prop := ts_w t = [] /\ ts_r t = [] /\ ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\
  ts_a t = [] /\ ts_e t = [] /\ ts_l t = false.
Definition runs_to (P Q : thread_sync -> Prop) (l : list epoch_action) : Prop :=
  forall t, P t -> exists t', settle_run t l = Some t' /\ Q t'.

Lemma runs_to_app : forall P Q S xs ys, runs_to P Q xs -> runs_to Q S ys -> runs_to P S (xs ++ ys).
Proof.
  intros P Q S xs ys Hx Hy t Ht. destruct (Hx t Ht) as (t1 & E1 & H1). destruct (Hy t1 H1) as (t2 & E2 & H2).
  exists t2. split; [rewrite settle_run_app, E1; exact E2|exact H2].
Qed.
Lemma runs_to_loop : forall P (f : nat -> list epoch_action) xs, (forall x, runs_to P P (f x)) -> runs_to P P (flat_map f xs).
Proof.
  intros P f xs H; induction xs as [|x xs IH]; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
  exact (runs_to_app _ _ _ _ _ (H x) IH).
Qed.
Lemma settled0 : settled_at thread_sync0. Proof. repeat split. Qed.
Lemma runs_settled : forall Q l, runs_to settled_at Q l -> thread_settled l.
Proof. intros Q l H. destruct (H _ settled0) as (t & E & _). unfold thread_settled. rewrite E. discriminate. Qed.

Lemma no_slot_of_nil : forall ss, no_slot_of [] ss = true.
Proof. intros ss. unfold no_slot_of. apply forallb_forall. reflexivity. Qed.

Ltac settled_start :=
  let t := fresh "t" in intros t (? & ? & ? & ? & ? & ? & ? & ?); destruct t as [w rd mb f fm ar ae l cp wg bk]; cbn in * |-; subst.
Ltac settle_cbn := cbn [settle_run settle_step no_slot_of forallb nat_in_list existsb andb orb negb is_nil app].
Ltac settle_tac :=
  settle_cbn;
  repeat (match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); [exfalso; lia|] end; settle_cbn).

(** *** Hopper: the two-ring and its epilogue *)
Lemma cons0_chunk_settled : forall R g, R >= 2 -> runs_to settled_at settled_at (cons0_chunk_acts R g).
Proof.
  intros R g HR. settled_start. pose proof (Nat.mod_upper_bound g R ltac:(lia)). pose proof (Nat.mod_upper_bound g 2 ltac:(lia)).
  unfold cons0_chunk_acts. settle_tac. eexists. split; [reflexivity|repeat split].
Qed.
Lemma cons1_chunk_settled : forall R g, R >= 2 -> runs_to settled_at settled_at (cons1_chunk_acts R g).
Proof.
  intros R g HR. settled_start. pose proof (Nat.mod_upper_bound g R ltac:(lia)). pose proof (Nat.mod_upper_bound g 2 ltac:(lia)).
  unfold cons1_chunk_acts. settle_tac. eexists. split; [reflexivity|repeat split].
Qed.
(** The producer's loop has no [bar.sync]: its elected thread arrives on the full mbarriers [0..R-1] and waits on the
    empty ones [R..2R-1]. *)
Definition prod_at (R : nat) (t : thread_sync) : Prop :=
  ts_w t = [] /\ ts_r t = [] /\ ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\
  forall m, In m (ts_e t) -> m < R.
Lemma prod_chunk_settled : forall R g, R >= 2 -> runs_to (prod_at R) (prod_at R) (prod_chunk_acts R g).
Proof.
  intros R g HR [w rd mb f fm ar ae l cp wg bk] (? & ? & ? & ? & ? & ? & He). cbn in * |-. subst.
  pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hs. unfold prod_chunk_acts.
  assert (Hn : nat_in_list (R + g mod R) ae = false).
  { destruct (nat_in_list _ ae) eqn:E; [|reflexivity]. apply nat_in_list_true_iff, He in E. lia. }
  set (x := g mod R) in *. clearbody x. cbn [settle_run settle_step]. rewrite Hn. cbn.
  eexists. split; [reflexivity|]. repeat split. cbn. intros m [<-|Hm]; [exact Hs|exact (He m Hm)].
Qed.

Lemma prod_init_settled : forall R, runs_to settled_at settled_at (prod_init_acts R).
Proof.
  intros R. unfold prod_init_acts. apply runs_to_app with (Q := fun _ => True).
  - intros t _. assert (L : forall xs t, exists t', settle_run t (flat_map (wgmma_init_pair_acts R) xs) = Some t').
    { induction xs as [|x xs IH]; intros t0; [eexists; reflexivity|]. cbn [flat_map]. rewrite settle_run_app.
      destruct t0. cbn. apply IH. }
    destruct (L (seq 0 R) t) as [t' E]. exists t'. split; [exact E|exact I].
  - intros [w rd mb f fm ar ae l cp wg bk] _. eexists. split; [reflexivity|repeat split].
Qed.

Lemma bar0_settled : runs_to settled_at settled_at [wgmma_bar0].
Proof. settled_start. eexists. split; [reflexivity|repeat split]. Qed.
Lemma cons0_drain_settled : runs_to settled_at settled_at cons0_drain_acts.
Proof. settled_start. eexists. split; [reflexivity|repeat split]. Qed.
Lemma cons1_drain_settled : runs_to settled_at settled_at cons1_drain_acts.
Proof. settled_start. eexists. split; [reflexivity|repeat split]. Qed.
Lemma epi0_settled : forall R, runs_to settled_at (fun _ => True) (epi0_acts R).
Proof. intros R. settled_start. eexists. split; [reflexivity|exact I]. Qed.
Lemma epi1_settled : forall R, runs_to settled_at (fun _ => True) (epi1_acts R).
Proof. intros R. settled_start. eexists. split; [reflexivity|exact I]. Qed.

Lemma prod_list_settled : forall R total, R >= 2 -> runs_to settled_at (prod_at R) (prod_init_acts R ++ flat_map (prod_chunk_acts R) (seq 0 total)).
Proof.
  intros R total HR. apply runs_to_app with (Q := prod_at R).
  - intros t Ht. destruct (prod_init_settled R t Ht) as (t' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8). exists t'.
    split; [exact E|]. repeat split; try assumption. rewrite H7. intros m [].
  - apply runs_to_loop. intros g. exact (prod_chunk_settled R g HR).
Qed.
Lemma cons0_list_settled : forall R total, R >= 2 ->
  runs_to settled_at settled_at (wgmma_bar0 :: flat_map (cons0_chunk_acts R) (seq 0 total) ++ cons0_drain_acts).
Proof.
  intros R total HR. apply (runs_to_app _ settled_at _ [wgmma_bar0]); [exact bar0_settled|].
  eapply runs_to_app; [apply runs_to_loop; intros g; exact (cons0_chunk_settled R g HR)|exact cons0_drain_settled].
Qed.
Lemma cons1_list_settled : forall R total, R >= 2 ->
  runs_to settled_at settled_at (wgmma_bar0 :: flat_map (cons1_chunk_acts R) (seq 0 total) ++ cons1_drain_acts).
Proof.
  intros R total HR. apply (runs_to_app _ settled_at _ [wgmma_bar0]); [exact bar0_settled|].
  eapply runs_to_app; [apply runs_to_loop; intros g; exact (cons1_chunk_settled R g HR)|exact cons1_drain_settled].
Qed.

(** ** The same fact for the composite gate (emit/AsyncCompositePrinter.v): all roles, every trip count and oracle *)
Theorem wgmma_two_ring_settled : forall R a0 a1 b total, R >= 2 ->
  role_pcs_settled (wgmma_full_program_pcs R a0 a1 b total).
Proof.
  intros R a0 a1 b total HR r acts. rewrite (wgmma_full_program_proj R a0 a1 b total HR).
  intros [E|[E|[E|[]]]]; injection E as _ <-; eapply runs_settled.
  - exact (prod_list_settled R total HR).
  - apply (cons0_list_settled R total HR).
  - apply (cons1_list_settled R total HR).
Qed.
Theorem wgmma_two_ring_epilogue_settled : forall R a0 a1 b total, R >= 2 ->
  role_pcs_settled (wgmma_epi_program_pcs R a0 a1 b total).
Proof.
  intros R a0 a1 b total HR r acts. rewrite (wgmma_epi_program_proj R a0 a1 b total HR).
  intros [E|[E|[E|[]]]]; injection E as _ <-; eapply runs_settled.
  - exact (prod_list_settled R total HR).
  - exact (runs_to_app _ _ _ _ _ (cons0_list_settled R total HR) (epi0_settled R)).
  - exact (runs_to_app _ _ _ _ _ (cons1_list_settled R total HR) (epi1_settled R)).
Qed.
Theorem wgmma_two_ring_reads_assigned : forall V (device : bridge_device V), h100_ptx_epoch_bridge device ->
  forall R a0 a1 b total tr st' p' c, R >= 2 ->
  let st0 := wgmma_init_state R in
  let p := progs_of (wgmma_full_program_pcs R a0 a1 b total) in
  device st0 p tr -> bridge_sched st0 p (map ev_act tr) st' p' -> trace_observes c st0 assigned0 tr.
Proof.
  intros V device Premise R a0 a1 b total tr st' p' c HR st0 p Dev Sch.
  apply (Premise c _ _ _ p tr st' p' Dev); [|left; intros r Hr|exact Sch].
  - apply bridge_safe_of_concurrent; [exact (cluster_free_of_settled _ (wgmma_two_ring_settled R a0 a1 b total HR))|].
    intros o. exact (wgmma_two_ring_full_program_no_err R a0 a1 b total o HR).
  - unfold p. rewrite (wgmma_full_program_proj R a0 a1 b total HR).
    destruct r as [|[|[|r]]]; [| | |lia]; eapply runs_settled.
    + exact (prod_list_settled R total HR).
    + apply (cons0_list_settled R total HR).
    + apply (cons1_list_settled R total HR).
Qed.

Theorem wgmma_two_ring_epilogue_reads_assigned : forall V (device : bridge_device V), h100_ptx_epoch_bridge device ->
  forall R a0 a1 b total tr st' p' c, R >= 2 ->
  let st0 := wgmma_epi_init_state R in
  let p := progs_of (wgmma_epi_program_pcs R a0 a1 b total) in
  device st0 p tr -> bridge_sched st0 p (map ev_act tr) st' p' -> trace_observes c st0 assigned0 tr.
Proof.
  intros V device Premise R a0 a1 b total tr st' p' c HR st0 p Dev Sch.
  apply (Premise c _ _ _ p tr st' p' Dev); [|left; intros r Hr|exact Sch].
  - apply bridge_safe_of_concurrent; [exact (cluster_free_of_settled _ (wgmma_two_ring_epilogue_settled R a0 a1 b total HR))|].
    intros o. exact (wgmma_two_ring_epilogue_program_no_err R a0 a1 b total o HR).
  - unfold p. rewrite (wgmma_epi_program_proj R a0 a1 b total HR).
    destruct r as [|[|[|r]]]; [| | |lia]; eapply runs_settled.
    + exact (prod_list_settled R total HR).
    + exact (runs_to_app _ _ _ _ _ (cons0_list_settled R total HR) (epi0_settled R)).
    + exact (runs_to_app _ _ _ _ _ (cons1_list_settled R total HR) (epi1_settled R)).
Qed.

(** *** Ampere: the cp.async ring *)
Lemma cp_body_settled : forall stages dec r k, stages >= 3 -> r < 2 ->
  runs_to (fun _ => True) (fun _ => True) (cp_body_acts stages dec r k).
Proof.
  intros stages dec r k Hs Hr [w rd mb f fm ar ae l cp wg bk] _. unfold cp_body_acts, cp_rd, cp_mid, cp_own, cp_bar.
  assert (Hne : (k + (stages - 1)) mod stages <> (k + 1) mod stages).
  { intros E. replace (k + (stages - 1)) with ((k + 1) + (stages - 2)) in E by lia.
    pose proof (Nat.div_mod (k + 1 + (stages - 2)) stages ltac:(lia)) as A.
    pose proof (Nat.div_mod (k + 1) stages ltac:(lia)) as B. rewrite E in A.
    assert (stages * ((k + 1 + (stages - 2)) / stages) = stages * ((k + 1) / stages) + (stages - 2)) as C by lia.
    destruct (Nat.le_gt_cases ((k + 1 + (stages - 2)) / stages) ((k + 1) / stages)) as [L|L];
      [apply (Nat.mul_le_mono_l _ _ stages) in L; lia|].
    apply (Nat.mul_le_mono_l (S _) _ stages) in L. rewrite Nat.mul_succ_r in L. lia. }
  pose proof (Nat.mod_upper_bound (k + (stages - 1)) stages ltac:(lia)).
  pose proof (Nat.mod_upper_bound (k + 1) stages ltac:(lia)).
  set (x := (k + (stages - 1)) mod stages) in *. set (y := (k + 1) mod stages) in *. clearbody x y.
  assert (r = 0 \/ r = 1) as [-> | ->] by lia; destruct (dec k); settle_tac;
    eexists; (split; [reflexivity|exact I]).
Qed.

Lemma cp_list_settled : forall stages n dec r, stages >= 3 -> r < 2 -> thread_settled (cp_role_prog stages n dec r).
Proof.
  intros stages n dec r Hs Hr. apply (runs_settled (fun _ => True)). unfold cp_role_prog.
  apply runs_to_app with (Q := fun _ => True).
  2:{ rewrite <- flat_map_concat_map. apply runs_to_app with (Q := fun _ => True).
      - apply runs_to_loop. intros k. exact (cp_body_settled stages dec r k Hs Hr).
      - intros [] _. eexists. split; [reflexivity|exact I]. }
  unfold cp_pro_acts. set (z := cp_own stages r (stages - 1)).
  set (P := fun t => ts_w t = [z] /\ ts_r t = [] /\ ts_l t = false).
  apply runs_to_app with (Q := P).
  { settled_start. eexists. split; [reflexivity|repeat split]. }
  apply runs_to_app with (Q := P).
  - unfold cp_fill. assert (G : forall xs, (forall j, In j xs -> j < stages - 1) ->
      runs_to P P (flat_map (fun j => [ActCpAsyncIssue r (cp_own stages r j); ActCpAsyncCommit r]) xs)).
    { induction xs as [|j xs IH]; intros Hx; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
      cbn [flat_map]. apply runs_to_app with (Q := P); [|apply IH; intros i Hi; apply Hx; right; exact Hi].
      intros [w rd mb f fm ar ae l cp wg bk] (Hw & Hd & Hl). cbn in Hw, Hd, Hl. subst.
      pose proof (Hx j (or_introl eq_refl)). assert (cp_own stages r j <> z).
      { unfold z, cp_own. rewrite (Nat.mod_small j), (Nat.mod_small (stages - 1)) by lia. lia. }
      settle_tac. eexists. split; [reflexivity|repeat split]. }
    apply G. intros j Hj. apply in_seq in Hj. lia.
  - intros [w rd mb f fm ar ae l cp wg bk] _. eexists. split; [reflexivity|exact I].
Qed.

Theorem cp_async_ring_settled : forall stages bo tc, stages >= 3 -> role_pcs_settled (cp_async_typed_pcs stages bo tc).
Proof.
  intros stages bo tc Hs r acts. unfold cp_async_typed_pcs. rewrite cp_async_program_projection.
  intros [E|[E|[]]]; injection E as _ <-; (apply cp_list_settled; [exact Hs|cbv; lia]).
Qed.
Theorem cp_async_ring_reads_assigned : forall V (device : bridge_device V), a100_ptx_epoch_bridge device ->
  forall stages bo tc tr st' p', stages >= 3 ->
  let st0 := cp_async_init_state stages in
  let p := progs_of (cp_async_typed_pcs stages bo tc) in
  device st0 p tr -> bridge_sched st0 p (map ev_act tr) st' p' ->
  trace_observes (SrcStore, RdGeneric) st0 assigned0 tr /\ trace_observes (SrcCpAsync, RdGeneric) st0 assigned0 tr.
Proof.
  intros V device [PStore PCp] stages bo tc tr st' p' Hs st0 p Dev Sch.
  assert (Safe : bridge_safe st0 p).
  { apply bridge_safe_of_concurrent; [exact (cluster_free_of_settled _ (cp_async_ring_settled stages bo tc Hs))|].
    intros o. exact (cp_async_ring_program_concurrent_no_err stages bo tc o Hs). }
  assert (Settled : forall r, r < 2 -> thread_settled (p r)).
  { intros r Hr. unfold p, cp_async_typed_pcs. rewrite cp_async_program_projection.
    destruct r as [|[|r]]; [| |lia]; (apply cp_list_settled; [exact Hs|cbv; lia]). }
  split; [exact (PStore _ _ _ p tr st' p' Dev Safe (or_introl Settled) Sch)|exact (PCp _ _ _ p tr st' p' Dev Safe (or_introl Settled) Sch)].
Qed.



(** * What the threads of a 2-CTA cluster know: [cluster_settled] and [cluster_phased] (KCert #1702 Part 2, D4)

    The one-CTA hypotheses of [ptx_epoch_bridge] refuse the two cluster actions: [settle_step] returns [None] on
    [ActMbarArriveWarps] and [ActClusterSync] (PtxEpochBridge.v), and [needs_met] returns [false] (PtxMbarPhases.v). So
    the approved one-CTA premise says nothing about a cluster program, and its meaning is unchanged. The cluster
    versions here are new definitions; every other action is handled by the one-CTA function.

    - [cluster_settle_step]: [ActClusterSync] resets as [ActBarSync] does (a barrier of every thread of both CTAs).
      [ActMbarArriveWarps r m] is the role-wide arrive arm: every warp's lead arrives after [bar.warp.sync], which
      orders the warp's lanes before it (D2), so it counts as the role's threads arriving. The read-only rule of the
      remote arrive is not here; it is [ro_release] of [cluster_wf] (PtxClusterWf.v).
    - [cluster_needs_met] / [cluster_teach]: [ActMbarArriveWarps r m] takes the non-elected arrive arms (needs
      [kn_all r]; gives [role_gives]). [ActClusterSync] takes the [ActBarSync] arm. [cluster_phased] asks for one
      complete cluster schedule ([cluster_ready]) that passes the check and ends quiet.
    - [ctstep] / [ctreach] / [cluster_phase_sound]: the thread-level steps of a cluster launch. [CTWarp] is the
      warp-lead arrive: the 32 lanes of warp [w] are at the action and pass together, adding one arrival. [CTCluster]
      is the cluster barrier, as [CTBar]. [cluster_phase_sound] is the cluster form of [phase_sound]: in every reached
      thread state, a thread at an mbarrier action of a [cluster_phased] launch sees the phase the check assigned.
      It is proved in analyses/staged/ClusterPhaseSound.v ([cluster_phase_sound_holds], closed under the global
      context), following the one-CTA [phase_sound_holds] (analyses/staged/MbarPhaseSound.v).

    Definitions only; no hardware hypothesis, no axiom.
    The proofs are in analyses/staged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge PtxMbarPhases PtxClusterSched.
Import ListNotations.

(** ** Settled between the threads of each role *)
Definition cluster_settle_step (t : thread_sync) (a : epoch_action) : option thread_sync :=
  let '(mk_thread_sync w rd mb f fm ar ae l cp wg bk) := t in
  match a with
  | ActClusterSync _ _ => Some (mk_thread_sync [] [] [] false false [] [] false cp wg bk)
  | ActMbarArriveWarps _ m =>
      if negb (nat_in_list m mb) && negb fm && negb l && negb (nat_in_list m ar) && negb (nat_in_list m ae)
      then Some (mk_thread_sync w rd mb f fm (m :: ar) ae l cp wg bk) else None
  | _ => settle_step t a
  end.
Fixpoint cluster_settle_run (t : thread_sync) (acts : list epoch_action) : option thread_sync :=
  match acts with
  | [] => Some t
  | a :: rest => match cluster_settle_step t a with Some t' => cluster_settle_run t' rest | None => None end
  end.
Definition cluster_settled (acts : list epoch_action) : Prop := cluster_settle_run thread_sync0 acts <> None.

(** On a list without cluster actions it is [thread_settled]. *)
Definition no_cluster_act (a : epoch_action) : bool :=
  match a with ActMbarArriveWarps _ _ | ActClusterSync _ _ => false | _ => true end.
Lemma cluster_settle_run_one_cta : forall acts t, forallb no_cluster_act acts = true ->
  cluster_settle_run t acts = settle_run t acts.
Proof.
  induction acts as [|a acts IH]; intros t H; [reflexivity|]. cbn [forallb] in H. apply andb_prop in H as [Ha H].
  cbn [cluster_settle_run settle_run]. destruct t as [w rd mb f fm ar ae l cp wg bk].
  destruct a; try discriminate Ha; cbn [cluster_settle_step];
    match goal with |- match ?x with _ => _ end = match ?x with _ => _ end => destruct x; [apply IH, H|reflexivity] end.
Qed.

(** ** Phases known across the cluster *)
Definition cluster_needs_met (st : epoch_state) (ks : kstate) (a : epoch_action) : bool :=
  match a with
  | ActMbarArriveWarps r m => knows_mbar ks (kn_all ks r) m && (count_of (kn_all ks r) (FPhase m) =? phase_of st m)
  | ActClusterSync _ _ => true
  | _ => needs_met st ks a
  end.
Definition cluster_teach (st st' : epoch_state) (ks : kstate) (a : epoch_action) : kstate :=
  match a with
  | ActMbarArriveWarps r m =>
      close_phase st st' m (set_kn ks (kn_all ks) (kn_lead ks) (upd (kn_now ks) m (know_join (role_gives st ks r) (kn_now ks m))))
  | ActClusterSync ps _ =>
      let k := fold_left (fun k r => know_join (role_gives st ks r) k) ps [] in
      let f (g : role_id -> know) r := if nat_in_list r ps then k else g r in
      set_kn ks (f (kn_all ks)) (f (kn_lead ks)) (kn_now ks)
  | _ => teach st st' ks a
  end.
Definition cluster_act_phase (st : epoch_state) (a : epoch_action) : nat :=
  match a with ActMbarArriveWarps _ m => phase_of st m | _ => act_phase st a end.

Inductive cluster_know_sched : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) -> epoch_state -> role_progs -> Prop :=
| CKnowNil : forall st ks p, cluster_know_sched st ks p [] st p
| CKnowCons : forall st ks p a st1 p1 tr st2 p2,
    cluster_ready st p a p1 -> epoch_step st a = Some st1 -> cluster_needs_met st ks a = true ->
    cluster_know_sched st1 (cluster_teach st st1 ks a) p1 tr st2 p2 ->
    cluster_know_sched st ks p ((a, cluster_act_phase st a) :: tr) st2 p2.
Definition cluster_phased_run (st0 : epoch_state) (p : role_progs) (tr : list (epoch_action * nat)) : Prop :=
  exists st' p', cluster_know_sched st0 kstate0 p tr st' p' /\ (forall r, p' r = []) /\ tma_quiet st' = true.
Definition cluster_phased (st0 : epoch_state) (p : role_progs) : Prop := exists tr, cluster_phased_run st0 p tr.

(** ** The claim, over single threads *)
(** The cluster thread machine extends [tstep] (PtxMbarPhases.v) by two steps. [CTWarp]: the 32 lanes of warp [w] of
    [r], all at the same [ActMbarArriveWarps r m], pass it together ([bar.warp.sync]) and the warp's lead arrives once
    on [m]. [CTCluster]: every thread of every participant at [ActClusterSync ps n] passes it at once. A single lane
    never passes a warp-lead arrive by itself. *)
Definition is_aw (a : epoch_action) : bool := match a with ActMbarArriveWarps _ _ => true | _ => false end.
Definition cluster_act_mbar (a : epoch_action) : option mbar_id :=
  match a with ActMbarArriveWarps _ m => Some m | _ => act_mbar a end.
(** A lane at a warp-lead arrive waits for its warp: it does not move by itself. *)
Definition ctact (t : tstate) (r : role_id) (i : nat) (a : epoch_action) : option tstate :=
  match a with ActMbarArriveWarps _ _ => Some t | _ => tact t r i a end.
(** Every lane of warp [w] of [r] one action further. *)
Definition warp_pc (t : tstate) (r : role_id) (w : nat) : role_id -> nat -> nat :=
  fun q j => if (q =? r) && (j / 32 =? w) then S (tm_pc t q j) else tm_pc t q j.
Inductive ctstep (threads : role_id -> nat) (p : role_progs) : tstate -> tstate -> Prop :=
| CTAct : forall t r i a t', i < threads r -> nth_error (p r) (tm_pc t r i) = Some a -> act_role a = Some r ->
    is_aw a = false -> lead_only a = false \/ i = 0 -> tact t r i a = Some t' -> ctstep threads p t t'
| CTSkip : forall t r i a, i < threads r -> nth_error (p r) (tm_pc t r i) = Some a -> lead_only a = true -> i <> 0 ->
    ctstep threads p t (with_pc t (next_pc t r i))
| CTBar : forall t b ps n, ps <> [] ->
    (forall r i, In r ps -> i < threads r -> nth_error (p r) (tm_pc t r i) = Some (ActBarSync b ps n)) ->
    ctstep threads p t (with_pc t (fun r i => if nat_in_list r ps then S (tm_pc t r i) else tm_pc t r i))
| CTCluster : forall t ps n, ps <> [] ->
    (forall r i, In r ps -> i < threads r -> nth_error (p r) (tm_pc t r i) = Some (ActClusterSync ps n)) ->
    ctstep threads p t (with_pc t (fun r i => if nat_in_list r ps then S (tm_pc t r i) else tm_pc t r i))
| CTWarp : forall t r w m, 32 * w + 32 <= threads r ->
    (forall j, j < 32 -> nth_error (p r) (tm_pc t r (32 * w + j)) = Some (ActMbarArriveWarps r m) /\
                         tm_pc t r (32 * w + j) = tm_pc t r (32 * w)) ->
    ctstep threads p t (tput t (warp_pc t r w) m (S (tm_arr t m)) (tm_tx t m) (tm_fly t m))
| CTLand : forall t m k x, tm_fly t m = S k -> tm_tx t m = S x -> ctstep threads p t (tput t (tm_pc t) m (tm_arr t m) x k).
Inductive ctreach (threads : role_id -> nat) (p : role_progs) : tstate -> Prop :=
| CTReach0 : ctreach threads p tstate0
| CTReachS : forall t t', ctreach threads p t -> ctstep threads p t t' -> ctreach threads p t'.

(** In every interleaving of the cluster's threads, an arrival (warp-lead arrivals included) or TMA issue lands in the
    phase the run gave it, and a wait passes no earlier than the phase the run gave it: [phase_sound] for
    [cluster_phased]. Proved in analyses/staged/ClusterPhaseSound.v ([cluster_phase_sound_holds]). *)
Definition cluster_phase_sound : Prop :=
  forall n slots threads p tr, let st0 := init_epoch_state n slots threads in
  cluster_phased_run st0 p tr ->
  forall t r i a m, ctreach threads p t -> i < threads r -> nth_error (p r) (tm_pc t r i) = Some a ->
  lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
  match a with
  | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
  | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
  end.

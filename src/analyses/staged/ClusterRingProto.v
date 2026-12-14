(** * #1702 Part 2: prototype of the 2-CTA multicast ring over the epoch machine (KCert #1702)

    A 2-CTA cluster is ONE [epoch_state] with doubled ids (decision D1): CTA [k]'s roles are [2k] (producer) and
    [2k+1] (consumer), its slots [k * nS + x] and its mbarriers [k * nM + x].  The ring is Wide-style: per stage [s]
    each CTA loads its own A tile (local TMA) and its half [k] of B by multicast, written as two adjacent
    [ActMbarTmaIssue] legs (one on each CTA's full mbarrier).  Consumers read with [ld.shared] (generic reads), fence
    (Option A shape), arrive role-wide on their own empty mbarrier and then, warp-lead after [bar.warp.sync] (D2),
    on the peer's empty mbarrier ([ActMbarArriveWarps]).  D3 ([.release.cta] remote arrive, [.acquire.cluster]
    producer wait) has no counterpart in the machine: scopes are not modelled, the remote arrive joins the role's
    whole clock (see the report).

    The file:
    - [cmoves gate]: the moves of a launch; [gate = false] gives exactly the [bridge_ready] moves, [gate = true] the
      moves of [cluster_ready], whose TMA-complete rule also needs [0 < mb_pending_tx] (as [TLand] in
      PtxMbarPhases.v needs [tm_tx t m = S x]).
    - [refute] / [crefute]: a checked trace to a [StepErr] move: the launch is not [bridge_safe] / [cluster_safe].
    - [xsearch]: an exhaustive search of the reachable states with a visited set.  Its result is computed evidence
      only: the visited set merges states with the same finite projection ([skey]), and no lemma shows that the
      projection determines the future ([canon] is also unproved).  Refutations, in contrast, are proofs: [refute_sound]
      ([~ bridge_safe]) and [crefute_sound] ([~ cluster_safe]) replay the trace the search returns.

    Definitions and examples only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia PArith NArith.
From Stdlib Require Import FSets.FMapPositive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases.
From Kcert.Spec.target Require Export PtxClusterSched.
From Kcert.Analyses.staged Require Import MbarPhaseSound.
Import ListNotations.

(** The cluster schedule relation (Q2 option a) is [cluster_ready] / [cluster_sched] / [cluster_safe] of
    spec/target/PtxClusterSched.v. *)

(** ** The moves of a launch *)
Definition is_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.
Definition at_cs (n : nat) (ps : list role_id) (l : list epoch_action) : bool :=
  match l with
  | ActClusterSync ps' n' :: _ => (n =? n') && (if list_eq_dec Nat.eq_dec ps ps' then true else false)
  | _ => false
  end.
Definition cmoves (gate : bool) (st : epoch_state) (ls : list (list epoch_action)) : list (epoch_action * list (list epoch_action)) :=
  flat_map (fun r => match nth r ls [] with
    | [] => []
    | ActBarSync b ps n :: _ =>
        if negb (is_nil ps) && (r =? hd 0 ps) && forallb (fun q => at_bar b n ps (nth q ls [])) ps
        then [(ActBarSync b ps n, drop_heads ps ls)] else []
    | ActClusterSync ps n :: _ =>
        if negb (is_nil ps) && (r =? hd 0 ps) && forallb (fun q => at_cs n ps (nth q ls [])) ps
        then [(ActClusterSync ps n, drop_heads ps ls)] else []
    | a :: _ => match act_role a with Some q => if q =? r then [(a, drop_heads [r] ls)] else [] | None => [] end
    end) (seq 0 (length ls)) ++
  flat_map (fun m => match es_mbars st m with
    | Some mb => if (mb_completed_tmas mb <? mb_issued_tmas mb) && (negb gate || (0 <? mb_pending_tx mb))
                 then [(ActMbarTmaComplete m, ls)] else []
    | None => [] end) (es_mbar_ids st).

Lemma bridge_sched_ext : forall st p tr st2 p2, bridge_sched st p tr st2 p2 -> forall q, (forall r, p r = q r) ->
  exists q2, bridge_sched st q tr st2 q2 /\ forall r, p2 r = q2 r.
Proof.
  induction 1 as [st p | st p a st1 p1 tr st2 p2 Hr Hs K IH]; intros q E.
  - exists q. split; [constructor|exact E].
  - destruct (ready_ext _ _ _ _ _ Hr E) as (q1 & R1 & E1). destruct (IH q1 E1) as (q2 & K2 & E2).
    exists q2. split; [econstructor; eauto|exact E2].
Qed.

(** Every move of [cmoves gate] is [bridge_ready]; with [gate = true] it is [cluster_ready]. *)
Lemma cmoves_ready : forall gate st ls a ls', In (a, ls') (cmoves gate st ls) ->
  exists p1, (if gate then cluster_ready st (progs_of_lists ls) a p1 else bridge_ready st (progs_of_lists ls) a p1) /\
             forall r, p1 r = progs_of_lists ls' r.
Proof.
  intros gate st ls a ls' I. unfold cmoves in I. apply in_app_iff in I as [I|I]; apply in_flat_map in I as (r & Ir & I).
  - destruct (nth r ls []) as [|a0 rest] eqn:E; [destruct I|].
    destruct a0;
      try (cbn [act_role] in I; match type of I with context [?x =? r] => destruct (Nat.eqb_spec x r) as [<-|] end;
           [|destruct I]; destruct I as [I|[]]; injection I as <- <-;
           eexists; split; [destruct gate; [apply CReadyRole|apply ReadyRole]; [exact E|reflexivity|exact E|reflexivity]|];
           intros q; unfold set_prog, progs_of_lists; rewrite nth_drop; unfold nat_in_list; cbn [existsb];
           match goal with |- context [q =? ?x] => destruct (Nat.eqb_spec q x) as [->|] end;
           [rewrite E; reflexivity|reflexivity]; fail);
      try (cbn in I; destruct I; fail).
    + (* bar.sync *)
      destruct (negb (is_nil participants) && (r =? hd 0 participants) && _) eqn:C; [|destruct I]. destruct I as [I|[]].
      injection I as <- <-. apply andb_prop in C as [C F]. apply andb_prop in C as [Ne _]. rewrite forallb_forall in F.
      assert (Ne' : participants <> []) by (destruct participants; [discriminate|congruence]).
      assert (H : forall q, In q participants -> exists rest0, progs_of_lists ls q = ActBarSync b participants threads :: rest0).
      { intros q Q. specialize (F q Q). unfold progs_of_lists, at_bar in *. destruct (nth q ls []) as [|y rest'] eqn:Y; [discriminate|].
        destruct y; try discriminate. apply andb_prop in F as [F P]. apply andb_prop in F as [B N].
        apply Nat.eqb_eq in B, N. destruct (list_eq_dec Nat.eq_dec participants participants0); [|discriminate]. subst. eauto. }
      exists (pass_barrier (progs_of_lists ls) participants). split.
      * destruct gate; [apply CReadyBar|apply ReadyBar]; assumption.
      * intros q. unfold pass_barrier, progs_of_lists. rewrite nth_drop. reflexivity.
    + (* the cluster barrier *)
      destruct (negb (is_nil participants) && (r =? hd 0 participants) && _) eqn:C; [|destruct I]. destruct I as [I|[]].
      injection I as <- <-. apply andb_prop in C as [C F]. apply andb_prop in C as [Ne _]. rewrite forallb_forall in F.
      assert (Ne' : participants <> []) by (destruct participants; [discriminate|congruence]).
      assert (H : forall q, In q participants -> exists rest0, progs_of_lists ls q = ActClusterSync participants threads :: rest0).
      { intros q Q. specialize (F q Q). unfold progs_of_lists, at_cs in *. destruct (nth q ls []) as [|y rest'] eqn:Y; [discriminate|].
        destruct y; try discriminate. apply andb_prop in F as [N P].
        apply Nat.eqb_eq in N. destruct (list_eq_dec Nat.eq_dec participants participants0); [|discriminate]. subst. eauto. }
      exists (pass_barrier (progs_of_lists ls) participants). split.
      * destruct gate; [apply CReadyCluster|apply ReadyCluster]; assumption.
      * intros q. unfold pass_barrier, progs_of_lists. rewrite nth_drop. reflexivity.
  - destruct (es_mbars st r) as [mb|] eqn:M; [|destruct I]. destruct (_ && _) eqn:L; [|destruct I].
    destruct I as [I|[]]. injection I as <- <-. apply andb_prop in L as [L G]. apply Nat.ltb_lt in L.
    exists (progs_of_lists ls). split; [|reflexivity].
    destruct gate; [|eapply ReadyTma; eauto]. cbn [negb orb] in G. apply Nat.ltb_lt in G. eapply CReadyTma; eauto.
Qed.

(** ** Refutation by a checked trace: the trace is a list of indices into [cmoves false]. *)
Fixpoint replay (st : epoch_state) (ls : list (list epoch_action)) (tr : list nat)
  : option (epoch_state * list (list epoch_action)) :=
  match tr with
  | [] => Some (st, ls)
  | i :: tr' => match nth_error (cmoves false st ls) i with
                | Some (a, ls') => match epoch_step st a with Some st' => replay st' ls' tr' | None => None end
                | None => None
                end
  end.
Definition is_err (o : step_outcome) : bool := match o with StepErr => true | _ => false end.
Definition refute (st : epoch_state) (ls : list (list epoch_action)) (tr : list nat) : bool :=
  match replay st ls tr with
  | Some (st', ls') => existsb (fun x => is_err (epoch_step_outcome st' (fst x))) (cmoves false st' ls')
  | None => false
  end.

Lemma replay_sched : forall tr st ls st' ls', replay st ls tr = Some (st', ls') ->
  exists acts p', bridge_sched st (progs_of_lists ls) acts st' p' /\ forall r, p' r = progs_of_lists ls' r.
Proof.
  induction tr as [|i tr IH]; intros st ls st' ls' H; cbn [replay] in H.
  - injection H as <- <-. exists [], (progs_of_lists ls). split; [constructor|reflexivity].
  - destruct (nth_error (cmoves false st ls) i) as [[a l1]|] eqn:N; [|discriminate].
    destruct (epoch_step st a) as [st1|] eqn:S; [|discriminate].
    destruct (IH _ _ _ _ H) as (acts & p2 & K & E2).
    destruct (cmoves_ready false st ls a l1 (nth_error_In _ _ N)) as (p1 & R & E1).
    destruct (bridge_sched_ext _ _ _ _ _ K p1 (fun r => eq_sym (E1 r))) as (q2 & K2 & E3).
    exists (a :: acts), q2. split; [econstructor; eauto|]. intros r. rewrite <- E3. apply E2.
Qed.

Theorem refute_sound : forall st ls tr, refute st ls tr = true -> ~ bridge_safe st (progs_of_lists ls).
Proof.
  intros st ls tr H S. unfold refute in H. destruct (replay st ls tr) as [[st' ls']|] eqn:Rp; [|discriminate].
  apply existsb_exists in H as ([a l1] & I & Er). cbn [fst] in Er.
  destruct (replay_sched _ _ _ _ _ Rp) as (acts & p' & K & E).
  destruct (cmoves_ready false st' ls' a l1 I) as (p1 & R & _).
  destruct (ready_ext _ _ _ _ _ R (fun r => eq_sym (E r))) as (q1 & R1 & _).
  apply (S acts st' p' a q1 K R1). destruct (epoch_step_outcome st' a); [discriminate|discriminate|reflexivity].
Qed.

(** The same under [cluster_ready]: the trace indexes [cmoves true]; [crefute_sound] gives [~ cluster_safe]. *)
Fixpoint creplay (st : epoch_state) (ls : list (list epoch_action)) (tr : list nat)
  : option (epoch_state * list (list epoch_action)) :=
  match tr with
  | [] => Some (st, ls)
  | i :: tr' => match nth_error (cmoves true st ls) i with
                | Some (a, ls') => match epoch_step st a with Some st' => creplay st' ls' tr' | None => None end
                | None => None
                end
  end.
Definition crefute (st : epoch_state) (ls : list (list epoch_action)) (tr : list nat) : bool :=
  match creplay st ls tr with
  | Some (st', ls') => existsb (fun x => is_err (epoch_step_outcome st' (fst x))) (cmoves true st' ls')
  | None => false
  end.

Lemma cready_ext : forall st p a p1 q, cluster_ready st p a p1 -> (forall r, p r = q r) ->
  exists q1, cluster_ready st q a q1 /\ forall r, p1 r = q1 r.
Proof.
  intros st p a p1 q H E. destruct H as [r a rest Hp Ra | b ps n Ne Hps | ps n Ne Hps | m mb M Lt Pt].
  - exists (set_prog q r rest). split; [apply CReadyRole; [rewrite <- E; exact Hp|exact Ra]|].
    intros x. unfold set_prog. destruct (x =? r); auto.
  - exists (pass_barrier q ps). split; [apply CReadyBar; [exact Ne|intros x I; rewrite <- E; auto]|].
    intros x. unfold pass_barrier. rewrite E. reflexivity.
  - exists (pass_barrier q ps). split; [apply CReadyCluster; [exact Ne|intros x I; rewrite <- E; auto]|].
    intros x. unfold pass_barrier. rewrite E. reflexivity.
  - exists q. split; [eapply CReadyTma; eauto|exact E].
Qed.
Lemma cluster_sched_ext : forall st p tr st2 p2, cluster_sched st p tr st2 p2 -> forall q, (forall r, p r = q r) ->
  exists q2, cluster_sched st q tr st2 q2 /\ forall r, p2 r = q2 r.
Proof.
  induction 1 as [st p | st p a st1 p1 tr st2 p2 Hr Hs K IH]; intros q E.
  - exists q. split; [constructor|exact E].
  - destruct (cready_ext _ _ _ _ _ Hr E) as (q1 & R1 & E1). destruct (IH q1 E1) as (q2 & K2 & E2).
    exists q2. split; [econstructor; eauto|exact E2].
Qed.
Lemma creplay_sched : forall tr st ls st' ls', creplay st ls tr = Some (st', ls') ->
  exists acts p', cluster_sched st (progs_of_lists ls) acts st' p' /\ forall r, p' r = progs_of_lists ls' r.
Proof.
  induction tr as [|i tr IH]; intros st ls st' ls' H; cbn [creplay] in H.
  - injection H as <- <-. exists [], (progs_of_lists ls). split; [constructor|reflexivity].
  - destruct (nth_error (cmoves true st ls) i) as [[a l1]|] eqn:N; [|discriminate].
    destruct (epoch_step st a) as [st1|] eqn:S; [|discriminate].
    destruct (IH _ _ _ _ H) as (acts & p2 & K & E2).
    destruct (cmoves_ready true st ls a l1 (nth_error_In _ _ N)) as (p1 & R & E1).
    destruct (cluster_sched_ext _ _ _ _ _ K p1 (fun r => eq_sym (E1 r))) as (q2 & K2 & E3).
    exists (a :: acts), q2. split; [econstructor; eauto|]. intros r. rewrite <- E3. apply E2.
Qed.
Theorem crefute_sound : forall st ls tr, crefute st ls tr = true -> ~ cluster_safe st (progs_of_lists ls).
Proof.
  intros st ls tr H S. unfold crefute in H. destruct (creplay st ls tr) as [[st' ls']|] eqn:Rp; [|discriminate].
  apply existsb_exists in H as ([a l1] & I & Er). cbn [fst] in Er.
  destruct (creplay_sched _ _ _ _ _ Rp) as (acts & p' & K & E).
  destruct (cmoves_ready true st' ls' a l1 I) as (p1 & R & _).
  destruct (cready_ext _ _ _ _ _ R (fun r => eq_sym (E r))) as (q1 & R1 & _).
  apply (S acts st' p' a q1 K R1). destruct (epoch_step_outcome st' a); [discriminate|discriminate|reflexivity].
Qed.

(** ** The 2-CTA ring (D1 encoding) *)
Section Ring.
Variable ST : nat.        (* ring stages *)
Variable with_a : bool.   (* own A tile per stage, as Wide; [false]: multicast B only *)
Definition nS : nat := 3 * ST.   (* slots of one CTA: A s, B0 s, B1 s *)
Definition nM : nat := 2 * ST.   (* mbarriers of one CTA: full s, empty s *)
Definition prod (k : nat) : role_id := 2 * k.
Definition cons (k : nat) : role_id := 2 * k + 1.
Definition peer (k : nat) : nat := 1 - k.
Definition full (k s : nat) : mbar_id := k * nM + s.
Definition empty (k s : nat) : mbar_id := k * nM + ST + s.
Definition slotA (k s : nat) : slot_id := k * nS + s.
(** CTA [j]'s copy of half [h] of B. *)
Definition slotB (j h s : nat) : slot_id := j * nS + ST * (1 + h) + s.
Definition all_roles : list role_id := [0; 1; 2; 3].
Definition csync : epoch_action := ActClusterSync all_roles 512.
(** full: one arrival (the expect_tx); tokens: own A, own B half, the peer's B half. empty: 128 local + 4 remote warps. *)
Definition ntok : nat := if with_a then 3 else 2.
Definition empty_count : nat := 128 + 4.

(** Producer: wait empty, expect, issue A, then the multicast as two adjacent legs. [early]: the legs before the
    expect_tx (for a negative example). *)
Definition prod_gen (k g : nat) : list epoch_action :=
  let s := g mod ST in
  [ActMbarTryWait (prod k) (empty k s) (negb (Nat.odd (g / ST))) true;
   ActMbarExpectTx (prod k) (full k s) ntok true] ++
  (if with_a then [ActMbarTmaIssue (prod k) (full k s) [slotA k s]] else []) ++
  [ActMbarTmaIssue (prod k) (full k s) [slotB k k s];
   ActMbarTmaIssue (prod k) (full (peer k) s) [slotB (peer k) k s]].
(** Consumer: wait full, read, fence (Option A), local role-wide arrive, then the warp-lead remote arrive. *)
Definition cons_gen (k g : nat) : list epoch_action :=
  let s := g mod ST in
  [ActMbarTryWait (cons k) (full k s) (Nat.odd (g / ST)) false] ++
  (if with_a then [ActGenericRead (cons k) (slotA k s)] else []) ++
  [ActGenericRead (cons k) (slotB k 0 s); ActGenericRead (cons k) (slotB k 1 s);
   ActFenceProxyAsync (cons k) false;
   ActMbarArrive (cons k) (empty k s) 1 false;
   ActMbarArriveWarps (cons k) (empty (peer k) s)].
Definition prod_init (k : nat) : list epoch_action :=
  flat_map (fun s => [ActMbarInit (prod k) (full k s) 1; ActMbarInit (prod k) (empty k s) empty_count]) (seq 0 ST) ++
  [ActFenceMbarInit (prod k)].
Definition prod_list (k n : nat) : list epoch_action := prod_init k ++ csync :: flat_map (prod_gen k) (seq 0 n) ++ [csync].
Definition cons_list (k n : nat) : list epoch_action := csync :: flat_map (cons_gen k) (seq 0 n) ++ [csync].
Definition ring2 (n : nat) : list (list epoch_action) := [prod_list 0 n; cons_list 0 n; prod_list 1 n; cons_list 1 n].
Definition launch2 : epoch_state := init_epoch_state 4 (2 * nS) (fun _ => 128).
End Ring.

(** ** Exhaustive search with a visited set (computed evidence; see the header) *)
Definition vc_key (n : nat) (vc : vclock) : list nat := map vc (seq 0 (S n)).
Definition pairs_key (ps : list (nat * nat)) : list nat := flat_map (fun x => [fst x; snd x]) ps.
Definition owner_key (o : async_owner) : list nat :=
  match o with
  | OwnerNone => [0] | OwnerCpAsync r => [1; r] | OwnerTma m p => [2; m; p]
  | OwnerWgmma rds => 3 :: length rds :: pairs_key rds | OwnerBulkStore r => [4; r]
  | OwnerFlag fb => [5; fb_role fb; fb_gen fb; fb_stamp fb; length (fb_readers fb)] ++ pairs_key (fb_readers fb)
  end.
Definition proxy_key (p : proxy_vis) : nat := match p with VisNone => 0 | VisGeneric => 1 | VisAsync => 2 | VisBoth => 3 end.
Definition slot_key (sl : slot_record) : list nat :=
  (match sl_writer sl with None => [0] | Some (r, e) => [1; r; e] end) ++
  [length (sl_readers sl)] ++ pairs_key (sl_readers sl) ++ [proxy_key (sl_proxy sl)] ++ owner_key (sl_owner sl).
Definition lists_key (xs : list (list nat)) : list nat := flat_map (fun l => length l :: l) xs.
Definition role_key (n : nat) (rs : role_state) : list nat :=
  vc_key n (rs_vc rs) ++ lists_key (rs_cp_queue rs) ++ lists_key [rs_cp_pending rs] ++
  lists_key (map (fun g => wg_smem_slots g ++ [1000] ++ wg_regs g) (rs_wgmma_queue rs)) ++
  lists_key [rs_wgmma_pending_smem rs; rs_wgmma_pending_regs rs; rs_wgmma_touched_regs rs; rs_bulk_pending rs] ++
  lists_key (rs_bulk_queue rs).
Definition mbar_key (n : nat) (mb : mbar_record) : list nat :=
  [mb_init_arrivals mb; mb_init_role mb; if mb_fenced_init mb then 1 else 0; mb_phase mb; mb_arrived mb;
   mb_pending_tx mb; mb_issued_tmas mb; mb_completed_tmas mb] ++ vc_key n (mb_init_vc mb) ++ vc_key n (mb_phase_vc mb) ++
  lists_key [mb_phase_slots mb] ++
  flat_map (fun p => match mb_completed_vcs mb p with None => [0] | Some v => 1 :: vc_key n v end) (seq 0 (mb_phase mb)).
Definition skey (nm : nat) (st : epoch_state) (ls : list (list epoch_action)) : list nat :=
  let n := es_n_roles st in
  map (@length _) ls ++ flat_map (fun r => role_key n (es_roles st r)) (seq 0 (S n)) ++
  flat_map (fun s => slot_key (es_slots st s)) (seq 0 (es_n_slots st)) ++
  flat_map (fun m => match es_mbars st m with None => [0] | Some mb => 1 :: mbar_key n mb end) (seq 0 nm) ++
  flat_map (fun b => match es_bars st b with None => [0] | Some (ps, k) => [1; k] ++ lists_key [ps] end) (seq 0 16) ++
  lists_key (es_syncs st) ++ lists_key (map (fun '(r, s) => [r; s]) (es_unfenced st)).

(** The visited set: [2^20] buckets in a [PositiveMap], indexed by a 20-bit hash of the key ([N.land] keeps the
    arithmetic small, so the search needs no primitive integers or arrays). *)
Definition hash (k : list nat) : positive :=
  N.succ_pos (fold_left (fun h x => N.land (h * 31 + N.of_nat x) 1048575) k 7%N).
Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => (x =? y) && list_nat_eqb a' b' | _, _ => false end.
Definition seen_t := PositiveMap.t (list (list nat)).
Definition seen0 : seen_t := PositiveMap.empty _.
Definition seen_mem (k : list nat) (s : seen_t) : bool :=
  match PositiveMap.find (hash k) s with None => false | Some b => existsb (list_nat_eqb k) b end.
Definition seen_add (k : list nat) (s : seen_t) : seen_t :=
  let h := hash k in PositiveMap.add h (k :: match PositiveMap.find h s with None => [] | Some b => b end) s.

Inductive xres : Type :=
| XDone (states finished dead : nat)
| XErr (trace : list nat) (acts : list epoch_action) (bad : epoch_action) (states : nat)
| XFuel (states : nat).

Definition finished (st : epoch_state) (ls : list (list epoch_action)) : bool := forallb is_nil ls && quiet st.

(** Evaluation cost.  Clocks are closures ([vc_join], [vc_set]); after a few barriers a clock lookup re-evaluates a
    tree of joins, which is exponential in the number of syncs.  [canon] re-tabulates every function field over the
    indices the machine can touch (roles [0 .. n] with the environment role [n], slots [0 .. es_n_slots), the ids in
    [es_mbar_ids], completed phases [0 .. mb_phase), the 16 barrier ids) with the default elsewhere.  It is meant to be
    pointwise equal to the state (no lemma is proved; the search is evidence only). *)
Definition canon_vc (n : nat) (vc : vclock) : vclock := let t := map vc (seq 0 (S n)) in fun r => nth r t 0.
Definition canon_role (n : nat) (rs : role_state) : role_state :=
  mk_role_state (canon_vc n (rs_vc rs)) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs).
Definition canon_mb (n : nat) (mb : mbar_record) : mbar_record :=
  let cv := mb_completed_vcs mb in
  let t := map (fun q => option_map (canon_vc n) (cv q)) (seq 0 (mb_phase mb)) in
  mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (canon_vc n (mb_init_vc mb)) (mb_fenced_init mb) (mb_phase mb)
    (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb) (canon_vc n (mb_phase_vc mb))
    (mb_phase_slots mb) (fun q => nth q t None).
Fixpoint assoc_mb (m : mbar_id) (t : list (mbar_id * option mbar_record)) : option mbar_record :=
  match t with [] => None | (m', x) :: t' => if m =? m' then x else assoc_mb m t' end.
Definition canon (st : epoch_state) : epoch_state :=
  let n := es_n_roles st in
  let tr := map (fun r => canon_role n (es_roles st r)) (seq 0 (S n)) in
  let ts := map (es_slots st) (seq 0 (es_n_slots st)) in
  let tm := map (fun m => (m, option_map (canon_mb n) (es_mbars st m))) (es_mbar_ids st) in
  let tb := map (es_bars st) (seq 0 16) in
  mk_epoch_state n (es_n_slots st) (es_role_threads st)
    (fun r => nth r tr empty_role_state) (fun s => nth s ts empty_slot_record) (fun m => assoc_mb m tm)
    (es_mbar_ids st) (fun b => nth b tb None) (es_syncs st) (es_unfenced st).

(** Depth-first; a todo item carries its trace (indices into [cmoves gate], for [refute] when [gate = false]) and its
    actions.  [finished]: every list done and no TMA in flight; [dead]: not finished and no move can run. *)
Fixpoint succs (st : epoch_state) (tr : list nat) (acts : list epoch_action)
    (l : list (epoch_action * list (list epoch_action))) (i : nat)
  : list (epoch_state * list (list epoch_action) * list nat * list epoch_action) :=
  match l with
  | [] => []
  | (a, ls') :: l' =>
      match epoch_step_outcome st a with
      | StepOk st' => (canon st', ls', i :: tr, a :: acts) :: succs st tr acts l' (S i)
      | _ => succs st tr acts l' (S i)
      end
  end.
Record xstate := mk_xstate {
  xs_todo : list (epoch_state * list (list epoch_action) * list nat * list epoch_action);
  xs_seen : seen_t; xs_n : nat; xs_fin : nat; xs_dead : nat; xs_res : option xres }.
(** One state of the search; the result, once found, stays. *)
Definition xstep (gate : bool) (nm : nat) (x : xstate) : xstate :=
  match xs_res x with
  | Some _ => x
  | None =>
      match xs_todo x with
      | [] => mk_xstate [] (xs_seen x) (xs_n x) (xs_fin x) (xs_dead x) (Some (XDone (xs_n x) (xs_fin x) (xs_dead x)))
      | (st, ls, tr, acts) :: rest =>
          let k := skey nm st ls in
          if seen_mem k (xs_seen x) then mk_xstate rest (xs_seen x) (xs_n x) (xs_fin x) (xs_dead x) None else
          let ms := cmoves gate st ls in
          match find (fun y => is_err (epoch_step_outcome st (fst y))) ms with
          | Some (a, _) => mk_xstate rest (xs_seen x) (S (xs_n x)) (xs_fin x) (xs_dead x) (Some (XErr (rev tr) (rev acts) a (S (xs_n x))))
          | None =>
              let nx := succs st tr acts ms 0 in
              let fs := finished st ls in
              mk_xstate (nx ++ rest) (seen_add k (xs_seen x)) (S (xs_n x))
                (if fs then S (xs_fin x) else xs_fin x) (if is_nil nx && negb fs then S (xs_dead x) else xs_dead x) None
          end
      end
  end.
(** [fuel] iterations ([Pos.iter] recurses only [log fuel] deep). *)
Definition xsearch (gate : bool) (nm : nat) (fuel : positive) (st : epoch_state) (ls : list (list epoch_action)) : xres :=
  let x := Pos.iter (xstep gate nm) (mk_xstate [(st, ls, [], [])] seen0 0 0 0 None) fuel in
  match xs_res x with Some r => r | None => XFuel (xs_n x) end.


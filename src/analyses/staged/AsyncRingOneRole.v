(** * The one-role cp.async ring: an abstract machine for the epoch monitor (KCert #1697, review 027)

    A one-role kernel (one role of 128 threads, [n] slots) whose actions are
    [cp.async] issues, commits and waits, generic reads, [gpu.barrier]
    ([ActBarSync 0 [0] 128]) and scalar register accesses.  For such a role
    the epoch monitor only needs, per slot, whether a copy is in flight and
    whether the slot was ever written: every clock comparison is between the
    role's own epochs, which never run ahead of its clock.  [astep] is that
    abstract machine, on finite data.  [ring_ok] is the invariant of the
    concrete [epoch_state] and [abs_rel] relates it to the abstract state;
    [astep_sim] proves that an abstract step is a concrete [epoch_step], and
    [arun_solo_ok] lifts it to the [solo_ok] of spec/target/PtxEpochBridge.v
    (every schedule of the one-role program is accepted, [solo_safe]).

    [ring_prog] is the role's list for a tile loop: a once-per-CTA store into the two slots no prologue window
    fills (stage [ns - 1] of each ring), with no barrier, then tiles that each restart the ring, with every prologue
    group full and every other group and trip count free (any branch or trip-count oracle).  [ring_prog_one_role]
    proves [bridge_safe /\ thread_settled] for it (review 027); [ring_tiles_drained] proves that after the
    initialisation and after every tile the whole [epoch_state] is [drained] (review 026 Q1): nothing in flight,
    every slot quiet and writable at the role's clock, no mbarrier, no wgmma group.  That is [ring_st0] up to the
    clocks, the barrier log [es_syncs] and the unfenced-read set [es_unfenced]: the log only records barriers, and the
    unfenced set holds role 0's read slots, which only a TMA issue consults (the ring issues none, and nothing but a
    [fence.proxy.async] clears it).  [barrier_needed] and [wait_needed] (review 027 Q4) show on concrete programs that
    deleting any barrier but the last leaves the list unsettled, and deleting or under-waiting any [wait_group] but the
    last drain makes the monitor reach an error. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncEpochBridge.
Import ListNotations.

Section OneRole.
(** [n] ring slots [0 .. n-1]; slot [n], when [n < m], is the vote bank of a block vote (#1706 Wave 1: the guarded
    kernel's [|x| < 2^54] vote, AsyncVoteFlag.v); [m] slots in all; one role of [T] threads. *)
Variable n m T : nat.
Hypothesis HT : layout_okb 1 (fun _ => T) = true.
Hypothesis Hnm : n <= m.

Definition ring_st0g : epoch_state := init_epoch_state 1 m (fun _ => T).

Notation rs0 st := (es_roles st 0).
Definition inflight (st : epoch_state) : list slot_id := concat (rs_cp_queue (rs0 st)) ++ rs_cp_pending (rs0 st).

Record ring_ok (st : epoch_state) : Prop := {
  ro_nr : es_n_roles st = 1;
  ro_ns : es_n_slots st = m;
  ro_th : forall r, es_role_threads st r = T;
  ro_mb : forall m, es_mbars st m = None;
  ro_bar : forall b, es_bars st b = None \/ es_bars st b = Some ([0], T);
  ro_wq : rs_wgmma_queue (rs0 st) = [];
  ro_wr : rs_wgmma_pending_regs (rs0 st) = [];
  ro_nd : NoDup (inflight st);
  ro_in : forall s, In s (inflight st) -> sl_owner (es_slots st s) = OwnerCpAsync 0;
  ro_out : forall s, s <> n -> ~ In s (inflight st) -> sl_owner (es_slots st s) = OwnerNone /\
             (sl_writer (es_slots st s) <> None -> proxy_generic_ok (sl_proxy (es_slots st s)) = true);
  ro_w : forall s r e, sl_writer (es_slots st s) = Some (r, e) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  ro_r : forall s r e, In (r, e) (sl_readers (es_slots st s)) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  ro_inl : forall s, In s (inflight st) -> s < n;
  ro_v : forall fb, sl_owner (es_slots st n) = OwnerFlag fb -> fb_role fb = 0 /\ fb_stamp fb <= length (es_syncs st) /\
           (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st))
}.

Lemma ring_ok_init : ring_ok ring_st0g.
Proof.
  constructor; cbn; try reflexivity; try (intros; reflexivity); try (intros; left; reflexivity).
  - intros s [].
  - intros s _ _. split; [reflexivity|]. intros H. contradiction H; reflexivity.
  - intros s r e H. discriminate.
  - intros s r e [].
  - intros s [].
  - intros fb H. discriminate.
Qed.

(** ** The abstract machine *)
(** [av]: the vote bank, untouched or holding evaluation [g], with [sy]: a barrier since its store, and [rd]: a read of
    it since the last barrier. *)
Record astate : Type := mk_astate { aq : list (list slot_id); ap : list slot_id; aav : list bool;
  av : option (nat * bool * bool) }.

Definition ainf (a : astate) : list slot_id := concat (aq a) ++ ap a.

Fixpoint set_av (l : list bool) (s : nat) : list bool :=
  match l, s with
  | [], _ => []
  | _ :: t, 0 => true :: t
  | b :: t, S s' => b :: set_av t s'
  end.

Definition vbar (v : option (nat * bool * bool)) : option (nat * bool * bool) :=
  match v with Some (g, _, _) => Some (g, true, false) | None => None end.

Definition astep (a : astate) (act : epoch_action) : option astate :=
  match act with
  | ActCpAsyncIssue 0 s =>
      if (s <? n) && negb (nat_in_list s (ainf a)) then Some (mk_astate (aq a) (s :: ap a) (aav a) (av a)) else None
  | ActGenericWrite 0 s =>
      if (s <? n) && negb (nat_in_list s (ainf a)) then Some (mk_astate (aq a) (ap a) (set_av (aav a) s) (av a)) else None
  | ActCpAsyncCommit 0 => Some (mk_astate (aq a ++ [ap a]) [] (aav a) (av a))
  | ActCpAsyncWait 0 k =>
      let rn := length (aq a) - k in
      Some (mk_astate (skipn rn (aq a)) (ap a) (fold_left set_av (concat (firstn rn (aq a))) (aav a)) (av a))
  | ActGenericRead 0 s =>
      if (s <? n) && negb (nat_in_list s (ainf a)) && nth s (aav a) false then Some a else None
  | ActBarSync b ps t =>
      if Nat.eqb b 0 && (match ps with [0] => true | _ => false end) && Nat.eqb t T
      then Some (mk_astate (aq a) (ap a) (aav a) (vbar (av a))) else None
  | ActScalarRegRead 0 _ | ActScalarRegWrite 0 _ => Some a
  (* the block vote of evaluation [gen] on bank [n]: a store once every read of the bank's previous evaluation is
     barrier-ordered before it, a read once a barrier follows the store *)
  | ActVoteStore 0 s warps gen false =>
      if Nat.eqb s n && (n <? m) && Nat.eqb (warps * 32) T &&
         (match av a with None => true | Some (g, _, rd) => (g <? gen) && negb rd end)
      then Some (mk_astate (aq a) (ap a) (aav a) (Some (gen, false, false))) else None
  | ActVoteRead 0 s warps gen =>
      if Nat.eqb s n && (n <? m) && Nat.eqb (warps * 32) T then
        match av a with
        | Some (g, true, _) => if Nat.eqb g gen then Some (mk_astate (aq a) (ap a) (aav a) (Some (g, true, true))) else None
        | _ => None
        end
      else None
  | _ => None
  end.

Fixpoint arun (a : astate) (l : list epoch_action) : option astate :=
  match l with
  | [] => Some a
  | x :: rest => match astep a x with Some a' => arun a' rest | None => None end
  end.

Definition a0 : astate := mk_astate [] [] (repeat false n) None.

(** The vote bank as in AsyncWgmmaOneRole.v: untouched, or the flag bank of evaluation [g]. *)
Definition vrel (st : epoch_state) (v : option (nat * bool * bool)) : Prop :=
  match v with
  | None => sl_owner (es_slots st n) = OwnerNone /\ sl_writer (es_slots st n) = None /\ sl_readers (es_slots st n) = []
  | Some (g, sy, rd) =>
      exists fb, sl_owner (es_slots st n) = OwnerFlag fb /\ fb_gen fb = g /\
        sl_writer (es_slots st n) = None /\ sl_readers (es_slots st n) = [] /\
        (sy = true -> synced_since (es_syncs st) (fb_stamp fb) 0 0 = true) /\
        (rd = false -> forall rr k, In (rr, k) (fb_readers fb) -> synced_since (es_syncs st) k 0 0 = true)
  end.

Definition abs_rel (st : epoch_state) (a : astate) : Prop :=
  rs_cp_queue (rs0 st) = aq a /\ rs_cp_pending (rs0 st) = ap a /\
  (forall s, s < n -> nth s (aav a) false = true -> sl_writer (es_slots st s) <> None) /\ vrel st (av a).

Lemma vrel_frame : forall st st' v, es_slots st' n = es_slots st n -> es_syncs st' = es_syncs st -> vrel st v -> vrel st' v.
Proof. intros st st' [[[g sy] rd]|] Hs Hy H; cbn in H |- *; rewrite Hs, ?Hy; exact H. Qed.

Lemma abs_rel_init : abs_rel ring_st0g a0.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|cbn; repeat split].
  intros s _ H. exfalso. cbn in H.
  revert s H. generalize n. intros n0. induction n0 as [|k IH]; intros [|s] H; cbn in H; try discriminate. exact (IH s H).
Qed.

(** ** Facts used by the simulation *)
Lemma act_wf_ring : forall st a, ring_ok st -> act_shape_ok st a = true -> act_wf st a = true.
Proof.
  intros st a H Hs. unfold act_wf, roles_layout_ok. rewrite Hs, andb_true_r.
  rewrite (ro_nr _ H). unfold layout_okb in HT |- *. cbn in HT |- *. rewrite (ro_th _ H 0). exact HT.
Qed.

Lemma nth_set_av : forall l s t, nth t (set_av l s) false = true <-> nth t l false = true \/ (t = s /\ s < length l).
Proof. clear HT Hnm.
  induction l as [|b l IH]; intros s t.
  - destruct t; cbn; (split; [intros H; discriminate|intros [H|[_ H]]; [discriminate|lia]]).
  - destruct s as [|s]; destruct t as [|t]; cbn.
    + split; [intros _; right; split; [reflexivity|lia]|intros _; reflexivity].
    + split; [intros H; left; exact H|intros [H|[H1 _]]; [exact H|discriminate]].
    + split; [intros H; left; exact H|intros [H|[H1 _]]; [exact H|discriminate]].
    + rewrite IH. split; (intros [H|[H1 H2]]; [left; exact H|right; split; lia]).
Qed.

Lemma nth_fold_set_av : forall xs l t, nth t (fold_left set_av xs l) false = true ->
  nth t l false = true \/ In t xs.
Proof. clear HT Hnm.
  induction xs as [|x xs IH]; cbn; intros l t H; [left; exact H|].
  destruct (IH _ _ H) as [H1|H1]; [|right; right; exact H1].
  apply nth_set_av in H1 as [H1|[-> _]]; [left; exact H1|right; left; reflexivity].
Qed.

Lemma nat_in_list_false : forall x xs, nat_in_list x xs = false -> ~ In x xs.
Proof. clear HT Hnm. intros x xs H Hin. apply nat_in_list_true_iff in Hin. congruence. Qed.

(** The retirement fold of [ActCpAsyncWait]. *)
Definition retire_f (r : role_id) (still : list slot_id) (e : nat) (acc : epoch_state) (s : slot_id) : epoch_state :=
  if nat_in_list s still then acc
  else match sl_owner (es_slots acc s) with
       | OwnerCpAsync r' => if Nat.eqb r' r then upd_slot acc s (mk_slot_record (Some (r, e)) [] VisGeneric OwnerNone) else acc
       | _ => acc
       end.

Lemma retire_fold_frame : forall r still e xs acc,
  let st' := fold_left (retire_f r still e) xs acc in
  es_n_roles st' = es_n_roles acc /\ es_n_slots st' = es_n_slots acc /\ es_role_threads st' = es_role_threads acc /\
  es_roles st' = es_roles acc /\ es_mbars st' = es_mbars acc /\ es_bars st' = es_bars acc /\
  es_syncs st' = es_syncs acc /\ es_unfenced st' = es_unfenced acc /\ es_mbar_ids st' = es_mbar_ids acc.
Proof. clear HT Hnm.
  intros r still e xs. induction xs as [|x xs IH]; intros acc; cbn; [repeat split|].
  destruct (IH (retire_f r still e acc x)) as (A & B & C & D & E & F & G & H & I).
  unfold retire_f in *. destruct (nat_in_list x still); [repeat split; assumption|].
  destruct (sl_owner (es_slots acc x)) as [|r0|? ?|?|?|?]; try (repeat split; assumption).
  destruct (Nat.eqb r0 r); repeat split; assumption.
Qed.

Lemma retire_fold_slot : forall r still e xs acc s,
  NoDup xs ->
  es_slots (fold_left (retire_f r still e) xs acc) s =
  if nat_in_list s xs && negb (nat_in_list s still) &&
     (match sl_owner (es_slots acc s) with OwnerCpAsync r' => Nat.eqb r' r | _ => false end)
  then mk_slot_record (Some (r, e)) [] VisGeneric OwnerNone else es_slots acc s.
Proof. clear HT Hnm.
  intros r still e xs. induction xs as [|x xs IH]; intros acc s Hnd; cbn; [reflexivity|].
  inversion Hnd as [|? ? Hx Hnd']; subst. rewrite (IH _ s Hnd').
  unfold retire_f. destruct (Nat.eqb s x) eqn:Esx.
  - apply Nat.eqb_eq in Esx. subst x.
    assert (Hn : nat_in_list s xs = false) by (destruct (nat_in_list s xs) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]).
    rewrite Hn. cbn.
    destruct (nat_in_list s still) eqn:Es; cbn; [reflexivity|].
    destruct (sl_owner (es_slots acc s)) as [|r0|? ?|?|?|?] eqn:Eo; cbn; try reflexivity; try (rewrite Eo; reflexivity).
    destruct (Nat.eqb r0 r) eqn:Er; cbn.
    + cbn; rewrite ?Nat.eqb_refl; reflexivity.
    + rewrite ?Eo, ?Er; reflexivity.
  - cbn. destruct (nat_in_list x still); [reflexivity|].
    destruct (sl_owner (es_slots acc x)) as [|r0|? ?|?|?|?]; try reflexivity.
    destruct (Nat.eqb r0 r); [|reflexivity].
    cbn; rewrite ?Esx; reflexivity.
Qed.

Lemma nodup_app_disj : forall (l1 l2 : list nat) x, NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof. clear HT Hnm.
  induction l1 as [|y l1 IH]; cbn; intros l2 x H Hin Hin2; [contradiction|].
  inversion H as [|? ? Hy Hnd]; subst. destruct Hin as [->|Hin].
  - apply Hy. apply in_or_app. right. exact Hin2.
  - exact (IH _ _ Hnd Hin Hin2).
Qed.

Lemma pair_add_bound : forall ps e B, (forall x y, In (x, y) ps -> x = 0 /\ y <= B) -> e <= B ->
  forall x y, In (x, y) (epoch_pair_add 0 e ps) -> x = 0 /\ y <= B.
Proof. clear HT Hnm.
  induction ps as [|[r' e'] ps IH]; cbn; intros e B Hps He x y Hin.
  - destruct Hin as [Hin|[]]. inversion Hin; subst. split; [reflexivity|exact He].
  - destruct (Nat.eqb r' 0) eqn:Er.
    + destruct Hin as [Hin|Hin].
      * inversion Hin; subst. split; [reflexivity|]. destruct (Hps r' e' (or_introl eq_refl)) as [_ H1]. lia.
      * exact (Hps x y (or_intror Hin)).
    + destruct Hin as [Hin|Hin].
      * inversion Hin; subst. exact (Hps x y (or_introl eq_refl)).
      * exact (IH e B (fun x y H => Hps x y (or_intror H)) He x y Hin).
Qed.

Lemma shape_role0 : forall st, ring_ok st -> role_ok st 0 = true.
Proof. intros st H. unfold role_ok. rewrite (ro_nr _ H). reflexivity. Qed.

Lemma shape_slot : forall st s, ring_ok st -> s < n -> slot_ok st s = true.
Proof. intros st s H Hs. unfold slot_ok. rewrite (ro_ns _ H). apply Nat.ltb_lt. lia. Qed.

Lemma reg_free : forall st reg, ring_ok st -> reg_in_flight (rs0 st) reg = false.
Proof. intros st reg H. unfold reg_in_flight. rewrite (ro_wq _ H), (ro_wr _ H). reflexivity. Qed.

Ltac ring_wf H := apply act_wf_ring; [exact H|]; unfold act_shape_ok, role_ok, slot_ok;
  rewrite (ro_nr _ H); try rewrite (ro_ns _ H); cbn; first [reflexivity | apply Nat.ltb_lt; lia].
Ltac ring_wf_rw H := unfold epoch_step;
  match goal with |- context [act_wf ?s ?x] => replace (act_wf s x) with true by (symmetry; ring_wf H) end.

Lemma neq_n : forall s, s < n -> Nat.eqb n s = false.
Proof. intros s Hs. apply Nat.eqb_neq. lia. Qed.

Lemma inl_cons : forall st s l, ring_ok st -> s < n -> (forall t, In t l -> In t (inflight st)) ->
  forall t, In t (s :: l) -> t < n.
Proof. intros st s l H Hs Hl t [<-|Ht]; [exact Hs|exact (ro_inl _ H t (Hl t Ht))]. Qed.

(** *** Issue *)
Lemma sim_issue : forall st a s, ring_ok st -> abs_rel st a -> s < n -> ~ In s (ainf a) ->
  exists st', epoch_step st (ActCpAsyncIssue 0 s) = Some st' /\ ring_ok st' /\
              abs_rel st' (mk_astate (aq a) (s :: ap a) (aav a) (av a)).
Proof.
  intros st a s H [Hq [Hp [Hav Hv]]] Hs Hni.
  assert (Hni' : ~ In s (inflight st)) by (unfold inflight; rewrite Hq, Hp; exact Hni).
  destruct (ro_out _ H s ltac:(lia) Hni') as [Ho _].
  assert (Hwr : slot_writable_by (rs_vc (rs0 st)) (es_slots st s) = true).
  { unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before. rewrite Ho. cbn.
    apply andb_true_intro. split.
    - destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew; [|reflexivity].
      destruct (ro_w _ H _ _ _ Ew) as [-> He]. apply Nat.leb_le. exact He.
    - apply forallb_forall. intros [r e] Hin. destruct (ro_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He. }
  eexists. split.
  { ring_wf_rw H.
    cbn [epoch_step_core]. rewrite Hwr. reflexivity. }
  split.
  - constructor; cbn.
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + unfold inflight. cbn. apply (Permutation_NoDup (Permutation_middle _ _ _)).
      constructor; [exact Hni'|exact (ro_nd _ H)].
    + intros t Ht. unfold inflight in Ht. cbn in Ht. destruct (Nat.eqb t s) eqn:E; [reflexivity|].
      apply (ro_in _ H). unfold inflight. apply in_app_or in Ht as [Ht|[Ht|Ht]]; apply in_or_app; auto.
      apply Nat.eqb_neq in E. congruence.
    + intros t Htn Ht. unfold inflight in Ht. cbn in Ht. destruct (Nat.eqb t s) eqn:E.
      { exfalso. apply Ht. apply Nat.eqb_eq in E. subst. apply in_or_app. right. left. reflexivity. }
      apply (ro_out _ H t Htn). unfold inflight. intros Ht'. apply Ht. apply in_app_or in Ht' as [Ht'|Ht']; apply in_or_app; auto.
      right. right. exact Ht'.
    + intros t r e Hw. destruct (Nat.eqb t s) eqn:E; cbn in Hw; [apply Nat.eqb_eq in E; subst|]; exact (ro_w _ H _ _ _ Hw).
    + intros t r e Hr. destruct (Nat.eqb t s) eqn:E; cbn in Hr; [apply Nat.eqb_eq in E; subst|]; exact (ro_r _ H _ _ _ Hr).
    + intros t Ht. unfold inflight in Ht. cbn in Ht. apply in_app_or in Ht as [Ht|[<-|Ht]]; [|exact Hs|];
        apply (ro_inl _ H); unfold inflight; apply in_or_app; [left|right]; exact Ht.
    + rewrite (neq_n s Hs). exact (ro_v _ H).
  - split; [cbn; exact Hq|]. split; [cbn; rewrite Hp; reflexivity|]. split.
    + intros t Htn Ht. cbn. destruct (Nat.eqb t s) eqn:E; cbn; [apply Nat.eqb_eq in E; subst|]; exact (Hav _ Htn Ht).
    + apply (vrel_frame st); [cbn; rewrite (neq_n s Hs); reflexivity|reflexivity|exact Hv].
Qed.

(** *** Generic write (the once-per-CTA initialisation of a slot) *)
Lemma sim_write : forall st a s, ring_ok st -> abs_rel st a -> s < n -> ~ In s (ainf a) ->
  exists st', epoch_step st (ActGenericWrite 0 s) = Some st' /\ ring_ok st' /\
              abs_rel st' (mk_astate (aq a) (ap a) (set_av (aav a) s) (av a)).
Proof.
  intros st a s H [Hq [Hp [Hav Hv]]] Hs Hni.
  assert (Hni' : ~ In s (inflight st)) by (unfold inflight; rewrite Hq, Hp; exact Hni).
  destruct (ro_out _ H s ltac:(lia) Hni') as [Ho _].
  assert (Hwr : slot_writable_by (rs_vc (rs0 st)) (es_slots st s) = true).
  { unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before. rewrite Ho. cbn.
    apply andb_true_intro. split.
    - destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew; [|reflexivity].
      destruct (ro_w _ H _ _ _ Ew) as [-> He]. apply Nat.leb_le. exact He.
    - apply forallb_forall. intros [r e] Hin. destruct (ro_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He. }
  eexists. split.
  { ring_wf_rw H. cbn [epoch_step_core]. rewrite Hwr. reflexivity. }
  split.
  - constructor; cbn.
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + exact (ro_nd _ H).
    + intros t Ht. destruct (Nat.eqb t s) eqn:E; cbn; [apply Nat.eqb_eq in E; subst; contradiction|].
      exact (ro_in _ H t Ht).
    + intros t Htn Ht. destruct (Nat.eqb t s) eqn:E; cbn; [split; [reflexivity|intros _; reflexivity]|exact (ro_out _ H t Htn Ht)].
    + intros t r e Hw. destruct (Nat.eqb t s) eqn:E; cbn in Hw.
      * inversion Hw; subst. split; [reflexivity|lia].
      * destruct (ro_w _ H _ _ _ Hw) as [-> He]. split; [reflexivity|lia].
    + intros t r e Hr. destruct (Nat.eqb t s) eqn:E; cbn in Hr; [destruct Hr|].
      destruct (ro_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
    + exact (ro_inl _ H).
    + rewrite (neq_n s Hs). exact (ro_v _ H).
  - split; [cbn; exact Hq|]. split; [cbn; exact Hp|]. split.
    + intros t Htn Ht. cbn. apply nth_set_av in Ht as [Ht|[-> _]].
      * destruct (Nat.eqb t s); cbn; [discriminate|exact (Hav _ Htn Ht)].
      * rewrite Nat.eqb_refl. discriminate.
    + apply (vrel_frame st); [cbn; rewrite (neq_n s Hs); reflexivity|reflexivity|exact Hv].
Qed.

(** *** Commit *)
Lemma sim_commit : forall st a, ring_ok st -> abs_rel st a ->
  exists st', epoch_step st (ActCpAsyncCommit 0) = Some st' /\ ring_ok st' /\
              abs_rel st' (mk_astate (aq a ++ [ap a]) [] (aav a) (av a)).
Proof.
  intros st a H [Hq [Hp [Hav Hv]]]. eexists. split.
  { ring_wf_rw H.
    reflexivity. }
  assert (Hinf : forall t, In t (concat (rs_cp_queue (rs0 st) ++ [rs_cp_pending (rs0 st)]) ++ []) <-> In t (inflight st)).
  { intros t. rewrite app_nil_r, concat_app. cbn. rewrite app_nil_r. reflexivity. }
  split.
  - constructor; cbn.
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + unfold inflight. cbn. rewrite app_nil_r, concat_app. cbn. rewrite app_nil_r. exact (ro_nd _ H).
    + intros t Ht. apply (ro_in _ H). apply Hinf. exact Ht.
    + intros t Htn Ht. apply (ro_out _ H t Htn). rewrite <- Hinf. exact Ht.
    + exact (ro_w _ H).
    + exact (ro_r _ H).
    + intros t Ht. apply (ro_inl _ H). apply Hinf. exact Ht.
    + exact (ro_v _ H).
  - split; [cbn; rewrite Hq, Hp; reflexivity|]. split; [reflexivity|]. split; [exact Hav|exact Hv].
Qed.

(** *** Wait *)
Lemma retire_cases : forall st still e R t, NoDup R -> (forall t, In t R -> ~ In t still) ->
  (forall t, In t R -> sl_owner (es_slots st t) = OwnerCpAsync 0) ->
  (In t R -> es_slots (fold_left (retire_f 0 still e) R st) t = mk_slot_record (Some (0, e)) [] VisGeneric OwnerNone) /\
  (~ In t R -> es_slots (fold_left (retire_f 0 still e) R st) t = es_slots st t).
Proof. clear HT Hnm.
  intros st still e R t Hnd Hdis Ho. rewrite (retire_fold_slot 0 still e R st t Hnd). split; intros Ht.
  - assert (E1 : nat_in_list t R = true) by (apply nat_in_list_true_iff; exact Ht).
    assert (E2 : nat_in_list t still = false).
    { destruct (nat_in_list t still) eqn:E; [|reflexivity]. apply nat_in_list_true_iff in E. exfalso. exact (Hdis t Ht E). }
    rewrite E1, E2, (Ho t Ht). reflexivity.
  - assert (E1 : nat_in_list t R = false).
    { destruct (nat_in_list t R) eqn:E; [|reflexivity]. apply nat_in_list_true_iff in E. contradiction. }
    rewrite E1. reflexivity.
Qed.

Lemma sim_wait : forall st a k, ring_ok st -> abs_rel st a ->
  exists st', epoch_step st (ActCpAsyncWait 0 k) = Some st' /\ ring_ok st' /\
    abs_rel st' (mk_astate (skipn (length (aq a) - k) (aq a)) (ap a)
                   (fold_left set_av (concat (firstn (length (aq a) - k) (aq a))) (aav a)) (av a)).
Proof.
  intros st a k H [Hq [Hp [Hav Hv]]].
  set (q := rs_cp_queue (rs0 st)) in *. set (p := rs_cp_pending (rs0 st)) in *.
  set (rn := length q - k). set (R := concat (firstn rn q)). set (K := skipn rn q).
  set (still := p ++ concat K). set (vc := rs_vc (rs0 st)).
  set (rs' := mk_role_state (vc_inc 0 vc) K p (rs_wgmma_queue (rs0 st)) (rs_wgmma_pending_smem (rs0 st))
                (rs_wgmma_pending_regs (rs0 st)) (rs_wgmma_touched_regs (rs0 st)) (rs_bulk_queue (rs0 st)) (rs_bulk_pending (rs0 st))).
  set (st1 := upd_role st 0 rs').
  exists (fold_left (retire_f 0 still (S (vc 0))) R st1). split.
  { ring_wf_rw H.
    reflexivity. }
  assert (Hsplit : inflight st = R ++ (concat K ++ p)).
  { unfold inflight. fold q p. unfold R, K. rewrite app_assoc, <- concat_app, firstn_skipn. reflexivity. }
  pose proof (ro_nd _ H) as Hnd. rewrite Hsplit in Hnd.
  assert (HndR : NoDup R) by exact (NoDup_app_remove_r _ _ Hnd).
  assert (HndK : NoDup (concat K ++ p)) by exact (NoDup_app_remove_l _ _ Hnd).
  assert (Hdis : forall t, In t R -> ~ In t still).
  { intros t Ht Hs. apply (nodup_app_disj _ _ t Hnd Ht). unfold still in Hs.
    apply in_app_or in Hs as [Hs|Hs]; apply in_or_app; auto. }
  assert (Hown : forall t, In t R -> sl_owner (es_slots st1 t) = OwnerCpAsync 0).
  { intros t Ht. cbn. apply (ro_in _ H). rewrite Hsplit. apply in_or_app. left. exact Ht. }
  pose proof (retire_fold_frame 0 still (S (vc 0)) R st1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
  set (st' := fold_left (retire_f 0 still (S (vc 0))) R st1) in *.
  assert (Hr0 : rs0 st' = rs') by (rewrite F4; cbn; reflexivity).
  assert (Hslot : forall t, (In t R -> es_slots st' t = mk_slot_record (Some (0, S (vc 0))) [] VisGeneric OwnerNone) /\
                           (~ In t R -> es_slots st' t = es_slots st t)).
  { intros t. exact (retire_cases st1 still (S (vc 0)) R t HndR Hdis Hown). }
  assert (Hinf' : inflight st' = concat K ++ p) by (unfold inflight; rewrite Hr0; reflexivity).
  assert (Hvc : rs_vc (rs0 st') 0 = S (vc 0)) by (rewrite Hr0; cbn; reflexivity).
  assert (HnnR : ~ In n R).
  { intros HR. assert (Hl : n < n); [|lia]. apply (ro_inl _ H). rewrite Hsplit. apply in_or_app. left. exact HR. }
  assert (Hsn : es_slots st' n = es_slots st n) by exact (proj2 (Hslot n) HnnR).
  assert (Hsy : es_syncs st' = es_syncs st) by (rewrite F7; reflexivity).
  split.
  - constructor.
    + rewrite F1. exact (ro_nr _ H).
    + rewrite F2. exact (ro_ns _ H).
    + rewrite F3. exact (ro_th _ H).
    + rewrite F5. exact (ro_mb _ H).
    + rewrite F6. exact (ro_bar _ H).
    + rewrite Hr0. exact (ro_wq _ H).
    + rewrite Hr0. exact (ro_wr _ H).
    + rewrite Hinf'. exact HndK.
    + intros t Ht. rewrite Hinf' in Ht.
      assert (HnR : ~ In t R) by (intros HR; exact (nodup_app_disj _ _ t Hnd HR Ht)).
      rewrite (proj2 (Hslot t) HnR). apply (ro_in _ H). rewrite Hsplit. apply in_or_app. right. exact Ht.
    + intros t Htn Ht. rewrite Hinf' in Ht. destruct (in_dec Nat.eq_dec t R) as [HR|HR].
      * rewrite (proj1 (Hslot t) HR). split; reflexivity.
      * rewrite (proj2 (Hslot t) HR). apply (ro_out _ H t Htn). rewrite Hsplit. intros Hin.
        apply in_app_or in Hin as [Hin|Hin]; contradiction.
    + intros t r e Hw. rewrite Hvc. destruct (in_dec Nat.eq_dec t R) as [HR|HR].
      * rewrite (proj1 (Hslot t) HR) in Hw. cbn in Hw. inversion Hw; subst. split; [reflexivity|lia].
      * rewrite (proj2 (Hslot t) HR) in Hw. destruct (ro_w _ H _ _ _ Hw) as [-> He]. split; [reflexivity|]. fold vc in He. lia.
    + intros t r e Hr. rewrite Hvc. destruct (in_dec Nat.eq_dec t R) as [HR|HR].
      * rewrite (proj1 (Hslot t) HR) in Hr. destruct Hr.
      * rewrite (proj2 (Hslot t) HR) in Hr. destruct (ro_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|]. fold vc in He. lia.
    + intros t Ht. rewrite Hinf' in Ht. apply (ro_inl _ H). rewrite Hsplit. apply in_or_app. right. exact Ht.
    + rewrite Hsn, Hsy. exact (ro_v _ H).
  - split; [rewrite Hr0; cbn; unfold K, rn; rewrite Hq; reflexivity|].
    split; [rewrite Hr0; cbn; exact Hp|]. split.
    + intros t Htn Ht. cbn in Ht. rewrite <- Hq in Ht. fold rn R in Ht. apply nth_fold_set_av in Ht as [Ht|Ht].
      * destruct (in_dec Nat.eq_dec t R) as [HR|HR].
        -- rewrite (proj1 (Hslot t) HR). discriminate.
        -- rewrite (proj2 (Hslot t) HR). exact (Hav _ Htn Ht).
      * rewrite (proj1 (Hslot t) Ht). discriminate.
    + exact (vrel_frame st st' _ Hsn Hsy Hv).
Qed.

(** *** Generic read *)
Lemma sim_read : forall st a s, ring_ok st -> abs_rel st a -> s < n -> ~ In s (ainf a) -> nth s (aav a) false = true ->
  exists st', epoch_step st (ActGenericRead 0 s) = Some st' /\ ring_ok st' /\ abs_rel st' a.
Proof.
  intros st a s H [Hq [Hp [Hav Hvr]]] Hs Hni Hv.
  assert (Hni' : ~ In s (inflight st)) by (unfold inflight; rewrite Hq, Hp; exact Hni).
  destruct (ro_out _ H s ltac:(lia) Hni') as [Ho Hpr].
  pose proof (Hav s Hs Hv) as Hw.
  destruct (sl_writer (es_slots st s)) as [[wr we]|] eqn:Ew; [|contradiction Hw; reflexivity].
  destruct (ro_w _ H _ _ _ Ew) as [-> Hwe].
  assert (Hok : proxy_generic_ok (sl_proxy (es_slots st s)) && slot_owner_allows_generic_read (sl_owner (es_slots st s)) &&
                slot_has_visible_writer (rs_vc (rs0 st)) (es_slots st s) = true).
  { rewrite (Hpr Hw), Ho. unfold slot_has_visible_writer. rewrite Ew. cbn. apply Nat.leb_le. exact Hwe. }
  eexists. split.
  { ring_wf_rw H.
    cbn [epoch_step_core]. rewrite Hok. reflexivity. }
  split.
  - constructor; cbn.
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + exact (ro_nd _ H).
    + intros t Ht. destruct (Nat.eqb t s) eqn:E; cbn; [apply Nat.eqb_eq in E; subst; contradiction|].
      exact (ro_in _ H t Ht).
    + intros t Htn Ht. destruct (Nat.eqb t s) eqn:E; cbn; [apply Nat.eqb_eq in E; subst|exact (ro_out _ H t Htn Ht)].
      split; [exact Ho|]. intros _. exact (Hpr Hw).
    + intros t r e Hw'. destruct (Nat.eqb t s) eqn:E; cbn in Hw'.
      * apply Nat.eqb_eq in E; subst. rewrite Ew in Hw'. inversion Hw'; subst. split; [reflexivity|lia].
      * destruct (ro_w _ H _ _ _ Hw') as [-> He]. split; [reflexivity|lia].
    + intros t r e Hr. destruct (Nat.eqb t s) eqn:E; cbn in Hr.
      * apply Nat.eqb_eq in E; subst. revert r e Hr. apply pair_add_bound; [|lia].
        intros x y Hin. destruct (ro_r _ H _ _ _ Hin) as [-> He]. split; [reflexivity|lia].
      * destruct (ro_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
    + exact (ro_inl _ H).
    + rewrite (neq_n s Hs). exact (ro_v _ H).
  - split; [cbn; exact Hq|]. split; [cbn; exact Hp|]. split.
    + intros t Htn Ht. cbn. destruct (Nat.eqb t s) eqn:E; cbn; [apply Nat.eqb_eq in E; subst; rewrite Ew; discriminate|].
      exact (Hav _ Htn Ht).
    + apply (vrel_frame st); [cbn; rewrite (neq_n s Hs); reflexivity|reflexivity|exact Hvr].
Qed.

(** *** Barrier *)
Lemma synced_head : forall log k, k <= length log -> synced_since ([0] :: log) k 0 0 = true.
Proof. clear HT Hnm.
  intros log k Hk. unfold synced_since.
  change (length ([0] :: log)) with (S (length log)).
  rewrite (Nat.sub_succ_l k (length log) Hk). reflexivity.
Qed.

Lemma sim_bar : forall st a, ring_ok st -> abs_rel st a ->
  exists st', epoch_step st (ActBarSync 0 [0] T) = Some st' /\ ring_ok st' /\
    abs_rel st' (mk_astate (aq a) (ap a) (aav a) (vbar (av a))).
Proof.
  intros st a H [Hq [Hp [Hav Hv]]].
  assert (Hwf : act_wf st (ActBarSync 0 [0] T) = true).
  { apply act_wf_ring; [exact H|]. unfold act_shape_ok, role_ok, role_threads_sum. cbn.
    rewrite (ro_nr _ H), (ro_th _ H 0), Nat.add_0_r, Nat.eqb_refl. reflexivity. }
  assert (Hb : bar_ok st 0 [0] T = true).
  { destruct (ro_bar _ H 0) as [E|E]; [apply bar_ok_fresh|apply bar_ok_bound_same]; exact E. }
  eexists. split.
  { unfold epoch_step. rewrite Hwf. cbn [epoch_step_core]. rewrite Hb. reflexivity. }
  assert (Hbb : forall b, es_bars (bar_bind st 0 [0] T) b = None \/ es_bars (bar_bind st 0 [0] T) b = Some ([0], T)).
  { intros b. rewrite bar_bind_bars. destruct (Nat.eqb b 0) eqn:E; [|exact (ro_bar _ H b)].
    apply Nat.eqb_eq in E; subst. destruct (ro_bar _ H 0) as [E|E]; rewrite E; right; reflexivity. }
  assert (Hsl : es_slots (bar_bind st 0 [0] T) = es_slots st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hro : es_roles (bar_bind st 0 [0] T) = es_roles st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hsy : es_syncs (bar_bind st 0 [0] T) = es_syncs st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hfr : es_n_roles (bar_bind st 0 [0] T) = es_n_roles st /\ es_n_slots (bar_bind st 0 [0] T) = es_n_slots st /\
                es_role_threads (bar_bind st 0 [0] T) = es_role_threads st /\ es_mbars (bar_bind st 0 [0] T) = es_mbars st)
    by (unfold bar_bind; destruct (es_bars st 0); repeat split).
  destruct Hfr as (F1 & F2 & F3 & F4).
  set (sb := bar_bind st 0 [0] T) in *. clearbody sb.
  cbn [bar_sync_apply fold_left log_sync upd_role es_roles es_slots es_n_roles es_n_slots es_role_threads es_mbars es_bars es_syncs Nat.eqb].
  rewrite Hro; rewrite ?Hsy.
  split.
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn.
    + rewrite F1. exact (ro_nr _ H).
    + rewrite F2. exact (ro_ns _ H).
    + rewrite F3. exact (ro_th _ H).
    + rewrite F4. exact (ro_mb _ H).
    + exact Hbb.
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + exact (ro_nd _ H).
    + rewrite Hsl. exact (ro_in _ H).
    + rewrite Hsl. exact (ro_out _ H).
    + rewrite Hsl. intros t r e Hw. destruct (ro_w _ H _ _ _ Hw) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + rewrite Hsl. intros t r e Hr. destruct (ro_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + exact (ro_inl _ H).
    + rewrite Hsl, ?Hsy. intros fb Hfb. destruct (ro_v _ H fb Hfb) as (A & B & C). split; [exact A|]. split; [lia|].
      intros rr k Hin. destruct (C rr k Hin). split; [assumption|lia].
  - split; [exact Hq|]. split; [exact Hp|]. unfold upd_role, log_sync. cbn. rewrite Hsl. split; [exact Hav|].
    destruct (av a) as [[[g sy] rd]|]; cbn in Hv |- *; rewrite ?Hsl; [|exact Hv].
    destruct Hv as (fb & Ho & Hg & Hw & Hr & _ & _). exists fb.
    destruct (ro_v _ H fb Ho) as (_ & Hst & Hrd).
    repeat split; try assumption.
    + intros _. apply synced_head. rewrite Hsy. exact Hst.
    + intros _ rr k Hin. apply synced_head. rewrite Hsy. exact (proj2 (Hrd rr k Hin)).
Qed.

(** *** Scalar registers *)
Lemma sim_sread : forall st a reg, ring_ok st -> abs_rel st a ->
  exists st', epoch_step st (ActScalarRegRead 0 reg) = Some st' /\ ring_ok st' /\ abs_rel st' a.
Proof.
  intros st a reg H Ha. exists st. split; [|split; assumption].
  ring_wf_rw H.
  cbn [epoch_step_core]. rewrite reg_free by exact H. reflexivity.
Qed.

Lemma sim_swrite : forall st a reg, ring_ok st -> abs_rel st a ->
  exists st', epoch_step st (ActScalarRegWrite 0 reg) = Some st' /\ ring_ok st' /\ abs_rel st' a.
Proof.
  intros st a reg H [Hq [Hp Hav]]. eexists. split.
  { ring_wf_rw H.
    cbn [epoch_step_core]. rewrite reg_free by exact H. reflexivity. }
  split.
  - constructor; cbn.
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + exact (ro_nd _ H).
    + exact (ro_in _ H).
    + exact (ro_out _ H).
    + exact (ro_w _ H).
    + exact (ro_r _ H).
    + exact (ro_inl _ H).
    + exact (ro_v _ H).
  - split; [exact Hq|]. split; [exact Hp|]. exact Hav.
Qed.

(** *** The vote bank *)
Lemma sim_vflag : forall st a fb v', ring_ok st -> abs_rel st a ->
  fb_role fb = 0 -> fb_stamp fb <= length (es_syncs st) ->
  (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st)) ->
  vrel (upd_slot st n (flag_slot fb)) v' ->
  ring_ok (upd_slot st n (flag_slot fb)) /\ abs_rel (upd_slot st n (flag_slot fb)) (mk_astate (aq a) (ap a) (aav a) v').
Proof.
  intros st a fb v' H [Hq [Hp [Hav _]]] Hr Hs Hrd Hv.
  assert (Hni : forall t, In t (inflight st) -> Nat.eqb t n = false).
  { intros t Ht. apply Nat.eqb_neq. pose proof (ro_inl _ H t Ht). lia. }
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_slot].
    + exact (ro_nr _ H).
    + exact (ro_ns _ H).
    + exact (ro_th _ H).
    + exact (ro_mb _ H).
    + exact (ro_bar _ H).
    + exact (ro_wq _ H).
    + exact (ro_wr _ H).
    + exact (ro_nd _ H).
    + intros t Ht. rewrite (Hni t Ht). exact (ro_in _ H t Ht).
    + intros t Htn Ht. destruct (Nat.eqb_spec t n); [contradiction|exact (ro_out _ H t Htn Ht)].
    + intros t r e Hw. destruct (Nat.eqb_spec t n); [discriminate|exact (ro_w _ H _ _ _ Hw)].
    + intros t r e Hrd'. destruct (Nat.eqb_spec t n); [destruct Hrd'|exact (ro_r _ H _ _ _ Hrd')].
    + exact (ro_inl _ H).
    + intros fb' Hfb. rewrite Nat.eqb_refl in Hfb. cbn in Hfb. injection Hfb as <-. auto.
  - split; [exact Hq|]. split; [exact Hp|]. split; [|exact Hv].
    intros t Htn Ht. cbn. destruct (Nat.eqb_spec t n); [lia|exact (Hav t Htn Ht)].
Qed.

Lemma sim_vstore : forall st a gen warps, ring_ok st -> abs_rel st a -> n < m -> warps * 32 = T ->
  match av a with None => true | Some (g, _, rd) => (g <? gen) && negb rd end = true ->
  exists st', epoch_step st (ActVoteStore 0 n warps gen false) = Some st' /\ ring_ok st' /\
              abs_rel st' (mk_astate (aq a) (ap a) (aav a) (Some (gen, false, false))).
Proof.
  intros st a gen warps H Ha Hnm' Hw Hc.
  assert (Hok : exists rds, vote_store_ok (es_syncs st) 0 gen (es_slots st n) = Some rds /\
                  forall rr k, In (rr, k) rds -> rr = 0 /\ k <= length (es_syncs st) /\ synced_since (es_syncs st) k 0 0 = true).
  { pose proof (proj2 (proj2 (proj2 Ha))) as Hv. destruct (av a) as [[[g sy] rd]|]; cbn in Hv.
    - apply andb_prop in Hc as [Hg Hrd]. apply negb_true_iff in Hrd. subst rd.
      destruct Hv as (fb & Ho & Hfg & _ & _ & _ & Hsync).
      destruct (ro_v _ H fb Ho) as (Hr & _ & Hb).
      exists (fb_readers fb). split.
      + unfold vote_store_ok. rewrite Ho, Hr, Hfg, Hg, Nat.eqb_refl. cbn [andb].
        replace (forallb _ (fb_readers fb)) with true; [reflexivity|]. symmetry.
        apply forallb_forall. intros [rr k] Hin. destruct (Hb rr k Hin) as [-> _]. exact (Hsync eq_refl 0 k Hin).
      + intros rr k Hin. destruct (Hb rr k Hin) as [-> Hk]. repeat split; [exact Hk|exact (Hsync eq_refl 0 k Hin)].
    - destruct Hv as (Ho & Hw' & Hr). exists []. split; [unfold vote_store_ok; rewrite Ho, Hw', Hr; reflexivity|intros rr k []]. }
  destruct Hok as (rds & Hst & Hrds).
  exists (upd_slot st n (flag_slot (mk_flag_bank 0 gen (length (es_syncs st)) rds))). split.
  { unfold epoch_step. replace (act_wf st (ActVoteStore 0 n warps gen false)) with true.
    2:{ symmetry. apply act_wf_ring; [exact H|]. cbn [act_shape_ok]. rewrite (shape_role0 _ H).
        unfold slot_ok. rewrite (ro_ns _ H), (ro_th _ H 0), <- Hw, Nat.eqb_refl.
        replace (n <? m) with true by (symmetry; apply Nat.ltb_lt; exact Hnm'). reflexivity. }
    cbn [epoch_step_core]. rewrite Hst. reflexivity. }
  apply sim_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption; try reflexivity.
  - intros rr k Hin. destruct (Hrds rr k Hin) as (A & B & _). auto.
  - cbn. rewrite Nat.eqb_refl. exists (mk_flag_bank 0 gen (length (es_syncs st)) rds). cbn.
    repeat split; try discriminate. intros _ rr k Hin. exact (proj2 (proj2 (Hrds rr k Hin))).
Qed.

Lemma sim_vread : forall st a g rd warps, ring_ok st -> abs_rel st a -> n < m -> warps * 32 = T ->
  av a = Some (g, true, rd) ->
  exists st', epoch_step st (ActVoteRead 0 n warps g) = Some st' /\ ring_ok st' /\
              abs_rel st' (mk_astate (aq a) (ap a) (aav a) (Some (g, true, true))).
Proof.
  intros st a g rd warps H Ha Hnm' Hw Ev. pose proof (proj2 (proj2 (proj2 Ha))) as Hv. rewrite Ev in Hv. cbn in Hv.
  destruct Hv as (fb & Ho & Hg & _ & _ & Hsy & _). specialize (Hsy eq_refl).
  destruct (ro_v _ H fb Ho) as (Hr & Hs & Hb).
  exists (upd_slot st n (flag_slot (mk_flag_bank (fb_role fb) (fb_gen fb) (fb_stamp fb) ((0, length (es_syncs st)) :: fb_readers fb)))).
  split.
  { unfold epoch_step. replace (act_wf st (ActVoteRead 0 n warps g)) with true.
    2:{ symmetry. apply act_wf_ring; [exact H|]. cbn [act_shape_ok]. rewrite (shape_role0 _ H).
        unfold slot_ok. rewrite (ro_ns _ H). apply Nat.ltb_lt. exact Hnm'. }
    cbn [epoch_step_core]. rewrite Ho, Hr, (ro_th _ H 0), Hg, <- Hw, Hsy, !Nat.eqb_refl. reflexivity. }
  apply sim_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption.
  - intros rr k [E|Hin]; [injection E as <- <-; split; [reflexivity|lia]|exact (Hb rr k Hin)].
  - cbn. rewrite Nat.eqb_refl. eexists. cbn. repeat split; try discriminate. exact Hg. intros _. exact Hsy.
Qed.


(** One abstract step is one accepted concrete step that keeps the invariant. *)
Theorem astep_sim : forall st a act a', ring_ok st -> abs_rel st a -> astep a act = Some a' ->
  exists st', epoch_step st act = Some st' /\ ring_ok st' /\ abs_rel st' a'.
Proof.
  intros st a act a' H Ha Hs.
  destruct act; cbn [astep] in Hs; try discriminate;
    try (destruct r as [|r]; [|discriminate]).
  - destruct ((s <? n) && negb (nat_in_list s (ainf a))) eqn:E; [|discriminate].
    injection Hs as <-. apply andb_prop in E as [Hn Hi].
    apply sim_write; try assumption; [apply Nat.ltb_lt; exact Hn|apply nat_in_list_false; apply negb_true_iff; exact Hi].
  - destruct ((s <? n) && negb (nat_in_list s (ainf a)) && nth s (aav a) false) eqn:E; [|discriminate].
    injection Hs as <-. apply andb_prop in E as [E Hv]. apply andb_prop in E as [Hn Hi].
    apply sim_read; try assumption; [apply Nat.ltb_lt; exact Hn|apply nat_in_list_false; apply negb_true_iff; exact Hi].
  - injection Hs as <-. apply sim_sread; assumption.
  - injection Hs as <-. apply sim_swrite; assumption.
  - destruct ((s <? n) && negb (nat_in_list s (ainf a))) eqn:E; [|discriminate].
    injection Hs as <-. apply andb_prop in E as [Hn Hi].
    apply sim_issue; try assumption; [apply Nat.ltb_lt; exact Hn|apply nat_in_list_false; apply negb_true_iff; exact Hi].
  - injection Hs as <-. apply sim_commit; assumption.
  - injection Hs as <-. apply sim_wait; assumption.
  - destruct b as [|b]; [|discriminate]. destruct participants as [|[|x] [|y l]]; cbn in Hs; try discriminate.
    destruct (Nat.eqb threads T) eqn:E; [|discriminate]. apply Nat.eqb_eq in E; subst.
    injection Hs as <-. apply sim_bar; assumption.
  - destruct elected; [discriminate|].
    match type of Hs with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    apply andb_prop in E as [E Hc]. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    apply Nat.eqb_eq in E1, E3. apply Nat.ltb_lt in E2. subst.
    injection Hs as <-. apply sim_vstore; assumption.
  - destruct (Nat.eqb s n && (n <? m) && Nat.eqb (warps * 32) T) eqn:E; [|discriminate].
    apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    apply Nat.eqb_eq in E1, E3. apply Nat.ltb_lt in E2. subst.
    destruct (av a) as [[[g [|]] rd]|] eqn:Ev; try discriminate.
    destruct (Nat.eqb_spec g gen); [subst|discriminate]. injection Hs as <-. apply (sim_vread _ _ _ rd); assumption.
Qed.

Lemma astep_role : forall a x a', astep a x = Some a' -> act_role x = Some 0 \/ exists b t, x = ActBarSync b [0] t.
Proof.
  intros a x a' Hs. destruct x; cbn [astep] in Hs; try discriminate;
    try (destruct r as [|r]; [left; reflexivity|discriminate]).
  destruct participants as [|[|x] [|y l]]; cbn in Hs; try (rewrite !andb_false_r in Hs); try discriminate.
  right. exists b, threads. reflexivity.
Qed.

(** Every abstract run is a [solo_ok] run of the monitor, hence [bridge_safe] for every schedule ([solo_safe]). *)
Theorem arun_solo_ok : forall l st a, ring_ok st -> abs_rel st a -> arun a l <> None -> solo_ok st l.
Proof.
  induction l as [|x l IH]; intros st a H Ha Hr; cbn.
  - split; [exact (ro_mb _ H)|exact I].
  - split; [exact (ro_mb _ H)|]. cbn in Hr. destruct (astep a x) as [a'|] eqn:Es; [|contradiction Hr; reflexivity].
    split; [exact (astep_role _ _ _ Es)|].
    destruct (astep_sim _ _ _ _ H Ha Es) as (st' & S' & H' & Ha'). exists st'. split; [exact S'|].
    exact (IH _ _ H' Ha' Hr).
Qed.

Lemma arun_sim : forall l st a a', ring_ok st -> abs_rel st a -> arun a l = Some a' ->
  exists st', run_actions st l = Some st' /\ ring_ok st' /\ abs_rel st' a'.
Proof.
  induction l as [|x l IH]; intros st a a' H Ha Hr; cbn in Hr |- *.
  - injection Hr as <-. exists st. split; [reflexivity|split; assumption].
  - destruct (astep a x) as [a1|] eqn:Es; [|discriminate].
    destruct (astep_sim _ _ _ _ H Ha Es) as (st1 & S1 & H1 & Ha1). rewrite S1. exact (IH _ _ _ H1 Ha1 Hr).
Qed.

(** A drained ring (review 026 Q1, the full [epoch_state]): nothing in flight, every slot quiet (no owner) and
    writable at the role's clock (its writer and readers ordered before it), no wgmma group or register pending, no
    mbarrier, and barrier 0 at most bound to the role's [T] threads.  This is [ring_st0g] up to the clocks, the
    barrier log [es_syncs], the unfenced-read set [es_unfenced] (which only a TMA issue consults) and the vote bank
    [n], which [ring_ok] keeps a flag bank of role 0 or untouched. *)
Definition drained (st : epoch_state) : Prop :=
  ring_ok st /\ inflight st = [] /\ rs_cp_queue (rs0 st) = [] /\ rs_cp_pending (rs0 st) = [] /\
  forall s, s <> n -> sl_owner (es_slots st s) = OwnerNone /\ slot_writable_by (rs_vc (rs0 st)) (es_slots st s) = true.

Lemma drained_of_abs : forall st a, ring_ok st -> abs_rel st a -> aq a = [] -> ap a = [] -> drained st.
Proof.
  intros st a H [Hq [Hp _]] Eq Ep. rewrite Eq in Hq. rewrite Ep in Hp.
  assert (Hi : inflight st = []) by (unfold inflight; rewrite Hq, Hp; reflexivity).
  split; [exact H|]. split; [exact Hi|]. split; [exact Hq|]. split; [exact Hp|].
  intros s Hsn. assert (Hn : ~ In s (inflight st)) by (rewrite Hi; intros []).
  destruct (ro_out _ H s Hsn Hn) as [Ho _]. split; [exact Ho|].
  unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before. rewrite Ho. cbn.
  apply andb_true_intro. split.
  - destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew; [|reflexivity].
    destruct (ro_w _ H _ _ _ Ew) as [-> He]. apply Nat.leb_le. exact He.
  - apply forallb_forall. intros [r e] Hin. destruct (ro_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He.
Qed.

Corollary arun_bridge_safe : forall l, arun a0 l <> None -> bridge_safe ring_st0g (solo l).
Proof. intros l Hr. apply solo_safe. exact (arun_solo_ok l _ _ ring_ok_init abs_rel_init Hr). Qed.

End OneRole.

(** The 128-thread ring of the composites without a vote: [n] slots, no vote bank. *)
Definition ring_st0 (n : nat) : epoch_state := ring_st0g n 128.

(** ** The ring program of one role: per-operand rings A and B of [ns] slots each

    Slot [sa j] of ring A and [sb j] of ring B hold k-window [j].  The program stores once per CTA into the two
    slots of stage [ns - 1] (one generic write each, no barrier: the prologue copies go to the other stages, and the
    prologue barrier orders the stores before any copy into or read of stage [ns - 1]) and then runs its tiles; every
    tile restarts the ring at window 0 (design (d)):

    - prologue: windows [0 .. ns-2], each a group of both its slots or a zero store into each of them and an empty
      group (so every slot has a writer before its first read, #1706 Wave 1), [wait_group (ns-2)], [gpu.barrier],
      then reads of window 0;
    - window [w]: reads of window [w], [wait_group (ns-3)], [gpu.barrier], the group of window [w + ns - 1], reads
      of window [w + 1];
    - the peeled last window [np]: its reads, [wait_group 0], the tile-end [gpu.barrier].

    The reads ([ldmatrix]) and register actions between them are any list whose reads are of the window's slots
    ([rd_ok]).  The trip count [np] and every group are free per tile, so the theorems below cover every branch and
    trip-count oracle.

    The slot arithmetic, the abstract invariant and the group, wait, read and settle lemmas hold for every depth
    [ns >= 1] (#1706 Wave 1); only this read-ahead schedule (the reads of window [w + 1] after the one barrier of
    window [w]) needs [3 <= ns], which its theorems take as a premise.  AsyncRingTrail.v proves the trailing-barrier
    schedule of the same ring for every [ns >= 1]. *)
Section RingProgram.
Variable ns : nat.
Hypothesis Hns : 0 < ns.
(** One role of [T] threads; [M] slots: the rings' [2 * ns], and the vote bank [2 * ns] when [2 * ns < M]. *)
Variable T M : nat.

Definition sa (j : nat) : slot_id := j mod ns.
Definition sb (j : nat) : slot_id := ns + j mod ns.
Definition rbar : epoch_action := ActBarSync 0 [0] T.

Definition rd_ok (j : nat) (x : epoch_action) : bool :=
  match x with
  | ActGenericRead 0 s => Nat.eqb s (sa j) || Nat.eqb s (sb j)
  | ActScalarRegRead 0 _ | ActScalarRegWrite 0 _ => true
  | _ => false
  end.

Definition g_ok (j : nat) (g : list slot_id) : Prop :=
  g = [] \/ g = [sa j] \/ g = [sb j] \/ g = [sa j; sb j] \/ g = [sb j; sa j].

Definition iss (g : list slot_id) : list epoch_action := map (ActCpAsyncIssue 0) g ++ [ActCpAsyncCommit 0].

(** Register actions of the role (the lowering of arithmetic, [extractvalue], address computations). *)
Definition is_sc (x : epoch_action) : bool :=
  match x with ActScalarRegRead 0 _ | ActScalarRegWrite 0 _ => true | _ => false end.

Definition issued (l : list epoch_action) : list slot_id :=
  flat_map (fun x => match x with ActCpAsyncIssue 0 s => [s] | _ => [] end) l.
Definition written (l : list epoch_action) : list slot_id :=
  flat_map (fun x => match x with ActGenericWrite 0 s => [s] | _ => [] end) l.

(** A group of window [j]: register actions and copies into the window's two slots, each slot at most once, then
    the commit.  Every branch of a printed issue block (full, partial, empty) is one. *)
Definition grp_ok (j : nat) (l : list epoch_action) : Prop :=
  exists b, l = b ++ [ActCpAsyncCommit 0] /\
    (forall x, In x b -> is_sc x = true \/ exists s, x = ActCpAsyncIssue 0 s /\ (s = sa j \/ s = sb j)) /\
    NoDup (issued b).

(** The once-per-CTA initialisation: register actions and one store into each slot of stage [ns - 1], the two
    slots no prologue window fills. *)
Definition init_ok (ini : list epoch_action) : Prop :=
  (forall x, In x ini -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s) /\ written ini = [ns - 1; 2 * ns - 1].

(** A prologue window past the trip count: a zero store into each of its two slots and an empty group, so every
    slot still has a writer before its first read. *)
Definition zgrp (j : nat) : list epoch_action := [ActGenericWrite 0 (sa j); ActGenericWrite 0 (sb j); ActCpAsyncCommit 0].

(** A prologue group of window [j]: a group that copies into both its slots, or register actions and [zgrp j]. *)
Definition pro_ok (j : nat) (l : list epoch_action) : Prop :=
  (grp_ok j l /\ In (sa j) (issued l) /\ In (sb j) (issued l)) \/ exists b, forallb is_sc b = true /\ l = b ++ zgrp j.

Record tile_ch : Type := mk_tile {
  tc_pro : nat -> list epoch_action;     (* group of prologue window [st] *)
  tc_r0 : list epoch_action;             (* reads of window 0 after the prologue barrier *)
  tc_np : nat;                           (* windows before the peeled one *)
  tc_g : nat -> list epoch_action;       (* group issued in window [w] (window [w + ns - 1]) *)
  tc_rw : nat -> list epoch_action;      (* reads of window [w] before its barrier *)
  tc_rn : nat -> list epoch_action;      (* reads of window [w + 1] after it *)
  tc_rp : list epoch_action;             (* reads of the peeled window [np] *)
  tc_ep : list epoch_action;             (* the epilogue's register actions, before the tile-end barrier *)
  tc_pre : nat -> bool                   (* true -> issue [tc_g] before [wait (ns - 2); rbar] *)
}.

Definition win_acts (t : tile_ch) (w : nat) : list epoch_action :=
  if tc_pre t w then
    tc_g t w ++ tc_rw t w ++ [ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_rn t w
  else
    tc_rw t w ++ [ActCpAsyncWait 0 (ns - 3); rbar] ++ tc_g t w ++ tc_rn t w.

Definition pro_acts (t : tile_ch) : list epoch_action :=
  flat_map (tc_pro t) (seq 0 (ns - 1)) ++ [ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_r0 t.

Definition tile_acts (t : tile_ch) : list epoch_action :=
  pro_acts t ++ flat_map (win_acts t) (seq 0 (tc_np t)) ++ tc_rp t ++ [ActCpAsyncWait 0 0] ++ tc_ep t ++ [rbar].

(** Epilogue SMEM reuse after [wait_group 0]: register actions, optionally followed by any number of
    [rbar ;; distinct slot writes < 2*ns ;; rbar ;; reads < 2*ns] passes (e.g. coalesced SMEM output
    transpose reusing the ring buffers with zero extra SMEM). *)
Definition ep_wr_ok (l : list epoch_action) : Prop :=
  (forall x, In x l -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s /\ s < 2 * ns) /\
  NoDup (written l).

Definition ep_rd_ok (l : list epoch_action) : Prop :=
  forallb (fun a => is_sc a || match a with ActGenericRead 0 s => s <? 2 * ns | _ => false end) l = true.

Inductive ep_ok : list epoch_action -> Prop :=
| EpSc : forall l, forallb is_sc l = true -> ep_ok l
| EpReuse : forall p wr rd,
    ep_ok p -> ep_wr_ok wr -> ep_rd_ok rd ->
    ep_ok (p ++ [rbar] ++ wr ++ [rbar] ++ rd).

Definition tile_ok (t : tile_ch) : Prop :=
  (forall st, st < ns - 1 -> pro_ok st (tc_pro t st)) /\
  forallb (rd_ok 0) (tc_r0 t) = true /\
  (forall w, grp_ok (w + ns - 1) (tc_g t w) /\ forallb (rd_ok w) (tc_rw t w) = true /\
             forallb (rd_ok (S w)) (tc_rn t w) = true) /\
  forallb (rd_ok (tc_np t)) (tc_rp t) = true /\ ep_ok (tc_ep t).

Definition ring_prog (ini : list epoch_action) (ts : list tile_ch) : list epoch_action :=
  ini ++ flat_map tile_acts ts.

(** *** Arithmetic of the slots *)
Lemma mod_off : forall w d, 0 < d < ns -> (w + d) mod ns <> w mod ns.
Proof.
  intros w d Hd E.
  pose proof (Nat.div_mod (w + d) ns ltac:(lia)) as A. pose proof (Nat.div_mod w ns ltac:(lia)) as B.
  rewrite E in A.
  destruct (Nat.le_gt_cases ((w + d) / ns) (w / ns)) as [L|L].
  - apply (Nat.mul_le_mono_l _ _ ns) in L. lia.
  - assert (L' : S (w / ns) <= (w + d) / ns) by lia. apply (Nat.mul_le_mono_l _ _ ns) in L'.
    rewrite Nat.mul_succ_r in L'. lia.
Qed.

Lemma sa_lt : forall j, sa j < 2 * ns.
Proof. intros j. unfold sa. pose proof (Nat.mod_upper_bound j ns ltac:(lia)). lia. Qed.
Lemma sb_lt : forall j, sb j < 2 * ns.
Proof. intros j. unfold sb. pose proof (Nat.mod_upper_bound j ns ltac:(lia)). lia. Qed.
Lemma sa_sb : forall i j, sa i <> sb j.
Proof. intros i j. unfold sa, sb. pose proof (Nat.mod_upper_bound i ns ltac:(lia)). lia. Qed.

Lemma slot_sep : forall j k s t, j < k < j + ns -> (s = sa j \/ s = sb j) -> (t = sa k \/ t = sb k) -> s <> t.
Proof.
  intros j k s t Hjk Hs Ht. pose proof (mod_off j (k - j) ltac:(lia)) as L0. replace (j + (k - j)) with k in L0 by lia.
  pose proof (sa_sb j k). pose proof (sa_sb k j). unfold sa, sb in *.
  destruct Hs as [->| ->]; destruct Ht as [->| ->]; lia.
Qed.

(** *** The abstract state of a ring between actions *)
Fixpoint gat (lo : nat) (Q : list (list slot_id)) : Prop :=
  match Q with
  | [] => True
  | g :: Q' => (forall s, In s g -> s = sa lo \/ s = sb lo) /\ gat (S lo) Q'
  end.

Lemma gat_in : forall Q lo s, gat lo Q -> In s (concat Q) -> exists i, i < length Q /\ (s = sa (lo + i) \/ s = sb (lo + i)).
Proof.
  induction Q as [|g Q IH]; cbn; intros lo s H Hin; [contradiction|].
  destruct H as [Hg HQ]. apply in_app_or in Hin as [Hin|Hin].
  - exists 0. rewrite Nat.add_0_r. split; [lia|exact (Hg s Hin)].
  - destruct (IH (S lo) s HQ Hin) as (i & Hi & Hs). exists (S i). split; [lia|]. rewrite Nat.add_succ_r. exact Hs.
Qed.

Lemma gat_app1 : forall Q lo g, gat lo Q -> (forall s, In s g -> s = sa (lo + length Q) \/ s = sb (lo + length Q)) ->
  gat lo (Q ++ [g]).
Proof.
  induction Q as [|h Q IH]; cbn; intros lo g H Hg.
  - rewrite Nat.add_0_r in Hg. split; [exact Hg|exact I].
  - destruct H as [Hh HQ]. split; [exact Hh|]. apply IH; [exact HQ|]. replace (S lo + length Q) with (lo + S (length Q)) by lia. exact Hg.
Qed.

Lemma gat_skipn : forall m Q lo, gat lo Q -> gat (lo + m) (skipn m Q).
Proof.
  induction m as [|m IH]; intros Q lo H; [rewrite Nat.add_0_r; exact H|].
  destruct Q as [|g Q]; [exact I|]. cbn. destruct H as [_ HQ]. replace (lo + S m) with (S lo + m) by lia. exact (IH Q (S lo) HQ).
Qed.

Lemma length_set_av : forall l s, length (set_av l s) = length l.
Proof. induction l as [|b l IH]; intros [|s]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma nth_fold_set_av_in : forall xs l t, nth t l false = true \/ (In t xs /\ t < length l) ->
  nth t (fold_left set_av xs l) false = true.
Proof.
  induction xs as [|x xs IH]; cbn; intros l t H; [destruct H as [H|[[] _]]; exact H|].
  apply IH. destruct H as [H|[[->|H] Hl]].
  - left. apply (proj2 (nth_set_av _ _ _)). left. exact H.
  - left. apply nth_set_av. right. split; [reflexivity|exact Hl].
  - right. rewrite length_set_av. split; assumption.
Qed.

Lemma length_fold_set_av : forall xs l, length (fold_left set_av xs l) = length l.
Proof. induction xs as [|x xs IH]; intros l; cbn; [reflexivity|]. rewrite IH. apply length_set_av. Qed.

(** Every slot is available (it has a writer), in flight ([Q]), or in [R]: a slot a later prologue group of the
    current tile fills (the first tile, whose slots of stages [0 .. ns-2] have no writer before its prologue). *)
Definition avok (R : slot_id -> Prop) (Q : list (list slot_id)) (av : list bool) : Prop :=
  length av = 2 * ns /\ forall s, s < 2 * ns -> nth s av false = true \/ In s (concat Q) \/ R s.
Definition ainvr (R : slot_id -> Prop) (lo : nat) (Q : list (list slot_id)) (a : astate) : Prop :=
  aq a = Q /\ ap a = [] /\ avok R Q (aav a) /\ gat lo Q.
Definition nor (_ : slot_id) : Prop := False.
Notation ainv := (ainvr nor).
(** The slots of the prologue windows [m .. ns-2]. *)
Definition pend (m : nat) (s : slot_id) : Prop := exists st, m <= st < ns - 1 /\ (s = sa st \/ s = sb st).

Lemma ainvr_weak : forall (R R' : slot_id -> Prop) lo Q a, (forall s, R s -> R' s) -> ainvr R lo Q a -> ainvr R' lo Q a.
Proof.
  intros R R' lo Q a HR (A & B & [L H] & G). split; [exact A|]. split; [exact B|]. split; [|exact G]. split; [exact L|].
  intros s Hs. destruct (H s Hs) as [X|[X|X]]; [left; exact X|right; left; exact X|right; right; exact (HR s X)].
Qed.

Lemma avok_app : forall R Q g av, avok R Q av -> avok R (Q ++ [g]) av.
Proof.
  intros R Q g av [L H]. split; [exact L|]. intros s Hs. destruct (H s Hs) as [A|[B|C]]; [left; exact A| |right; right; exact C].
  right. left. rewrite concat_app. apply in_or_app. left. exact B.
Qed.

Lemma arun_app : forall k k' T' xs ys a,
  arun k k' T' a (xs ++ ys) = match arun k k' T' a xs with Some a' => arun k k' T' a' ys | None => None end.
Proof.
  intros k k' T'. induction xs as [|x xs IH]; intros ys a; cbn; [reflexivity|].
  destruct (astep k k' T' a x); [apply IH|reflexivity].
Qed.

Lemma nth_repeat_true : forall m s, s < m -> nth s (repeat true m) false = true.
Proof. induction m as [|m IH]; intros [|s] Hs; cbn; try lia; try reflexivity; apply IH; lia. Qed.

Lemma set_av_repeat_true : forall m s, set_av (repeat true m) s = repeat true m.
Proof. induction m as [|m IH]; intros [|s]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma fold_set_av_true : forall xs m, fold_left set_av xs (repeat true m) = repeat true m.
Proof. induction xs as [|x xs IH]; intros m; cbn; [reflexivity|]. rewrite set_av_repeat_true. apply IH. Qed.

Lemma not_inflight {R : slot_id -> Prop} : forall lo Q a s, ainvr R lo Q a -> (forall i, i < length Q -> s <> sa (lo + i) /\ s <> sb (lo + i)) ->
  nat_in_list s (ainf a) = false.
Proof.
  intros lo Q a s (Hq & Hp & _ & Hg) Hs. destruct (nat_in_list s (ainf a)) eqn:E; [|reflexivity]. exfalso.
  apply nat_in_list_true_iff in E. unfold ainf in E. rewrite Hq, Hp, app_nil_r in E.
  destruct (gat_in Q lo s Hg E) as (i & Hi & [H1|H1]); destruct (Hs i Hi); contradiction.
Qed.

Lemma slot_cases : forall j x, rd_ok j (ActGenericRead 0 x) = true -> x = sa j \/ x = sb j.
Proof. intros j x Hx. cbn in Hx. apply orb_prop in Hx as [E|E]; apply Nat.eqb_eq in E; auto. Qed.

Lemma slot_lt : forall j x, (x = sa j \/ x = sb j) -> x < 2 * ns.
Proof. intros j x [->| ->]; auto using sa_lt, sb_lt. Qed.

(** Reads of window [j] while windows [j + 1 .. j + length Q] are in flight. *)
Lemma reads_run : forall rl j Q a, ainv (S j) Q a -> length Q < ns -> forallb (rd_ok j) rl = true -> arun (2 * ns) M T a rl = Some a.
Proof.
  induction rl as [|x rl IH]; intros j Q a Ha HQ Hr; [reflexivity|].
  cbn in Hr. apply andb_prop in Hr as [Hx Hr]. cbn [arun].
  assert (Hs : astep (2 * ns) M T a x = Some a).
  { destruct x; cbn in Hx; cbn [astep]; try discriminate; destruct r as [|r]; try discriminate; try reflexivity.
    assert (Hs : s = sa j \/ s = sb j) by (apply slot_cases; exact Hx).
    assert (Hni : nat_in_list s (ainf a) = false).
    { apply (not_inflight (S j) Q a s Ha). intros i Hi. split; apply (slot_sep j (S j + i) s); auto; lia. }
    pose proof (slot_lt j s Hs) as Hlt. rewrite Hni.
    destruct Ha as (Hq & Hp & [_ Hav] & _). destruct (Hav s Hlt) as [Ht|[Hin|[]]].
    - rewrite Ht. replace (s <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; exact Hlt). reflexivity.
    - exfalso. assert (E : nat_in_list s (ainf a) = true).
      { apply nat_in_list_true_iff. unfold ainf. rewrite Hq, Hp, app_nil_r. exact Hin. }
      congruence. }
  rewrite Hs. exact (IH j Q a Ha HQ Hr).
Qed.

Lemma sc_step : forall k k' T' a x, is_sc x = true -> astep k k' T' a x = Some a /\ (forall l, issued (x :: l) = issued l) /\
  (forall l, written (x :: l) = written l).
Proof. intros k k' T' a x H. destruct x; try discriminate; destruct r; try discriminate; repeat split; reflexivity. Qed.

Lemma in_issued : forall b s, In s (issued b) -> In (ActCpAsyncIssue 0 s) b.
Proof.
  induction b as [|x b IH]; cbn; intros s H; [contradiction|].
  apply in_app_or in H as [H|H]; [|right; exact (IH s H)].
  destruct x; try contradiction; destruct r; try contradiction. destruct H as [->|[]]. left. reflexivity.
Qed.

Lemma body_run : forall b a, (forall x, In x b -> is_sc x = true \/ exists s, x = ActCpAsyncIssue 0 s) ->
  NoDup (issued b) -> (forall s, In s (issued b) -> s < 2 * ns /\ ~ In s (ainf a)) ->
  arun (2 * ns) M T a b = Some (mk_astate (aq a) (rev (issued b) ++ ap a) (aav a) (av a)).
Proof.
  induction b as [|x b IH]; intros a Hb Hnd Hg; [destruct a; reflexivity|].
  destruct (Hb x (or_introl eq_refl)) as [Hx|(s & ->)].
  - destruct (sc_step (2 * ns) M T a x Hx) as (E & Ei & _). rewrite Ei in Hnd, Hg |- *. cbn [arun]. rewrite E.
    apply IH; [intros y Hy; exact (Hb y (or_intror Hy))|exact Hnd|exact Hg].
  - change (issued (ActCpAsyncIssue 0 s :: b)) with (s :: issued b) in Hnd, Hg |- *.
    inversion Hnd as [|? ? Hs Hnd']; subst. cbn [arun astep].
    destruct (Hg s (or_introl eq_refl)) as [Hlt Hni].
    replace ((s <? 2 * ns) && negb (nat_in_list s (ainf a))) with true.
    2:{ symmetry. apply andb_true_intro. split; [apply Nat.ltb_lt; exact Hlt|].
        destruct (nat_in_list s (ainf a)) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]. }
    rewrite IH; cbn.
    + rewrite <- app_assoc. reflexivity.
    + intros y Hy. exact (Hb y (or_intror Hy)).
    + exact Hnd'.
    + intros t Ht. destruct (Hg t (or_intror Ht)) as [H1 H2]. split; [exact H1|]. unfold ainf. cbn. intros Hin.
      apply in_app_or in Hin as [Hin|[->|Hin]]; [apply H2; apply in_or_app; left; exact Hin|contradiction|].
      apply H2. apply in_or_app. right. exact Hin.
Qed.

Lemma g_ok_parts : forall j g, g_ok j g -> NoDup g /\ forall s, In s g -> s = sa j \/ s = sb j.
Proof.
  intros j g Hg. pose proof (sa_sb j j).
  destruct Hg as [->|[->|[->|[->| ->]]]]; split; try (repeat constructor; cbn; intuition congruence);
    intros s Hs; cbn in Hs; intuition.
Qed.

Lemma issued_map : forall g, issued (map (ActCpAsyncIssue 0) g) = g.
Proof. induction g as [|x g IH]; [reflexivity|]. cbn [map]. change (x :: issued (map (ActCpAsyncIssue 0) g) = x :: g). rewrite IH. reflexivity. Qed.

Lemma iss_grp_ok : forall j g, g_ok j g -> grp_ok j (iss g).
Proof.
  intros j g Hg. destruct (g_ok_parts j g Hg) as [Hnd Hs]. exists (map (ActCpAsyncIssue 0) g). split; [reflexivity|].
  split; [|rewrite issued_map; exact Hnd]. intros x Hx. apply in_map_iff in Hx as (s & <- & Hx). right. exists s.
  split; [reflexivity|exact (Hs s Hx)].
Qed.

(** A group of window [lo + length Q] while windows [lo .. lo + length Q - 1] are in flight. *)
Lemma grp_run {R : slot_id -> Prop} : forall l lo Q a, ainvr R lo Q a -> length Q < ns -> grp_ok (lo + length Q) l ->
  exists a' g, arun (2 * ns) M T a l = Some a' /\ ainvr R lo (Q ++ [g]) a' /\ (forall s, In s (issued l) -> In s g).
Proof.
  intros l lo Q a Ha HQ (b & -> & Hb & Hnd).
  assert (Hsl : forall s, In s (issued b) -> s = sa (lo + length Q) \/ s = sb (lo + length Q)).
  { intros s Hs. destruct (Hb _ (in_issued b s Hs)) as [E|(s' & E & Hs')]; [discriminate E|injection E as <-; exact Hs']. }
  assert (Hfree : forall s, In s (issued b) -> s < 2 * ns /\ ~ In s (ainf a)).
  { intros s Hs. split; [exact (slot_lt _ s (Hsl s Hs))|]. intros Hin. apply nat_in_list_true_iff in Hin.
    rewrite (not_inflight lo Q a s Ha) in Hin; [discriminate|].
    intros i Hi. split; intros E; [apply (slot_sep (lo + i) (lo + length Q) (sa (lo + i)) s)|
                                   apply (slot_sep (lo + i) (lo + length Q) (sb (lo + i)) s)];
      auto; lia. }
  assert (Hb' : forall x, In x b -> is_sc x = true \/ exists s, x = ActCpAsyncIssue 0 s).
  { intros x Hx. destruct (Hb x Hx) as [H|(s & H & _)]; [left; exact H|right; exists s; exact H]. }
  destruct Ha as (Hq & Hp & Hav & Hgat).
  exists (mk_astate (Q ++ [rev (issued b)]) [] (aav a) (av a)), (rev (issued b)). split.
  - rewrite arun_app, body_run by (try assumption; split; assumption). cbn. rewrite Hp, app_nil_r, Hq. reflexivity.
  - split; [|intros s Hs; unfold issued in Hs; rewrite flat_map_app in Hs; cbn [flat_map] in Hs;
               rewrite !app_nil_r in Hs; apply -> in_rev; exact Hs].
    split; [reflexivity|]. split; [reflexivity|]. split; [apply avok_app; exact Hav|].
    apply gat_app1; [exact Hgat|]. intros s Hs. apply Hsl. apply in_rev. exact Hs.
Qed.

Lemma wait_run {R : slot_id -> Prop} : forall k lo Q a, ainvr R lo Q a ->
  exists a', arun (2 * ns) M T a [ActCpAsyncWait 0 k] = Some a' /\ ainvr R (lo + (length Q - k)) (skipn (length Q - k) Q) a'.
Proof.
  intros k lo Q a (Hq & Hp & [Hl Hav] & Hg). eexists. split; [reflexivity|].
  unfold ainvr. cbn [aq ap aav]. rewrite Hq, Hp. split; [reflexivity|]. split; [reflexivity|].
  split; [|apply gat_skipn; exact Hg]. split; [rewrite length_fold_set_av; exact Hl|].
  intros s Hs. destruct (Hav s Hs) as [A|[B|C]].
  - left. apply nth_fold_set_av_in. left. exact A.
  - rewrite <- (firstn_skipn (length Q - k) Q), concat_app in B. apply in_app_or in B as [B|B].
    + left. apply nth_fold_set_av_in. right. split; [exact B|rewrite Hl; exact Hs].
    + right. left. exact B.
  - right. right. exact C.
Qed.

Definition abar (a : astate) : astate := mk_astate (aq a) (ap a) (aav a) (vbar (av a)).

Lemma bar_run : forall a, arun (2 * ns) M T a [rbar] = Some (abar a).
Proof. intros a. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma scs_run : forall l a, forallb is_sc l = true -> arun (2 * ns) M T a l = Some a.
Proof.
  induction l as [|x l IH]; intros a H; [reflexivity|]. cbn in H. apply andb_prop in H as [Hx H].
  cbn [arun]. rewrite (proj1 (sc_step _ _ _ a x Hx)). exact (IH a H).
Qed.

(** *** One tile, from a drained ring to a drained ring *)
Ltac arun_step E := rewrite ?arun_app, E; cbv beta iota.

(** The zero group of prologue window [m]: its two slots become available. *)
Lemma zgrp_run : forall m Q a, m < ns - 1 -> ainvr (pend m) 0 Q a -> length Q = m ->
  exists a', arun (2 * ns) M T a (zgrp m) = Some a' /\ ainvr (pend (S m)) 0 (Q ++ [[]]) a'.
Proof.
  intros m Q a Hm Ha HL.
  assert (Hsep : forall s, (s = sa m \/ s = sb m) -> nat_in_list s (ainf a) = false).
  { intros s Hs. apply (not_inflight 0 Q a s Ha). intros i Hi. rewrite HL in Hi.
    split; intros E; [apply (slot_sep i m (sa i) s)|apply (slot_sep i m (sb i) s)]; auto; lia. }
  destruct Ha as (Hq & Hp & [Hl Hav] & Hg).
  assert (Hsb : nat_in_list (sb m) (concat (aq a) ++ ap a) = false) by exact (Hsep (sb m) (or_intror eq_refl)).
  eexists. split.
  - unfold zgrp. cbn [arun astep]. rewrite (Hsep (sa m) (or_introl eq_refl)).
    replace (sa m <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; apply sa_lt). cbn [andb negb].
    unfold ainf. cbn [aq ap]. rewrite Hsb.
    replace (sb m <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; apply sb_lt). cbn [andb negb]. reflexivity.
  - unfold ainvr, avok. cbn [aq ap aav]. split; [rewrite Hq, Hp; reflexivity|]. split; [reflexivity|].
    split; [|apply gat_app1; [exact Hg|intros s []]].
    split; [rewrite !length_set_av; exact Hl|].
    intros s Hs. destruct (Hav s Hs) as [A|[B|(st & Hst & Y)]].
    + left. apply nth_set_av. left. apply nth_set_av. left. exact A.
    + right. left. rewrite concat_app. apply in_or_app. left. exact B.
    + destruct (Nat.eq_dec st m) as [->|Hne].
      * left. destruct Y as [->| ->].
        -- apply nth_set_av. left. apply nth_set_av. right. split; [reflexivity|rewrite Hl; apply sa_lt].
        -- apply nth_set_av. right. split; [reflexivity|rewrite length_set_av, Hl; apply sb_lt].
      * right. right. exists st. split; [lia|exact Y].
Qed.

Lemma pro_issue_run : forall t m, m <= ns - 1 ->
  (forall st, st < ns - 1 -> pro_ok st (tc_pro t st)) ->
  forall a, ainvr (pend 0) 0 [] a ->
  exists a' Q, arun (2 * ns) M T a (flat_map (tc_pro t) (seq 0 m)) = Some a' /\ ainvr (pend m) 0 Q a' /\ length Q = m.
Proof.
  intros t m. induction m as [|m IH]; intros Hm Hg a Ha; [exists a, []; split; [reflexivity|split; [exact Ha|reflexivity]]|].
  destruct (IH ltac:(lia) Hg a Ha) as (a1 & Q & E1 & H1 & L1).
  destruct (Hg m ltac:(lia)) as [(Hgm & Fa & Fb)|Hz].
  2:{ destruct Hz as (b & Hb & Hz). destruct (zgrp_run m Q a1 ltac:(lia) H1 L1) as (a2 & E2 & H2). exists a2, (Q ++ [[]]).
      rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map Nat.add]. rewrite app_nil_r, Hz.
      rewrite arun_app, (scs_run b a1 Hb). cbv beta iota.
      split; [exact E2|]. split; [exact H2|rewrite length_app, L1; cbn; lia]. }
  destruct (grp_run (tc_pro t m) 0 Q a1 H1 ltac:(lia) ltac:(rewrite L1; exact Hgm)) as (a2 & g & E2 & H2 & Hin).
  exists a2, (Q ++ [g]). rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map]. rewrite app_nil_r.
  split; [exact E2|]. split; [|rewrite length_app, L1; cbn; lia].
  destruct H2 as (A & B & [C D] & G). split; [exact A|]. split; [exact B|]. split; [|exact G]. split; [exact C|].
  intros s Hs. destruct (D s Hs) as [X|[X|(st & Hst & Y)]]; [left; exact X|right; left; exact X|].
  destruct (Nat.eq_dec st m) as [->|Hne].
  - right. left. rewrite concat_app. apply in_or_app. right. cbn. rewrite app_nil_r.
    destruct Y as [->| ->]; [exact (Hin _ Fa)|exact (Hin _ Fb)].
  - right. right. exists st. split; [lia|exact Y].
Qed.

Lemma win_run : 3 <= ns -> forall t w Q a, tile_ok t -> ainv (S w) Q a -> length Q = ns - 2 ->
  exists a' Q', arun (2 * ns) M T a (win_acts t w) = Some a' /\ ainv (S (S w)) Q' a' /\ length Q' = ns - 2.
Proof. intros H3.
  intros t w Q a (_ & _ & Hw & _) Ha HL. destruct (Hw w) as (Hg & Hrw & Hrn).
  unfold win_acts. destruct (tc_pre t w).
  - destruct (grp_run (tc_g t w) (S w) Q a Ha ltac:(lia)) as (a1 & g & E1 & H1 & _).
    { rewrite HL. replace (S w + (ns - 2)) with (w + ns - 1) by lia. exact Hg. }
    assert (LQ1 : length (Q ++ [g]) = ns - 1) by (rewrite length_app, HL; cbn; lia).
    destruct (wait_run (ns - 2) (S w) (Q ++ [g]) a1 H1) as (a2 & E2 & H2).
    replace (length (Q ++ [g]) - (ns - 2)) with 1 in H2 by lia.
    assert (L2 : length (skipn 1 (Q ++ [g])) = ns - 2) by (rewrite length_skipn; lia).
    replace (S w + 1) with (S (S w)) in H2 by lia.
    exists (abar a2), (skipn 1 (Q ++ [g])).
    change ([ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_rn t w) with
           ([ActCpAsyncWait 0 (ns - 2)] ++ [rbar] ++ tc_rn t w).
    arun_step E1. rewrite arun_app, (reads_run _ w (Q ++ [g]) a1 H1 ltac:(lia) Hrw); cbv beta iota.
    arun_step E2. arun_step bar_run.
    split; [|split; [exact H2|exact L2]].
    apply (reads_run _ (S w) _ (abar a2) H2); [lia|exact Hrn].
  - rewrite arun_app, (reads_run _ w Q a Ha ltac:(lia) Hrw); cbv beta iota.
    destruct (wait_run (ns - 3) (S w) Q a Ha) as (a1 & E1 & H1).
    replace (length Q - (ns - 3)) with 1 in H1 by lia.
    assert (L1 : length (skipn 1 Q) = ns - 3) by (rewrite length_skipn; lia).
    destruct (grp_run (tc_g t w) (S w + 1) (skipn 1 Q) (abar a1) H1 ltac:(lia)) as (a2 & g & E2 & H2 & _).
    { rewrite L1. replace (S w + 1 + (ns - 3)) with (w + ns - 1) by lia. exact Hg. }
    replace (S w + 1) with (S (S w)) in H2 by lia.
    exists a2, (skipn 1 Q ++ [g]).
    change ([ActCpAsyncWait 0 (ns - 3); rbar] ++ tc_g t w ++ tc_rn t w) with
           ([ActCpAsyncWait 0 (ns - 3)] ++ [rbar] ++ tc_g t w ++ tc_rn t w).
    arun_step E1. arun_step bar_run. arun_step E2.
    split; [|split; [exact H2|rewrite length_app, L1; cbn; lia]].
    apply (reads_run _ (S w) _ a2 H2); [rewrite length_app, L1; cbn; lia|exact Hrn].
Qed.

Lemma wins_run : 3 <= ns -> forall t np Q a, tile_ok t -> ainv 1 Q a -> length Q = ns - 2 ->
  exists a' Q', arun (2 * ns) M T a (flat_map (win_acts t) (seq 0 np)) = Some a' /\ ainv (S np) Q' a' /\ length Q' = ns - 2.
Proof. intros H3.
  intros t np. induction np as [|np IH]; intros Q a Ht Ha HL; [exists a, Q; split; [reflexivity|split; assumption]|].
  destruct (IH Q a Ht Ha HL) as (a1 & Q1 & E1 & H1 & L1).
  destruct (win_run H3 t np Q1 a1 Ht H1 L1) as (a2 & Q2 & E2 & H2 & L2).
  exists a2, Q2. rewrite seq_S, flat_map_app, arun_app, E1; cbv beta iota. cbn [flat_map]. rewrite app_nil_r. split; [exact E2|].
  split; assumption.
Qed.

(** The tile up to its tile-end barrier. *)
Definition tile_body (t : tile_ch) : list epoch_action :=
  pro_acts t ++ flat_map (win_acts t) (seq 0 (tc_np t)) ++ tc_rp t ++ [ActCpAsyncWait 0 0] ++ tc_ep t.

Lemma tile_acts_body : forall t, tile_acts t = tile_body t ++ [rbar].
Proof. intros t. unfold tile_acts, tile_body. rewrite <- !app_assoc. reflexivity. Qed.

Lemma ep_set_av_id : forall l s, nth s l false = true -> set_av l s = l.
Proof.
  induction l as [|x l IH]; intros [|s] H; cbn in H |- *; try discriminate; [subst; reflexivity|f_equal; apply IH; exact H].
Qed.

Lemma ep_wr_run : forall wr a, ainv 0 [] a -> ep_wr_ok wr -> arun (2 * ns) M T a wr = Some a.
Proof.
  induction wr as [|x wr IH]; intros a Ha [Hx Hnd]; [reflexivity|].
  destruct (Hx x (or_introl eq_refl)) as [Hs|(s & -> & Hlt)].
  - destruct (sc_step (2 * ns) M T a x Hs) as (Es & _ & Ew). cbn [arun]. rewrite Es.
    apply IH; [exact Ha|split; [intros y Hy; exact (Hx y (or_intror Hy))|]].
    rewrite Ew in Hnd. exact Hnd.
  - destruct Ha as (Hq & Hp & [Hlen Havs] & _).
    assert (Hav : nth s (aav a) false = true) by (destruct (Havs s Hlt) as [Ht|[[]|[]]]; exact Ht).
    cbn [arun astep]. unfold ainf. rewrite Hq, Hp, (proj2 (Nat.ltb_lt _ _) Hlt). cbn [app nat_in_list negb andb].
    rewrite (ep_set_av_id _ _ Hav). destruct a as [aq0 ap0 aav0 av0]; cbn in *. subst aq0 ap0.
    apply IH; [split; [reflexivity|split; [reflexivity|split; [split; [exact Hlen|exact Havs]|exact I]]]|].
    split; [intros y Hy; exact (Hx y (or_intror Hy))|].
    change (written (ActGenericWrite 0 s :: wr)) with (s :: written wr) in Hnd. inversion Hnd; assumption.
Qed.

Lemma ep_rd_run : forall rd a, ainv 0 [] a -> ep_rd_ok rd -> arun (2 * ns) M T a rd = Some a.
Proof.
  induction rd as [|x rd IH]; intros a Ha Hrd; [reflexivity|].
  cbn in Hrd. apply andb_prop in Hrd as [Hx Hr].
  assert (Hs : astep (2 * ns) M T a x = Some a).
  { destruct (is_sc x) eqn:Esc; [destruct x; try discriminate; destruct r; try discriminate; reflexivity|].
    cbn in Hx. destruct x; try discriminate; destruct r; try discriminate.
    apply Nat.ltb_lt in Hx. destruct Ha as (Hq & Hp & [_ Havs] & _).
    assert (Hav : nth s (aav a) false = true) by (destruct (Havs s Hx) as [Ht|[[]|[]]]; exact Ht).
    cbn [astep]. unfold ainf. rewrite Hq, Hp, Hav. replace (s <? 2 * ns) with true by (symmetry; apply Nat.ltb_lt; exact Hx). reflexivity. }
  cbn [arun]. rewrite Hs. exact (IH a Ha Hr).
Qed.

Lemma ep_run : forall l a, ainv 0 [] a -> ep_ok l -> exists a', arun (2 * ns) M T a l = Some a' /\ ainv 0 [] a'.
Proof.
  intros l a Ha H. generalize dependent a. induction H as [l Hl|p wr rd Hp IH Hwr Hrd]; intros a Ha.
  - exists a. split; [exact (scs_run l a Hl)|exact Ha].
  - destruct (IH a Ha) as (a1 & E1 & Ha1).
    pose proof (ep_wr_run wr (abar a1) Ha1 Hwr) as E2.
    pose proof (ep_rd_run rd (abar (abar a1)) Ha1 Hrd) as E3.
    exists (abar (abar a1)). split; [|exact Ha1].
    arun_step E1. arun_step bar_run. arun_step E2. arun_step bar_run. exact E3.
Qed.

Lemma tile_body_run : 3 <= ns -> forall t lo a, tile_ok t -> ainvr (pend 0) lo [] a ->
  exists a', arun (2 * ns) M T a (tile_body t) = Some a' /\ ainv 0 [] a'.
Proof. intros H3.
  intros t lo a Ht Ha. pose proof Ht as (Hpro & Hr0 & _ & Hrp & Hep).
  assert (Ha0 : ainvr (pend 0) 0 [] a) by (destruct Ha as (A & B & C & _); split; [exact A|split; [exact B|split; [exact C|exact I]]]).
  destruct (pro_issue_run t (ns - 1) ltac:(lia) Hpro a Ha0) as (a1 & Q & E1 & H1 & L1).
  assert (H1' : ainv 0 Q a1).
  { apply (ainvr_weak (pend (ns - 1)) nor); [|exact H1]. intros s Hs. unfold pend in Hs. destruct Hs as (st & Hst & _). lia. }
  destruct (wait_run (ns - 2) 0 Q a1 H1') as (a2 & E2 & H2). replace (length Q - (ns - 2)) with 1 in H2 by lia.
  assert (L2 : length (skipn 1 Q) = ns - 2) by (rewrite length_skipn; lia).
  assert (E3 : arun (2 * ns) M T (abar a2) (tc_r0 t) = Some (abar a2)) by (apply (reads_run _ 0 (skipn 1 Q)); [exact H2|lia|exact Hr0]).
  destruct (wins_run H3 t (tc_np t) (skipn 1 Q) (abar a2) Ht H2 L2) as (a4 & Q4 & E4 & H4 & L4).
  assert (E5 : arun (2 * ns) M T a4 (tc_rp t) = Some a4) by (apply (reads_run _ (tc_np t) Q4); [exact H4|lia|exact Hrp]).
  destruct (wait_run 0 (S (tc_np t)) Q4 a4 H4) as (a6 & E6 & H6). rewrite Nat.sub_0_r, skipn_all in H6.
  assert (Ha6 : ainv 0 [] a6) by (destruct H6 as (A & B & C & _); split; [exact A|split; [exact B|split; [exact C|exact I]]]).
  destruct (ep_run (tc_ep t) a6 Ha6 Hep) as (a7 & E7 & Ha7).
  exists a7. split; [|exact Ha7].
  unfold tile_body, pro_acts.
  change ([ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_r0 t) with ([ActCpAsyncWait 0 (ns - 2)] ++ [rbar] ++ tc_r0 t).
  rewrite <- !app_assoc.
  arun_step E1. arun_step E2. arun_step bar_run. arun_step E3. arun_step E4. arun_step E5. arun_step E6.
  exact E7.
Qed.

Lemma tile_run : 3 <= ns -> forall t lo a, tile_ok t -> ainvr (pend 0) lo [] a ->
  exists a', arun (2 * ns) M T a (tile_acts t) = Some a' /\ ainv 0 [] a'.
Proof. intros H3.
  intros t lo a Ht Ha. destruct (tile_body_run H3 t lo a Ht Ha) as (a1 & E1 & H1).
  exists (abar a1). rewrite tile_acts_body, arun_app, E1. split; [exact (bar_run a1)|exact H1].
Qed.

(** *** The initialisation and the whole program *)
Lemma writes_run : forall l a, aq a = [] -> ap a = [] ->
  (forall x, In x l -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s) -> (forall s, In s (written l) -> s < 2 * ns) ->
  arun (2 * ns) M T a l = Some (mk_astate [] [] (fold_left set_av (written l) (aav a)) (av a)).
Proof.
  induction l as [|x l IH]; intros a Hq Hp Hx Hl.
  - destruct a; cbn in *; subst; reflexivity.
  - destruct (Hx x (or_introl eq_refl)) as [Hs|(s & ->)].
    + destruct (sc_step (2 * ns) M T a x Hs) as (E & _ & Ew). cbn [arun]. rewrite E, Ew.
      apply IH; try assumption; [intros y Hy; exact (Hx y (or_intror Hy))|intros t Ht; apply Hl; rewrite Ew; exact Ht].
    + change (written (ActGenericWrite 0 s :: l)) with (s :: written l) in Hl |- *. cbn [arun astep].
      replace ((s <? 2 * ns) && negb (nat_in_list s (ainf a))) with true.
      2:{ unfold ainf. rewrite Hq, Hp. cbn [concat app nat_in_list negb]. rewrite andb_true_r. symmetry.
          apply Nat.ltb_lt. exact (Hl s (or_introl eq_refl)). }
      rewrite IH; cbn; try assumption; [reflexivity| |].
      * intros y Hy. exact (Hx y (or_intror Hy)).
      * intros t Ht. exact (Hl t (or_intror Ht)).
Qed.

(** After the initialisation the two slots of stage [ns - 1] are available and every other slot is one the first
    tile's prologue fills. *)
Lemma init_run : forall ini, init_ok ini -> exists a, arun (2 * ns) M T (a0 (2 * ns)) ini = Some a /\ ainvr (pend 0) 0 [] a.
Proof.
  intros ini [Hx Hw]. rewrite writes_run; try reflexivity; try exact Hx.
  - eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    cbn [aav a0]. rewrite Hw. split; [rewrite length_fold_set_av, repeat_length; reflexivity|].
    intros s Hs.
    destruct (Nat.eq_dec s (ns - 1)) as [E|N1].
    { left. apply nth_fold_set_av_in. right. rewrite repeat_length. split; [left; symmetry; exact E|exact Hs]. }
    destruct (Nat.eq_dec s (2 * ns - 1)) as [E|N2].
    { left. apply nth_fold_set_av_in. right. rewrite repeat_length. split; [right; left; symmetry; exact E|exact Hs]. }
    right. right. unfold pend. destruct (Nat.lt_ge_cases s ns) as [L|L].
    + exists s. split; [lia|]. left. unfold sa. rewrite Nat.mod_small by exact L. reflexivity.
    + exists (s - ns). split; [lia|]. right. unfold sb. rewrite Nat.mod_small by lia. lia.
  - intros s Hs. rewrite Hw in Hs. destruct Hs as [<-|[<-|[]]]; lia.
Qed.

Lemma tiles_run : 3 <= ns -> forall ts a lo, Forall tile_ok ts -> ainvr (pend 0) lo [] a ->
  exists a', arun (2 * ns) M T a (flat_map tile_acts ts) = Some a' /\ ainvr (pend 0) 0 [] a'.
Proof. intros H3.
  induction ts as [|t ts IH]; intros a lo Hf Ha.
  - exists a. split; [reflexivity|]. destruct Ha as (A & B & C & _). split; [exact A|split; [exact B|split; [exact C|exact I]]].
  - inversion Hf as [|? ? Ht Hf']; subst. cbn [flat_map]. rewrite arun_app.
    destruct (tile_run H3 t lo a Ht Ha) as (a' & E & Ha'). rewrite E; cbv beta iota.
    apply (IH a' 0 Hf'). apply (ainvr_weak nor); [intros s []|exact Ha'].
Qed.

Theorem ring_prog_arun : 3 <= ns -> forall ini ts, init_ok ini -> Forall tile_ok ts ->
  arun (2 * ns) M T (a0 (2 * ns)) (ring_prog ini ts) <> None.
Proof. intros H3.
  intros ini ts Hi Hts. unfold ring_prog. rewrite arun_app. destruct (init_run ini Hi) as (a & Ei & Ha). rewrite Ei.
  cbv beta iota. destruct (tiles_run H3 ts a 0 Hts Ha) as (a' & E & _). rewrite E. discriminate.
Qed.

(** Review 026 Q1: after the initialisation and after every tile the full monitor state is drained, so each tile
    starts the ring from the same state up to clocks, the barrier log and the unfenced-read set.  The deviation is
    inert here: [es_unfenced] is read only by [ActMbarTmaIssue] and [es_syncs] only by the vote actions, neither of
    which the ring has (review 030 Q3).  A future TMA composite that reuses this tile restart also needs
    [es_unfenced = []] at the restart, cleared by [fence.proxy.async]. *)
Theorem ring_tiles_drained : 3 <= ns -> forall ini ts, layout_okb 1 (fun _ => T) = true -> 2 * ns <= M ->
  init_ok ini -> Forall tile_ok ts ->
  exists st, run_actions (ring_st0g M T) (ring_prog ini ts) = Some st /\ drained (2 * ns) M T st.
Proof. intros H3.
  intros ini ts HT HM Hi Hts. destruct (init_run ini Hi) as (a & Ei & Ha).
  destruct (tiles_run H3 ts a 0 Hts Ha) as (a' & E & Ha').
  assert (Er : arun (2 * ns) M T (a0 (2 * ns)) (ring_prog ini ts) = Some a')
    by (unfold ring_prog; rewrite arun_app, Ei; exact E).
  destruct (arun_sim _ _ _ HT HM _ _ _ _ (ring_ok_init _ _ _) (abs_rel_init _ _ _) Er) as (st & S & H & Hb).
  exists st. split; [exact S|]. destruct Ha' as (A & B & _). eapply drained_of_abs; eauto.
Qed.

(** The ring program is accepted by the epoch monitor in every schedule of its one role. *)
Theorem ring_prog_bridge_safe : 3 <= ns -> forall ini ts, layout_okb 1 (fun _ => T) = true -> 2 * ns <= M ->
  init_ok ini -> Forall tile_ok ts -> bridge_safe (ring_st0g M T) (solo (ring_prog ini ts)).
Proof. intros H3. intros ini ts HT HM Hi Hts. apply (arun_bridge_safe (2 * ns)); [exact HT|exact HM|]. exact (ring_prog_arun H3 ini ts Hi Hts). Qed.

(** *** The ring program is settled between the threads of its role ([thread_settled]) *)
Definition rd_at (t : thread_sync) : Prop := ts_w t = [] /\ ts_l t = false.

Lemma runs_to_weaken : forall (P P' Q Q' : thread_sync -> Prop) l, (forall t, P' t -> P t) -> (forall t, Q t -> Q' t) ->
  runs_to P Q l -> runs_to P' Q' l.
Proof. intros P P' Q Q' l HP HQ H t Ht. destruct (H t (HP t Ht)) as (t' & E & Hq). exists t'. split; [exact E|exact (HQ t' Hq)]. Qed.

Lemma settled_rd : forall t, settled_at t -> rd_at t.
Proof. intros t (A & _ & _ & _ & _ & _ & _ & B). split; assumption. Qed.

Lemma reads_settle : forall rl j, forallb (rd_ok j) rl = true -> runs_to rd_at rd_at rl.
Proof.
  induction rl as [|x rl IH]; intros j Hr; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
  cbn in Hr. apply andb_prop in Hr as [Hx Hr]. change (x :: rl) with ([x] ++ rl). apply runs_to_app with (Q := rd_at); [|exact (IH j Hr)].
  intros [w rd mb f fm ar ae l cp wg bk] [Hw Hl]. cbn in Hw, Hl. subst.
  destruct x; cbn in Hx; try discriminate; destruct r; try discriminate;
    (eexists; split; [reflexivity|split; reflexivity]).
Qed.

Lemma scs_settle : forall l (P : thread_sync -> Prop), forallb is_sc l = true -> runs_to P P l.
Proof.
  induction l as [|x l IH]; intros P H; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
  cbn in H. apply andb_prop in H as [Hx H]. change (x :: l) with ([x] ++ l). apply runs_to_app with (Q := P); [|exact (IH P H)].
  intros t Ht. exists t. split; [|exact Ht]. destruct t; destruct x; try discriminate; destruct r; try discriminate; reflexivity.
Qed.

Lemma wait_settle : forall k, runs_to (fun _ => True) (fun _ => True) [ActCpAsyncWait 0 k].
Proof. intros k [w rd mb f fm ar ae l cp wg bk] _. eexists. split; [reflexivity|exact I]. Qed.

Lemma bar_settle : runs_to (fun _ => True) settled_at [rbar].
Proof. intros [w rd mb f fm ar ae l cp wg bk] _. eexists. split; [reflexivity|repeat split]. Qed.

Lemma grp_settle : forall j l, grp_ok j l -> runs_to settled_at settled_at l.
Proof.
  intros j l (b & -> & Hb & _). apply runs_to_app with (Q := settled_at).
  - clear -Hb. induction b as [|x b IH]; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
    change (x :: b) with ([x] ++ b). apply runs_to_app with (Q := settled_at); [|apply IH; intros y Hy; exact (Hb y (or_intror Hy))].
    destruct (Hb x (or_introl eq_refl)) as [Hx|(s & -> & _)].
    + apply scs_settle. cbn. rewrite Hx. reflexivity.
    + settled_start. eexists. split; [reflexivity|repeat split].
  - settled_start. eexists. split; [reflexivity|repeat split].
Qed.

Lemma writes_settle : forall l t, NoDup (written l) -> (forall x, In x l -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s) ->
  ts_r t = [] -> ts_l t = false -> (forall s, In s (written l) -> ~ In s (ts_w t)) ->
  exists t', settle_run t l = Some t'.
Proof.
  induction l as [|x l IH]; intros t Hnd Hx Hr Hl Hw; [exists t; reflexivity|].
  destruct (Hx x (or_introl eq_refl)) as [Hs|(s & ->)].
  - destruct (sc_step 0 0 0 (a0 0) x Hs) as (_ & _ & Ew). rewrite Ew in Hnd, Hw.
    assert (E : settle_step t x = Some t) by (destruct t; destruct x; try discriminate; destruct r; try discriminate; reflexivity).
    cbn [settle_run]. rewrite E. apply IH; try assumption. intros y Hy. exact (Hx y (or_intror Hy)).
  - change (written (ActGenericWrite 0 s :: l)) with (s :: written l) in Hnd, Hw.
    inversion Hnd as [|? ? Hs Hnd']; subst. destruct t as [w rd mb f fm ar ae l0 cp wg bk]. cbn in Hr, Hl, Hw. subst.
    cbn [settle_run settle_step].
    assert (E : no_slot_of w [s] = true).
    { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w) eqn:E; [|reflexivity].
      apply nat_in_list_true_iff in E. exfalso. exact (Hw s (or_introl eq_refl) E). }
    rewrite E. cbn. apply IH; try reflexivity; [exact Hnd'|intros y Hy; exact (Hx y (or_intror Hy))|].
    intros t Ht [->|Hin]; [contradiction|exact (Hw t (or_intror Ht) Hin)].
Qed.

(** Settled but for the initialisation's stores into the two slots of stage [ns - 1] and the read of the vote bank
    [2 * ns] by a voting tile: the state from the initialisation, or a voting tile's vote, to the next prologue
    barrier. *)
Definition pre_at (t : thread_sync) : Prop :=
  (forall s, In s (ts_w t) -> s = ns - 1 \/ s = 2 * ns - 1) /\ (forall s, In s (ts_r t) -> s = 2 * ns) /\ ts_m t = [] /\
  ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false.

Lemma settled_pre : forall t, settled_at t -> pre_at t.
Proof.
  intros t (A & B & C & D & E & F & G & H). split; [rewrite A; intros s []|]. split; [rewrite B; intros s []|].
  repeat split; assumption.
Qed.

Lemma no_slot_rd : forall (rd : list slot_id) (s : slot_id), (forall x, In x rd -> x = 2 * ns) -> s <> 2 * ns -> no_slot_of rd [s] = true.
Proof.
  intros rd s H Hs. unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s rd) eqn:E; [|reflexivity].
  apply nat_in_list_true_iff in E. exfalso. exact (Hs (H s E)).
Qed.

Lemma writes_pre : forall l t, (forall x, In x l -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s) ->
  NoDup (written l) -> (forall s, In s (written l) -> (s = ns - 1 \/ s = 2 * ns - 1) /\ ~ In s (ts_w t)) -> pre_at t ->
  exists t', settle_run t l = Some t' /\ pre_at t'.
Proof.
  induction l as [|x l IH]; intros t Hx Hnd Hw Ht; [exists t; split; [reflexivity|exact Ht]|].
  destruct (Hx x (or_introl eq_refl)) as [Hs|(s & ->)].
  - destruct (sc_step 0 0 0 (a0 0) x Hs) as (_ & _ & Ew). rewrite Ew in Hnd, Hw.
    assert (E : settle_step t x = Some t) by (destruct t; destruct x; try discriminate; destruct r; try discriminate; reflexivity).
    cbn [settle_run]. rewrite E. apply IH; try assumption. intros y Hy. exact (Hx y (or_intror Hy)).
  - change (written (ActGenericWrite 0 s :: l)) with (s :: written l) in Hnd, Hw.
    inversion Hnd as [|? ? Hs Hnd']; subst. destruct t as [w rd mb f fm ar ae l0 cp wg bk].
    destruct Ht as (Hw0 & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw0, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
    destruct (Hw s (or_introl eq_refl)) as [Hs01 Hsw]. cbn in Hsw.
    cbn [settle_run settle_step].
    assert (E : no_slot_of w [s] = true).
    { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w) eqn:E; [|reflexivity].
      apply nat_in_list_true_iff in E. exfalso. exact (Hsw E). }
    rewrite E, (no_slot_rd rd s Hr ltac:(lia)). cbn. apply IH.
    + intros y Hy. exact (Hx y (or_intror Hy)).
    + exact Hnd'.
    + intros t Ht. destruct (Hw t (or_intror Ht)) as [H1 H2]. split; [exact H1|]. cbn. intros [->|Hin]; [contradiction|exact (H2 Hin)].
    + split; [cbn; intros t [<-|Ht]; [exact Hs01|exact (Hw0 t Ht)]|]. cbn. split; [exact Hr|]. repeat split.
Qed.

Lemma init_settle : forall ini, init_ok ini -> runs_to settled_at pre_at ini.
Proof.
  intros ini [Hx Hw] t Ht. apply (writes_pre ini t Hx).
  - rewrite Hw. constructor; [cbn; intros [E|[]]; lia|constructor; [intros []|constructor]].
  - intros s Hs. rewrite Hw in Hs. destruct Ht as (A & _). rewrite A. split; [|intros []].
    destruct Hs as [<-|[<-|[]]]; [left|right]; reflexivity.
  - apply settled_pre. exact Ht.
Qed.

(** Settled but for the initialisation's stores and the zero stores of the prologue windows before [m]. *)
Definition pre_k (m : nat) (t : thread_sync) : Prop :=
  (forall s, In s (ts_w t) -> s = ns - 1 \/ s = 2 * ns - 1 \/ exists j, j < m /\ (s = sa j \/ s = sb j)) /\
  (forall s, In s (ts_r t) -> s = 2 * ns) /\
  ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false.

Lemma pre_k0 : forall t, pre_at t -> pre_k 0 t.
Proof.
  intros t (Hw & H). split; [|exact H]. intros s Hs. destruct (Hw s Hs) as [A|A]; [left; exact A|right; left; exact A].
Qed.

(** The prologue windows' slots are not the vote bank. *)
Lemma sab_ne2 : forall j (s : slot_id), (s = sa j \/ s = sb j) -> s <> 2 * ns.
Proof. intros j s Hs. pose proof (Nat.mod_upper_bound j ns ltac:(lia)). unfold sa, sb in Hs. lia. Qed.

(** Slot [s] of prologue window [st] is not among the stores [pre_k st] allows. *)
Lemma pre_k_fresh : forall st (s : slot_id) (w : list slot_id), st < ns - 1 -> (s = sa st \/ s = sb st) ->
  (forall x, In x w -> x = ns - 1 \/ x = 2 * ns - 1 \/ exists j, j < st /\ (x = sa j \/ x = sb j)) -> no_slot_of w [s] = true.
Proof.
  intros st s w Hst Hs Hw. unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w) eqn:E; [|reflexivity].
  apply nat_in_list_true_iff in E. exfalso. destruct (Hw s E) as [X|[X|(j & Hj & X)]];
    unfold sa, sb in Hs, X; rewrite ?(Nat.mod_small st ns) in Hs by lia; rewrite ?(Nat.mod_small j ns) in X by lia; lia.
Qed.

(** A prologue group copies into stage [st < ns - 1], or stores into its two slots, never into the initialised
    slots or a stage before it. *)
Lemma pgrp_settle : forall st l, st < ns - 1 -> pro_ok st l -> runs_to (pre_k st) (pre_k (S st)) l.
Proof.
  intros st l Hst [[(b & -> & Hb & _) _]|(b0 & Hb0 & ->)].
  - apply runs_to_app with (Q := pre_k st).
    + clear -Hb Hst Hns. induction b as [|x b IH]; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
      change (x :: b) with ([x] ++ b). apply runs_to_app with (Q := pre_k st); [|apply IH; intros y Hy; exact (Hb y (or_intror Hy))].
      destruct (Hb x (or_introl eq_refl)) as [Hx|(s & -> & Hs)].
      * apply scs_settle. cbn. rewrite Hx. reflexivity.
      * intros [w rd mb f fm ar ae l cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
        cbn [settle_run settle_step]. rewrite (pre_k_fresh st s w Hst Hs Hw), (no_slot_rd rd s Hr (sab_ne2 st s Hs)).
        eexists. split; [reflexivity|]. split; [exact Hw|split; [exact Hr|repeat split]].
    + intros [w rd mb f fm ar ae l cp wg bk] (Hw & Ht). eexists. split; [reflexivity|]. split; [|exact Ht].
      intros s Hs. destruct (Hw s Hs) as [X|[X|(j & Hj & X)]]; [left; exact X|right; left; exact X|right; right; exists j; split; [lia|exact X]].
  - apply runs_to_app with (Q := pre_k st); [apply scs_settle; exact Hb0|].
    intros [w rd mb f fm ar ae l cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
    unfold zgrp. cbn [settle_run settle_step]. rewrite (pre_k_fresh st (sa st) w Hst (or_introl eq_refl) Hw).
    assert (Hw' : forall x, In x (sa st :: w) -> x = ns - 1 \/ x = 2 * ns - 1 \/ exists j, j < S st /\ (x = sa j \/ x = sb j)).
    { intros x [<-|Hx]; [right; right; exists st; split; [lia|left; reflexivity]|].
      destruct (Hw x Hx) as [X|[X|(j & Hj & X)]]; [left; exact X|right; left; exact X|right; right; exists j; split; [lia|exact X]]. }
    assert (E : no_slot_of (sa st :: w) [sb st] = true).
    { pose proof (pre_k_fresh st (sb st) w Hst (or_intror eq_refl) Hw) as F. unfold no_slot_of in F |- *. cbn in F |- *.
      destruct (Nat.eqb_spec (sb st) (sa st)) as [X|X]; [exfalso; exact (sa_sb st st (eq_sym X))|]. cbn. exact F. }
    rewrite (no_slot_rd rd (sa st) Hr (sab_ne2 st (sa st) (or_introl eq_refl))). cbn [andb negb]. cbn [settle_step]. rewrite E.
    rewrite (no_slot_rd rd (sb st) Hr (sab_ne2 st (sb st) (or_intror eq_refl))). cbn. eexists. split; [reflexivity|].
    split; [|split; [exact Hr|repeat split]].
    intros x [<-|Hx]; [right; right; exists st; split; [lia|right; reflexivity]|exact (Hw' x Hx)].
Qed.

Lemma runs_to_seq : forall (P : nat -> thread_sync -> Prop) (f : nat -> list epoch_action) n,
  (forall i, i < n -> runs_to (P i) (P (S i)) (f i)) -> runs_to (P 0) (P n) (flat_map f (seq 0 n)).
Proof.
  intros P f n. induction n as [|n IH]; intros H; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
  rewrite seq_S, flat_map_app. apply runs_to_app with (Q := P n); [apply IH; intros i Hi; apply H; lia|].
  cbn [flat_map Nat.add]. rewrite app_nil_r. apply H. lia.
Qed.

Lemma runs_to_flat_in : forall (P : thread_sync -> Prop) (f : nat -> list epoch_action) l,
  (forall i, In i l -> runs_to P P (f i)) -> runs_to P P (flat_map f l).
Proof.
  intros P f l. induction l as [|i l IH]; intros H; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
  cbn [flat_map]. apply runs_to_app with (Q := P); [apply H; left; reflexivity|apply IH; intros j Hj; apply H; right; exact Hj].
Qed.

(** Settled except for reads of window [w]'s two slots [{sa w, sb w}]. *)
Definition rd_at_w (w : nat) (t : thread_sync) : Prop :=
  ts_w t = [] /\ (forall s, In s (ts_r t) -> s = sa w \/ s = sb w) /\
  ts_m t = [] /\ ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false.

Lemma settled_rd_w : forall w t, settled_at t -> rd_at_w w t.
Proof. intros w t (A & B & C & D & E & F & G & H). repeat split; try assumption. rewrite B. intros s []. Qed.

Lemma rd_at_w_rd : forall w t, rd_at_w w t -> rd_at t.
Proof. intros w t (A & _ & C & D & E & F & G & H). repeat split; assumption. Qed.

Lemma reads_settle_w : forall j l, forallb (rd_ok j) l = true -> runs_to (rd_at_w j) (rd_at_w j) l.
Proof.
  intros j. induction l as [|x l IH]; intros H t Ht; [exists t; split; [reflexivity|exact Ht]|].
  cbn in H. apply andb_prop in H as [Hx H].
  destruct t as [w rd mb f fm ar ae l0 cp wg bk].
  destruct Ht as (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl). cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
  destruct x; try discriminate; destruct r; try discriminate.
  - cbn [rd_ok] in Hx. apply orb_prop in Hx as [Hx|Hx]; apply Nat.eqb_eq in Hx; subst.
    + cbn [settle_run settle_step]. apply IH; [exact H|repeat split; intros s [<-|Hs]; [left; reflexivity|exact (Hr s Hs)]].
    + cbn [settle_run settle_step]. apply IH; [exact H|repeat split; intros s [<-|Hs]; [right; reflexivity|exact (Hr s Hs)]].
  - cbn [settle_run settle_step]. apply IH; [exact H|repeat split; exact Hr].
  - cbn [settle_run settle_step]. apply IH; [exact H|repeat split; exact Hr].
Qed.

Lemma grp_settle_w : 3 <= ns -> forall w l, grp_ok (w + ns - 1) l -> runs_to (rd_at_w w) (rd_at_w w) l.
Proof.
  intros H3 w l (b & -> & Hb & _). apply runs_to_app with (Q := rd_at_w w).
  - clear -H3 Hb Hns. induction b as [|x b IH]; [intros t Ht; exists t; split; [reflexivity|exact Ht]|].
    change (x :: b) with ([x] ++ b). apply runs_to_app with (Q := rd_at_w w); [|apply IH; intros y Hy; exact (Hb y (or_intror Hy))].
    destruct (Hb x (or_introl eq_refl)) as [Hx|(s & -> & Hs)].
    + apply scs_settle. cbn. rewrite Hx. reflexivity.
    + intros [w0 rd mb f fm ar ae l0 cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl).
      cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
      assert (Erd : no_slot_of rd [s] = true).
      { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s rd) eqn:E; [|reflexivity].
        apply nat_in_list_true_iff in E. exfalso.
        exact (slot_sep w (w + ns - 1) s s ltac:(lia) (Hr s E) Hs eq_refl). }
      cbn [settle_run settle_step]. rewrite Erd. cbn. eexists. split; [reflexivity|repeat split; exact Hr].
  - intros [w0 rd mb f fm ar ae l0 cp wg bk] (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl).
    cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst. eexists. split; [reflexivity|repeat split; exact Hr].
Qed.

Lemma win_settle : 3 <= ns -> forall t w, tile_ok t -> runs_to (rd_at_w w) (rd_at_w (S w)) (win_acts t w).
Proof.
  intros H3 t w (_ & _ & Hw & _). destruct (Hw w) as (Hg & Hrw & Hrn). unfold win_acts. destruct (tc_pre t w).
  - apply runs_to_app with (Q := rd_at_w w); [exact (grp_settle_w H3 w _ Hg)|].
    apply runs_to_app with (Q := rd_at_w w); [exact (reads_settle_w _ _ Hrw)|].
    change ([ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_rn t w) with
           ([ActCpAsyncWait 0 (ns - 2)] ++ [rbar] ++ tc_rn t w).
    apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply wait_settle|].
    apply runs_to_app with (Q := settled_at); [exact bar_settle|].
    exact (runs_to_weaken (rd_at_w (S w)) _ (rd_at_w (S w)) _ _ (settled_rd_w (S w)) (fun _ H => H) (reads_settle_w _ _ Hrn)).
  - apply runs_to_app with (Q := rd_at_w w); [exact (reads_settle_w _ _ Hrw)|].
    change ([ActCpAsyncWait 0 (ns - 3); rbar] ++ tc_g t w ++ tc_rn t w) with
           ([ActCpAsyncWait 0 (ns - 3)] ++ [rbar] ++ tc_g t w ++ tc_rn t w).
    apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply wait_settle|].
    apply runs_to_app with (Q := settled_at); [exact bar_settle|].
    apply runs_to_app with (Q := settled_at); [exact (grp_settle _ _ Hg)|].
    exact (runs_to_weaken (rd_at_w (S w)) _ (rd_at_w (S w)) _ _ (settled_rd_w (S w)) (fun _ H => H) (reads_settle_w _ _ Hrn)).
Qed.

Lemma ep_wr_settle_aux : forall wr t,
  (forall x, In x wr -> is_sc x = true \/ exists s, x = ActGenericWrite 0 s /\ s < 2 * ns) ->
  NoDup (written wr) -> (forall s, In s (written wr) -> ~ In s (ts_w t)) ->
  ts_r t = [] -> ts_m t = [] -> ts_f t = false -> ts_fm t = false -> ts_a t = [] -> ts_e t = [] -> ts_l t = false ->
  exists t', settle_run t wr = Some t'.
Proof.
  induction wr as [|x wr IH]; intros t Hx Hnd Hw Hr Hm Hf Hfm Ha He Hl; [exists t; reflexivity|].
  destruct (Hx x (or_introl eq_refl)) as [Hs|(s & -> & Hlt)].
  - destruct (sc_step 0 0 0 (a0 0) x Hs) as (_ & _ & Ew). rewrite Ew in Hnd, Hw.
    assert (E : settle_step t x = Some t) by (destruct t; destruct x; try discriminate; destruct r; try discriminate; reflexivity).
    cbn [settle_run]. rewrite E. apply IH; try assumption. intros y Hy. exact (Hx y (or_intror Hy)).
  - change (written (ActGenericWrite 0 s :: wr)) with (s :: written wr) in Hnd, Hw.
    inversion Hnd as [|? ? Hs Hnd']; subst. destruct t as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 wg0 bk0].
    cbn in Hw, Hr, Hm, Hf, Hfm, Ha, He, Hl. subst.
    assert (E : no_slot_of w0 [s] = true).
    { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w0) eqn:E; [|reflexivity].
      apply nat_in_list_true_iff in E. exfalso. exact (Hw s (or_introl eq_refl) E). }
    cbn [settle_run settle_step]. rewrite E. cbn.
    apply IH; try reflexivity; [intros y Hy; exact (Hx y (or_intror Hy))|exact Hnd'|].
    intros u Hu. cbn. intros [->|Hin]; [contradiction|exact (Hw u (or_intror Hu) Hin)].
Qed.

Lemma ep_rd_settle : forall rd, ep_rd_ok rd -> runs_to rd_at rd_at rd.
Proof.
  induction rd as [|x rd IH]; intros Hrd u Hu; [exists u; split; [reflexivity|exact Hu]|].
  cbn in Hrd. apply andb_prop in Hrd as [Hx Hr].
  destruct u as [w0 rd0 mb0 f0 fm0 ar0 ae0 l0 cp0 wg0 bk0].
  destruct Hu as [Hw Hl]. cbn in Hw, Hl. subst.
  destruct (is_sc x) eqn:Esc.
  - assert (E : settle_step (mk_thread_sync [] rd0 mb0 f0 fm0 ar0 ae0 false cp0 wg0 bk0) x =
                Some (mk_thread_sync [] rd0 mb0 f0 fm0 ar0 ae0 false cp0 wg0 bk0))
      by (destruct x; try discriminate; destruct r; try discriminate; reflexivity).
    cbn [settle_run]. rewrite E. apply IH; [exact Hr|split; reflexivity].
  - cbn in Hx. destruct x; try discriminate; destruct r; try discriminate.
    cbn [settle_run settle_step]. apply IH; [exact Hr|split; reflexivity].
Qed.

Lemma ep_settle : forall l, ep_ok l -> runs_to (fun _ => True) (fun _ => True) l.
Proof.
  intros l H. induction H as [l Hl|p wr rd Hp IH Hwr Hrd].
  - apply scs_settle; exact Hl.
  - apply runs_to_app with (Q := fun _ => True); [exact IH|].
    apply runs_to_app with (Q := settled_at); [exact bar_settle|].
    apply runs_to_app with (Q := fun _ => True).
    { intros t (Hw & Hr & Hm & Hf & Hfm & Ha & He & Hl).
      destruct Hwr as [Hx Hnd].
      destruct (ep_wr_settle_aux wr t Hx Hnd ltac:(intros s _; rewrite Hw; intros []) Hr Hm Hf Hfm Ha He Hl) as [t' Et'].
      exists t'. split; [exact Et'|exact I]. }
    apply runs_to_app with (Q := rd_at);
      [apply (runs_to_weaken (fun _ => True) _ settled_at); [auto|exact settled_rd|exact bar_settle]|].
    apply (runs_to_weaken rd_at _ rd_at); auto. exact (ep_rd_settle rd Hrd).
Qed.

Lemma tile_settle : 3 <= ns -> forall t, tile_ok t -> runs_to pre_at settled_at (tile_acts t).
Proof.
  intros H3 t Ht. pose proof Ht as (Hpro & Hr0 & _ & Hrp & Hep). unfold tile_acts, pro_acts. rewrite <- app_assoc.
  apply runs_to_app with (Q := pre_k (ns - 1)).
  { apply (runs_to_weaken (pre_k 0) _ (pre_k (ns - 1)) _ _ pre_k0 (fun _ H => H)).
    apply runs_to_seq. intros st Hst. exact (pgrp_settle st _ Hst (Hpro st Hst)). }
  change ([ActCpAsyncWait 0 (ns - 2); rbar] ++ tc_r0 t) with ([ActCpAsyncWait 0 (ns - 2)] ++ [rbar] ++ tc_r0 t).
  rewrite <- !app_assoc.
  apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply wait_settle|].
  apply runs_to_app with (Q := settled_at); [exact bar_settle|].
  apply runs_to_app with (Q := rd_at_w 0); [exact (runs_to_weaken (rd_at_w 0) _ (rd_at_w 0) _ _ (settled_rd_w 0) (fun _ H => H) (reads_settle_w _ _ Hr0))|].
  apply runs_to_app with (Q := rd_at_w (tc_np t)); [apply runs_to_seq; intros w _; apply (win_settle H3); exact Ht|].
  apply runs_to_app with (Q := rd_at_w (tc_np t)); [exact (reads_settle_w _ _ Hrp)|].
  apply runs_to_app with (Q := fun _ => True); [apply (runs_to_weaken (fun _ => True) _ (fun _ => True)); auto; apply wait_settle|].
  apply runs_to_app with (Q := fun _ => True); [exact (ep_settle _ Hep)|].
  exact bar_settle.
Qed.

Theorem ring_prog_settled : 3 <= ns -> forall ini ts, init_ok ini -> Forall tile_ok ts -> thread_settled (ring_prog ini ts).
Proof.
  intros H3 ini ts Hi Hts. apply (runs_settled pre_at). unfold ring_prog.
  apply runs_to_app with (Q := pre_at); [exact (init_settle ini Hi)|].
  induction Hts as [|t ts Ht Hts IH]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
  cbn [flat_map]. apply runs_to_app with (Q := pre_at); [|exact IH].
  apply (runs_to_weaken pre_at pre_at settled_at pre_at); [auto|exact settled_pre|exact (tile_settle H3 t Ht)].
Qed.

(** The one-role route of review 027: [bridge_safe] and [thread_settled] for every oracle. *)
Theorem ring_prog_one_role_g : 3 <= ns -> forall ini ts, layout_okb 1 (fun _ => T) = true -> 2 * ns <= M ->
  init_ok ini -> Forall tile_ok ts ->
  bridge_safe (ring_st0g M T) (solo (ring_prog ini ts)) /\ thread_settled (ring_prog ini ts).
Proof. intros H3.
  intros ini ts HT HM Hi Hts. split; [exact (ring_prog_bridge_safe H3 ini ts HT HM Hi Hts)|exact (ring_prog_settled H3 ini ts Hi Hts)].
Qed.

(** *** Skipped tiles (#1697: the zero tile of a triangular mask) and voting tiles (#1706 Wave 1)

    A tile that touches no slot is register work followed by the tile-end barrier.  It runs from a drained ring to
    the same drained ring, so a program may interleave such tiles with ring tiles.

    A voting tile is a ring or skipped tile ([b]) followed by the block vote of evaluation [gen] on the vote bank
    (slot [2 * ns], when [2 * ns < M]): every warp stores its vote ([w] warps, [w * 32 = T]), a barrier, every
    thread reads the [w] votes, then register work (the branch on the decision: the epilogue, or the exact
    fallback).  The bank's previous readers are barrier-ordered before the next store by the barriers of the next
    tile; the evaluations of the voting tiles of a program increase ([gens_ok]). *)
Inductive titem : Type :=
  TRing (t : tile_ch) | TSkip (l : list epoch_action) | TVote (b : titem) (w gen : nat) (tl : list epoch_action)
| TVoteEp (t : tile_ch) (w gen : nat) (tl : list epoch_action).

Definition vote_acts (w gen : nat) : list epoch_action :=
  [ActVoteStore 0 (2 * ns) w gen false; rbar; ActVoteRead 0 (2 * ns) w gen].

Fixpoint item_acts (i : titem) : list epoch_action :=
  match i with
  | TRing t => tile_acts t
  | TSkip l => l ++ [rbar]
  | TVote b w gen tl => item_acts b ++ vote_acts w gen ++ tl
  | TVoteEp t w gen tl => tile_acts t ++ vote_acts w gen ++ tl ++ [rbar]
  end.

(** A tile without a vote. *)
Definition base_ok (b : titem) : Prop :=
  match b with
  | TRing t => tile_ok t
  | TSkip l => forallb is_sc l = true
  | TVote _ _ _ _ | TVoteEp _ _ _ _ => False
  end.

Definition item_ok (i : titem) : Prop :=
  match i with
  | TVote b w gen tl => base_ok b /\ w * 32 = T /\ 2 * ns < M /\ forallb is_sc tl = true
  | TVoteEp t w gen tl => tile_ok t /\ w * 32 = T /\ 2 * ns < M /\ ep_ok tl
  | _ => base_ok i
  end.

(** The evaluations of the voting tiles, in program order, are at least [lo] and increase. *)
Fixpoint gens_ok (lo : nat) (its : list titem) : Prop :=
  match its with
  | [] => True
  | TVote _ _ gen _ :: r | TVoteEp _ _ gen _ :: r => lo <= gen /\ gens_ok (S gen) r
  | _ :: r => gens_ok lo r
  end.

Definition ring_prog_items (ini : list epoch_action) (its : list titem) : list epoch_action :=
  ini ++ flat_map item_acts its.

Lemma ring_prog_items_ring : forall ini ts, ring_prog_items ini (map TRing ts) = ring_prog ini ts.
Proof.
  intros ini ts. unfold ring_prog_items, ring_prog. f_equal.
  induction ts as [|t ts IH]; [reflexivity|]. cbn [map flat_map item_acts]. rewrite IH. reflexivity.
Qed.

(** Without a voting tile ([2 * ns = M]: no vote bank) the evaluation condition holds. *)
Lemma gens_ok_novote : forall its lo, 2 * ns = M -> Forall item_ok its -> gens_ok lo its.
Proof.
  induction its as [|i its IH]; intros lo HM Hf; [exact I|]. inversion Hf as [|? ? Hi Hf']; subst.
  destruct i as [t|l|b w gen tl|t w gen tl]; cbn [gens_ok]; [exact (IH lo HM Hf')|exact (IH lo HM Hf')| |];
    exfalso; destruct Hi as (_ & _ & HM' & _); lia.
Qed.

(** **** The vote bank of the abstract machine across actions other than votes *)
Definition novote (x : epoch_action) : bool :=
  match x with ActVoteStore _ _ _ _ _ | ActVoteRead _ _ _ _ => false | _ => true end.

Lemma vbar_idem : forall v, vbar (vbar v) = vbar v.
Proof. intros [[[g sy] rd]|]; reflexivity. Qed.

Lemma novote_step : forall a x a', novote x = true -> astep (2 * ns) M T a x = Some a' -> av a' = av a \/ av a' = vbar (av a).
Proof.
  intros a x a' Hx H. destruct x; cbn [novote] in Hx; try discriminate; cbn [astep] in H;
    repeat match goal with
           | H : context [match ?c with _ => _ end] |- _ => destruct c
           end; try discriminate; injection H as <-; cbn [av]; auto.
Qed.

Lemma novote_run : forall l a a', forallb novote l = true -> arun (2 * ns) M T a l = Some a' ->
  av a' = av a \/ av a' = vbar (av a).
Proof.
  induction l as [|x l IH]; intros a a' Hl H; [injection H as <-; left; reflexivity|].
  cbn in Hl. apply andb_prop in Hl as [Hx Hl]. cbn [arun] in H. destruct (astep (2 * ns) M T a x) as [a1|] eqn:E; [|discriminate].
  destruct (novote_step a x a1 Hx E) as [E1|E1]; destruct (IH a1 a' Hl H) as [E2|E2]; rewrite E2, E1;
    [left; reflexivity|right; reflexivity|right; reflexivity|right; apply vbar_idem].
Qed.

Lemma forallb_flat_map {A B : Type} : forall (p : B -> bool) (f : A -> list B) l,
  forallb p (flat_map f l) = forallb (fun x => forallb p (f x)) l.
Proof. intros p f l. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map forallb]. rewrite forallb_app, IH. reflexivity. Qed.

Lemma novote_of : forall (q : epoch_action -> bool) l, (forall x, q x = true -> novote x = true) -> forallb q l = true ->
  forallb novote l = true.
Proof.
  intros q l Hq H. apply forallb_forall. intros x Hx. apply Hq. exact (proj1 (forallb_forall q l) H x Hx).
Qed.

Lemma novote_sc : forall x, is_sc x = true -> novote x = true.
Proof. intros x H. destruct x; try discriminate; reflexivity. Qed.

Lemma novote_rd : forall j x, rd_ok j x = true -> novote x = true.
Proof. intros j x H. destruct x; try discriminate; reflexivity. Qed.

Lemma novote_grp : forall j l, grp_ok j l -> forallb novote l = true.
Proof.
  intros j l (b & -> & Hb & _). rewrite forallb_app. apply andb_true_intro. split; [|reflexivity].
  apply forallb_forall. intros x Hx. destruct (Hb x Hx) as [Hs|(s & -> & _)]; [exact (novote_sc x Hs)|reflexivity].
Qed.

Lemma novote_pro : forall j l, pro_ok j l -> forallb novote l = true.
Proof.
  intros j l [[Hg _]|(b & Hb & ->)]; [exact (novote_grp j l Hg)|].
  rewrite forallb_app. apply andb_true_intro. split; [exact (novote_of is_sc b novote_sc Hb)|reflexivity].
Qed.

Lemma novote_ep : forall l, ep_ok l -> forallb novote l = true.
Proof.
  intros l H. induction H as [l Hl|p wr rd Hp IH [Hwr _] Hrd].
  - exact (novote_of is_sc _ novote_sc Hl).
  - rewrite !forallb_app, IH. cbn [forallb novote].
    assert (Ew : forallb novote wr = true).
    { apply forallb_forall. intros x Hx. destruct (Hwr x Hx) as [Hs|(s & -> & _)]; [exact (novote_sc x Hs)|reflexivity]. }
    assert (Er : forallb novote rd = true).
    { apply forallb_forall. intros x Hx. unfold ep_rd_ok in Hrd. rewrite forallb_forall in Hrd. specialize (Hrd x Hx).
      apply orb_prop in Hrd as [Hs|Hr]; [exact (novote_sc x Hs)|destruct x; try discriminate; reflexivity]. }
    rewrite Ew, Er. reflexivity.
Qed.

Lemma novote_tile : forall t, tile_ok t -> forallb novote (tile_acts t) = true.
Proof.
  intros t (Hpro & Hr0 & Hw & Hrp & Hep). unfold tile_acts, pro_acts.
  assert (P : forallb novote (flat_map (tc_pro t) (seq 0 (ns - 1))) = true).
  { rewrite forallb_flat_map. apply forallb_forall. intros st Hst. apply in_seq in Hst. exact (novote_pro st _ (Hpro st ltac:(lia))). }
  assert (W : forallb novote (flat_map (win_acts t) (seq 0 (tc_np t))) = true).
  { rewrite forallb_flat_map. apply forallb_forall. intros w _. destruct (Hw w) as (Hg & Hrw & Hrn).
    unfold win_acts. destruct (tc_pre t w);
    rewrite !forallb_app, (novote_of _ _ (novote_rd w) Hrw), (novote_grp _ _ Hg), (novote_of _ _ (novote_rd (S w)) Hrn);
    reflexivity. }
  rewrite !forallb_app, P, W, (novote_of _ _ (novote_rd 0) Hr0), (novote_of _ _ (novote_rd _) Hrp), (novote_ep _ Hep).
  reflexivity.
Qed.

(** After a tile the bank holds its evaluation, barrier-ordered and unread since. *)
Lemma tile_av : forall t a a', tile_ok t -> arun (2 * ns) M T a (tile_acts t) = Some a' -> av a' = vbar (av a).
Proof.
  intros t a a' Ht E. rewrite tile_acts_body, arun_app in E.
  destruct (arun (2 * ns) M T a (tile_body t)) as [a1|] eqn:E1; [|discriminate]. rewrite bar_run in E. injection E as <-.
  assert (Hb : forallb novote (tile_body t) = true).
  { pose proof (novote_tile t Ht) as N. rewrite tile_acts_body, forallb_app in N. apply andb_prop in N as [N _]. exact N. }
  cbn [abar av]. destruct (novote_run _ a a1 Hb E1) as [-> | ->]; [reflexivity|apply vbar_idem].
Qed.

(** The bank holds no evaluation, or one before [lo]. *)
Definition vlo (lo : nat) (v : option (nat * bool * bool)) : Prop :=
  match v with None => True | Some (g, _, _) => g < lo end.

Lemma vlo_bar : forall lo v, vlo lo v -> vlo lo (vbar v).
Proof. intros lo [[[g sy] rd]|] H; exact H. Qed.

Lemma vlo_mono : forall lo lo' v, lo <= lo' -> vlo lo v -> vlo lo' v.
Proof. intros lo lo' [[[g sy] rd]|] Hl H; cbn in *; lia || exact I. Qed.

Lemma vote_run : forall a w gen lo, w * 32 = T -> 2 * ns < M -> lo <= gen -> vlo lo (av a) ->
  arun (2 * ns) M T (abar a) (vote_acts w gen) = Some (mk_astate (aq a) (ap a) (aav a) (Some (gen, true, true))).
Proof.
  intros a w gen lo Hw HM Hl Hv. unfold vote_acts. cbn [arun astep abar av aq ap aav].
  rewrite Nat.eqb_refl, Hw, Nat.eqb_refl. replace (2 * ns <? M) with true by (symmetry; apply Nat.ltb_lt; exact HM).
  cbn [andb]. replace (match vbar (av a) with None => true | Some (g, _, rd) => (g <? gen) && negb rd end) with true.
  2:{ destruct (av a) as [[[g sy] rd]|]; cbn [vbar vlo] in Hv |- *; [|reflexivity].
      replace (g <? gen) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity. }
  cbn [av aq ap aav vbar]. unfold rbar. cbn [arun astep Nat.eqb andb av aq ap aav vbar]. rewrite !Nat.eqb_refl.
  cbn [av aq ap aav]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** A tile without a vote, from a drained ring to a drained ring; the bank is barrier-ordered after it. *)
Lemma base_run : 3 <= ns -> forall b a lo, base_ok b -> ainvr (pend 0) lo [] a ->
  exists a', arun (2 * ns) M T a (item_acts b) = Some a' /\ ainvr (pend 0) 0 [] a' /\ av a' = vbar (av a).
Proof.
  intros H3 [t|l|b0 w gen tl|t w gen tl] a lo Hb Ha; cbn [base_ok item_acts] in *; [| |contradiction|contradiction].
  - destruct (tile_run H3 t lo a Hb Ha) as (a' & E & Ha'). exists a'. split; [exact E|]. split; [|exact (tile_av t a a' Hb E)].
    apply (ainvr_weak nor); [intros s []|exact Ha'].
  - exists (abar a). rewrite arun_app, (scs_run l a Hb), bar_run. split; [reflexivity|]. split; [|reflexivity].
    destruct Ha as (A & B & C & _). split; [exact A|split; [exact B|split; [exact C|exact I]]].
Qed.

Lemma items_run : 3 <= ns -> forall its a lo glo, Forall item_ok its -> gens_ok glo its -> vlo glo (av a) -> ainvr (pend 0) lo [] a ->
  exists a', arun (2 * ns) M T a (flat_map item_acts its) = Some a' /\ ainvr (pend 0) 0 [] a'.
Proof. intros H3.
  induction its as [|i its IH]; intros a lo glo Hf Hg Hv Ha.
  - exists a. split; [reflexivity|]. destruct Ha as (A & B & C & _). split; [exact A|split; [exact B|split; [exact C|exact I]]].
  - inversion Hf as [|? ? Hi Hf']; subst. cbn [flat_map]. rewrite arun_app.
    destruct i as [t|l|b w gen tl|t w gen tl].
    1, 2: destruct (base_run H3 _ a lo Hi Ha) as (a' & E & Ha' & Hav); rewrite E; cbv beta iota;
      apply (IH a' 0 glo Hf' Hg); [rewrite Hav; exact (vlo_bar _ _ Hv)|exact Ha'].
    + cbn [item_ok item_acts gens_ok] in Hi, Hg |- *. destruct Hi as (Hb & Hw & HM & Htl). destruct Hg as [Hl Hg].
      destruct (base_run H3 b a lo Hb Ha) as (a1 & E & Ha1 & Hav1). rewrite arun_app, E; cbv beta iota.
      assert (A1 : abar a1 = a1) by (destruct a1 as [q p v x]; unfold abar; cbn [av] in Hav1 |- *; rewrite Hav1, vbar_idem; reflexivity).
      rewrite arun_app.
      replace (arun (2 * ns) M T a1 (vote_acts w gen)) with (arun (2 * ns) M T (abar a1) (vote_acts w gen)) by (rewrite A1; reflexivity).
      rewrite (vote_run a1 w gen glo Hw HM Hl); [|rewrite Hav1; exact (vlo_bar _ _ Hv)].
      cbv beta iota. rewrite (scs_run tl _ Htl).
      apply (IH _ 0 (S gen) Hf' Hg); [cbn; lia|].
      destruct Ha1 as (A & B & C & _). split; [exact A|split; [exact B|split; [exact C|exact I]]].
    + cbn [item_ok item_acts gens_ok] in Hi, Hg |- *. destruct Hi as (Ht & Hw & HM & Htl). destruct Hg as [Hl Hg].
      destruct (tile_run H3 t lo a Ht Ha) as (a1 & E1 & Ha1).
      pose proof (tile_av t a a1 Ht E1) as Hav1.
      assert (A1 : abar a1 = a1) by (destruct a1 as [q p v x]; unfold abar; cbn [av] in Hav1 |- *; rewrite Hav1, vbar_idem; reflexivity).
      rewrite arun_app, E1; cbv beta iota.
      rewrite arun_app.
      replace (arun (2 * ns) M T a1 (vote_acts w gen)) with (arun (2 * ns) M T (abar a1) (vote_acts w gen)) by (rewrite A1; reflexivity).
      rewrite (vote_run a1 w gen glo Hw HM Hl); [|rewrite Hav1; exact (vlo_bar _ _ Hv)].
      cbv beta iota.
      set (a2 := mk_astate (aq a1) (ap a1) (aav a1) (Some (gen, true, true))).
      assert (Ha2 : ainv 0 [] a2) by (destruct Ha1 as (A & B & C & D); exact (conj A (conj B (conj C D)))).
      destruct (ep_run tl a2 Ha2 Htl) as (a3 & E3 & Ha3). rewrite arun_app, E3; cbv beta iota.
      rewrite bar_run; cbv beta iota.
      assert (Hv3 : vlo (S gen) (av (abar a3))).
      { apply vlo_bar. destruct (novote_run tl a2 a3 (novote_ep tl Htl) E3) as [-> | ->]; cbn; lia. }
      apply (IH (abar a3) 0 (S gen) Hf' Hg Hv3).
      apply (ainvr_weak nor); [intros s []|exact Ha3].
Qed.

Theorem ring_prog_items_bridge_safe : 3 <= ns -> forall ini its, layout_okb 1 (fun _ => T) = true -> 2 * ns <= M ->
  init_ok ini -> Forall item_ok its -> gens_ok 0 its -> bridge_safe (ring_st0g M T) (solo (ring_prog_items ini its)).
Proof. intros H3.
  intros ini its HT HM Hi Hits Hg. apply (arun_bridge_safe (2 * ns)); [exact HT|exact HM|]. unfold ring_prog_items.
  rewrite arun_app. destruct (init_run ini Hi) as (a & Ei & Ha). rewrite Ei. cbv beta iota.
  assert (Hv : vlo 0 (av a)).
  { assert (N : forallb novote ini = true) by (apply forallb_forall; intros x Hx; destruct (proj1 Hi x Hx) as [S|(s & ->)];
      [exact (novote_sc x S)|reflexivity]).
    destruct (novote_run ini _ a N Ei) as [-> | ->]; exact I. }
  destruct (items_run H3 its a 0 0 Hits Hg Hv Ha) as (a' & E & _). rewrite E. discriminate.
Qed.

Lemma base_settle : 3 <= ns -> forall b, base_ok b -> runs_to pre_at settled_at (item_acts b).
Proof.
  intros H3 [t|l|b0 wv gen tl|t wv gen tl] H; cbn [base_ok item_acts] in *; [exact (tile_settle H3 t H)| |contradiction|contradiction].
  apply runs_to_app with (Q := pre_at); [apply scs_settle; exact H|].
  apply (runs_to_weaken (fun _ => True) _ settled_at); auto. exact bar_settle.
Qed.

Lemma item_settle : 3 <= ns -> forall i, item_ok i -> runs_to pre_at pre_at (item_acts i).
Proof.
  intros H3 [t|l|b wv gen tl|t wv gen tl] H.
  1, 2: exact (runs_to_weaken pre_at pre_at settled_at pre_at _ (fun _ H => H) settled_pre (base_settle H3 _ H)).
  - cbn [item_ok item_acts] in *.
    destruct H as (Hb & _ & _ & Htl). apply runs_to_app with (Q := settled_at); [exact (base_settle H3 b Hb)|].
    apply runs_to_app with (Q := pre_at); [|apply scs_settle; exact Htl].
    settled_start. unfold vote_acts, rbar. cbn [settle_run settle_step]. cbn. eexists. split; [reflexivity|].
    split; [intros s []|]. split; [intros s [<-|[]]; reflexivity|]. repeat split.
  - cbn [item_ok item_acts] in *.
    destruct H as (Ht & _ & _ & Htl). apply runs_to_app with (Q := settled_at); [exact (tile_settle H3 t Ht)|].
    apply runs_to_app with (Q := fun _ => True).
    { settled_start. unfold vote_acts, rbar. cbn [settle_run settle_step]. cbn. eexists. split; [reflexivity|exact I]. }
    apply runs_to_app with (Q := fun _ => True); [exact (ep_settle tl Htl)|].
    apply (runs_to_weaken (fun _ => True) _ settled_at); [auto|exact settled_pre|exact bar_settle].
Qed.

Theorem ring_prog_items_settled : 3 <= ns -> forall ini its, init_ok ini -> Forall item_ok its ->
  thread_settled (ring_prog_items ini its).
Proof.
  intros H3 ini its Hi Hits. apply (runs_settled pre_at). unfold ring_prog_items.
  apply runs_to_app with (Q := pre_at); [exact (init_settle ini Hi)|].
  induction Hits as [|i its Hi' Hits IH]; [intros u Hu; exists u; split; [reflexivity|exact Hu]|].
  cbn [flat_map]. apply runs_to_app with (Q := pre_at); [exact (item_settle H3 i Hi')|exact IH].
Qed.

Theorem ring_prog_items_one_role_g : 3 <= ns -> forall ini its, layout_okb 1 (fun _ => T) = true -> 2 * ns <= M ->
  init_ok ini -> Forall item_ok its -> gens_ok 0 its ->
  bridge_safe (ring_st0g M T) (solo (ring_prog_items ini its)) /\ thread_settled (ring_prog_items ini its).
Proof. intros H3.
  intros ini its HT HM Hi Hits Hg.
  split; [exact (ring_prog_items_bridge_safe H3 ini its HT HM Hi Hits Hg)|exact (ring_prog_items_settled H3 ini its Hi Hits)].
Qed.

End RingProgram.

(** The 128-thread statements of the composites without a vote (ring of [2 * ns] slots). *)
Lemma layout_128 : layout_okb 1 (fun _ => 128) = true.
Proof. reflexivity. Qed.

Theorem ring_prog_one_role : forall ns, 0 < ns -> 3 <= ns -> forall ini ts, init_ok ns ini -> Forall (tile_ok ns 128) ts ->
  bridge_safe (ring_st0 (2 * ns)) (solo (ring_prog ns 128 ini ts)) /\ thread_settled (ring_prog ns 128 ini ts).
Proof.
  intros ns Hns H3 ini ts Hi Hts. unfold ring_st0. eapply ring_prog_one_role_g.
  all: first [exact layout_128|exact Hi|exact Hts|lia].
Qed.

Theorem ring_prog_items_one_role : forall ns, 0 < ns -> 3 <= ns -> forall ini its, init_ok ns ini ->
  Forall (item_ok ns 128 (2 * ns)) its ->
  bridge_safe (ring_st0 (2 * ns)) (solo (ring_prog_items ns 128 ini its)) /\ thread_settled (ring_prog_items ns 128 ini its).
Proof.
  intros ns Hns H3 ini its Hi Hits. unfold ring_st0. eapply ring_prog_items_one_role_g.
  all: first [exact layout_128|exact Hi|exact Hits|lia|exact (gens_ok_novote ns Hns 128 _ its 0 eq_refl Hits)].
Qed.

(** ** Negative theorems (review 027 Q4): the barriers and the waits are needed *)

(** An error the sequential run of a solo list reaches is reached by a schedule. *)
Fixpoint solo_err (st : epoch_state) (l : list epoch_action) : bool :=
  match l with
  | [] => false
  | a :: rest =>
      (match act_role a with Some 0 => true | _ => match a with ActBarSync _ [0] _ => true | _ => false end end) &&
      match epoch_step st a with
      | Some st' => solo_err st' rest
      | None => match epoch_step_outcome st a with StepErr => true | _ => false end
      end
  end.

Lemma solo_err_sched : forall l st p, (forall r, p r = solo l r) -> solo_err st l = true ->
  exists acts st1 p1 a p', bridge_sched st p acts st1 p1 /\ bridge_ready st1 p1 a p' /\ epoch_step_outcome st1 a = StepErr.
Proof.
  induction l as [|a l IH]; intros st p Hp H; [discriminate|].
  cbn [solo_err] in H. apply andb_prop in H as [Ha H].
  assert (R : exists p1, bridge_ready st p a p1 /\ forall r, p1 r = solo l r).
  { destruct a; cbn [act_role] in Ha;
      try (destruct r as [|r]; [|discriminate Ha]; eexists; split; [eapply ReadyRole; [exact (Hp 0)|reflexivity]|];
           intros [|r']; [reflexivity|apply Hp]);
      try discriminate Ha.
    destruct participants as [|[|x] [|y ps]]; try discriminate Ha.
    eexists. split; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; exists l; exact (Hp 0)|].
    intros [|r]; unfold pass_barrier; cbn; rewrite Hp; reflexivity. }
  destruct R as (p1 & R & Hp1).
  destruct (epoch_step st a) as [st'|] eqn:Es.
  - destruct (IH st' p1 Hp1 H) as (acts & st1 & p2 & b & p' & S & Rb & E).
    exists (a :: acts), st1, p2, b, p'. split; [econstructor; eassumption|split; assumption].
  - exists [], st, p, a, p1. split; [constructor|split; [exact R|]].
    destruct (epoch_step_outcome st a); try discriminate H; reflexivity.
Qed.

Theorem solo_err_not_safe : forall st l, solo_err st l = true -> ~ bridge_safe st (solo l).
Proof.
  intros st l H Safe. destruct (solo_err_sched l st (solo l) (fun _ => eq_refl) H) as (acts & st1 & p1 & a & p' & S & R & E).
  exact (Safe _ _ _ _ _ S R E).
Qed.

Fixpoint del_at (k : nat) (l : list epoch_action) : list epoch_action :=
  match l, k with
  | [], _ => []
  | _ :: t, 0 => t
  | x :: t, S k' => x :: del_at k' t
  end.

(** [wait_group k] becomes [wait_group (k + 1)]: one group fewer is waited for. *)
Fixpoint underwait_at (k : nat) (l : list epoch_action) : list epoch_action :=
  match l, k with
  | [], _ => []
  | ActCpAsyncWait r w :: t, 0 => ActCpAsyncWait r (S w) :: t
  | x :: t, 0 => x :: t
  | x :: t, S k' => x :: underwait_at k' t
  end.

Fixpoint ixs (f : epoch_action -> bool) (l : list epoch_action) (i : nat) : list nat :=
  match l with
  | [] => []
  | x :: t => if f x then i :: ixs f t (S i) else ixs f t (S i)
  end.

Definition is_bar (x : epoch_action) : bool := match x with ActBarSync _ _ _ => true | _ => false end.
Definition is_wait (x : epoch_action) : bool := match x with ActCpAsyncWait _ _ => true | _ => false end.

(** A concrete program: every group full, reads of both slots, two tiles (one with two windows before the peeled one,
    one with none), for [ns = 3] and [ns = 4] (the A100 tile configurations). *)
Definition rds (ns j : nat) : list epoch_action := [ActGenericRead 0 (sa ns j); ActGenericRead 0 (sb ns j)].
Definition full_tile (ns np : nat) : tile_ch :=
  mk_tile (fun st => iss [sa ns st; sb ns st]) (rds ns 0) np (fun w => iss [sa ns (w + ns - 1); sb ns (w + ns - 1)])
          (rds ns) (fun w => rds ns (S w)) (rds ns np) [] (fun _ => false).
Definition neg_ini (ns : nat) : list epoch_action := map (ActGenericWrite 0) [ns - 1; 2 * ns - 1].
Definition neg_prog (ns : nat) : list epoch_action := ring_prog ns 128 (neg_ini ns) [full_tile ns 2; full_tile ns 0].

Lemma rds_ok : forall ns j, forallb (rd_ok ns j) (rds ns j) = true.
Proof. intros ns j. unfold rds, rd_ok. cbn. rewrite !Nat.eqb_refl, !orb_true_r. reflexivity. Qed.

Lemma full_tile_ok : forall ns np, 3 <= ns -> tile_ok ns 128 (full_tile ns np).
Proof.
  intros ns np Hns. unfold tile_ok, full_tile. cbn [tc_pro tc_r0 tc_np tc_g tc_rw tc_rn tc_rp tc_ep].
  split; [intros st _; left; split; [apply iss_grp_ok; [lia|]; right; right; right; left; reflexivity|split; cbn; auto]|].
  split; [apply rds_ok|].
  split; [intros w; split; [apply iss_grp_ok; [lia|]; right; right; right; left; reflexivity|split; apply rds_ok]|].
  split; [apply rds_ok|apply EpSc; reflexivity].
Qed.

Lemma neg_ini_ok : forall ns, init_ok ns (neg_ini ns).
Proof.
  intros ns. split.
  - intros x Hx. apply in_map_iff in Hx as (s & <- & _). right. exists s. reflexivity.
  - reflexivity.
Qed.

(** The positive theorems apply to these programs. *)
Corollary neg_prog_one_role : forall ns, 3 <= ns ->
  bridge_safe (ring_st0 (2 * ns)) (solo (neg_prog ns)) /\ thread_settled (neg_prog ns).
Proof. intros ns Hns. apply ring_prog_one_role; [lia|exact Hns|apply neg_ini_ok|]. constructor; [apply full_tile_ok; exact Hns|constructor; [apply full_tile_ok; exact Hns|constructor]]. Qed.

Definition settle_fails (l : list epoch_action) : bool := match settle_run thread_sync0 l with None => true | Some _ => false end.

Definition bar_checks (ns : nat) : bool :=
  forallb (fun k => settle_fails (del_at k (neg_prog ns))) (removelast (ixs is_bar (neg_prog ns) 0)).
Definition wait_checks (ns : nat) : bool :=
  forallb (fun k => solo_err (ring_st0 (2 * ns)) (del_at k (neg_prog ns)) &&
                    solo_err (ring_st0 (2 * ns)) (underwait_at k (neg_prog ns)))
          (removelast (ixs is_wait (neg_prog ns) 0)).

(** (1) Deleting any [gpu.barrier] but the last one (after which the kernel only exits) leaves the list unsettled
    between the role's threads: the window barriers order the [ldmatrix] reads after the copies [wait_group] retired
    (RAW), the prologue barrier does the same for window 0 and orders the initialisation's stores before the first
    copies into their slots, and the tile-end barrier orders the last reads before the next tile's refill (WAR). *)
Theorem barrier_needed : forall ns, ns = 3 \/ ns = 4 ->
  forall k, In k (removelast (ixs is_bar (neg_prog ns) 0)) -> settle_run thread_sync0 (del_at k (neg_prog ns)) = None.
Proof.
  intros ns Hns k Hk.
  assert (C : bar_checks ns = true) by (destruct Hns as [->| ->]; vm_compute; reflexivity).
  unfold bar_checks in C. rewrite forallb_forall in C. specialize (C k Hk). unfold settle_fails in C.
  destruct (settle_run thread_sync0 (del_at k (neg_prog ns))); [discriminate|reflexivity].
Qed.

(** (2) Deleting any [wait_group] but the last tile's drain, or waiting for one group fewer, makes the epoch monitor
    reach an error in a schedule: a read of a slot whose copy is in flight, or a copy into one. *)
Theorem wait_needed : forall ns, ns = 3 \/ ns = 4 ->
  forall k, In k (removelast (ixs is_wait (neg_prog ns) 0)) ->
  ~ bridge_safe (ring_st0 (2 * ns)) (solo (del_at k (neg_prog ns))) /\
  ~ bridge_safe (ring_st0 (2 * ns)) (solo (underwait_at k (neg_prog ns))).
Proof.
  intros ns Hns k Hk.
  assert (C : wait_checks ns = true) by (destruct Hns as [->| ->]; vm_compute; reflexivity).
  unfold wait_checks in C. rewrite forallb_forall in C. specialize (C k Hk). apply andb_prop in C as [C1 C2].
  split; apply solo_err_not_safe; assumption.
Qed.

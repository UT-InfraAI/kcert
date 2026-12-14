(** * Concurrent Value/Dataflow Semantics for Async GPU Staging (KCert #1649, Phase 3a)

    Layer-1 pure-Stdlib dataflow semantics layered on the concurrent
    interleaving semantics [AsyncProtocolChecker.conc_step], generic over an
    abstract slot value type [V : Type].

    ** API summary (for porting refinements, e.g. the [cp.async] ring)

    - Data programs.  A data program is [data_pcs V := list (role_id * list
      (data_action V))].  Every slot-WRITING action carries its value by
      construction:
        - [DWrite r s f]     : generic SMEM store; the stored value is
                               [f (ds_loc dst r)], a function of the values
                               role [r] has read so far (its local view);
        - [DCpIssue r s v]   : [cp.async] issue of global value [v];
        - [DTmaIssue r m svs]: TMA issue on mbarrier [m] of the slots
                               [map fst svs], each paired with its value;
        - [DAct a]           : any other (non-writing) epoch action.
      [erase_da] / [erase_pcs] project a data program to the [role_pcs]
      consumed by [conc_step] ([DTmaIssue r m svs] erases to
      [ActMbarTmaIssue r m (map fst svs)]).  [da_wf] (decidable) rejects
      [DAct a] for the three writing epoch actions; [data_conc_step] only
      fires well-formed actions, and [dpcs_wf] is a hypothesis of the
      completeness theorems, so no write can be executed without its value.

    - Data states.  [data_state V] = epoch state [ds_epoch] + slot memory
      [ds_mem] + per-role local read view [ds_loc] + in-flight [cp.async]
      values [ds_cp r s] + in-flight TMA values [ds_tma m p s] (keyed by
      mbarrier and PHASE).

    - How async landing values travel.  A [cp.async] issue stores its value in
      [ds_cp r s]; it lands into [ds_mem s] at the [ActCpAsyncWait r keep]
      that retires [s] ([cp_slot_retires]).  A TMA issue on [m] stores each
      value in [ds_tma m p s], where [p] is the CURRENT phase of [m]; the
      value lands into [ds_mem s] at whatever step completes that phase
      ([tma_lands]: [s] owned by [OwnerTma m p] and [tma_slot_completes]),
      be it the environment [ActMbarTmaComplete], an [arrive] or an
      [expect_tx].  Landing is applied uniformly after every step.

    - Reads.  [ActGenericRead r s] and [ActWgmmaIssue r smem _] record the
      current [ds_mem] values into [ds_loc r]; later [DWrite r] values are
      functions of that view.

    - Semantics.  [data_conc_step] mirrors the three [ConcOk] cases of
      [conc_step] (local role step, synchronous barrier, environment TMA
      completion), with the memory effect [data_effect].  Simulation in both
      directions: [data_conc_step_sound] (every data step erases to a
      [conc_step ... (ConcOk ..)]) and [data_conc_step_complete] (every
      [ConcOk] step of an erased well-formed program lifts, so all
      interleavings are covered); lifted to [conc_reach_n] by
      [data_reach_sound] / [data_reach_complete]; [data_reach_epoch_inv] and
      [data_concurrent_no_err] lift [concurrent_no_err]; [data_reach_inv] is
      the induction principle for data invariants.

    - Hazard lemmas (concurrent): [data_conc_step_no_overwrite_while_wgmma_reading],
      [data_conc_step_no_overwrite_while_tma_in_flight],
      [data_effect_no_overwrite_while_cp_async_in_flight]; commit lemmas
      [data_effect_tma_lands], [data_effect_cp_wait_commits],
      [data_effect_write_sets_mem], read lemmas [data_effect_read_records],
      [data_effect_wgmma_records].

    - Generic epoch facts used by refinements: [epoch_step_owner_tma_origin]
      (a slot becomes [OwnerTma m p] only by a TMA issue in phase [p]) and
      [epoch_step_mbar_phase] (mbarrier phases never decrease, advance by at
      most one, and only via [expect_tx]/[arrive]/[tma_complete] on that
      mbarrier). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import AsyncProtocolChecker.
Import ListNotations.

(** ** Part A: Generic Epoch-Step Facts *)

Lemma epoch_step_outcome_ok_core : forall st a st',
  epoch_step_outcome st a = StepOk st' ->
  act_wf st a = true /\ epoch_step_core st a = Some st'.
Proof.
  intros st a st' H.
  pose proof (epoch_step_outcome_compat st a) as Hc. rewrite H in Hc.
  unfold epoch_step in Hc.
  destruct (act_wf st a); [split; [reflexivity | exact Hc] | discriminate].
Qed.

Lemma fold_left_invariant : forall (A B : Type) (P : B -> Prop) (f : B -> A -> B)
    (l : list A) (b : B),
  P b -> (forall acc y, P acc -> P (f acc y)) -> P (fold_left f l b).
Proof.
  intros A B P f l; induction l as [|y l IH]; intros b Hb Hf; simpl; auto.
Qed.

Lemma es_slots_upd_slot : forall st s sl x,
  es_slots (upd_slot st s sl) x = if Nat.eqb x s then sl else es_slots st x.
Proof. reflexivity. Qed.
Lemma es_slots_upd_role : forall st r rs, es_slots (upd_role st r rs) = es_slots st.
Proof. reflexivity. Qed.
Lemma es_slots_upd_mbar : forall st m mb, es_slots (upd_mbar st m mb) = es_slots st.
Proof. reflexivity. Qed.
Lemma es_mbars_upd_slot : forall st s sl, es_mbars (upd_slot st s sl) = es_mbars st.
Proof. reflexivity. Qed.
Lemma es_mbars_upd_role : forall st r rs, es_mbars (upd_role st r rs) = es_mbars st.
Proof. reflexivity. Qed.
Lemma es_mbars_upd_mbar : forall st m mb x,
  es_mbars (upd_mbar st m mb) x = if Nat.eqb x m then Some mb else es_mbars st x.
Proof. reflexivity. Qed.

Lemma es_slots_set_unfenced : forall st l, es_slots (set_unfenced st l) = es_slots st.
Proof. reflexivity. Qed.
Lemma es_mbars_set_unfenced : forall st l, es_mbars (set_unfenced st l) = es_mbars st.
Proof. reflexivity. Qed.
Lemma es_roles_set_unfenced : forall st l, es_roles (set_unfenced st l) = es_roles st.
Proof. reflexivity. Qed.
Lemma es_slots_log_sync : forall st ps, es_slots (log_sync st ps) = es_slots st.
Proof. reflexivity. Qed.
Lemma es_mbars_log_sync : forall st ps, es_mbars (log_sync st ps) = es_mbars st.
Proof. reflexivity. Qed.
Lemma es_slots_bar_bind : forall st b ps n, es_slots (bar_bind st b ps n) = es_slots st.
Proof. intros st b ps n. unfold bar_bind. destruct (es_bars st b); reflexivity. Qed.
Lemma es_mbars_bar_bind : forall st b ps n, es_mbars (bar_bind st b ps n) = es_mbars st.
Proof. intros st b ps n. unfold bar_bind. destruct (es_bars st b); reflexivity. Qed.

Ltac core_inv H :=
  repeat match type of H with
  | Some _ = Some _ => injection H as H; subst
  | None = Some _ => discriminate H
  | (if ?c then _ else _) = Some _ => destruct c eqn:?
  | (match ?e with _ => _ end) = Some _ => destruct e eqn:?
  end.

Ltac owner_back H :=
  cbv beta in H;
  unfold release_wgmma_owner, add_wgmma_owner, flag_slot in H;
  repeat first
   [ progress rewrite ?es_slots_set_unfenced, ?es_slots_upd_slot, ?es_slots_upd_role, ?es_slots_upd_mbar in H
   | match type of H with
     | context [if Nat.eqb ?a ?b then _ else _] =>
         destruct (Nat.eqb_spec a b); [try subst|]
     | context [match ?e with _ => _ end] => destruct e eqn:?
     end ];
  cbn [sl_owner] in H; congruence.

Lemma fold_owner_back : forall (A : Type) (f : epoch_state -> A -> epoch_state) l st0 x m p,
  (forall acc y, sl_owner (es_slots (f acc y) x) = OwnerTma m p ->
                 sl_owner (es_slots acc x) = OwnerTma m p) ->
  sl_owner (es_slots (fold_left f l st0) x) = OwnerTma m p ->
  sl_owner (es_slots st0 x) = OwnerTma m p.
Proof.
  intros A f l st0 x m p Hb.
  apply (fold_left_invariant A epoch_state
           (fun acc => sl_owner (es_slots acc x) = OwnerTma m p ->
                       sl_owner (es_slots st0 x) = OwnerTma m p)).
  - auto.
  - intros acc y IH H. apply IH, Hb with (y := y), H.
Qed.

Lemma mbar_maybe_complete_owner_back : forall st m mb x m' p,
  sl_owner (es_slots (mbar_maybe_complete st m mb) x) = OwnerTma m' p ->
  sl_owner (es_slots st x) = OwnerTma m' p.
Proof.
  intros st m mb x m' p H. unfold mbar_maybe_complete in H.
  destruct (_ && _ && _).
  - apply fold_owner_back in H; [exact H|].
    intros acc y Hy. owner_back Hy.
  - exact H.
Qed.

Ltac owner_solve Hown :=
  first [ exact Hown
        | rewrite es_slots_set_unfenced in Hown; owner_solve Hown
        | rewrite es_slots_log_sync in Hown; owner_solve Hown
        | rewrite es_slots_bar_bind in Hown; owner_solve Hown
        | apply mbar_maybe_complete_owner_back in Hown; owner_solve Hown
        | apply fold_owner_back in Hown; [owner_solve Hown | intros acc y Hy; owner_back Hy]
        | owner_back Hown ].

(** A slot becomes [OwnerTma m p] only by a TMA issue on [m] in phase [p]. *)
Theorem epoch_step_owner_tma_origin : forall st a st' x m p,
  epoch_step_outcome st a = StepOk st' ->
  sl_owner (es_slots st' x) = OwnerTma m p ->
  sl_owner (es_slots st x) = OwnerTma m p \/
  (exists r slots mb, a = ActMbarTmaIssue r m slots /\ In x slots /\
                      es_mbars st m = Some mb /\ mb_phase mb = p).
Proof.
  intros st a st' x m p Hstep Hown.
  apply epoch_step_outcome_ok_core in Hstep as [_ Hcore].
  destruct a; cbn [epoch_step_core] in Hcore; core_inv Hcore;
    try (left; owner_solve Hown; fail).
  (* ActMbarTmaIssue *)
  - set (body := fun acc s0 =>
          upd_slot acc s0
            (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) VisNone
               (OwnerTma m0 (mb_phase m1)))) in Hown.
    assert (Hgen : forall l st0,
      sl_owner (es_slots (fold_left body l st0) x) = OwnerTma m p ->
      sl_owner (es_slots st0 x) = OwnerTma m p \/ (In x l /\ m0 = m /\ mb_phase m1 = p)).
    { induction l as [|y l IH]; intros st0 H; simpl in H; [left; exact H|].
      destruct (IH _ H) as [H1 | [Hin [Hm Hp]]]; [| right; split; [right; exact Hin | split; assumption]].
      unfold body in H1. rewrite es_slots_upd_slot in H1.
      destruct (Nat.eqb_spec x y) as [-> | Hne].
      - cbn [sl_owner] in H1. injection H1 as <- <-. right; split; [left; reflexivity | split; reflexivity].
      - left; exact H1. }
    destruct (Hgen _ _ Hown) as [H1 | [Hin [<- <-]]].
    + left. rewrite es_slots_upd_mbar in H1. exact H1.
    + right. exists r, slots, m1. repeat split; assumption.
Qed.

Lemma fold_mbars_eq : forall (A : Type) (f : epoch_state -> A -> epoch_state) l st0,
  (forall acc y, es_mbars (f acc y) = es_mbars acc) ->
  es_mbars (fold_left f l st0) = es_mbars st0.
Proof.
  intros A f l st0 Hb.
  apply (fold_left_invariant A epoch_state (fun acc => es_mbars acc = es_mbars st0)).
  - reflexivity.
  - intros acc y IH. rewrite Hb. exact IH.
Qed.

Ltac mbars_body :=
  intros acc y; cbv beta;
  repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
  reflexivity.

Lemma mbar_maybe_complete_mbars : forall st m mb,
  (exists mb', es_mbars (mbar_maybe_complete st m mb) m = Some mb' /\
               (mb_phase mb' = mb_phase mb \/ mb_phase mb' = S (mb_phase mb))) /\
  (forall x, x <> m -> es_mbars (mbar_maybe_complete st m mb) x = es_mbars st x).
Proof.
  intros st m mb. unfold mbar_maybe_complete.
  destruct (_ && _ && _).
  - rewrite fold_mbars_eq by mbars_body.
    split.
    + eexists; split; [rewrite es_mbars_upd_mbar, Nat.eqb_refl; reflexivity | right; reflexivity].
    + intros x Hx. rewrite es_mbars_upd_mbar. destruct (Nat.eqb_spec x m); [contradiction | reflexivity].
  - split.
    + eexists; split; [rewrite es_mbars_upd_mbar, Nat.eqb_refl; reflexivity | left; reflexivity].
    + intros x Hx. rewrite es_mbars_upd_mbar. destruct (Nat.eqb_spec x m); [contradiction | reflexivity].
Qed.

(** Actions that may complete a phase of mbarrier [m]. *)
Definition mbar_completing (a : epoch_action) (m : mbar_id) : Prop :=
  match a with
  | ActMbarExpectTx _ m' _ _ | ActMbarArrive _ m' _ _ | ActMbarTmaComplete m' | ActMbarArriveWarps _ m' => m' = m
  | _ => False
  end.

(** Mbarrier phases never decrease, advance by at most one per step, and only
    through [expect_tx] / [arrive] / [tma_complete] on that mbarrier. *)
Theorem epoch_step_mbar_phase : forall st a st' m mb,
  epoch_step_outcome st a = StepOk st' ->
  es_mbars st m = Some mb ->
  exists mb', es_mbars st' m = Some mb' /\
    (mb_phase mb' = mb_phase mb \/
     (mb_phase mb' = S (mb_phase mb) /\ mbar_completing a m)).
Proof.
  intros st a st' m mb Hstep Hmb.
  apply epoch_step_outcome_ok_core in Hstep as [_ Hcore].
  assert (Hsame : es_mbars st' = es_mbars st ->
                  exists mb', es_mbars st' m = Some mb' /\
                    (mb_phase mb' = mb_phase mb \/ (mb_phase mb' = S (mb_phase mb) /\ mbar_completing a m)))
    by (intros E; rewrite E; exists mb; split; [exact Hmb | left; reflexivity]).
  assert (Hmc : forall m0 mb0 mb1, es_mbars st m0 = Some mb0 -> mb_phase mb1 = mb_phase mb0 ->
                  mbar_completing a m0 ->
                  st' = mbar_maybe_complete st m0 mb1 ->
                  exists mb', es_mbars st' m = Some mb' /\
                    (mb_phase mb' = mb_phase mb \/ (mb_phase mb' = S (mb_phase mb) /\ mbar_completing a m))).
  { intros m0 mb0 mb1 Hm0 Hph Hc ->.
    destruct (mbar_maybe_complete_mbars st m0 mb1) as [[mb' [Hm' Hp']] Hoth].
    destruct (Nat.eq_dec m m0) as [-> | Hne].
    - rewrite Hm0 in Hmb. injection Hmb as <-. exists mb'. split; [exact Hm'|].
      rewrite Hph in Hp'. destruct Hp' as [Hp' | Hp']; [left; exact Hp' | right; split; [exact Hp' | exact Hc]].
    - rewrite (Hoth m Hne). exists mb. split; [exact Hmb | left; reflexivity]. }
  destruct a; cbn [epoch_step_core] in Hcore; core_inv Hcore;
    try (apply Hsame; rewrite ?es_mbars_set_unfenced;
         first [ reflexivity | rewrite fold_mbars_eq by mbars_body; reflexivity ]; fail);
    try (match goal with |- context [mbar_maybe_complete st ?k _] =>
           eapply (Hmc k); [eassumption | idtac | reflexivity | reflexivity]; reflexivity end; fail).
  - (* BarSync *)
    apply Hsame.
    unfold bar_sync_apply.
    repeat first [ rewrite fold_mbars_eq by (intros acc y; reflexivity)
                 | rewrite es_mbars_log_sync
                 | rewrite es_mbars_bar_bind
                 | progress cbn [es_mbars upd_role set_unfenced] ].
    reflexivity.
  - (* MbarInit *)
    rewrite es_mbars_upd_mbar. destruct (Nat.eqb_spec m m0) as [-> | Hne]; [congruence|].
    exists mb. split; [exact Hmb | left; reflexivity].
  - (* FenceMbarInit *)
    cbn [es_mbars]. rewrite Hmb.
    destruct (Nat.eqb (mb_init_role mb) r); eexists; (split; [reflexivity | left; reflexivity]).
  - (* TmaIssue *)
    rewrite fold_mbars_eq by mbars_body. rewrite es_mbars_upd_mbar.
    destruct (Nat.eqb_spec m m0) as [-> | Hne].
    + rewrite Heqo in Hmb. injection Hmb as <-. eexists; split; [reflexivity | left; reflexivity].
    + exists mb. split; [exact Hmb | left; reflexivity].
  - (* ClusterSync *)
    apply Hsame.
    unfold bar_sync_apply.
    repeat first [ rewrite fold_mbars_eq by (intros acc y; reflexivity)
                 | rewrite es_mbars_log_sync
                 | rewrite es_mbars_bar_bind
                 | progress cbn [es_mbars upd_role] ].
    reflexivity.
Qed.

(** ** Part B: Data Programs, Data States and the Data Effect of a Step *)

(** Data actions: every slot-writing action carries its value(s). *)
Inductive data_action (V : Type) : Type :=
| DWrite (r : role_id) (s : slot_id) (f : (slot_id -> option V) -> V)
| DCpIssue (r : role_id) (s : slot_id) (v : V)
| DTmaIssue (r : role_id) (m : mbar_id) (svs : list (slot_id * V))
| DAct (a : epoch_action).
Arguments DWrite {V} _ _ _. Arguments DCpIssue {V} _ _ _.
Arguments DTmaIssue {V} _ _ _. Arguments DAct {V} _.

Definition erase_da {V : Type} (da : data_action V) : epoch_action :=
  match da with
  | DWrite r s _ => ActGenericWrite r s
  | DCpIssue r s _ => ActCpAsyncIssue r s
  | DTmaIssue r m svs => ActMbarTmaIssue r m (map fst svs)
  | DAct a => a
  end.

(** The epoch actions that write slot contents (directly or asynchronously).
    A vote store writes a flag bank, never a data slot; the values of flag
    words are the subject of [AsyncVoteFlag]. *)
Definition epoch_action_writes_slot (a : epoch_action) : bool :=
  match a with
  | ActGenericWrite _ _ | ActCpAsyncIssue _ _ | ActMbarTmaIssue _ _ _ => true
  | _ => false
  end.

(** Decidable well-formedness: a writing epoch action may only appear through
    its value-carrying constructor. *)
Definition da_wf {V : Type} (da : data_action V) : bool :=
  match da with
  | DAct a => negb (epoch_action_writes_slot a)
  | _ => true
  end.

Definition data_pcs (V : Type) : Type := list (role_id * list (data_action V)).

Definition erase_pcs {V : Type} (dpcs : data_pcs V) : role_pcs :=
  map (fun p => (fst p, map erase_da (snd p))) dpcs.

Definition dpcs_wf {V : Type} (dpcs : data_pcs V) : bool :=
  forallb (fun p => forallb da_wf (snd p)) dpcs.

Fixpoint lookup_dpc {V : Type} (r : role_id) (dpcs : data_pcs V)
    : option (list (data_action V)) :=
  match dpcs with
  | [] => None
  | (r', acts) :: rest => if Nat.eqb r' r then Some acts else lookup_dpc r rest
  end.

Fixpoint update_dpc {V : Type} (r : role_id) (acts : list (data_action V))
    (dpcs : data_pcs V) : data_pcs V :=
  match dpcs with
  | [] => []
  | (r', old) :: rest =>
      if Nat.eqb r' r then (r, acts) :: rest else (r', old) :: update_dpc r acts rest
  end.

Fixpoint advance_barrier_dpcs {V : Type} (participants : list role_id)
    (dpcs : data_pcs V) : data_pcs V :=
  match dpcs with
  | [] => []
  | (r, acts) :: rest =>
      let acts' :=
        if nat_in_list r participants then
          match acts with _ :: tl => tl | [] => [] end
        else acts in
      (r, acts') :: advance_barrier_dpcs participants rest
  end.

(** Data states: epoch state + slot memory + per-role read view + in-flight
    [cp.async] values (per role and slot) + in-flight TMA values (per
    mbarrier, phase and slot). *)
Record data_state (V : Type) : Type := mk_data_state {
  ds_epoch : epoch_state;
  ds_mem : slot_id -> option V;
  ds_loc : role_id -> slot_id -> option V;
  ds_cp : role_id -> slot_id -> option V;
  ds_tma : mbar_id -> nat -> slot_id -> option V
}.
Arguments mk_data_state {V} _ _ _ _ _.
Arguments ds_epoch {V} _. Arguments ds_mem {V} _ _. Arguments ds_loc {V} _ _ _.
Arguments ds_cp {V} _ _ _. Arguments ds_tma {V} _ _ _ _.

Definition init_data_state {V : Type} (st : epoch_state) : data_state V :=
  mk_data_state st (fun _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ _ _ => None).

Fixpoint slot_assoc {V : Type} (x : slot_id) (svs : list (slot_id * V)) : option V :=
  match svs with
  | [] => None
  | (y, v) :: rest => if Nat.eqb x y then Some v else slot_assoc x rest
  end.

Definition mbar_phase_of (st : epoch_state) (m : mbar_id) : nat :=
  match es_mbars st m with Some mb => mb_phase mb | None => 0 end.

(** ** Retirement & Completion Predicates *)

Definition cp_slot_retires
    (st : epoch_state) (r : role_id) (keep : nat) (s : slot_id) : bool :=
  let rs := es_roles st r in
  let q := rs_cp_queue rs in
  let retire_n := length q - keep in
  let retired := concat (firstn retire_n q) in
  let still := rs_cp_pending rs ++ concat (skipn retire_n q) in
  nat_in_list s retired && negb (nat_in_list s still) &&
  match sl_owner (es_slots st s) with
  | OwnerCpAsync r' => Nat.eqb r' r
  | _ => false
  end.

Definition tma_slot_completes
    (st st' : epoch_state) (m : mbar_id) (s : slot_id) : bool :=
  match es_mbars st m, es_mbars st' m with
  | Some mb, Some mb' =>
      (mb_phase mb <? mb_phase mb') &&
      nat_in_list s (mb_phase_slots mb) &&
      match sl_owner (es_slots st s) with
      | OwnerTma m' p' => Nat.eqb m' m && Nat.eqb p' (mb_phase mb)
      | _ => false
      end
  | _, _ => false
  end.

(** Slot [x] lands a TMA value in the step [st -> st']: it is owned by
    [OwnerTma m p] and the step completes phase [p] of [m]. *)
Definition tma_lands (st st' : epoch_state) (x : slot_id) : option (mbar_id * nat) :=
  match sl_owner (es_slots st x) with
  | OwnerTma m p => if tma_slot_completes st st' m x then Some (m, p) else None
  | _ => None
  end.

Definition mbar_completed_phase (st st' : epoch_state) (m : mbar_id) (p : nat) : Prop :=
  exists mb mb',
    es_mbars st m = Some mb /\ es_mbars st' m = Some mb' /\
    mb_phase mb = p /\ p < mb_phase mb'.

(** The data effect of executing [da] (whose erased epoch step yields [st']). *)
Definition data_effect {V : Type} (dst : data_state V) (da : data_action V)
    (st' : epoch_state) : data_state V :=
  let st := ds_epoch dst in
  let mem1 :=
    match da with
    | DWrite r s f => fun x => if Nat.eqb x s then Some (f (ds_loc dst r)) else ds_mem dst x
    | DAct (ActCpAsyncWait r keep) =>
        fun x => if cp_slot_retires st r keep x then ds_cp dst r x else ds_mem dst x
    | _ => ds_mem dst
    end in
  let mem' := fun x =>
    match tma_lands st st' x with
    | Some (m, p) => ds_tma dst m p x
    | None => mem1 x
    end in
  let loc' :=
    match da with
    | DAct (ActGenericRead r s) =>
        fun r' x => if Nat.eqb r' r && Nat.eqb x s then ds_mem dst x else ds_loc dst r' x
    | DAct (ActWgmmaIssue r smem _) =>
        fun r' x => if Nat.eqb r' r && nat_in_list x smem then ds_mem dst x else ds_loc dst r' x
    | _ => ds_loc dst
    end in
  let cp' :=
    match da with
    | DCpIssue r s v => fun r' x => if Nat.eqb r' r && Nat.eqb x s then Some v else ds_cp dst r' x
    | _ => ds_cp dst
    end in
  let tma' :=
    match da with
    | DTmaIssue r m svs =>
        fun m' p' x =>
          if Nat.eqb m' m && Nat.eqb p' (mbar_phase_of st m) then
            match slot_assoc x svs with Some v => Some v | None => ds_tma dst m' p' x end
          else ds_tma dst m' p' x
    | _ => ds_tma dst
    end in
  mk_data_state st' mem' loc' cp' tma'.

(** ** Concurrent Data Semantics *)

Inductive data_conc_step {V : Type}
    : data_state V -> data_pcs V -> data_state V -> data_pcs V -> Prop :=
| DConcLocal : forall dst dpcs r da rest st',
    lookup_dpc r dpcs = Some (da :: rest) ->
    da_wf da = true ->
    is_local_action (erase_da da) = true ->
    epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
    data_conc_step dst dpcs (data_effect dst da st') (update_dpc r rest dpcs)
| DConcBarrier : forall dst dpcs b participants threads st',
    participants <> [] ->
    all_at_barrier b participants threads (erase_pcs dpcs) ->
    epoch_step_outcome (ds_epoch dst) (ActBarSync b participants threads) = StepOk st' ->
    data_conc_step dst dpcs
      (data_effect dst (DAct (ActBarSync b participants threads)) st')
      (advance_barrier_dpcs participants dpcs)
| DConcEnvTma : forall dst dpcs m mb st',
    es_mbars (ds_epoch dst) m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    epoch_step_outcome (ds_epoch dst) (ActMbarTmaComplete m) = StepOk st' ->
    data_conc_step dst dpcs (data_effect dst (DAct (ActMbarTmaComplete m)) st') dpcs.

Inductive data_conc_reach_n {V : Type}
    : nat -> data_state V -> data_pcs V -> data_state V -> data_pcs V -> Prop :=
| DReachRefl : forall d p, data_conc_reach_n 0 d p d p
| DReachStep : forall n d p d1 p1 d2 p2,
    data_conc_step d p d1 p1 ->
    data_conc_reach_n n d1 p1 d2 p2 ->
    data_conc_reach_n (S n) d p d2 p2.

(** ** Erasure Commutes with Program-Counter Operations *)

Lemma lookup_erase : forall V r (dpcs : data_pcs V),
  lookup_pc r (erase_pcs dpcs) = option_map (map erase_da) (lookup_dpc r dpcs).
Proof.
  intros V r dpcs. induction dpcs as [|[r' l] rest IH]; simpl; [reflexivity|].
  destruct (Nat.eqb r' r); [reflexivity | exact IH].
Qed.

Lemma update_erase : forall V r (l : list (data_action V)) dpcs,
  erase_pcs (update_dpc r l dpcs) = update_pc r (map erase_da l) (erase_pcs dpcs).
Proof.
  intros V r l dpcs. induction dpcs as [|[r' l'] rest IH]; simpl; [reflexivity|].
  destruct (Nat.eqb r' r); simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma advance_erase : forall V ps (dpcs : data_pcs V),
  erase_pcs (advance_barrier_dpcs ps dpcs) = advance_barrier_pcs ps (erase_pcs dpcs).
Proof.
  intros V ps dpcs. induction dpcs as [|[r l] rest IH]; simpl; [reflexivity|].
  rewrite IH. destruct (nat_in_list r ps); [destruct l|]; reflexivity.
Qed.

Lemma lookup_dpc_wf : forall V r (dpcs : data_pcs V) l,
  dpcs_wf dpcs = true -> lookup_dpc r dpcs = Some l -> forallb da_wf l = true.
Proof.
  intros V r dpcs l. induction dpcs as [|[r' l'] rest IH]; simpl; [discriminate|].
  intros Hwf Hlk. apply andb_true_iff in Hwf as [H1 H2].
  destruct (Nat.eqb r' r); [injection Hlk as <-; exact H1 | exact (IH H2 Hlk)].
Qed.

Lemma update_dpc_wf : forall V r (l : list (data_action V)) dpcs,
  dpcs_wf dpcs = true -> forallb da_wf l = true -> dpcs_wf (update_dpc r l dpcs) = true.
Proof.
  intros V r l dpcs. induction dpcs as [|[r' l'] rest IH]; simpl; [reflexivity|].
  intros Hwf Hl. apply andb_true_iff in Hwf as [H1 H2].
  destruct (Nat.eqb r' r); simpl; rewrite ?Hl, ?H1, ?H2; [reflexivity|].
  rewrite IH by assumption. reflexivity.
Qed.

Lemma advance_dpcs_wf : forall V ps (dpcs : data_pcs V),
  dpcs_wf dpcs = true -> dpcs_wf (advance_barrier_dpcs ps dpcs) = true.
Proof.
  intros V ps dpcs. induction dpcs as [|[r l] rest IH]; simpl; [reflexivity|].
  intros Hwf. apply andb_true_iff in Hwf as [H1 H2].
  rewrite IH by exact H2. rewrite andb_true_r.
  destruct (nat_in_list r ps); [destruct l as [|a l]; [reflexivity|] |exact H1].
  simpl in H1. apply andb_true_iff in H1 as [_ H1]. exact H1.
Qed.

Lemma data_effect_epoch : forall V (dst : data_state V) da st',
  ds_epoch (data_effect dst da st') = st'.
Proof. reflexivity. Qed.

(** ** Simulation: Data Steps vs. [conc_step] *)

Theorem data_conc_step_sound : forall V (dst dst' : data_state V) dpcs dpcs',
  data_conc_step dst dpcs dst' dpcs' ->
  conc_step (ds_epoch dst) (erase_pcs dpcs) (ConcOk (ds_epoch dst') (erase_pcs dpcs')).
Proof.
  intros V dst dst' dpcs dpcs' H. destruct H; rewrite data_effect_epoch.
  - rewrite update_erase. eapply ConcStepLocalOk; [| eassumption | eassumption].
    rewrite lookup_erase, H. reflexivity.
  - rewrite advance_erase. eapply ConcStepBarrierOk; eassumption.
  - eapply ConcStepEnvTmaOk; eassumption.
Qed.

Theorem data_conc_step_complete : forall V (dst : data_state V) dpcs st' pcs',
  dpcs_wf dpcs = true ->
  conc_step (ds_epoch dst) (erase_pcs dpcs) (ConcOk st' pcs') ->
  exists dst' dpcs',
    data_conc_step dst dpcs dst' dpcs' /\
    ds_epoch dst' = st' /\ erase_pcs dpcs' = pcs' /\ dpcs_wf dpcs' = true.
Proof.
  intros V dst dpcs st' pcs' Hwf H.
  inversion H as [? ? r act rest ? Hlk Hla Hok
                 | |
                 | ? ? b participants threads ? Hne Hall Hok
                 |
                 | ? ? m mb ? Hmb Hlt Hok |]; subst.
  - rewrite lookup_erase in Hlk.
    destruct (lookup_dpc r dpcs) as [dl|] eqn:Elk; [|discriminate].
    injection Hlk as Hdl. destruct dl as [|da drest]; [discriminate|].
    injection Hdl as Hact Hrest. subst.
    pose proof (lookup_dpc_wf V r dpcs _ Hwf Elk) as Hl. simpl in Hl.
    apply andb_true_iff in Hl as [Hda Hrw].
    eexists; eexists; split; [eapply DConcLocal; eassumption|].
    split; [reflexivity|]. split; [apply update_erase | apply update_dpc_wf; assumption].
  - eexists; eexists; split; [eapply DConcBarrier; eassumption|].
    split; [reflexivity|]. split; [apply advance_erase | apply advance_dpcs_wf; exact Hwf].
  - eexists; eexists; split; [eapply DConcEnvTma; eassumption|].
    split; [reflexivity|]. split; [reflexivity | exact Hwf].
Qed.

Lemma data_conc_step_wf : forall V (dst dst' : data_state V) dpcs dpcs',
  dpcs_wf dpcs = true -> data_conc_step dst dpcs dst' dpcs' -> dpcs_wf dpcs' = true.
Proof.
  intros V dst dst' dpcs dpcs' Hwf H. destruct H.
  - pose proof (lookup_dpc_wf V r dpcs _ Hwf H) as Hl. simpl in Hl.
    apply andb_true_iff in Hl as [_ Hl]. apply update_dpc_wf; assumption.
  - apply advance_dpcs_wf; exact Hwf.
  - exact Hwf.
Qed.

Theorem data_reach_sound : forall V n (d d' : data_state V) p p',
  data_conc_reach_n n d p d' p' ->
  conc_reach_n n (ds_epoch d) (erase_pcs p) (ds_epoch d') (erase_pcs p').
Proof.
  intros V n d d' p p' H. induction H; [constructor|].
  econstructor; [apply data_conc_step_sound; eassumption | exact IHdata_conc_reach_n].
Qed.

(** Every interleaving of the erased program is covered by a data run. *)
Theorem data_reach_complete : forall V n st pcs st' pcs',
  conc_reach_n n st pcs st' pcs' ->
  forall (d : data_state V) p,
    ds_epoch d = st -> erase_pcs p = pcs -> dpcs_wf p = true ->
    exists d' p', data_conc_reach_n n d p d' p' /\
                  ds_epoch d' = st' /\ erase_pcs p' = pcs' /\ dpcs_wf p' = true.
Proof.
  intros V n st pcs st' pcs' H.
  induction H as [st pcs | n st pcs st1 pcs1 st2 pcs2 Hs Hr IH]; intros d p Hd Hp Hwf.
  - exists d, p. split; [constructor | auto].
  - subst. destruct (data_conc_step_complete V d p st1 pcs1 Hwf Hs)
      as [d1 [p1 [Hds [Hd1 [Hp1 Hwf1]]]]].
    destruct (IH d1 p1 Hd1 Hp1 Hwf1) as [d' [p' [Hr' Hrest]]].
    exists d', p'. split; [econstructor; eassumption | exact Hrest].
Qed.

(** Induction principle for data invariants over all data interleavings. *)
Theorem data_reach_inv : forall V (DInv : data_state V -> data_pcs V -> Prop) (d0 : data_state V) (p0 : data_pcs V),
  DInv d0 p0 ->
  (forall d p d' p', DInv d p -> data_conc_step d p d' p' -> DInv d' p') ->
  forall n d p, data_conc_reach_n n d0 p0 d p -> DInv d p.
Proof.
  intros V DInv d0 p0 H0 Hstep n d p Hr.
  induction Hr; [exact H0 | apply IHHr; eapply Hstep; eassumption].
Qed.

(** Lifting [concurrent_no_err]: every data-reachable state satisfies the
    epoch invariant and cannot step to [ConcErr]. *)
Theorem data_reach_epoch_inv :
  forall V (Inv : epoch_state -> role_pcs -> Prop) (d0 : data_state V) (p0 : data_pcs V),
    Inv (ds_epoch d0) (erase_pcs p0) ->
    (forall st pcs,
       Inv st pcs ->
       (forall st' pcs', conc_step st pcs (ConcOk st' pcs') -> Inv st' pcs') /\
       ~ conc_step st pcs ConcErr) ->
    forall n (d : data_state V) (p : data_pcs V), data_conc_reach_n n d0 p0 d p ->
      Inv (ds_epoch d) (erase_pcs p) /\ ~ conc_step (ds_epoch d) (erase_pcs p) ConcErr.
Proof.
  intros V Inv d0 p0 H0 Hstep n d p Hr.
  assert (HI : Inv (ds_epoch d) (erase_pcs p)).
  { apply (data_reach_inv V (fun d p => Inv (ds_epoch d) (erase_pcs p)) d0 p0 H0)
      with (n := n); [| exact Hr].
    intros d1 p1 d2 p2 Hi Hs. apply (proj1 (Hstep _ _ Hi)). apply data_conc_step_sound; exact Hs. }
  split; [exact HI | exact (proj2 (Hstep _ _ HI))].
Qed.

Theorem data_concurrent_no_err :
  forall V (Inv : epoch_state -> role_pcs -> Prop) (d0 : data_state V) (p0 : data_pcs V),
    Inv (ds_epoch d0) (erase_pcs p0) ->
    (forall st pcs,
       Inv st pcs ->
       (forall st' pcs', conc_step st pcs (ConcOk st' pcs') -> Inv st' pcs') /\
       ~ conc_step st pcs ConcErr) ->
    forall o, exec_concurrent (ds_epoch d0) (erase_pcs p0) o -> o <> ExecErr.
Proof.
  intros V Inv d0 p0 H0 Hstep o Hex.
  exact (proj1 (concurrent_no_err Inv _ _ H0 Hstep o Hex)).
Qed.

Lemma data_conc_step_effect : forall V (dst dst' : data_state V) dpcs dpcs',
  data_conc_step dst dpcs dst' dpcs' ->
  exists da, da_wf da = true /\
    epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk (ds_epoch dst') /\
    dst' = data_effect dst da (ds_epoch dst').
Proof.
  intros V dst dst' dpcs dpcs' H. destruct H; rewrite data_effect_epoch.
  - exists da. auto.
  - exists (DAct (ActBarSync b participants threads)). auto.
  - exists (DAct (ActMbarTmaComplete m)). auto.
Qed.

(** ** Part C: Effect Lemmas and Concurrent Hazard Theorems *)

(** A well-formed data action whose epoch action writes a slot is one of the
    value-carrying constructors: no write can be executed without its value. *)
Lemma da_wf_write_has_value : forall V (da : data_action V),
  da_wf da = true -> epoch_action_writes_slot (erase_da da) = true ->
  (exists r s f, da = DWrite r s f) \/ (exists r s v, da = DCpIssue r s v) \/
  (exists r m svs, da = DTmaIssue r m svs).
Proof.
  intros V da Hwf Hw. destruct da as [r s f | r s v | r m svs | a].
  - left. exists r, s, f. reflexivity.
  - right; left. exists r, s, v. reflexivity.
  - right; right. exists r, m, svs. reflexivity.
  - simpl in Hwf, Hw. rewrite Hw in Hwf. discriminate.
Qed.

(** Synchronous memory writes of [da] on slot [x] (TMA landings excluded). *)
Definition da_writes_mem {V : Type} (st : epoch_state) (da : data_action V) (x : slot_id) : bool :=
  match da with
  | DWrite _ s _ => Nat.eqb x s
  | DAct (ActCpAsyncWait r keep) => cp_slot_retires st r keep x
  | _ => false
  end.

(** Reads by role [r] of slot [x] recorded into [ds_loc]. *)
Definition da_reads {V : Type} (da : data_action V) (r : role_id) (x : slot_id) : bool :=
  match da with
  | DAct (ActGenericRead r' s) => Nat.eqb r r' && Nat.eqb x s
  | DAct (ActWgmmaIssue r' smem _) => Nat.eqb r r' && nat_in_list x smem
  | _ => false
  end.

Lemma data_effect_mem : forall V (dst : data_state V) da st' x,
  ds_mem (data_effect dst da st') x =
  match tma_lands (ds_epoch dst) st' x with
  | Some (m, p) => ds_tma dst m p x
  | None =>
      match da with
      | DWrite r s f => if Nat.eqb x s then Some (f (ds_loc dst r)) else ds_mem dst x
      | DAct (ActCpAsyncWait r keep) =>
          if cp_slot_retires (ds_epoch dst) r keep x then ds_cp dst r x else ds_mem dst x
      | _ => ds_mem dst x
      end
  end.
Proof.
  intros V dst da st' x. unfold data_effect. cbn [ds_mem].
  destruct (tma_lands _ _ x) as [[m p]|]; [reflexivity|].
  destruct da as [| | |a]; try reflexivity; destruct a; reflexivity.
Qed.

Lemma data_effect_mem_frame : forall V (dst : data_state V) da st' x,
  tma_lands (ds_epoch dst) st' x = None ->
  da_writes_mem (ds_epoch dst) da x = false ->
  ds_mem (data_effect dst da st') x = ds_mem dst x.
Proof.
  intros V dst da st' x Hl Hw. rewrite data_effect_mem, Hl.
  destruct da as [| | |a]; simpl in Hw; try rewrite Hw; try reflexivity.
  destruct a; try reflexivity. rewrite Hw. reflexivity.
Qed.

Lemma data_effect_loc : forall V (dst : data_state V) da st' r x,
  ds_loc (data_effect dst da st') r x =
  if da_reads da r x then ds_mem dst x else ds_loc dst r x.
Proof.
  intros V dst da st' r x. unfold data_effect, da_reads. cbn [ds_loc].
  destruct da as [| | |a]; try reflexivity; destruct a; reflexivity.
Qed.

Lemma data_effect_tma : forall V (dst : data_state V) da st' m p x,
  ds_tma (data_effect dst da st') m p x =
  match da with
  | DTmaIssue _ m0 svs =>
      if Nat.eqb m m0 && Nat.eqb p (mbar_phase_of (ds_epoch dst) m0) then
        match slot_assoc x svs with Some v => Some v | None => ds_tma dst m p x end
      else ds_tma dst m p x
  | _ => ds_tma dst m p x
  end.
Proof.
  intros V dst da st' m p x. unfold data_effect. cbn [ds_tma].
  destruct da as [| | |a]; try reflexivity; destruct a; reflexivity.
Qed.

Lemma data_effect_cp : forall V (dst : data_state V) da st' r x,
  ds_cp (data_effect dst da st') r x =
  match da with
  | DCpIssue r0 s v => if Nat.eqb r r0 && Nat.eqb x s then Some v else ds_cp dst r x
  | _ => ds_cp dst r x
  end.
Proof.
  intros V dst da st' r x. unfold data_effect. cbn [ds_cp].
  destruct da as [| | |a]; try reflexivity; destruct a; reflexivity.
Qed.

Lemma epoch_step_generic_write_owner_none : forall st r s st',
  epoch_step_outcome st (ActGenericWrite r s) = StepOk st' ->
  sl_owner (es_slots st s) = OwnerNone.
Proof.
  intros st r s st' H. apply epoch_step_outcome_ok_core in H as [_ H].
  cbn [epoch_step_core] in H.
  destruct (slot_writable_by _ _) eqn:E; [|discriminate].
  unfold slot_writable_by, slot_owner_is_none in E.
  destruct (sl_owner (es_slots st s)); try reflexivity; discriminate.
Qed.

Lemma epoch_step_cp_async_issue_owner_none : forall st r s st',
  epoch_step_outcome st (ActCpAsyncIssue r s) = StepOk st' ->
  sl_owner (es_slots st s) = OwnerNone.
Proof.
  intros st r s st' H. apply epoch_step_outcome_ok_core in H as [_ H].
  cbn [epoch_step_core] in H.
  destruct (slot_writable_by _ _) eqn:E; [|discriminate].
  unfold slot_writable_by, slot_owner_is_none in E.
  destruct (sl_owner (es_slots st s)); try reflexivity; discriminate.
Qed.

Lemma epoch_step_tma_issue_owner_none : forall st r m slots s st',
  epoch_step_outcome st (ActMbarTmaIssue r m slots) = StepOk st' ->
  In s slots ->
  sl_owner (es_slots st s) = OwnerNone.
Proof.
  intros st r m slots s st' H Hin. apply epoch_step_outcome_ok_core in H as [_ H].
  cbn [epoch_step_core] in H.
  destruct (es_mbars st m) as [mb|]; [|discriminate].
  destruct (mbar_visible_to _ r mb && forallb _ slots) eqn:E; [|discriminate].
  apply andb_true_iff in E as [_ Hfb]. rewrite forallb_forall in Hfb.
  specialize (Hfb s Hin).
  unfold slot_writable_by, slot_owner_is_none in Hfb.
  destruct (sl_owner (es_slots st s)); try reflexivity; discriminate.
Qed.

Lemma slot_assoc_in : forall V x (svs : list (slot_id * V)) v,
  slot_assoc x svs = Some v -> In x (map fst svs).
Proof.
  intros V x svs v. induction svs as [|[y w] rest IH]; simpl; [discriminate|].
  destruct (Nat.eqb_spec x y); [intros _; left; congruence | intros H; right; exact (IH H)].
Qed.

Lemma cp_slot_retires_owner : forall st r keep x,
  cp_slot_retires st r keep x = true -> sl_owner (es_slots st x) = OwnerCpAsync r.
Proof.
  intros st r keep x H. unfold cp_slot_retires in H.
  apply andb_true_iff in H as [_ H].
  destruct (sl_owner (es_slots st x)); try discriminate.
  apply Nat.eqb_eq in H. subst. reflexivity.
Qed.

Lemma tma_lands_some : forall st st' x m p,
  tma_lands st st' x = Some (m, p) ->
  sl_owner (es_slots st x) = OwnerTma m p /\ tma_slot_completes st st' m x = true.
Proof.
  intros st st' x m p H. unfold tma_lands in H.
  destruct (sl_owner (es_slots st x)) eqn:E; try discriminate.
  destruct (tma_slot_completes st st' m0 x) eqn:Ec; [|discriminate].
  injection H as <- <-. auto.
Qed.

Lemma tma_lands_of_owner : forall st st' x m p,
  sl_owner (es_slots st x) = OwnerTma m p ->
  tma_slot_completes st st' m x = true ->
  tma_lands st st' x = Some (m, p).
Proof. intros st st' x m p Ho Hc. unfold tma_lands. rewrite Ho, Hc. reflexivity. Qed.

Lemma tma_lands_non_tma : forall st st' x,
  (forall m p, sl_owner (es_slots st x) <> OwnerTma m p) -> tma_lands st st' x = None.
Proof.
  intros st st' x H. unfold tma_lands.
  destruct (sl_owner (es_slots st x)) eqn:E; try reflexivity.
  exfalso; eapply H; reflexivity.
Qed.

Lemma tma_slot_completes_implies_phase : forall st st' m s m0 p0,
  sl_owner (es_slots st s) = OwnerTma m0 p0 ->
  tma_slot_completes st st' m s = true ->
  m = m0 /\ mbar_completed_phase st st' m0 p0.
Proof.
  intros st st' m s m0 p0 Hown Htc. unfold tma_slot_completes in Htc. rewrite Hown in Htc.
  destruct (es_mbars st m) as [mb|] eqn:Emb; [|discriminate].
  destruct (es_mbars st' m) as [mb'|] eqn:Emb'; [|discriminate].
  apply andb_true_iff in Htc as [Htc Hmp]; apply andb_true_iff in Htc as [Hlt _].
  apply andb_true_iff in Hmp as [Hm Hp].
  apply Nat.eqb_eq in Hm; apply Nat.eqb_eq in Hp; apply Nat.ltb_lt in Hlt; subst.
  split; [reflexivity | exists mb, mb'; repeat split; auto; lia].
Qed.

Lemma tma_lands_none_unless_completed : forall st st' x m p,
  sl_owner (es_slots st x) = OwnerTma m p ->
  ~ mbar_completed_phase st st' m p ->
  tma_lands st st' x = None.
Proof.
  intros st st' x m p Ho Hn. unfold tma_lands. rewrite Ho.
  destruct (tma_slot_completes st st' m x) eqn:E; [|reflexivity].
  destruct (tma_slot_completes_implies_phase _ _ _ _ _ _ Ho E) as [_ Hc]. contradiction.
Qed.

(** In-flight TMA values of a slot that is not free are untouched. *)
Lemma data_effect_tma_frame : forall V (dst : data_state V) da st' m p x,
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  sl_owner (es_slots (ds_epoch dst) x) <> OwnerNone ->
  ds_tma (data_effect dst da st') m p x = ds_tma dst m p x.
Proof.
  intros V dst da st' m p x Hst Hown. rewrite data_effect_tma.
  destruct da as [| |r m0 svs|]; try reflexivity.
  destruct (_ && _); [|reflexivity].
  destruct (slot_assoc x svs) eqn:E; [|reflexivity].
  exfalso. apply Hown. apply slot_assoc_in in E.
  exact (epoch_step_tma_issue_owner_none _ _ _ _ _ _ Hst E).
Qed.

Lemma data_effect_tma_issue_sets : forall V (dst : data_state V) r m svs st' x v,
  slot_assoc x svs = Some v ->
  ds_tma (data_effect dst (DTmaIssue r m svs) st') m (mbar_phase_of (ds_epoch dst) m) x = Some v.
Proof.
  intros V dst r m svs st' x v H. rewrite data_effect_tma, !Nat.eqb_refl, H. reflexivity.
Qed.

(** Commit lemmas. *)
Lemma data_effect_tma_lands : forall V (dst : data_state V) da st' x m p,
  tma_lands (ds_epoch dst) st' x = Some (m, p) ->
  ds_mem (data_effect dst da st') x = ds_tma dst m p x.
Proof. intros V dst da st' x m p H. rewrite data_effect_mem, H. reflexivity. Qed.

Lemma data_effect_cp_wait_commits : forall V (dst : data_state V) r keep st' x,
  cp_slot_retires (ds_epoch dst) r keep x = true ->
  ds_mem (data_effect dst (DAct (ActCpAsyncWait r keep)) st') x = ds_cp dst r x.
Proof.
  intros V dst r keep st' x H. rewrite data_effect_mem.
  rewrite tma_lands_non_tma by (rewrite (cp_slot_retires_owner _ _ _ _ H); discriminate).
  rewrite H. reflexivity.
Qed.

Lemma data_effect_write_sets_mem : forall V (dst : data_state V) r s f st',
  epoch_step_outcome (ds_epoch dst) (ActGenericWrite r s) = StepOk st' ->
  ds_mem (data_effect dst (DWrite r s f) st') s = Some (f (ds_loc dst r)).
Proof.
  intros V dst r s f st' H. rewrite data_effect_mem.
  rewrite tma_lands_non_tma by (rewrite (epoch_step_generic_write_owner_none _ _ _ _ H); discriminate).
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma data_effect_read_records : forall V (dst : data_state V) r s st',
  ds_loc (data_effect dst (DAct (ActGenericRead r s)) st') r s = ds_mem dst s.
Proof. intros. rewrite data_effect_loc. simpl. rewrite !Nat.eqb_refl. reflexivity. Qed.

Lemma data_effect_wgmma_records : forall V (dst : data_state V) r smem regs st' x,
  In x smem ->
  ds_loc (data_effect dst (DAct (ActWgmmaIssue r smem regs)) st') r x = ds_mem dst x.
Proof.
  intros V dst r smem regs st' x Hin. rewrite data_effect_loc. simpl.
  rewrite Nat.eqb_refl. apply nat_in_list_true_iff in Hin. rewrite Hin. reflexivity.
Qed.

(** Hazard theorems, single step. *)
Theorem data_effect_no_overwrite_while_wgmma_reading :
  forall V (dst : data_state V) da st' x readers,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerWgmma readers ->
    epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
    ds_mem (data_effect dst da st') x = ds_mem dst x.
Proof.
  intros V dst da st' x readers Hown Hst.
  apply data_effect_mem_frame; [apply tma_lands_non_tma; intros m p; rewrite Hown; discriminate|].
  destruct da as [r s f| | |a]; simpl.
  - destruct (Nat.eqb_spec x s) as [-> | ]; [|reflexivity].
    simpl in Hst. apply epoch_step_generic_write_owner_none in Hst. congruence.
  - reflexivity.
  - reflexivity.
  - destruct a; try reflexivity.
    destruct (cp_slot_retires _ _ _ x) eqn:E; [|reflexivity].
    apply cp_slot_retires_owner in E. congruence.
Qed.

Theorem data_effect_no_overwrite_while_cp_async_in_flight :
  forall V (dst : data_state V) da st' x r,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerCpAsync r ->
    epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
    (forall keep, erase_da da <> ActCpAsyncWait r keep) ->
    ds_mem (data_effect dst da st') x = ds_mem dst x /\
    ds_cp (data_effect dst da st') r x = ds_cp dst r x.
Proof.
  intros V dst da st' x r Hown Hst Hnw. split.
  - apply data_effect_mem_frame; [apply tma_lands_non_tma; intros m p; rewrite Hown; discriminate|].
    destruct da as [r0 s f| | |a]; simpl.
    + destruct (Nat.eqb_spec x s) as [-> | ]; [|reflexivity].
      simpl in Hst. apply epoch_step_generic_write_owner_none in Hst. congruence.
    + reflexivity.
    + reflexivity.
    + destruct a; try reflexivity.
      destruct (cp_slot_retires _ _ _ x) eqn:E; [|reflexivity].
      apply cp_slot_retires_owner in E. rewrite Hown in E. injection E as ->.
      exfalso. exact (Hnw keep eq_refl).
  - rewrite data_effect_cp. destruct da as [| r0 s v | |]; try reflexivity.
    destruct (Nat.eqb_spec r r0), (Nat.eqb_spec x s); subst; simpl; try reflexivity.
    simpl in Hst. apply epoch_step_cp_async_issue_owner_none in Hst. congruence.
Qed.

Theorem data_effect_no_overwrite_while_tma_in_flight :
  forall V (dst : data_state V) da st' x m p,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerTma m p ->
    ~ mbar_completed_phase (ds_epoch dst) st' m p ->
    epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
    ds_mem (data_effect dst da st') x = ds_mem dst x /\
    ds_tma (data_effect dst da st') m p x = ds_tma dst m p x.
Proof.
  intros V dst da st' x m p Hown Hnc Hst. split.
  - apply data_effect_mem_frame; [eapply tma_lands_none_unless_completed; eassumption|].
    destruct da as [r0 s f| | |a]; simpl.
    + destruct (Nat.eqb_spec x s) as [-> | ]; [|reflexivity].
      simpl in Hst. apply epoch_step_generic_write_owner_none in Hst. congruence.
    + reflexivity.
    + reflexivity.
    + destruct a; try reflexivity.
      destruct (cp_slot_retires _ _ _ x) eqn:E; [|reflexivity].
      apply cp_slot_retires_owner in E. congruence.
  - apply data_effect_tma_frame; [exact Hst | rewrite Hown; discriminate].
Qed.

(** Hazard theorems, for every concurrent data step (all interleavings). *)
Theorem data_conc_step_no_overwrite_while_wgmma_reading :
  forall V (dst dst' : data_state V) dpcs dpcs' x readers,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerWgmma readers ->
    data_conc_step dst dpcs dst' dpcs' ->
    ds_mem dst' x = ds_mem dst x.
Proof.
  intros V dst dst' dpcs dpcs' x readers Hown Hs.
  destruct (data_conc_step_effect V dst dst' dpcs dpcs' Hs) as [da [_ [Hst ->]]].
  eapply data_effect_no_overwrite_while_wgmma_reading; eassumption.
Qed.

Theorem data_conc_step_no_overwrite_while_tma_in_flight :
  forall V (dst dst' : data_state V) dpcs dpcs' x m p,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerTma m p ->
    ~ mbar_completed_phase (ds_epoch dst) (ds_epoch dst') m p ->
    data_conc_step dst dpcs dst' dpcs' ->
    ds_mem dst' x = ds_mem dst x /\ ds_tma dst' m p x = ds_tma dst m p x.
Proof.
  intros V dst dst' dpcs dpcs' x m p Hown Hnc Hs.
  destruct (data_conc_step_effect V dst dst' dpcs dpcs' Hs) as [da [_ [Hst Heq]]].
  rewrite Heq. eapply data_effect_no_overwrite_while_tma_in_flight; eassumption.
Qed.

Theorem data_conc_step_no_overwrite_while_cp_async_in_flight :
  forall V (dst dst' : data_state V) dpcs dpcs' x r,
    sl_owner (es_slots (ds_epoch dst) x) = OwnerCpAsync r ->
    (forall r' keep rest, lookup_dpc r' dpcs <> Some (DAct (ActCpAsyncWait r keep) :: rest)) ->
    data_conc_step dst dpcs dst' dpcs' ->
    ds_mem dst' x = ds_mem dst x /\ ds_cp dst' r x = ds_cp dst r x.
Proof.
  intros V dst dst' dpcs dpcs' x r Hown Hnw Hs. destruct Hs as [dst dpcs r0 da rest st' Hlk _ _ Hst | |].
  - eapply data_effect_no_overwrite_while_cp_async_in_flight; [exact Hown | exact Hst |].
    intros keep He. destruct da as [| | |a]; try discriminate. simpl in He. subst a.
    exact (Hnw r0 keep rest Hlk).
  - eapply data_effect_no_overwrite_while_cp_async_in_flight; [exact Hown | eassumption | discriminate].
  - eapply data_effect_no_overwrite_while_cp_async_in_flight; [exact Hown | eassumption | discriminate].
Qed.

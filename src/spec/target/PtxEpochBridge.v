(** * The epoch-machine bridge premise: what an accepted schedule says about values (KCert #1703)

    The epoch machine (spec/machine/EpochState.v, EpochStep.v) is a monitor: it accepts or rejects synchronisation
    actions and knows nothing about values. Maintainer decision (2026-12-08): there will be no byte-level machine of
    Hopper PTX. This file states, as one named hardware premise, what acceptance means for the words a kernel reads.

    The claim. Take a launch whose roles run the action lists [p]. If
    - every schedule of [p] is accepted by the monitor ([bridge_safe]), and
    - every role's own list is settled between its threads ([thread_settled], see below), or the launch has a run
      in which every action knows the mbarrier phases it relies on ([thread_phased], PtxMbarPhases.v; APPROVED 2026-12-08, #1697),
    then every shared-memory word read in an execution of that launch is the word the ownership state assigns to that
    place ([assign]): the word a generic store left, the word a retired [cp.async] group copied (the staged word), or
    the word a completed TMA box delivered. The assigned value is computed from the accepted actions and the words
    the stores and copies carried, so a device run can refute the premise.

    Clauses. [ptx_epoch_bridge] is the conjunction over [bridge_clause = (source, reader)]: how the word got into the
    slot, and which instruction reads it. Each epoch action has one arm in [act_role], [act_data_of] and
    [settle_step]. Those matches have no wildcard, so a new action does not compile until its arms are written; the
    premise itself is not restated.

    Why [thread_settled]. The monitor's unit is a role of 32 threads or more, with one clock for all of them. It
    accepts a role that stores a slot and reads it back with no barrier, although on the device the two accesses
    belong to different threads and race ([bridge_intra_role_gap]). Without this hypothesis the premise would be
    false on hardware. It is a check of one role's list, with no interleaving: between two conflicting accesses of a
    slot by the same role, and between a role's proxy fence, mbarrier init or mbarrier-init fence and its own use of
    them, there is a [bar.sync] of that role; one elected thread does not arrive on an mbarrier for accesses or proxy
    fences its role has not settled; and the mbarrier phases a role relies on do not depend on which of its threads
    arrived first (see [settle_step]). That last rule is stricter than the hardware needs: it refuses the usual Hopper
    consumer loop, which has no [bar.sync] and arrives on a stage's mbarrier again one ring later, and an expect_tx by
    one thread followed by a wait of the whole role. Accepting those needs a rule about phases across roles.

    Why [thread_phased] (APPROVED 2026-12-08, #1697). The alternative to [thread_settled]: one run of the launch, in
    any schedule, in which each action knows, as facts passed along by arrivals, waits and barriers, the accesses it
    conflicts with and the phases of the mbarriers it uses ([needs_met]). [phase_sound_holds]
    (analyses/staged/MbarPhaseSound.v) proves that then every arrival and TMA of every thread lands in the phase that
    run gave it, and every wait passes no earlier, in every interleaving of single threads. It is about values, not
    progress: an accepted launch can still hang. GH200 litmus: docs/validation/mbar_phases.
    Keeping it out of [epoch_step] is a modularity choice (maintainer, 2026-12-08). The monitor would not need to
    follow individual threads: the same per-role abstract state ([thread_sync]) would be enough. The composite gate
    (emit/AsyncCompositePrinter.v) checks it.

    Why every schedule, and not only the observed one. [ActFenceProxyAsync] and [ActFenceMbarInit] do not advance the
    role's clock, so one lucky order can be accepted although nothing orders the fence before the other role's read.

    What an action stands for. An action of role [r] is done by all its threads, or, inside an elected conditional,
    by one thread, the same one each time: the printed conditional tests for the first thread id of the role
    ([async_cfg_consistent_role_sound], AsyncOpConsistency.v). Arrivals, waits and proxy fences carry an [elected] flag.
    Mbarrier inits and their fences, TMA loads and the bulk-store actions are one thread's; every other action is all
    threads'. The validator refuses a program that puts one on the wrong side ([elected_op_ok]).

    Generic reads (approved-premise amendment, #1697, review 020, Option A). [ActGenericRead r s] is any generic-proxy
    load of slot [s] by the threads of role [r], including [ldmatrix.sync.aligned.m8n8.x4.shared.b16] and its [.trans]
    form. For such a load, [ev_reads] records each (slot, offset, word) the warp received, over all its lanes. Which
    lane receives which word is the PTX fragment layout, which this premise does not state. The clauses
    (SrcStore, RdGeneric) and (SrcCpAsync, RdGeneric) cover it on both instances; (SrcTma, ldmatrix) was not tested.
    The validator accepts only [num = 4] ([async_cfg_consistent_ldmatrix_x4], AsyncOpConsistency.v), never inside an
    elected conditional. Record: docs/validation/ldmatrix_bridge (A100 and GH200).

    Relation to P1 to P6. None of them mentions the value of a read. P1 says which threads a [bar.sync] releases and
    orders; P2, P5 and P6 say that the printed barrier, the launch and the branches are the ones the machine models;
    P3a and P3b say where slots and descriptors point; P4 says how many bytes a box completes. They are what makes a
    launched kernel an execution of the lists [p], which this premise takes as given. It adds the facts they do not
    state: [cp.async.wait_group] returns after the copies landed, an mbarrier phase that completed orders the box
    data and the arrivals before a successful [try_wait], [fence.proxy.async] makes generic stores visible to
    [wgmma] and bulk stores, and nothing the monitor keeps apart overwrites a slot that is being read. For a TMA
    refill of a slot that was read generically, "kept apart" means narrowly: the reader's [fence.proxy.async] came
    after its reads ([es_unfenced] is cleared by that fence, and [ActMbarTmaIssue] is refused while a read of the
    slot is unfenced), and that fence is known to the issuing thread ([kn_rf], PtxMbarPhases.v). Ordering by the
    mbarrier alone, with the fence before the reads or missing, is not covered (KCert #1702 Part 2, Option A; an
    approved-premise amendment, user approved 2026-12-08). The barrier's ordering is also in P1; here it is used for
    its effect on values.

    Known gaps.
    - The monitor lets the role that initialised an mbarrier use it, also for a TMA, with no mbarrier-init fence.
    - P3b ([ptx_wgmma_desc_agreement]) fixes only the start address of a [wgmma] operand, not LBO, SBO, swizzle or
      extent. A [wgmma] read here is a triple (slot, offset, word) the device did fetch; which offsets an instruction
      fetches, and that they stay inside the slot, is not stated.
    - [ActBarSync] is an atomic arrival: the machine has no state in which only some participants have arrived. The
      premise says nothing about a launch that stops, or is observed, with a barrier partly arrived.
    - Registers (accumulators, loaded values) and global memory are not covered, and nothing here says that a launch
      finishes.

    Status: APPROVED 2026-12-08 (#1703), both instances, after litmus on A100 and GH200, with [thread_settled] as the
    second hypothesis. Record: docs/validation/epoch_bridge. The [thread_phased] alternative was APPROVED 2026-12-08 (#1697)
    on GH200 phase litmus (docs/validation/mbar_phases). The [ldmatrix.x4] reading of [ActGenericRead] is an
    approved-premise amendment, user approved 2026-12-08 (#1697, review 020), on A100 and GH200 litmus
    (docs/validation/ldmatrix_bridge). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Export PtxEpochSched.
From Kcert.Spec.target Require Import PtxMbarPhases.
Import ListNotations.

(** ** Per-action tables *)
(** How a word got into a slot, and what reads it. *)
Inductive value_source := SrcStore | SrcCpAsync | SrcTma.
Inductive value_reader := RdGeneric | RdWgmma | RdBulkStore.
Definition bridge_clause := (value_source * value_reader)%type.

Inductive act_data :=
| DataNone
| DataStore (s : slot_id)                             (* the words are in the slot at once *)
| DataIssue (src : value_source) (ss : list slot_id)  (* the words land when the monitor releases the slot *)
| DataRead (rd : value_reader) (ss : list slot_id).

Definition act_data_of (a : epoch_action) : act_data :=
  match a with
  | ActGenericWrite _ s => DataStore s
  (* #1697, review 020: also [ldmatrix.sync.aligned.m8n8.x4[.trans].shared.b16], the words of all lanes *)
  | ActGenericRead _ s => DataRead RdGeneric [s]
  (* #1702: the flag words of a vote, word k stored by lane 0 of the role's warp k and loaded by every thread *)
  | ActVoteStore _ s _ _ _ => DataStore s
  | ActVoteRead _ s _ _ => DataRead RdGeneric [s]
  | ActCpAsyncIssue _ s => DataIssue SrcCpAsync [s]
  | ActMbarTmaIssue _ _ ss => DataIssue SrcTma ss
  | ActWgmmaIssue _ ss _ => DataRead RdWgmma ss
  | ActBulkStoreIssue _ ss => DataRead RdBulkStore ss
  | ActScalarRegRead _ _ | ActScalarRegWrite _ _ | ActCpAsyncCommit _ | ActCpAsyncWait _ _
  | ActFenceProxyAsync _ _ | ActBarSync _ _ _ | ActWgmmaFence _ | ActWgmmaCommit _ | ActWgmmaWait _ _
  | ActBulkCommit _ | ActBulkWait _ _ | ActMbarInit _ _ _ | ActFenceMbarInit _ | ActMbarExpectTx _ _ _ _
  | ActMbarTmaComplete _ | ActMbarArrive _ _ _ _ | ActMbarTryWait _ _ _ _ => DataNone
  | ActMbarArriveWarps _ _ | ActClusterSync _ _ => DataNone
  end.

(** ** Threads of one role *)
(** [ts_w], [ts_r]: slots the role stored or read since its last barrier. [ts_m]: mbarriers it initialised since
    then. [ts_f], [ts_fm]: it did a proxy fence, or an mbarrier-init fence, since then. [ts_a], [ts_e]: mbarriers all
    its threads, or its elected thread, arrived on since then. [ts_l]: its elected thread waited on an mbarrier alone since then. The queues hold the slots of its uncommitted and committed
    async groups. *)
Definition group_queue := (list (list slot_id) * list slot_id)%type.
Record thread_sync := mk_thread_sync {
  ts_w : list slot_id; ts_r : list slot_id; ts_m : list mbar_id; ts_f : bool; ts_fm : bool; ts_a : list mbar_id; ts_e : list mbar_id; ts_l : bool;
  ts_cp : group_queue; ts_wg : group_queue; ts_bulk : group_queue }.
Definition thread_sync0 := mk_thread_sync [] [] [] false false [] [] false ([], []) ([], []) ([], []).

Definition gq_issue (ss : list slot_id) (q : group_queue) : group_queue := (fst q, ss ++ snd q).
Definition gq_commit (q : group_queue) : group_queue := (fst q ++ [snd q], []).
Definition gq_retired (keep : nat) (q : group_queue) : list slot_id := concat (firstn (length (fst q) - keep) (fst q)).
Definition gq_wait (keep : nat) (q : group_queue) : group_queue := (skipn (length (fst q) - keep) (fst q), snd q).
Definition no_slot_of (xs ss : list slot_id) : bool := forallb (fun s => negb (nat_in_list s xs)) ss.
Definition is_nil (xs : list nat) : bool := match xs with [] => true | _ => false end.

(** Mbarrier phases. The monitor counts a role's arrivals as one step, but its threads arrive one by one. So, with no
    [bar.sync] in between:
    - no wait on an mbarrier the role arrived on, by all threads or by the elected one: a thread could pass on an older
      phase of the same parity before the others arrive;
    - no arrival by all threads on an mbarrier the role arrived on: some threads could complete the phase alone;
    - no arrival or TMA issue by the elected thread, on any mbarrier, after an arrival by all threads: it could tell
      another role that a phase is complete for which the role's other threads have not arrived.
    [ActMbarExpectTx] is an arrival. A TMA issue is not: after it the role may wait or arrive, because the phase does not
    advance until the data landed. The elected thread may arrive again, since its own arrivals are ordered. *)
(** One thread's wait or proxy fence. The monitor gives what a wait learned to the whole role. After a wait by the elected
    thread alone ([ts_l]), until the next [bar.sync] only that thread goes on: it may arrive, issue TMAs and wait again.
    Nothing that all threads do may rely on the wait: no access ([cp.async], [wgmma], bulk stores and vote words
    included), no arrival or [expect_tx], which would pass the knowledge on, and no wait, which could pass on an older
    phase of the same parity. Retiring or committing a role's own async groups and its proxy fence rely on no wait.
    A fence by the elected thread alone makes no slot visible in the monitor. It is refused while stores of the role are
    unsettled, and otherwise changes nothing here. *)
(** One action of the role's list; [None]: not settled between the role's threads. *)
Definition settle_step (t : thread_sync) (a : epoch_action) : option thread_sync :=
  let '(mk_thread_sync w rd mb f fm ar ae l cp wg bk) := t in
  let keep_if (c : bool) (t' : thread_sync) := if c then Some t' else None in
  match a with
  | ActGenericWrite _ s => keep_if (negb l && no_slot_of w [s] && no_slot_of rd [s]) (mk_thread_sync (s :: w) rd mb f fm ar ae l cp wg bk)
  | ActGenericRead _ s => keep_if (negb l && no_slot_of w [s]) (mk_thread_sync w (s :: rd) mb f fm ar ae l cp wg bk)
  | ActVoteStore _ s _ _ _ => keep_if (negb l && no_slot_of w [s] && no_slot_of rd [s]) (mk_thread_sync (s :: w) rd mb f fm ar ae l cp wg bk)
  | ActVoteRead _ s _ _ => keep_if (negb l && no_slot_of w [s]) (mk_thread_sync w (s :: rd) mb f fm ar ae l cp wg bk)
  | ActCpAsyncIssue _ s =>
      keep_if (negb l && no_slot_of w [s] && no_slot_of rd [s]) (mk_thread_sync w rd mb f fm ar ae l (gq_issue [s] cp) wg bk)
  | ActCpAsyncCommit _ => Some (mk_thread_sync w rd mb f fm ar ae l (gq_commit cp) wg bk)
  | ActCpAsyncWait _ k => Some (mk_thread_sync (gq_retired k cp ++ w) rd mb f fm ar ae l (gq_wait k cp) wg bk)
  | ActWgmmaIssue _ ss _ => keep_if (negb l && no_slot_of w ss && negb f) (mk_thread_sync w rd mb f fm ar ae l cp (gq_issue ss wg) bk)
  | ActWgmmaCommit _ => Some (mk_thread_sync w rd mb f fm ar ae l cp (gq_commit wg) bk)
  | ActWgmmaWait _ k => Some (mk_thread_sync w (gq_retired k wg ++ rd) mb f fm ar ae l cp (gq_wait k wg) bk)
  | ActBulkStoreIssue _ ss => keep_if (negb l && no_slot_of w ss && negb f) (mk_thread_sync w rd mb f fm ar ae l cp wg (gq_issue ss bk))
  | ActBulkCommit _ => Some (mk_thread_sync w rd mb f fm ar ae l cp wg (gq_commit bk))
  | ActBulkWait _ k => Some (mk_thread_sync w (gq_retired k bk ++ rd) mb f fm ar ae l cp wg (gq_wait k bk))
  | ActFenceProxyAsync _ el => if el then keep_if (is_nil w) t else Some (mk_thread_sync w rd mb true fm ar ae l cp wg bk)
  | ActBarSync _ _ _ => Some (mk_thread_sync [] [] [] false false [] [] false cp wg bk)
  | ActMbarInit _ m _ => Some (mk_thread_sync w rd (m :: mb) f fm ar ae l cp wg bk)
  | ActMbarTmaIssue _ m ss => keep_if (negb (nat_in_list m mb) && negb fm && no_slot_of w ss && no_slot_of rd ss && is_nil ar) t
  | ActMbarExpectTx _ m _ el | ActMbarArrive _ m _ el =>
      keep_if (negb (nat_in_list m mb) && negb fm &&
               (if el then is_nil w && is_nil rd && negb f && is_nil ar
                else negb l && negb (nat_in_list m ar) && negb (nat_in_list m ae)))
              (if el then mk_thread_sync w rd mb f fm ar (m :: ae) l cp wg bk else mk_thread_sync w rd mb f fm (m :: ar) ae l cp wg bk)
  | ActMbarTryWait _ m _ el =>
      keep_if (negb (nat_in_list m mb) && negb fm && negb (nat_in_list m ar) && negb (nat_in_list m ae) && (el || negb l))
              (if el then mk_thread_sync w rd mb f fm ar ae true cp wg bk else t)
  | ActFenceMbarInit _ => Some (mk_thread_sync w rd mb f true ar ae l cp wg bk)
  | ActScalarRegRead _ _ | ActScalarRegWrite _ _ | ActWgmmaFence _ | ActMbarTmaComplete _ => Some t
  (* #1702 Part 2: cluster actions are outside this one-CTA premise; ptx_epoch_bridge_cluster covers them. *)
  | ActMbarArriveWarps _ _ | ActClusterSync _ _ => None
  end.

Fixpoint settle_run (t : thread_sync) (acts : list epoch_action) : option thread_sync :=
  match acts with
  | [] => Some t
  | a :: rest => match settle_step t a with Some t' => settle_run t' rest | None => None end
  end.
Definition thread_settled (acts : list epoch_action) : Prop := settle_run thread_sync0 acts <> None.

Lemma settle_run_app : forall xs ys t,
  settle_run t (xs ++ ys) = match settle_run t xs with Some t' => settle_run t' ys | None => None end.
Proof.
  induction xs as [|a xs IH]; intros ys t; cbn [app settle_run]; [reflexivity|].
  destruct (settle_step t a); [apply IH|reflexivity].
Qed.

(** ** Observed executions and assigned values *)
Section Bridge.
Context {V : Type}.
(** The words of a slot by word offset; [None]: not written by that action, or not by exactly one thread. *)
Definition image := nat -> option V.
(** One observed action: the words it stored (generic store) or copied (async issue) into each slot it names, and the
    words it read, as (slot, offset, word). *)
Record hw_event := mk_hw_event { ev_act : epoch_action; ev_image : slot_id -> image; ev_reads : list (slot_id * nat * V) }.

(** The value the ownership state assigns to each slot, with its source, and the words still in flight to it. *)
Record assigned := mk_assigned {
  av_mem : slot_id -> option (value_source * image); av_fly : slot_id -> option (value_source * image) }.
Definition assigned0 : assigned := mk_assigned (fun _ => None) (fun _ => None).

Definition in_flight (st : epoch_state) (s : slot_id) : bool :=
  match sl_owner (es_slots st s) with
  | OwnerCpAsync _ | OwnerTma _ _ => true
  | OwnerNone | OwnerWgmma _ | OwnerBulkStore _ | OwnerFlag _ => false
  end.

(** After [e] took the monitor from [st] to [st']: in-flight words land when the monitor releases their slot. *)
Definition assign (st st' : epoch_state) (e : hw_event) (av : assigned) : assigned :=
  mk_assigned
    (fun s =>
       if in_flight st s && negb (in_flight st' s) then av_fly av s
       else match act_data_of (ev_act e) with
            | DataStore s0 => if Nat.eqb s s0 then Some (SrcStore, ev_image e s) else av_mem av s
            | DataNone | DataIssue _ _ | DataRead _ _ => av_mem av s
            end)
    (fun s =>
       match act_data_of (ev_act e) with
       | DataIssue src ss => if nat_in_list s ss then Some (src, ev_image e s) else av_fly av s
       | DataNone | DataStore _ | DataRead _ _ => av_fly av s
       end).

(** Clause [c] at one action: each word it read from an assigned place is the assigned word. *)
Definition event_observes (c : bridge_clause) (av : assigned) (e : hw_event) : Prop :=
  match act_data_of (ev_act e) with
  | DataRead rd ss =>
      rd = snd c -> forall s o v img w, In (s, o, v) (ev_reads e) -> In s ss ->
      av_mem av s = Some (fst c, img) -> img o = Some w -> v = w
  | DataNone | DataStore _ | DataIssue _ _ => True
  end.

Fixpoint trace_observes (c : bridge_clause) (st : epoch_state) (av : assigned) (tr : list hw_event) : Prop :=
  match tr with
  | [] => True
  | e :: rest =>
      match epoch_step st (ev_act e) with
      | Some st' => event_observes c av e /\ trace_observes c st' (assign st st' e av) rest
      | None => True
      end
  end.

(** ** The premise *)
(** [device st0 p tr]: in some launch with the role layout and slots of the fresh state [st0] whose roles ran the
    lists [p], the device did the actions of [tr], which stored, copied and read the words [tr] records. [tr] lists
    them in an order that keeps each role's program order and the device's synchronisation order. It is a parameter
    of the theorems that use the premise, never an axiom. *)
Definition bridge_device := epoch_state -> role_progs -> list hw_event -> Prop.

Definition epoch_bridge_clause (device : bridge_device) (c : bridge_clause) : Prop :=
  forall n slots threads p tr st' p',
  let st0 := init_epoch_state n slots threads in
  device st0 p tr ->
  bridge_safe st0 p -> ((forall r, r < n -> thread_settled (p r)) \/ thread_phased st0 p) ->
  bridge_sched st0 p (map ev_act tr) st' p' ->
  trace_observes c st0 assigned0 tr.

Definition ptx_epoch_bridge (device : bridge_device) : Prop := forall c, epoch_bridge_clause device c.
(** The h100@v0 instance: APPROVED 2026-12-08 (#1703). *)
Definition h100_ptx_epoch_bridge (device : bridge_device) : Prop := ptx_epoch_bridge device.
(** The a100@v0 instance: APPROVED 2026-12-08 (#1703). Generic reads of stored and [cp.async] words; Ampere has no TMA, [wgmma]
    or bulk stores. *)
Definition a100_ptx_epoch_bridge (device : bridge_device) : Prop :=
  epoch_bridge_clause device (SrcStore, RdGeneric) /\ epoch_bridge_clause device (SrcCpAsync, RdGeneric).
End Bridge.
Arguments hw_event : clear implicits.
Arguments assigned : clear implicits.
Arguments bridge_device : clear implicits.
Arguments image : clear implicits.

(** ** Facts of the machine (no premise) *)
Lemma fold_flight_back : forall A (f : epoch_state -> A -> epoch_state) s,
  (forall acc x, in_flight (f acc x) s = true -> in_flight acc s = true) ->
  forall l st, in_flight (fold_left f l st) s = true -> in_flight st s = true.
Proof. intros A f s Hf l; induction l as [|x l IH]; intros st H; [exact H|]. exact (Hf _ _ (IH _ H)). Qed.

Lemma flight_upd_slot : forall st s0 sl s,
  in_flight (upd_slot st s0 sl) s =
  if Nat.eqb s s0 then match sl_owner sl with OwnerCpAsync _ | OwnerTma _ _ => true | _ => false end else in_flight st s.
Proof. intros. unfold in_flight. cbn [es_slots upd_slot]. destruct (Nat.eqb s s0); reflexivity. Qed.
Lemma flight_set_unfenced : forall st l s, in_flight (set_unfenced st l) s = in_flight st s.
Proof. reflexivity. Qed.

Ltac flight_body :=
  let H := fresh in
  intros ? ? H; cbv beta in H;
  repeat match type of H with
         | context [if nat_in_list ?a ?b then _ else _] => destruct (nat_in_list a b)
         | context [match sl_proxy ?x with _ => _ end] => destruct (sl_proxy x)
         | context [match sl_writer ?x with _ => _ end] => destruct (sl_writer x) as [[? ?]|]
         | context [if ?c && ?d then _ else _] => destruct (c && d)
         | context [match sl_owner (es_slots ?a ?b) with _ => _ end] =>
             lazymatch goal with E : sl_owner (es_slots a b) = _ |- _ => rewrite E in H
             | _ => destruct (sl_owner (es_slots a b)) eqn:? end
         | context [if Nat.eqb ?a ?b then upd_slot _ _ _ else _] => destruct (Nat.eqb a b)
         end; try exact H;
  rewrite flight_upd_slot in H; cbn [sl_owner] in H;
  match type of H with context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); [subst|exact H] end;
  first [ discriminate H
        | unfold in_flight;
          match type of H with context [sl_owner (es_slots ?a ?b)] =>
            destruct (sl_owner (es_slots a b)); cbn in H |- *;
            repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
            first [reflexivity | discriminate H | exact H] end
        | unfold in_flight;
          match goal with E : sl_owner _ = _ |- _ => rewrite E; first [reflexivity|discriminate H] end ].

Lemma maybe_complete_flight : forall st m mb s, in_flight (mbar_maybe_complete st m mb) s = true -> in_flight st s = true.
Proof.
  intros st m mb s H. unfold mbar_maybe_complete in H. destruct (_ && _ && _); [|exact H].
  apply fold_flight_back in H; [exact H|flight_body].
Qed.

Lemma bar_apply_flight : forall st ps s, in_flight (bar_sync_apply st ps) s = in_flight st s.
Proof.
  assert (E : forall A (f : epoch_state -> A -> epoch_state), (forall acc x, es_slots (f acc x) = es_slots acc) ->
              forall l st, es_slots (fold_left f l st) = es_slots st).
  { intros A f Hf l; induction l as [|x l IH]; intros st; [reflexivity|]. cbn [fold_left]. rewrite IH. apply Hf. }
  intros st ps s. unfold in_flight, bar_sync_apply. rewrite !E by reflexivity. reflexivity.
Qed.

(** An accepted action: stores and issues only go to slots that are not in flight, reads only come from such slots, and
    a slot goes in flight exactly by an issue. *)
Lemma epoch_step_flight : forall st a st', epoch_step st a = Some st' ->
  (forall s, match act_data_of a with
             | DataNone => True | DataStore s0 => s = s0 -> in_flight st s = false
             | DataIssue _ ss => In s ss -> in_flight st s = false /\ in_flight st' s = true
             | DataRead _ ss => In s ss -> in_flight st s = false
             end) /\
  (forall s, in_flight st' s = true ->
     in_flight st s = true \/ exists src ss, act_data_of a = DataIssue src ss /\ In s ss).
Proof.
  intros st a st' H. unfold epoch_step in H. destruct (act_wf st a); [|discriminate].
  assert (Hw : forall vc s, slot_writable_by vc (es_slots st s) = true -> in_flight st s = false).
  { intros vc s Hs. unfold slot_writable_by in Hs. apply andb_prop in Hs as [Hs _]. apply andb_prop in Hs as [Hs _].
    unfold in_flight. destruct (sl_owner (es_slots st s)); first [reflexivity|discriminate]. }
  destruct a; cbn [epoch_step_core] in H;
    repeat match type of H with
           | (if ?c then _ else _) = Some _ => destruct c eqn:?; [|try discriminate H]
           | match ?x with _ => _ end = Some _ => destruct x eqn:?; try discriminate H
           end; try discriminate H; injection H as <-; cbn [act_data_of];
    (split; [intros x; try exact I | intros x Hs; try rewrite flight_set_unfenced in Hs;
       try (left; first
         [ exact Hs | exact (maybe_complete_flight _ _ _ _ Hs)
         | rewrite bar_apply_flight in Hs; unfold bar_bind in Hs; destruct (es_bars st b); exact Hs
         | rewrite bar_apply_flight in Hs; exact Hs
         | apply fold_flight_back in Hs; [exact Hs|flight_body] ]; fail)]).
  - intros ->. eapply Hw; eassumption.
  - left. rewrite flight_upd_slot in Hs. cbn [sl_owner] in Hs. destruct (Nat.eqb x s); [discriminate Hs|exact Hs].
  - intros [<-|[]]. apply andb_prop in Heqb as [Hb _]. apply andb_prop in Hb as [_ Hb].
    unfold in_flight. destruct (sl_owner (es_slots st s)); first [reflexivity|discriminate Hb].
  - left. rewrite flight_upd_slot in Hs. cbn [sl_owner] in Hs. destruct (Nat.eqb_spec x s) as [E|]; [rewrite E|]; exact Hs.
  - intros [<-|[]]. split; [eapply Hw; eassumption|]. rewrite flight_upd_slot, Nat.eqb_refl. reflexivity.
  - rewrite flight_upd_slot in Hs. destruct (Nat.eqb_spec x s) as [E|]; [|left; exact Hs].
    right. do 2 eexists. split; [reflexivity|left; symmetry; exact E].
  - intros Hx. apply andb_prop in Heqb as [_ Hb]. rewrite forallb_forall in Hb. specialize (Hb x Hx).
    apply andb_prop in Hb as [Hb _]. apply andb_prop in Hb as [_ Hb].
    unfold in_flight. destruct (sl_owner (es_slots st x)); first [reflexivity|discriminate Hb].
  - left. apply fold_flight_back in Hs; [exact Hs|]. intros acc y Hy. cbv beta in Hy. rewrite flight_upd_slot in Hy.
    destruct (Nat.eqb_spec x y) as [->|]; [|exact Hy]. cbn [sl_owner] in Hy. unfold in_flight, release_wgmma_owner in *.
    destruct (sl_owner (es_slots acc y)) as [| | |rds| |]; try exact Hy. destruct (dec_wgmma_reader r rds); discriminate Hy.
  - intros Hx. rewrite forallb_forall in Heqb. specialize (Heqb x Hx).
    apply andb_prop in Heqb as [Hb _]. apply andb_prop in Hb as [_ Hb].
    unfold in_flight. destruct (sl_owner (es_slots st x)); first [reflexivity|discriminate Hb].
  - intros Hx. apply andb_prop in Heqb as [_ Hb]. rewrite forallb_forall in Hb.
    split; [exact (Hw _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (Hb x Hx))))))|].
    set (g := fun (acc : epoch_state) (s : slot_id) => _).
    assert (Keep : forall l acc, in_flight acc x = true -> in_flight (fold_left g l acc) x = true).
    { induction l as [|y l IH]; intros acc Ha; [exact Ha|]. apply IH. unfold g. rewrite flight_upd_slot.
      destruct (Nat.eqb x y); [reflexivity|exact Ha]. }
    clear Hb Heqo. match goal with |- context [fold_left g _ ?s0] => generalize s0 end.
    induction slots as [|y l IH]; intros acc; [destruct Hx|]. cbn [fold_left]. destruct Hx as [->|Hx]; [|exact (IH Hx _)].
    apply Keep. unfold g. rewrite flight_upd_slot, Nat.eqb_refl. reflexivity.
  - destruct (in_dec Nat.eq_dec x slots) as [Hin|Hout]; [right; do 2 eexists; split; [reflexivity|exact Hin]|].
    left. match type of Hs with in_flight (fold_left ?f _ ?s0) _ = true =>
      assert (K : forall l, ~ In x l -> forall acc, in_flight (fold_left f l acc) x = in_flight acc x) end.
    { induction l as [|y l IH]; intros Hn acc; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros Hi; apply Hn; right; exact Hi).
      rewrite flight_upd_slot. destruct (Nat.eqb_spec x y) as [->|]; [destruct Hn; left; reflexivity|reflexivity]. }
    rewrite (K _ Hout) in Hs. exact Hs.
  - intros ->. match goal with E : vote_store_ok _ _ _ _ = Some _ |- _ => unfold vote_store_ok in E end.
    unfold in_flight. destruct (sl_owner (es_slots st s)); first [reflexivity|discriminate].
  - left. rewrite flight_upd_slot in Hs. cbn [flag_slot sl_owner] in Hs. destruct (Nat.eqb x s); [discriminate Hs|exact Hs].
  - intros [<-|[]]. unfold in_flight. match goal with E : sl_owner _ = OwnerFlag _ |- _ => rewrite E end. reflexivity.
  - left. rewrite flight_upd_slot in Hs. cbn [flag_slot sl_owner] in Hs. destruct (Nat.eqb x s); [discriminate Hs|exact Hs].
Qed.

(** ** The premise is satisfiable
    [plain_device]: one flat memory. A generic store, and an async copy at its issue, replace the slot's words; a read
    returns the word that is there. It never looks at the monitor, and it runs rejected programs too. *)
Section Witness.
Context {V : Type}.
Definition plain_step (m : slot_id -> image V) (e : hw_event V) : slot_id -> image V :=
  fun s => match act_data_of (ev_act e) with
           | DataStore s0 => if Nat.eqb s s0 then ev_image e s else m s
           | DataIssue _ ss => if nat_in_list s ss then ev_image e s else m s
           | DataNone | DataRead _ _ => m s
           end.
Fixpoint plain_run (m : slot_id -> image V) (tr : list (hw_event V)) : Prop :=
  match tr with
  | [] => True
  | e :: rest => (forall s o v w, In (s, o, v) (ev_reads e) -> m s o = Some w -> v = w) /\ plain_run (plain_step m e) rest
  end.
Definition plain_device : bridge_device V := fun _ _ tr => plain_run (fun _ _ => None) tr.

(** The flat memory holds the in-flight words of a slot in flight, and the assigned words of every other slot. *)
Definition plain_inv (st : epoch_state) (av : assigned V) (m : slot_id -> image V) : Prop :=
  forall s src img, (if in_flight st s then av_fly av s else av_mem av s) = Some (src, img) -> m s = img.

Lemma plain_inv_step : forall st st' av m e, epoch_step st (ev_act e) = Some st' -> plain_inv st av m ->
  plain_inv st' (assign st st' e av) (plain_step m e).
Proof.
  intros st st' av m e Hs Inv s src img. destruct (epoch_step_flight _ _ _ Hs) as [Fd Fb].
  specialize (Fd s). specialize (Fb s). specialize (Inv s src img). unfold assign, plain_step. cbn [av_fly av_mem].
  destruct (act_data_of (ev_act e)) as [|s0|src0 ss|rd ss].
  - destruct (in_flight st' s), (in_flight st s); cbn [andb negb]; try exact Inv.
    destruct (Fb eq_refl) as [F|(? & ? & F & _)]; discriminate F.
  - destruct (Nat.eqb_spec s s0) as [->|].
    + rewrite (Fd eq_refl) in *. cbn [andb]. destruct (in_flight st' s0); [destruct (Fb eq_refl) as [F|(? & ? & F & _)]; discriminate F|].
      intros E. injection E as _ E. exact E.
    + destruct (in_flight st' s), (in_flight st s); cbn [andb negb]; try exact Inv.
      destruct (Fb eq_refl) as [F|(? & ? & F & _)]; discriminate F.
  - destruct (nat_in_list s ss) eqn:Hin.
    + apply nat_in_list_true_iff in Hin. destruct (Fd Hin) as [F0 F1]. rewrite F1. intros E. injection E as _ E. exact E.
    + destruct (in_flight st' s), (in_flight st s); cbn [andb negb]; try exact Inv.
      destruct (Fb eq_refl) as [F|(? & ? & F & Hi)]; [discriminate F|]. injection F as _ <-.
      apply nat_in_list_true_iff in Hi. congruence.
  - destruct (in_flight st' s), (in_flight st s); cbn [andb negb]; try exact Inv.
    destruct (Fb eq_refl) as [F|(? & ? & F & _)]; discriminate F.
Qed.

Lemma plain_observes : forall c tr st av m, plain_inv st av m -> plain_run m tr -> trace_observes c st av tr.
Proof.
  intros c tr; induction tr as [|e rest IH]; intros st av m Inv Run; [exact I|]. destruct Run as [Rd Run].
  cbn [trace_observes]. destruct (epoch_step st (ev_act e)) as [st'|] eqn:Hs; [|exact I].
  split; [|exact (IH _ _ _ (plain_inv_step _ _ _ _ _ Hs Inv) Run)].
  unfold event_observes. pose proof (proj1 (epoch_step_flight _ _ _ Hs)) as Fd.
  destruct (act_data_of (ev_act e)) as [| | |rd ss]; try exact I.
  intros _ s o v img w Hin Hss Ha Hw. apply (Rd s o v w Hin).
  specialize (Inv s (fst c) img). rewrite (Fd s Hss) in Inv. rewrite (Inv Ha). exact Hw.
Qed.

Theorem ptx_epoch_bridge_satisfiable : ptx_epoch_bridge plain_device.
Proof.
  intros c n slots threads p tr st' p' st0 Dev _ _ _. apply (plain_observes c tr st0 assigned0 (fun _ _ => None)); [|exact Dev].
  intros s src img. unfold st0, in_flight, assigned0. cbn. discriminate.
Qed.

(** The premise asks nothing of programs the monitor rejects: adding any execution of one keeps it true. *)
Theorem ptx_epoch_bridge_rejected_free : forall (device other : bridge_device V), ptx_epoch_bridge device ->
  (forall st0 p tr, other st0 p tr -> ~ bridge_safe st0 p) ->
  ptx_epoch_bridge (fun st0 p tr => device st0 p tr \/ other st0 p tr).
Proof.
  intros device other B Rej c n slots threads p tr st' p' st0 [D|O] Safe Set_ Sch;
    [exact (B c n slots threads p tr st' p' D Safe Set_ Sch)|]. destruct (Rej _ _ _ O Safe).
Qed.
End Witness.

(** ** The premise is refutable
    Three one-role kernels (128 threads, one slot) that the monitor accepts in every schedule. A device with the
    execution shown, in which the read misses the word it is assigned, does not satisfy the premise. *)
Definition solo (l : list epoch_action) : role_progs := fun r => match r with 0 => l | S _ => [] end.
Definition solo_st : epoch_state := init_epoch_state 1 1 (fun _ => 128).
Fixpoint solo_ok (st : epoch_state) (l : list epoch_action) : Prop :=
  (forall m, es_mbars st m = None) /\
  match l with
  | [] => True
  | a :: rest => (act_role a = Some 0 \/ exists b n, a = ActBarSync b [0] n) /\
                 exists st', epoch_step st a = Some st' /\ solo_ok st' rest
  end.

(** In a solo program only the next action of the list is ready. *)
Lemma solo_ready : forall st l p a p', (forall r, p r = solo l r) -> solo_ok st l -> bridge_ready st p a p' ->
  exists rest st', l = a :: rest /\ epoch_step st a = Some st' /\ solo_ok st' rest /\ forall r, p' r = solo rest r.
Proof.
  intros st l p a p' Hp Ok Rd. destruct Rd as [r a rest Hr Ha|b ps n Hne Hall|ps n Hne Hall|m mb Hm _].
  - rewrite Hp in Hr. destruct r as [|r]; [|discriminate Hr]. cbn in Hr. subst l.
    destruct Ok as (_ & _ & st' & Hs & Ok). exists rest, st'. split; [reflexivity|]. split; [exact Hs|]. split; [exact Ok|].
    intros [|r]; unfold set_prog; cbn; [reflexivity|apply Hp].
  - destruct ps as [|r0 ps]; [congruence|].
    assert (All0 : forall r, In r (r0 :: ps) -> r = 0).
    { intros [|r] Hr; [reflexivity|]. destruct (Hall _ Hr) as [x Hx]. rewrite Hp in Hx. discriminate Hx. }
    pose proof (All0 r0 (or_introl eq_refl)) as E0. subst r0.
    destruct (Hall 0 (or_introl eq_refl)) as [rest Hr]. rewrite Hp in Hr. cbn in Hr. subst l.
    destruct Ok as (_ & _ & st' & Hs & Ok). exists rest, st'. split; [reflexivity|]. split; [exact Hs|]. split; [exact Ok|].
    intros r. unfold pass_barrier.
    assert (D : forall c, nat_in_list r (0 :: ps) = c -> (if c then tl (p r) else p r) = solo rest r);
      [|exact (D _ eq_refl)].
    intros [] Hin.
    + apply nat_in_list_true_iff, All0 in Hin. subst r. rewrite Hp. reflexivity.
    + destruct r as [|r]; [discriminate Hin|apply Hp].
  - (* a cluster barrier is neither role 0's action nor a [bar.sync] *)
    destruct ps as [|r0 ps]; [congruence|].
    destruct (Hall r0 (or_introl eq_refl)) as [rest Hr]. rewrite Hp in Hr.
    destruct r0 as [|r0]; [|discriminate Hr]. cbn in Hr. subst l.
    destruct Ok as (_ & [Hc|(b' & n' & Hc)] & _); discriminate Hc.
  - destruct l; destruct Ok as [Hn _]; rewrite Hn in Hm; discriminate Hm.
Qed.

Lemma solo_safe : forall st l, solo_ok st l -> bridge_safe st (solo l).
Proof.
  intros st l Ok acts st1 p1 a p' Sch Rd.
  assert (Gen : exists l1, (forall r, p1 r = solo l1 r) /\ solo_ok st1 l1).
  { remember (solo l) as p eqn:E. assert (Hp : forall r, p r = solo l r) by (intros; subst; reflexivity). clear E Rd.
    revert l Ok Hp. induction Sch as [st p|st p b st1 p1 acts st2 p2 R S _ IH]; intros l Ok Hp; [exists l; split; assumption|].
    destruct (solo_ready _ _ _ _ _ Hp Ok R) as (rest & st' & _ & S' & Ok' & Hp'). rewrite S' in S. injection S as <-.
    exact (IH rest Ok' Hp'). }
  destruct Gen as (l1 & Hp & Ok1). destruct (solo_ready _ _ _ _ _ Hp Ok1 Rd) as (_ & st' & _ & S & _).
  pose proof (epoch_step_outcome_compat st1 a) as C. rewrite S in C. intros E. rewrite E in C. discriminate C.
Qed.

Lemma solo_sched : forall l st p, (forall r, p r = solo l r) -> solo_ok st l -> exists st' p', bridge_sched st p l st' p'.
Proof.
  induction l as [|a l IH]; intros st p Hp Ok; [do 2 eexists; constructor|].
  destruct Ok as (_ & Ha & st1 & S & Ok).
  assert (R : exists p1, bridge_ready st p a p1 /\ forall r, p1 r = solo l r).
  { destruct Ha as [Ha|(b & n & ->)].
    - eexists. split; [eapply ReadyRole; [exact (Hp 0)|exact Ha]|]. intros [|r]; [reflexivity|apply Hp].
    - eexists. split; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; exists l; exact (Hp 0)|].
      intros [|r]; unfold pass_barrier; cbn; rewrite Hp; reflexivity. }
  destruct R as (p1 & R & Hp1). destruct (IH _ _ Hp1 Ok) as (st' & p' & Sch).
  exists st', p'. econstructor; eassumption.
Qed.

(** Computes one accepted step to a normal form, so that [Qed] does not unfold the whole run again. *)
Ltac vm_step := match goal with |- ?x = _ => let v := eval vm_compute in x in exact (eq_refl v <: x = v) end.
Ltac solo_tac :=
  repeat (split; [reflexivity|]; split; [first [left; reflexivity|right; do 2 eexists; reflexivity]|];
          eexists; split; [vm_step|]);
  split; [reflexivity|exact I].

(** One execution event of words of type [bool]: the word at offset 0 that was stored or copied, or read. *)
Definition ev_do (a : epoch_action) : hw_event bool := mk_hw_event a (fun _ _ => None) [].
Definition ev_put (a : epoch_action) : hw_event bool := mk_hw_event a (fun _ _ => Some true) [].
Definition ev_got (a : epoch_action) (v : bool) : hw_event bool := mk_hw_event a (fun _ _ => None) [(0, 0, v)].

Definition bar_solo := ActBarSync 0 [0] 128.
(** [fence.proxy.async] had no effect: the [wgmma] missed the fenced store. *)
Definition fence_run (v : bool) :=
  [ev_put (ActGenericWrite 0 0); ev_do (ActFenceProxyAsync 0 false); ev_do bar_solo; ev_got (ActWgmmaIssue 0 [0] []) v].
(** [cp.async.wait_group] returned early: the read missed the copied word. *)
Definition cp_run (v : bool) :=
  [ev_put (ActCpAsyncIssue 0 0); ev_do (ActCpAsyncCommit 0); ev_do (ActCpAsyncWait 0 0); ev_do bar_solo;
   ev_got (ActGenericRead 0 0) v].
(** [bar.sync] did not order the store before the read. *)
Definition bar_run (v : bool) := [ev_put (ActGenericWrite 0 0); ev_do bar_solo; ev_got (ActGenericRead 0 0) v].

Lemma solo_violation : forall (tr : list (hw_event bool)) c, solo_ok solo_st (map ev_act tr) ->
  thread_settled (map ev_act tr) -> ~ trace_observes c solo_st assigned0 tr ->
  forall device, device solo_st (solo (map ev_act tr)) tr -> ~ epoch_bridge_clause device c.
Proof.
  intros tr c Ok St Bad device D B. apply Bad.
  destruct (solo_sched (map ev_act tr) solo_st (solo (map ev_act tr)) (fun _ => eq_refl) Ok) as (st' & p' & Sch).
  apply (B 1 1 (fun _ => 128) _ _ st' p' D (solo_safe _ _ Ok)); [|exact Sch].
  left. intros r Hr. assert (r = 0) by lia. subst r. exact St.
Qed.

Ltac violation_tac tr c :=
  apply (solo_violation tr c); [solo_tac|vm_compute; discriminate|];
  intros H; lazy in H; decompose [and] H;
  match goal with
  | K : _ = _ -> forall s o v img w, _ |- _ =>
      specialize (K eq_refl 0 0 false _ true (or_introl eq_refl) (or_introl eq_refl) eq_refl eq_refl); discriminate K
  end.

Theorem ineffective_fence_refutes : forall device : bridge_device bool,
  device solo_st (solo (map ev_act (fence_run false))) (fence_run false) -> ~ epoch_bridge_clause device (SrcStore, RdWgmma).
Proof. violation_tac (fence_run false) (SrcStore, RdWgmma). Qed.
Theorem early_cp_async_read_refutes : forall device : bridge_device bool,
  device solo_st (solo (map ev_act (cp_run false))) (cp_run false) -> ~ epoch_bridge_clause device (SrcCpAsync, RdGeneric).
Proof. violation_tac (cp_run false) (SrcCpAsync, RdGeneric). Qed.
Theorem unordered_barrier_refutes : forall device : bridge_device bool,
  device solo_st (solo (map ev_act (bar_run false))) (bar_run false) -> ~ epoch_bridge_clause device (SrcStore, RdGeneric).
Proof. violation_tac (bar_run false) (SrcStore, RdGeneric). Qed.

(** The vote (#1702): a flag load after the barrier missed the stored word. *)
Definition vote_run (v : bool) :=
  [ev_put (ActVoteStore 0 0 4 0 false); ev_do bar_solo; ev_got (ActVoteRead 0 0 4 0) v].
Theorem unordered_vote_refutes : forall device : bridge_device bool,
  device solo_st (solo (map ev_act (vote_run false))) (vote_run false) -> ~ epoch_bridge_clause device (SrcStore, RdGeneric).
Proof. violation_tac (vote_run false) (SrcStore, RdGeneric). Qed.

(** The same kernels with the right word are executions of [plain_device], so the clauses are not vacuous. *)
Theorem plain_device_runs : plain_device solo_st (solo (map ev_act (fence_run true))) (fence_run true) /\
  plain_device solo_st (solo (map ev_act (cp_run true))) (cp_run true) /\
  plain_device solo_st (solo (map ev_act (bar_run true))) (bar_run true).
Proof.
  unfold plain_device, fence_run, cp_run, bar_run, ev_do, ev_put, ev_got. cbn.
  repeat split; intros; repeat match goal with H : _ \/ _ |- _ => destruct H | H : False |- _ => destruct H
                                         | H : (_, _, _) = (_, _, _) |- _ => injection H as <- <- <- end;
    cbn in *; congruence.
Qed.

(** ** The limits of acceptance *)
(** Without the proxy fence the monitor rejects the kernel, so the premise says nothing about it. *)
Theorem missing_fence_not_safe : ~ bridge_safe solo_st (solo [ActGenericWrite 0 0; bar_solo; ActWgmmaIssue 0 [0] []]).
Proof.
  intros Safe. eapply (Safe [ActGenericWrite 0 0; bar_solo]).
  - eapply SchedCons; [eapply (ReadyRole _ _ 0); reflexivity|reflexivity|].
    eapply SchedCons; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity|reflexivity|apply SchedNil].
  - eapply (ReadyRole _ _ 0); reflexivity.
  - vm_compute. reflexivity.
Qed.
(** The monitor accepts a store and a read of one slot by one role with no barrier between them. The role's threads are
    not ordered, so on the device this is a race; only [thread_settled] excludes it. *)
Theorem bridge_intra_role_gap :
  bridge_safe solo_st (solo [ActGenericWrite 0 0; ActGenericRead 0 0]) /\
  ~ thread_settled [ActGenericWrite 0 0; ActGenericRead 0 0].
Proof. split; [apply solo_safe; solo_tac|intros H; apply H; reflexivity]. Qed.

(** ** One role with mbarrier 0: the refutation of a TMA clause, and two gaps [thread_settled] closes *)
(** The monitor accepts every schedule of the role's list [l] from [st], wherever the TMA completions fall. *)
Inductive solo_mbar_ok : epoch_state -> list epoch_action -> Prop :=
| SoloMbarOk : forall st l, (forall m, es_mbars st (S m) = None) ->
    (forall mb, es_mbars st 0 = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb ->
       epoch_step_outcome st (ActMbarTmaComplete 0) <> StepErr /\
       forall st', epoch_step st (ActMbarTmaComplete 0) = Some st' -> solo_mbar_ok st' l) ->
    (forall a rest, l = a :: rest ->
       epoch_step_outcome st a <> StepErr /\ forall st', epoch_step st a = Some st' -> solo_mbar_ok st' rest) ->
    solo_mbar_ok st l.

Lemma solo_mbar_ready : forall st l p a p', (forall r, p r = solo l r) -> solo_mbar_ok st l -> bridge_ready st p a p' ->
  epoch_step_outcome st a <> StepErr /\
  forall st', epoch_step st a = Some st' -> exists l', solo_mbar_ok st' l' /\ forall r, p' r = solo l' r.
Proof.
  intros st l p a p' Hp Ok Rd. destruct Ok as [st l Hm Tma Next]. destruct Rd as [r a rest Hr Ha|b ps n Hne Hall|ps n Hne Hall|m mb Hmb Hlt].
  - rewrite Hp in Hr. destruct r as [|r]; [|discriminate Hr]. cbn in Hr. destruct (Next _ _ Hr) as [E K].
    split; [exact E|]. intros st' S. exists rest. split; [exact (K _ S)|].
    intros [|r]; unfold set_prog; cbn; [reflexivity|apply Hp].
  - assert (All0 : forall r, In r ps -> r = 0).
    { intros [|r] Hr; [reflexivity|]. destruct (Hall _ Hr) as [x Hx]. rewrite Hp in Hx. discriminate Hx. }
    assert (H0 : In 0 ps) by (destruct ps as [|r0 ps]; [congruence|left; apply All0; left; reflexivity]).
    destruct (Hall 0 H0) as [rest Hr]. rewrite Hp in Hr. cbn in Hr. destruct (Next _ _ Hr) as [E K].
    split; [exact E|]. intros st' S. exists rest. split; [exact (K _ S)|]. intros r. unfold pass_barrier.
    destruct (nat_in_list r ps) eqn:Hin.
    + apply nat_in_list_true_iff, All0 in Hin. subst r. rewrite Hp. cbn. rewrite Hr. reflexivity.
    + destruct r as [|r]; [apply nat_in_list_true_iff in H0; congruence|apply Hp].
  - assert (All0 : forall r, In r ps -> r = 0).
    { intros [|r] Hr; [reflexivity|]. destruct (Hall _ Hr) as [x Hx]. rewrite Hp in Hx. discriminate Hx. }
    assert (H0 : In 0 ps) by (destruct ps as [|r0 ps]; [congruence|left; apply All0; left; reflexivity]).
    destruct (Hall 0 H0) as [rest Hr]. rewrite Hp in Hr. cbn in Hr. destruct (Next _ _ Hr) as [E K].
    split; [exact E|]. intros st' S. exists rest. split; [exact (K _ S)|]. intros r. unfold pass_barrier.
    destruct (nat_in_list r ps) eqn:Hin.
    + apply nat_in_list_true_iff, All0 in Hin. subst r. rewrite Hp. cbn. rewrite Hr. reflexivity.
    + destruct r as [|r]; [apply nat_in_list_true_iff in H0; congruence|apply Hp].
  - destruct m as [|m]; [|rewrite Hm in Hmb; discriminate Hmb]. destruct (Tma _ Hmb Hlt) as [E K].
    split; [exact E|]. intros st' S. exists l. split; [exact (K _ S)|exact Hp].
Qed.

Lemma solo_mbar_safe : forall st l, solo_mbar_ok st l -> bridge_safe st (solo l).
Proof.
  intros st l Ok acts st1 p1 a p' Sch. remember (solo l) as p eqn:E.
  assert (Hp : forall r, p r = solo l r) by (intros; subst; reflexivity). clear E. revert l Ok Hp.
  induction Sch as [st p|st p b st1 p1 acts st2 p2 R S _ IH]; intros l Ok Hp Rd.
  - exact (proj1 (solo_mbar_ready _ _ _ _ _ Hp Ok Rd)).
  - destruct (proj2 (solo_mbar_ready _ _ _ _ _ Hp Ok R) _ S) as (l' & Ok' & Hp'). exact (IH l' Ok' Hp' Rd).
Qed.

Ltac solo_mbar_tac :=
  constructor;
  [ intros; reflexivity
  | let mb := fresh in let E := fresh in let L := fresh in
    intros mb E L; vm_compute in E;
    first [discriminate E | injection E as <-; vm_compute in L; first [exfalso; lia | solo_mbar_next]]
  | let E := fresh in intros ? ? E; first [discriminate E | injection E as <- <-; solo_mbar_next] ]
with solo_mbar_next :=
  split; [vm_compute; discriminate|];
  let S := fresh in intros ? S; vm_compute in S; first [discriminate S | injection S as <-; solo_mbar_tac].

(** The mbarrier phase completed before the box data landed: the read missed the delivered word. *)
Definition tma_list := [ActMbarInit 0 0 1; ActFenceMbarInit 0; bar_solo; ActMbarExpectTx 0 0 1 true;
  ActMbarTmaIssue 0 0 [0]; bar_solo; ActMbarTryWait 0 0 false false; ActGenericRead 0 0].
Definition tma_run (v : bool) :=
  [ev_do (ActMbarInit 0 0 1); ev_do (ActFenceMbarInit 0); ev_do bar_solo; ev_do (ActMbarExpectTx 0 0 1 true);
   ev_put (ActMbarTmaIssue 0 0 [0]); ev_do bar_solo; ev_do (ActMbarTmaComplete 0); ev_do (ActMbarTryWait 0 0 false false);
   ev_got (ActGenericRead 0 0) v].
(** The bulk store missed the fenced store. *)
Definition bulk_run (v : bool) :=
  [ev_put (ActGenericWrite 0 0); ev_do (ActFenceProxyAsync 0 false); ev_do bar_solo; ev_got (ActBulkStoreIssue 0 [0]) v].

Lemma tma_list_safe : bridge_safe solo_st (solo tma_list).
Proof. apply solo_mbar_safe. unfold tma_list. solo_mbar_tac. Qed.
Lemma tma_run_sched : forall v, exists st' p', bridge_sched solo_st (solo tma_list) (map ev_act (tma_run v)) st' p'.
Proof.
  intros v. do 2 eexists. cbn [map ev_act tma_run ev_do ev_put ev_got].
  repeat (eapply SchedCons;
    [ first [ eapply (ReadyRole _ _ 0); reflexivity
            | apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity
            | eapply ReadyTma; [reflexivity|apply Nat.ltb_lt; reflexivity] ]
    | vm_compute; reflexivity | ]).
  apply SchedNil.
Qed.

Theorem early_tma_read_refutes : forall device : bridge_device bool,
  device solo_st (solo tma_list) (tma_run false) -> ~ epoch_bridge_clause device (SrcTma, RdGeneric).
Proof.
  intros device D B. destruct (tma_run_sched false) as (st' & p' & Sch).
  assert (H : trace_observes (SrcTma, RdGeneric) solo_st assigned0 (tma_run false)).
  { apply (B 1 1 (fun _ => 128) _ _ st' p' D tma_list_safe); [|exact Sch].
    left. intros r Hr. assert (r = 0) by lia. subst r. vm_compute. discriminate. }
  lazy in H. decompose [and] H.
  match goal with
  | K : _ = _ -> forall s o v img w, _ |- _ =>
      specialize (K eq_refl 0 0 false _ true (or_introl eq_refl) (or_introl eq_refl) eq_refl eq_refl); discriminate K
  end.
Qed.
Theorem missed_bulk_store_refutes : forall device : bridge_device bool,
  device solo_st (solo (map ev_act (bulk_run false))) (bulk_run false) ->
  ~ epoch_bridge_clause device (SrcStore, RdBulkStore).
Proof. violation_tac (bulk_run false) (SrcStore, RdBulkStore). Qed.
Theorem plain_device_runs_async : plain_device solo_st (solo tma_list) (tma_run true) /\
  plain_device solo_st (solo (map ev_act (bulk_run true))) (bulk_run true).
Proof.
  unfold plain_device, tma_run, bulk_run, ev_do, ev_put, ev_got. cbn.
  repeat split; intros; repeat match goal with H : _ \/ _ |- _ => destruct H | H : False |- _ => destruct H
                                         | H : (_, _, _) = (_, _, _) |- _ => injection H as <- <- <- end;
    cbn in *; congruence.
Qed.

(** The monitor accepts a role that arrives after its mbarrier-init fence, or whose elected thread arrives after the
    role's proxy fence, with no barrier in between; [thread_settled] does not. *)
Definition late_init_fence :=
  [ActMbarInit 0 0 128; bar_solo; ActFenceMbarInit 0; ActMbarArrive 0 0 1 false].
Theorem bridge_init_fence_gap : bridge_safe solo_st (solo late_init_fence) /\ ~ thread_settled late_init_fence.
Proof. split; [apply solo_mbar_safe; unfold late_init_fence; solo_mbar_tac|intros H; apply H; reflexivity]. Qed.
Definition elected_after_fence :=
  [ActMbarInit 0 0 1; ActFenceMbarInit 0; ActGenericWrite 0 0; bar_solo; ActFenceProxyAsync 0 false; ActMbarArrive 0 0 1 true].
Theorem bridge_elected_fence_gap : bridge_safe solo_st (solo elected_after_fence) /\ ~ thread_settled elected_after_fence.
Proof. split; [apply solo_mbar_safe; unfold elected_after_fence; solo_mbar_tac|intros H; apply H; reflexivity]. Qed.

(** ** Two roles of 128 threads, mbarriers 0 and 1, no TMA: the phase gaps [thread_settled] closes *)
Definition duo (l0 l1 : list epoch_action) : role_progs := fun r => match r with 0 => l0 | 1 => l1 | S (S _) => [] end.
Definition duo_st : epoch_state := init_epoch_state 2 1 (fun _ => 128).
(** The monitor accepts every schedule of the two lists from [st]. *)
Inductive duo_ok : epoch_state -> list epoch_action -> list epoch_action -> Prop :=
| DuoOk : forall st l0 l1,
    (forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb -> False) ->
    (forall a rest, l0 = a :: rest -> act_role a = Some 0 ->
       epoch_step_outcome st a <> StepErr /\ forall st', epoch_step st a = Some st' -> duo_ok st' rest l1) ->
    (forall a rest, l1 = a :: rest -> act_role a = Some 1 ->
       epoch_step_outcome st a <> StepErr /\ forall st', epoch_step st a = Some st' -> duo_ok st' l0 rest) ->
    (forall b ps n, ps <> [] -> (forall r, In r ps -> exists rest, duo l0 l1 r = ActBarSync b ps n :: rest) ->
       epoch_step_outcome st (ActBarSync b ps n) <> StepErr /\ forall st', epoch_step st (ActBarSync b ps n) = Some st' ->
       duo_ok st' (if nat_in_list 0 ps then tl l0 else l0) (if nat_in_list 1 ps then tl l1 else l1)) ->
    (forall ps n, ps <> [] -> (forall r, In r ps -> exists rest, duo l0 l1 r = ActClusterSync ps n :: rest) -> False) ->
    duo_ok st l0 l1.

Lemma duo_ready : forall st l0 l1 p a p', (forall r, p r = duo l0 l1 r) -> duo_ok st l0 l1 -> bridge_ready st p a p' ->
  epoch_step_outcome st a <> StepErr /\
  forall st', epoch_step st a = Some st' -> exists l0' l1', duo_ok st' l0' l1' /\ forall r, p' r = duo l0' l1' r.
Proof.
  intros st l0 l1 p a p' Hp Ok Rd. destruct Ok as [st l0 l1 Tma N0 N1 NB NC].
  destruct Rd as [r a rest Hr Ha|b ps n Hne Hall|ps n Hne Hall|m mb Hm Hlt].
  - rewrite Hp in Hr. destruct r as [|[|r]]; [| |discriminate Hr]; cbn in Hr.
    + destruct (N0 _ _ Hr Ha) as [E K]. split; [exact E|]. intros st' S. exists rest, l1. split; [exact (K _ S)|].
      intros [|r]; unfold set_prog; cbn; [reflexivity|apply Hp].
    + destruct (N1 _ _ Hr Ha) as [E K]. split; [exact E|]. intros st' S. exists l0, rest. split; [exact (K _ S)|].
      intros [|[|r]]; unfold set_prog; cbn; [apply Hp|reflexivity|apply Hp].
  - assert (Hall' : forall r, In r ps -> exists rest, duo l0 l1 r = ActBarSync b ps n :: rest)
      by (intros r Hr; rewrite <- Hp; exact (Hall r Hr)).
    destruct (NB b ps n Hne Hall') as [E K]. split; [exact E|]. intros st' S. do 2 eexists. split; [exact (K _ S)|].
    intros r. unfold pass_barrier. rewrite Hp.
    destruct r as [|[|r]]; cbn [duo]; [reflexivity|reflexivity|].
    destruct (nat_in_list (Datatypes.S (Datatypes.S r)) ps); reflexivity.
  - exfalso. apply (NC ps n Hne). intros r Hr. rewrite <- Hp. exact (Hall r Hr).
  - destruct (Tma _ _ Hm Hlt).
Qed.

Lemma duo_safe : forall st l0 l1, duo_ok st l0 l1 -> bridge_safe st (duo l0 l1).
Proof.
  intros st l0 l1 Ok acts st1 p1 a p' Sch. remember (duo l0 l1) as p eqn:E.
  assert (Hp : forall r, p r = duo l0 l1 r) by (intros; subst; reflexivity). clear E. revert l0 l1 Ok Hp.
  induction Sch as [st p|st p b st1 p1 acts st2 p2 R S _ IH]; intros l0 l1 Ok Hp Rd.
  - exact (proj1 (duo_ready _ _ _ _ _ _ Hp Ok Rd)).
  - destruct (proj2 (duo_ready _ _ _ _ _ _ Hp Ok R) _ S) as (l0' & l1' & Ok' & Hp'). exact (IH l0' l1' Ok' Hp' Rd).
Qed.

Ltac duo_tac :=
  constructor;
  [ let m := fresh in let E := fresh in let L := fresh in
    intros [|[|m]] ? E L; vm_compute in E; first [discriminate E | injection E as <-; vm_compute in L; lia]
  | let E := fresh in let R := fresh in
    intros ? ? E R; first [discriminate E | injection E as <- <-; first [discriminate R | clear R; duo_next]]
  | let E := fresh in let R := fresh in
    intros ? ? E R; first [discriminate E | injection E as <- <-; first [discriminate R | clear R; duo_next]]
  | let ps := fresh in let Hne := fresh in let H := fresh in let r := fresh in let x := fresh in let E := fresh in
    intros ? ps ? Hne H; destruct ps as [|r ps]; [congruence|];
    destruct (H r (or_introl eq_refl)) as [x E]; destruct r as [|[|r]]; cbn [duo] in E; try discriminate E;
    injection E; clear E; intros; subst;
    first [ exfalso; destruct (H 0 ltac:(cbn; tauto)) as [? E]; discriminate E
          | exfalso; destruct (H 1 ltac:(cbn; tauto)) as [? E]; discriminate E
          | clear H Hne; duo_next ]
  | let ps := fresh in let Hne := fresh in let H := fresh in let r := fresh in let x := fresh in let E := fresh in
    intros ps ? Hne H; destruct ps as [|r ps]; [congruence|];
    destruct (H r (or_introl eq_refl)) as [x E]; destruct r as [|[|r]]; cbn [duo] in E; discriminate E ]
with duo_next :=
  split; [vm_compute; discriminate|];
  let S := fresh in intros ? S; vm_compute in S;
  first [discriminate S | injection S as <-; cbn [nat_in_list existsb Nat.eqb orb tl]; duo_tac].

Definition bar_duo := ActBarSync 0 [0; 1] 256.
Definition duo_init (n : nat) := [ActMbarInit 0 0 n; ActFenceMbarInit 0; bar_duo].
(** Role 0 arrives twice. Half its threads can complete the first phase, so role 1 reads before the rest stored. *)
Definition double_arrival := duo_init 128 ++ [ActGenericWrite 0 0; ActMbarArrive 0 0 1 false; ActMbarArrive 0 0 1 false].
Theorem bridge_double_arrival_gap :
  bridge_safe duo_st (duo double_arrival [bar_duo; ActMbarTryWait 1 0 false false; ActGenericRead 1 0]) /\
  ~ thread_settled double_arrival.
Proof. split; [apply duo_safe; unfold double_arrival, duo_init; cbn [app]; duo_tac|intros H; apply H; reflexivity]. Qed.

(** At the third barrier phase 1 is complete and role 1 has arrived for phase 2. Role 0 arrives and then waits for phase 3
    with the parity of phase 1: a thread that waits before the others arrived passes at once and reads before role 1
    stored. [el]: one elected thread of each role arrives, or all its threads. *)
Definition old_parity (el : bool) := duo_init (if el then 2 else 256) ++
  [ActMbarArrive 0 0 1 el; bar_duo; bar_duo; ActMbarArrive 0 0 1 el; ActMbarTryWait 0 0 false false; ActGenericRead 0 0].
Definition old_parity_peer (el : bool) :=
  [bar_duo; ActMbarArrive 1 0 1 el; bar_duo; ActMbarArrive 1 0 1 el; bar_duo; ActMbarTryWait 1 0 true false;
   ActGenericWrite 1 0; ActBarSync 1 [1] 128; ActMbarArrive 1 0 2 el].
Theorem bridge_old_parity_gap : forall el,
  bridge_safe duo_st (duo (old_parity el) (old_parity_peer el)) /\ ~ thread_settled (old_parity el).
Proof.
  intros []; (split; [apply duo_safe; unfold old_parity, old_parity_peer, duo_init; cbn [app]; duo_tac|intros H; apply H; reflexivity]).
Qed.

(** Role 0's threads arrive on mbarrier 0, completing phase 2, and its elected thread then arrives on mbarrier 1. Role 1
    takes that as "phase 2 is complete" and waits for phase 3, but other threads of role 0 may not have arrived yet. *)
Definition elected_report :=
  [ActMbarInit 0 0 128; ActMbarInit 0 1 1; ActFenceMbarInit 0; bar_duo; ActMbarArrive 0 0 1 false; bar_duo;
   ActMbarArrive 0 0 1 false; ActMbarArrive 0 1 1 true; ActBarSync 1 [0] 128; ActGenericWrite 0 0;
   ActMbarArrive 0 0 1 false].
Theorem bridge_elected_report_gap :
  bridge_safe duo_st (duo elected_report
    [bar_duo; bar_duo; ActMbarTryWait 1 1 false false; ActMbarTryWait 1 0 false false; ActGenericRead 1 0]) /\
  ~ thread_settled elected_report.
Proof. split; [apply duo_safe; unfold elected_report; duo_tac|intros H; apply H; reflexivity]. Qed.

(** What the exemption for the elected thread lets through: its own arrivals in a row, but no mix with the role's. *)
Theorem elected_arrivals_settled :
  thread_settled [ActMbarArrive 0 0 1 true; ActMbarArrive 0 0 1 true] /\
  thread_settled [ActMbarExpectTx 0 0 1 true; ActMbarTmaIssue 0 0 [0]; ActMbarExpectTx 0 0 1 true] /\
  ~ thread_settled [ActMbarArrive 0 0 1 true; ActMbarArrive 0 0 1 false] /\
  ~ thread_settled [ActMbarArrive 0 0 1 false; ActMbarArrive 0 0 1 true] /\
  ~ thread_settled [ActMbarExpectTx 0 0 1 true; ActMbarTryWait 0 0 false false] /\
  ~ thread_settled [ActMbarArrive 0 0 1 false; ActMbarTmaIssue 0 0 [0]].
Proof. repeat split; first [vm_compute; discriminate|intros H; apply H; reflexivity]. Qed.

(** The elected thread of role 1 waits for role 0's stores and all of role 1 reads: the other threads did not wait. The
    monitor accepts it. With a [bar.sync] of role 1 after the wait it is settled. *)
Definition lead_wait_read (mid : list epoch_action) := [bar_duo; ActMbarTryWait 1 0 false true] ++ mid ++ [ActGenericRead 1 0].
Theorem bridge_lead_wait_gap :
  bridge_safe duo_st (duo (duo_init 128 ++ [ActGenericWrite 0 0; ActMbarArrive 0 0 1 false]) (lead_wait_read [])) /\
  ~ thread_settled (lead_wait_read []) /\ thread_settled (lead_wait_read [ActBarSync 1 [1] 128]).
Proof.
  split; [apply duo_safe; unfold lead_wait_read, duo_init; cbn [app]; duo_tac|].
  split; [intros H; apply H; reflexivity|vm_compute; discriminate].
Qed.
(** After a wait by the elected thread alone: its own arrivals, TMAs and waits, and nothing that all threads do. *)
Theorem lead_wait_settled :
  thread_settled [ActMbarTryWait 0 1 true true; ActMbarExpectTx 0 0 1 true; ActMbarTmaIssue 0 0 [0]; ActMbarTryWait 0 2 true true] /\
  Forall (fun a => ~ thread_settled [ActMbarTryWait 0 0 true true; a])
    [ActGenericRead 0 0; ActGenericWrite 0 0; ActCpAsyncIssue 0 0; ActWgmmaIssue 0 [0] []; ActBulkStoreIssue 0 [0];
     ActVoteStore 0 0 4 0 false; ActVoteRead 0 0 4 0; ActMbarArrive 0 1 1 false; ActMbarExpectTx 0 1 1 false;
     ActMbarTryWait 0 1 true false].
Proof. split; [vm_compute; discriminate|repeat constructor; intros H; apply H; reflexivity]. Qed.

(** One thread's proxy fence is refused while the role's stores are unsettled. After a [bar.sync] it is allowed and stands
    for no store: the monitor still refuses the [wgmma]. *)
Definition elected_fence_wgmma := [ActGenericWrite 0 0; bar_solo; ActFenceProxyAsync 0 true; bar_solo; ActWgmmaIssue 0 [0] []].
Theorem elected_fence_counts_for_nothing :
  ~ thread_settled [ActGenericWrite 0 0; ActFenceProxyAsync 0 true] /\ thread_settled elected_fence_wgmma /\
  ~ bridge_safe solo_st (solo elected_fence_wgmma).
Proof.
  split; [intros H; apply H; reflexivity|]. split; [vm_compute; discriminate|]. intros Safe.
  eapply (Safe [ActGenericWrite 0 0; bar_solo; ActFenceProxyAsync 0 true; bar_solo]).
  - eapply SchedCons; [eapply (ReadyRole _ _ 0); reflexivity|reflexivity|].
    eapply SchedCons; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity|reflexivity|].
    eapply SchedCons; [eapply (ReadyRole _ _ 0); reflexivity|reflexivity|].
    eapply SchedCons; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity|reflexivity|apply SchedNil].
  - eapply (ReadyRole _ _ 0); reflexivity.
  - vm_compute. reflexivity.
Qed.

(** Bulk stores. All threads' stores need a [bar.sync] and a role-wide proxy fence before the elected thread's bulk store
    reads them; the slots its bulk wait retires stay read until a [bar.sync], so all threads may not overwrite them before
    one. An elected fence does not do: it makes no slot visible to the async proxy ([bulk_store_requires_proxy_fence]). *)
Definition bulk_round (fence_bar wait_bar : bool) :=
  [ActGenericWrite 0 0; ActFenceProxyAsync 0 false] ++ (if fence_bar then [bar_solo] else []) ++
  [ActBulkStoreIssue 0 [0]; ActBulkCommit 0; ActBulkWait 0 0] ++ (if wait_bar then [bar_solo] else []) ++ [ActGenericWrite 0 0].
Definition elected_fence_bulk := [ActGenericWrite 0 0; bar_solo; ActFenceProxyAsync 0 true; bar_solo; ActBulkStoreIssue 0 [0]].
Theorem bulk_store_settled_rules :
  thread_settled (bulk_round true true) /\ ~ thread_settled (bulk_round false true) /\ ~ thread_settled (bulk_round true false) /\
  ~ bridge_safe solo_st (solo elected_fence_bulk).
Proof.
  split; [vm_compute; discriminate|]. split; [intros H; apply H; reflexivity|]. split; [intros H; apply H; reflexivity|].
  intros Safe. eapply (Safe [ActGenericWrite 0 0; bar_solo; ActFenceProxyAsync 0 true; bar_solo]).
  - eapply SchedCons; [eapply (ReadyRole _ _ 0); reflexivity|reflexivity|].
    eapply SchedCons; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity|reflexivity|].
    eapply SchedCons; [eapply (ReadyRole _ _ 0); reflexivity|reflexivity|].
    eapply SchedCons; [apply ReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity|reflexivity|apply SchedNil].
  - eapply (ReadyRole _ _ 0); reflexivity.
  - vm_compute. reflexivity.
Qed.

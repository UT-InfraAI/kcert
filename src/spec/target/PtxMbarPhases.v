(** * Mbarrier phases without a [bar.sync]: what each thread knows (KCert #1697)

    [thread_settled] (PtxEpochBridge.v) refuses a wait or a second arrival on an mbarrier the role arrived on since its
    last [bar.sync]. The Hopper kernels do that all the time. This file proposes a finer condition, [thread_phased].

    The rule. A fact is a count that only grows ([fact]): the accesses of a role, its fences, the completed phases of an
    mbarrier. The check keeps, for each role, the facts ALL its threads know ([kn_all]) and those its elected thread knows
    ([kn_lead]). Facts travel only the way the device orders them:
    - an arrival gives its phase what the arriving threads know; a role-wide one adds the role's own accesses and fences
      so far, an elected one does not;
    - a wait that passes takes what the last completed phase was given, and that phase's completion;
    - a [bar.sync] gives every participant what any of them knows, and their accesses and fences so far.
    With [P] the number of completed phases of [m]:
    - an arrival, [expect_tx] or TMA issue on [m] needs "[P] phases of [m] are complete" to be known;
    - a wait that passes at [P] needs "[P-1] phases are complete" to be known;
    - an access needs the earlier conflicting accesses to be known, by the role's own other threads too;
    - a TMA write into a slot also needs known, by the issuing thread, the proxy fence that followed the slot's last
      generic store ([knows_store_fence]) and, for each role that read the slot generically, the fence that followed
      that read ([knows_read_fences], [kn_rf]). A fence done before the read does not count. So the consumer must
      fence after its generic reads and before the release that lets the refill in (KCert #1702 Part 2, Option A,
      user decision 2026-12-08).

    No stale phase. A wait for phase [P] has the parity of phase [P-2]. The thread knows that [P-1] phases are complete.
    At [P-1] the parity does not match and it blocks. So it passes at [P] or later, however slow the other threads are.
    An arrival cannot land early, since its thread knows that the phases before are complete, and cannot land late, since
    its phase is not complete without it. A thread that is two phases late passes knowing more, never less.

    One run is enough. By that argument every arrival lands in the same phase in every schedule, so the facts a thread
    has at each of its actions do not depend on the schedule. [thread_phased] therefore asks for one complete run that
    passes the check, of any schedule; [phase_sound] states the claim over a machine of single threads.

    Use. The premise [ptx_epoch_bridge] (PtxEpochBridge.v) takes [thread_settled] for every role, or [thread_phased]
    for the launch. That second half was APPROVED 2026-12-08 (#1697). Definitions only: no hardware hypothesis.
    Proved: [phase_sound] (analyses/staged/MbarPhaseSound.v, [phase_sound_holds]); [search] finds only phased runs
    ([search_phased], same file). *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched.
Import ListNotations.

(** ** Knowledge *)
Inductive fact := FAcc (r : role_id) | FFence (r : role_id) | FPhase (m : mbar_id).
Definition fact_eqb (a b : fact) : bool :=
  match a, b with
  | FAcc x, FAcc y | FFence x, FFence y | FPhase x, FPhase y => Nat.eqb x y
  | FAcc _, (FFence _ | FPhase _) | FFence _, (FAcc _ | FPhase _) | FPhase _, (FAcc _ | FFence _) => false
  end.
Definition know := list (fact * nat).
Definition count_of (k : know) (f : fact) : nat := match find (fun e => fact_eqb (fst e) f) k with Some e => snd e | None => 0 end.
Definition knows (k : know) (f : fact) (n : nat) : bool := n <=? count_of k f.
Fixpoint learn (f : fact) (n : nat) (k : know) : know :=
  match k with
  | [] => [(f, n)]
  | (g, x) :: rest => if fact_eqb g f then (g, Nat.max x n) :: rest else (g, x) :: learn f n rest
  end.
Definition know_join (a b : know) : know := fold_left (fun k e => learn (fst e) (snd e) k) a b.

Definition upd {A : Type} (f : nat -> A) (i : nat) (v : A) : nat -> A := fun j => if Nat.eqb j i then v else f j.

(** [kn_fence]: fences done per role. [kn_now], [kn_done]: what the open phase, and the last completed one, were given.
    [kn_env]: the phase behind each TMA-completion epoch. [kn_px]: the fence that made a slot visible to the async proxy.
    [kn_init]: the role, its epoch and its fence that initialised an mbarrier. [kn_rf]: per slot, the proxy fences that
    ordered the generic reads of it ([FFence r] at the index of the fence of [r] that cleared the read from
    [es_unfenced]); a TMA refill needs them known (KCert #1702 Part 2, user decision 2026-12-08). *)
Record kstate := mk_kstate {
  kn_all : role_id -> know; kn_lead : role_id -> know; kn_fence : role_id -> nat;
  kn_now : mbar_id -> know; kn_done : mbar_id -> know; kn_env : list (nat * (mbar_id * nat));
  kn_px : slot_id -> option (role_id * nat); kn_init : mbar_id -> option (role_id * nat * nat); kn_rf : slot_id -> know }.
Definition kstate0 : kstate :=
  mk_kstate (fun _ => []) (fun _ => []) (fun _ => 0) (fun _ => []) (fun _ => []) [] (fun _ => None) (fun _ => None) (fun _ => []).

Definition own_epoch (st : epoch_state) (r : role_id) : nat := rs_vc (es_roles st r) r.
Definition phase_of (st : epoch_state) (m : mbar_id) : nat := match es_mbars st m with Some mb => mb_phase mb | None => 0 end.
(** What [r]'s threads give together: the elected thread knows all that every thread knows. *)
Definition role_gives (st : epoch_state) (ks : kstate) (r : role_id) : know :=
  learn (FAcc r) (own_epoch st r) (learn (FFence r) (kn_fence ks r) (kn_lead ks r)).

(** ** What an action needs to know *)
Definition knows_writer (st : epoch_state) (ks : kstate) (k : know) (s : slot_id) : bool :=
  match sl_writer (es_slots st s) with
  | None => true
  | Some (q, e) =>
      if Nat.eqb q (role_env st)
      then match find (fun x => Nat.eqb (fst x) e) (kn_env ks) with Some (_, (m, n)) => knows k (FPhase m) n | None => false end
      else knows k (FAcc q) e
  end.
Definition knows_readers (st : epoch_state) (k : know) (s : slot_id) : bool :=
  forallb (fun x => knows k (FAcc (fst x)) (snd x)) (sl_readers (es_slots st s)).
Definition knows_fence (st : epoch_state) (ks : kstate) (k : know) (s : slot_id) : bool :=
  match sl_writer (es_slots st s), kn_px ks s with
  | Some (q, _), Some (r, n) => Nat.eqb q (role_env st) || knows k (FFence r) n
  | Some (q, _), None => Nat.eqb q (role_env st)
  | None, _ => false
  end.
(** A TMA refill of [s]: the proxy fence after the last generic store into [s] is known (a slot whose last writer is a
    role and whose proxy is not [VisGeneric] was made visible by the fence [kn_px] records, which a later store would
    have reset: the role machine refuses the TMA while [VisGeneric]), and so are the fences that ordered its generic
    reads ([kn_rf]). Each is the index of a fence AFTER that access, never an earlier one. *)
Definition knows_store_fence (st : epoch_state) (ks : kstate) (k : know) (s : slot_id) : bool :=
  match sl_writer (es_slots st s) with
  | Some (q, _) =>
      Nat.eqb q (role_env st) ||
      match kn_px ks s with Some (r, n) => knows k (FFence r) n | None => false end
  | None => true
  end.
Definition knows_read_fences (ks : kstate) (k : know) (s : slot_id) : bool :=
  forallb (fun e => knows k (fst e) (snd e)) (kn_rf ks s).
Definition knows_mbar (ks : kstate) (k : know) (m : mbar_id) : bool :=
  match kn_init ks m with Some (r, e, n) => knows k (FAcc r) e && knows k (FFence r) n | None => false end.

(** A TMA issue, an mbarrier init and its fence are the elected thread's. Bulk-store issues are too, but are held to what
    all threads know.
    Vote banks are not checked here. For a slot with [OwnerFlag], [sl_writer] is always [None] and [sl_readers] always
    [[]] ([flag_slot]), so [knows_writer] and [knows_readers] are trivially true. That is sound because the monitor itself
    demands a [bar.sync] between a vote store and its reads, and back, for the threads of one role too ([synced_since]
    over [es_syncs]). *)
Definition needs_met (st : epoch_state) (ks : kstate) (a : epoch_action) : bool :=
  match a with
  | ActGenericWrite r s | ActCpAsyncIssue r s | ActVoteStore r s _ _ _ =>
      knows_writer st ks (kn_all ks r) s && knows_readers st (kn_all ks r) s
  | ActGenericRead r s | ActVoteRead r s _ _ => knows_writer st ks (kn_all ks r) s
  | ActWgmmaIssue r ss _ | ActBulkStoreIssue r ss =>
      forallb (fun s => knows_writer st ks (kn_all ks r) s && knows_fence st ks (kn_all ks r) s) ss
  | ActMbarTmaIssue r m ss =>
      let k := kn_lead ks r in
      knows_mbar ks k m && (count_of k (FPhase m) =? phase_of st m) &&
      forallb (fun s => knows_writer st ks k s && knows_readers st k s &&
                        knows_store_fence st ks k s && knows_read_fences ks k s) ss
  | ActMbarExpectTx r m _ el | ActMbarArrive r m _ el =>
      let k := if el then kn_lead ks r else kn_all ks r in
      knows_mbar ks k m && (count_of k (FPhase m) =? phase_of st m)
  | ActMbarTryWait r m _ el =>
      let k := if el then kn_lead ks r else kn_all ks r in
      knows_mbar ks k m && (phase_of st m <=? S (count_of k (FPhase m)))
  | ActScalarRegRead _ _ | ActScalarRegWrite _ _ | ActCpAsyncCommit _ | ActCpAsyncWait _ _ | ActFenceProxyAsync _ _
  | ActBarSync _ _ _ | ActWgmmaFence _ | ActWgmmaCommit _ | ActWgmmaWait _ _ | ActBulkCommit _ | ActBulkWait _ _
  | ActMbarInit _ _ _ | ActFenceMbarInit _ | ActMbarTmaComplete _ => true
  (* #1702 Part 2: cluster actions are outside this one-CTA rule. *)
  | ActMbarArriveWarps _ _ | ActClusterSync _ _ => false
  end.

(** ** What it teaches *)
Definition set_kn (ks : kstate) (al ld : role_id -> know) (now : mbar_id -> know) : kstate :=
  mk_kstate al ld (kn_fence ks) now (kn_done ks) (kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks).
Definition set_fence (ks : kstate) (r : role_id) (px : slot_id -> option (role_id * nat))
    (ini : mbar_id -> option (role_id * nat * nat)) : kstate :=
  mk_kstate (kn_all ks) (kn_lead ks) (upd (kn_fence ks) r (S (kn_fence ks r))) (kn_now ks) (kn_done ks) (kn_env ks) px ini
    (kn_rf ks).
(** The proxy fence of all of [r]: it orders [r]'s reads still in [es_unfenced]; record its index for those slots. *)
Definition fence_reads (st : epoch_state) (ks : kstate) (r : role_id) : kstate :=
  mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks) (kn_now ks) (kn_done ks) (kn_env ks) (kn_px ks) (kn_init ks)
    (fun s => if existsb (fun e => Nat.eqb (fst e) r && Nat.eqb (snd e) s) (es_unfenced st)
              then learn (FFence r) (S (kn_fence ks r)) (kn_rf ks s) else kn_rf ks s).
(** [m] completed a phase in the step from [st] to [st']. *)
Definition close_phase (st st' : epoch_state) (m : mbar_id) (ks : kstate) : kstate :=
  if phase_of st m =? phase_of st' m then ks
  else mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks) (upd (kn_now ks) m [])
         (upd (kn_done ks) m (learn (FPhase m) (phase_of st' m) (kn_now ks m)))
         ((own_epoch st' (role_env st'), (m, phase_of st' m)) :: kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks).

Definition teach (st st' : epoch_state) (ks : kstate) (a : epoch_action) : kstate :=
  match a with
  | ActBarSync _ ps _ =>
      let k := fold_left (fun k r => know_join (role_gives st ks r) k) ps [] in
      let f (g : role_id -> know) r := if nat_in_list r ps then k else g r in
      set_kn ks (f (kn_all ks)) (f (kn_lead ks)) (kn_now ks)
  | ActMbarExpectTx r m _ el | ActMbarArrive r m _ el =>
      close_phase st st' m (set_kn ks (kn_all ks) (kn_lead ks)
        (upd (kn_now ks) m (know_join (if el then kn_lead ks r else role_gives st ks r) (kn_now ks m))))
  | ActMbarTmaComplete m => close_phase st st' m ks
  | ActMbarTryWait r m _ el =>
      let d := kn_done ks m in
      set_kn ks (if el then kn_all ks else upd (kn_all ks) r (know_join d (kn_all ks r)))
        (upd (kn_lead ks) r (know_join d (kn_lead ks r))) (kn_now ks)
  | ActFenceProxyAsync r true => ks
  | ActFenceProxyAsync r false =>
      set_fence (fence_reads st ks r) r (fun s => match sl_proxy (es_slots st s), sl_proxy (es_slots st' s) with
                               | VisGeneric, VisBoth => Some (r, S (kn_fence ks r)) | _, _ => kn_px ks s end) (kn_init ks)
  | ActFenceMbarInit r =>
      set_fence ks r (kn_px ks) (fun m => match kn_init ks m, es_mbars st m with
        | None, Some mb => if Nat.eqb (mb_init_role mb) r then Some (r, own_epoch st r, S (kn_fence ks r)) else None
        | i, _ => i end)
  | ActGenericWrite _ _ | ActGenericRead _ _ | ActVoteStore _ _ _ _ _ | ActVoteRead _ _ _ _ | ActScalarRegRead _ _
  | ActScalarRegWrite _ _ | ActCpAsyncIssue _ _ | ActCpAsyncCommit _ | ActCpAsyncWait _ _ | ActWgmmaFence _
  | ActWgmmaIssue _ _ _ | ActWgmmaCommit _ | ActWgmmaWait _ _ | ActBulkStoreIssue _ _ | ActBulkCommit _
  | ActBulkWait _ _ | ActMbarInit _ _ _ | ActMbarTmaIssue _ _ _ => ks
  | ActMbarArriveWarps _ _ | ActClusterSync _ _ => ks
  end.

(** ** The condition *)
(** A schedule ([bridge_sched]) whose every action passes the check. The trace pairs each action with the number of
    completed phases of its mbarrier when it ran. *)
Definition act_mbar (a : epoch_action) : option mbar_id :=
  match a with
  | ActMbarExpectTx _ m _ _ | ActMbarTmaIssue _ m _ | ActMbarArrive _ m _ _ | ActMbarTryWait _ m _ _ => Some m
  | _ => None
  end.
Definition act_phase (st : epoch_state) (a : epoch_action) : nat := match act_mbar a with Some m => phase_of st m | None => 0 end.
Inductive know_sched : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) -> epoch_state -> role_progs -> Prop :=
| KnowNil : forall st ks p, know_sched st ks p [] st p
| KnowCons : forall st ks p a st1 p1 tr st2 p2,
    bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
    know_sched st1 (teach st st1 ks a) p1 tr st2 p2 -> know_sched st ks p ((a, act_phase st a) :: tr) st2 p2.
(** No TMA is in flight: [tma_quiet] of EpochStep.v (R7, #1702 Part 2: one definition, not two). *)
Definition quiet (st : epoch_state) : bool := tma_quiet st.
(** A complete run: every role has finished and every TMA has landed. *)
Definition phased_run (st0 : epoch_state) (p : role_progs) (tr : list (epoch_action * nat)) : Prop :=
  exists st' p', know_sched st0 kstate0 p tr st' p' /\ (forall r, p' r = []) /\ quiet st' = true.
Definition thread_phased (st0 : epoch_state) (p : role_progs) : Prop := exists tr, phased_run st0 p tr.

(** ** The key lemma, over single threads *)
(** Thread [(r, i)] runs role [r]'s list on its own; thread 0 is the elected one. [tm_count], [tm_phase], [tm_arr],
    [tm_tx] and [tm_fly]: init count, completed phases, arrivals in the open phase, tokens still expected, TMAs in flight. *)
Record tstate := mk_tstate {
  tm_pc : role_id -> nat -> nat; tm_count : mbar_id -> nat; tm_phase : mbar_id -> nat;
  tm_arr : mbar_id -> nat; tm_tx : mbar_id -> nat; tm_fly : mbar_id -> nat }.
Definition tstate0 : tstate := mk_tstate (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0).
Definition lead_only (a : epoch_action) : bool :=
  match a with
  | ActMbarExpectTx _ _ _ el | ActMbarArrive _ _ _ el | ActMbarTryWait _ _ _ el | ActFenceProxyAsync _ el => el
  | ActMbarTmaIssue _ _ _ | ActMbarInit _ _ _ | ActFenceMbarInit _ => true
  | _ => false
  end.
Definition next_pc (t : tstate) (r : role_id) (i : nat) : role_id -> nat -> nat := upd (tm_pc t) r (upd (tm_pc t r) i (S (tm_pc t r i))).
(** [m] holds [arr] arrivals, [tx] tokens and [fly] TMAs: complete the phase if nothing is missing. *)
Definition tput (t : tstate) (pc : role_id -> nat -> nat) (m : mbar_id) (arr tx fly : nat) : tstate :=
  if (arr =? tm_count t m) && (tx =? 0) && (fly =? 0)
  then mk_tstate pc (tm_count t) (upd (tm_phase t) m (S (tm_phase t m))) (upd (tm_arr t) m 0) (upd (tm_tx t) m 0) (upd (tm_fly t) m 0)
  else mk_tstate pc (tm_count t) (tm_phase t) (upd (tm_arr t) m arr) (upd (tm_tx t) m tx) (upd (tm_fly t) m fly).
Definition with_pc (t : tstate) (pc : role_id -> nat -> nat) : tstate :=
  mk_tstate pc (tm_count t) (tm_phase t) (tm_arr t) (tm_tx t) (tm_fly t).
(** One thread does one action of its own; [None]: a wait that does not pass. *)
Definition tact (t : tstate) (r : role_id) (i : nat) (a : epoch_action) : option tstate :=
  let pc := next_pc t r i in
  match a with
  | ActMbarInit _ m n => Some (mk_tstate pc (upd (tm_count t) m n) (tm_phase t) (tm_arr t) (tm_tx t) (tm_fly t))
  | ActMbarArrive _ m c _ => Some (tput t pc m (tm_arr t m + c) (tm_tx t m) (tm_fly t m))
  | ActMbarExpectTx _ m tk _ => Some (tput t pc m (S (tm_arr t m)) (tm_tx t m + tk) (tm_fly t m))
  | ActMbarTmaIssue _ m _ =>
      Some (mk_tstate pc (tm_count t) (tm_phase t) (tm_arr t) (tm_tx t) (upd (tm_fly t) m (S (tm_fly t m))))
  | ActMbarTryWait _ m q _ => if Bool.eqb (Nat.odd (tm_phase t m)) q then None else Some (with_pc t pc)
  | _ => Some (with_pc t pc)
  end.
Inductive tstep (threads : role_id -> nat) (p : role_progs) : tstate -> tstate -> Prop :=
| TAct : forall t r i a t', i < threads r -> nth_error (p r) (tm_pc t r i) = Some a -> act_role a = Some r ->
    lead_only a = false \/ i = 0 -> tact t r i a = Some t' -> tstep threads p t t'
| TSkip : forall t r i a, i < threads r -> nth_error (p r) (tm_pc t r i) = Some a -> lead_only a = true -> i <> 0 ->
    tstep threads p t (with_pc t (next_pc t r i))
| TBar : forall t b ps n, ps <> [] ->
    (forall r i, In r ps -> i < threads r -> nth_error (p r) (tm_pc t r i) = Some (ActBarSync b ps n)) ->
    tstep threads p t (with_pc t (fun r i => if nat_in_list r ps then S (tm_pc t r i) else tm_pc t r i))
| TLand : forall t m k x, tm_fly t m = S k -> tm_tx t m = S x -> tstep threads p t (tput t (tm_pc t) m (tm_arr t m) x k).
Inductive treach (threads : role_id -> nat) (p : role_progs) : tstate -> Prop :=
| TReach0 : treach threads p tstate0
| TReachS : forall t t', treach threads p t -> tstep threads p t t' -> treach threads p t'.

(** The phase the run [tr] gave to the [k]-th action of role [r]. *)
Definition in_list_of (r : role_id) (a : epoch_action) : bool :=
  match a with ActBarSync _ ps _ | ActClusterSync ps _ => nat_in_list r ps | _ => match act_role a with Some q => Nat.eqb q r | None => false end end.
Definition run_phase (tr : list (epoch_action * nat)) (r : role_id) (k : nat) : nat :=
  nth k (map snd (filter (fun x => in_list_of r (fst x)) tr)) 0.

(** In every interleaving of the threads, an arrival or TMA issue lands in the phase the run gave it, and a wait passes
    no earlier than the phase the run gave it. Proved in analyses/staged/MbarPhaseSound.v ([phase_sound_holds]). *)
Definition phase_sound : Prop :=
  forall n slots threads p tr, let st0 := init_epoch_state n slots threads in
  phased_run st0 p tr ->
  forall t r i a m, treach threads p t -> i < threads r -> nth_error (p r) (tm_pc t r i) = Some a ->
  lead_only a = false \/ i = 0 -> act_mbar a = Some m -> tact t r i a <> None ->
  match a with
  | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
  | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
  end.

(** ** Running the check *)
(** The actions that can run next, with the lists they leave. Role [r]'s list is [nth r ls []]. *)
Definition drop_heads (ps : list role_id) (ls : list (list epoch_action)) : list (list epoch_action) :=
  map (fun i => if nat_in_list i ps then tl (nth i ls []) else nth i ls []) (seq 0 (length ls)).
Definition at_bar (b n : nat) (ps : list role_id) (l : list epoch_action) : bool :=
  match l with ActBarSync b' ps' n' :: _ => (b =? b') && (n =? n') && (if list_eq_dec Nat.eq_dec ps ps' then true else false) | _ => false end.
Definition moves (st : epoch_state) (ls : list (list epoch_action)) : list (epoch_action * list (list epoch_action)) :=
  flat_map (fun r => match nth r ls [] with
    | [] => []
    | ActBarSync b ps n :: _ =>
        if (r =? hd 0 ps) && forallb (fun q => at_bar b n ps (nth q ls [])) ps then [(ActBarSync b ps n, drop_heads ps ls)] else []
    | a :: _ => match act_role a with Some q => if q =? r then [(a, drop_heads [r] ls)] else [] | None => [] end
    end) (seq 0 (length ls)) ++
  flat_map (fun m => match es_mbars st m with
    | Some mb => if mb_completed_tmas mb <? mb_issued_tmas mb then [(ActMbarTmaComplete m, ls)] else []
    | None => [] end) (es_mbar_ids st).
(** Some schedule passes the check to the end. [all = false]: try only the first action that passes. *)
Fixpoint search (all : bool) (fuel : nat) (st : epoch_state) (ks : kstate) (ls : list (list epoch_action)) : bool :=
  match fuel with
  | 0 => false
  | S k =>
      forallb (fun l => match l with [] => true | _ => false end) ls && quiet st ||
      (fix go (ms : list (epoch_action * list (list epoch_action))) : bool :=
         match ms with
         | [] => false
         | (a, ls') :: rest =>
             match (if needs_met st ks a then epoch_step st a else None) with
             | Some st' => if search all k st' (teach st st' ks a) ls' then true else if all then go rest else false
             | None => go rest
             end
         end) (moves st ls)
  end.


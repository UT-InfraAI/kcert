(** * Abstract Epoch Transition System for Async GPU Staging (KCert #1649, Phase 2 v2)

    Pure-Stdlib operational semantics over [EpochState] covering:
    - Generic SMEM reads/writes with vector-clock WAW/WAR/RAW hazard checks
    - Scalar register reads/writes with in-flight [wgmma] register tracking
    - [cp.async] per-role FIFO queues
    - Async proxy fence ([fence.proxy.async])
    - Named subset barriers ([bar.sync]) merging clocks ONLY across participants;
      each barrier id is bound to ONE participant set and thread count on
      first use ([es_bars], [bar_ok], [bar_bind]) and later uses must match,
      since hardware releases a barrier id on ANY [count] arrivals
    - Warp-aligned thread layout ([layout_okb], checked by [act_wf] for every
      action): roles are consecutive in role-id order with sizes positive
      multiples of 32, and [wgmma] roles are warpgroup-aligned ([role_wg_okb])
    - [wgmma] per-role fences, multi-role reference-counted SMEM reads, and FIFO waits
    - Bulk async store ([cp.async.bulk.tensor] SMEM -> GMEM) queues
    - [mbarrier] init/fence, [expect_tx] (1 arrival + tokens), TMA issue/env-complete,
      role-multiplicity arrival with over-arrival rejection, and true hardware parity
      [try_wait]
    - Warp votes through shared flag words ([vote.sync all], lane-0 store,
      [bar.sync], load): a flag word may be read only after a barrier that
      includes both its writer's role and the reader's role, also when they
      are the same role. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState.
Import ListNotations.

(** ** Actions *)

Inductive epoch_action : Type :=
| ActGenericWrite (r : role_id) (s : slot_id)
| ActGenericRead (r : role_id) (s : slot_id)
| ActScalarRegRead (r : role_id) (reg : reg_id)
| ActScalarRegWrite (r : role_id) (reg : reg_id)
| ActCpAsyncIssue (r : role_id) (s : slot_id)
| ActCpAsyncCommit (r : role_id)
| ActCpAsyncWait (r : role_id) (keep : nat)
| ActFenceProxyAsync (r : role_id) (elected : bool)
| ActBarSync (b : bar_id) (participants : list role_id) (threads : nat)
| ActWgmmaFence (r : role_id)
| ActWgmmaIssue (r : role_id) (smem : list slot_id) (regs : list reg_id)
| ActWgmmaCommit (r : role_id)
| ActWgmmaWait (r : role_id) (keep : nat)
| ActBulkStoreIssue (r : role_id) (slots : list slot_id)
| ActBulkCommit (r : role_id)
| ActBulkWait (r : role_id) (keep : nat)
| ActMbarInit (r : role_id) (m : mbar_id) (arrivals : nat)
| ActFenceMbarInit (r : role_id)
| ActMbarExpectTx (r : role_id) (m : mbar_id) (tokens : nat) (elected : bool)
| ActMbarTmaIssue (r : role_id) (m : mbar_id) (slots : list slot_id)
| ActMbarTmaComplete (m : mbar_id)
| ActMbarArrive (r : role_id) (m : mbar_id) (count : nat) (elected : bool)
| ActMbarTryWait (r : role_id) (m : mbar_id) (parity : bool) (elected : bool)
| ActVoteStore (r : role_id) (s : slot_id) (warps : nat) (gen : nat) (elected : bool)
| ActVoteRead (r : role_id) (s : slot_id) (warps : nat) (gen : nat)
(* #1702 Part 2.  [ActMbarArriveWarps r m]: after [bar.warp.sync], lane 0 of every warp of [r] arrives once on [m]
   (in a cluster, [m] may be the other CTA's mbarrier, reached through [mapa]).  [ActClusterSync ps n]:
   [barrier.cluster.arrive] then [barrier.cluster.wait] by every thread of every role of the cluster. *)
| ActMbarArriveWarps (r : role_id) (m : mbar_id)
| ActClusterSync (participants : list role_id) (threads : nat).

(** ** Role & Slot Transition Helpers *)

Definition set_role_vc (rs : role_state) (vc : vclock) : role_state :=
  mk_role_state
    vc
    (rs_cp_queue rs) (rs_cp_pending rs)
    (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
    (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
    (rs_bulk_queue rs) (rs_bulk_pending rs).

Definition reg_in_wgmma_queue (reg : reg_id) (q : list wgmma_group) : bool :=
  existsb (fun g => nat_in_list reg (wg_regs g)) q.

Definition reg_in_flight (rs : role_state) (reg : reg_id) : bool :=
  nat_in_list reg (rs_wgmma_pending_regs rs) ||
  reg_in_wgmma_queue reg (rs_wgmma_queue rs).

Definition slot_writer_happens_before (vc : vclock) (sl : slot_record) : bool :=
  match sl_writer sl with
  | None => true
  | Some (wr, we) => vc_happens_after vc wr we
  end.

Definition slot_has_visible_writer (vc : vclock) (sl : slot_record) : bool :=
  match sl_writer sl with
  | None => false
  | Some (wr, we) => vc_happens_after vc wr we
  end.

Definition slot_readers_happen_before (vc : vclock) (sl : slot_record) : bool :=
  forallb (fun '(rr, re) => vc_happens_after vc rr re) (sl_readers sl).

Definition slot_owner_is_none (o : async_owner) : bool :=
  match o with
  | OwnerNone => true
  | _ => false
  end.

Definition slot_owner_allows_generic_read (o : async_owner) : bool :=
  match o with
  | OwnerNone | OwnerWgmma _ | OwnerBulkStore _ => true
  | OwnerCpAsync _ | OwnerTma _ _ | OwnerFlag _ => false
  end.

Definition slot_owner_allows_wgmma (o : async_owner) : bool :=
  match o with
  | OwnerNone | OwnerWgmma _ => true
  | OwnerCpAsync _ | OwnerTma _ _ | OwnerBulkStore _ | OwnerFlag _ => false
  end.

Definition slot_owner_allows_bulk_store (r : role_id) (o : async_owner) : bool :=
  match o with
  | OwnerNone => true
  | OwnerBulkStore r' => Nat.eqb r' r
  | OwnerCpAsync _ | OwnerTma _ _ | OwnerWgmma _ | OwnerFlag _ => false
  end.

Definition slot_writable_by (vc : vclock) (sl : slot_record) : bool :=
  slot_owner_is_none (sl_owner sl) &&
  slot_writer_happens_before vc sl &&
  slot_readers_happen_before vc sl.

Fixpoint inc_wgmma_reader (r : role_id) (rds : list (role_id * nat))
  : list (role_id * nat) :=
  match rds with
  | [] => [(r, 1)]
  | (r', n) :: rest =>
      if Nat.eqb r' r
      then (r, S n) :: rest
      else (r', n) :: inc_wgmma_reader r rest
  end.

Fixpoint dec_wgmma_reader (r : role_id) (rds : list (role_id * nat))
  : list (role_id * nat) :=
  match rds with
  | [] => []
  | (r', n) :: rest =>
      if Nat.eqb r' r then
        match n with
        | 0 | 1 => rest
        | S k => (r, k) :: rest
        end
      else (r', n) :: dec_wgmma_reader r rest
  end.

Definition add_wgmma_owner (r : role_id) (o : async_owner) : async_owner :=
  match o with
  | OwnerWgmma rds => OwnerWgmma (inc_wgmma_reader r rds)
  | _ => OwnerWgmma [(r, 1)]
  end.

Definition release_wgmma_owner (r : role_id) (o : async_owner) : async_owner :=
  match o with
  | OwnerWgmma rds =>
      match dec_wgmma_reader r rds with
      | [] => OwnerNone
      | rds' => OwnerWgmma rds'
      end
  | other => other
  end.

Definition mbar_visible_to (vc : vclock) (r : role_id) (mb : mbar_record) : bool :=
  if Nat.eqb r (mb_init_role mb)
  then true
  else mb_fenced_init mb &&
       vc_happens_after vc (mb_init_role mb) (mb_init_vc mb (mb_init_role mb)).

(** ** Vote-Flag Helpers *)

(** Some barrier completed after stamp [k] included both [a] and [b]. *)
Definition synced_since (log : list (list role_id)) (k : nat) (a b : role_id) : bool :=
  existsb (fun ps => nat_in_list a ps && nat_in_list b ps) (firstn (length log - k) log).

(** Role [r] may store the votes of evaluation [gen] in [sl]: no action has
    touched the slot, or it is [r]'s own bank, holds an older evaluation, and
    every role that read it is barrier-ordered before [r].  The result is the
    bank's reader list. *)
Definition vote_store_ok (log : list (list role_id)) (r : role_id) (gen : nat)
    (sl : slot_record) : option (list (role_id * nat)) :=
  match sl_owner sl, sl_writer sl, sl_readers sl with
  | OwnerFlag fb, _, _ =>
      if Nat.eqb (fb_role fb) r && (fb_gen fb <? gen) &&
         forallb (fun '(rr, k) => synced_since log k rr r) (fb_readers fb)
      then Some (fb_readers fb) else None
  | OwnerNone, None, [] => Some []
  | _, _, _ => None
  end.

Definition flag_slot (fb : flag_bank) : slot_record :=
  mk_slot_record None [] VisNone (OwnerFlag fb).

(** ** Mbarrier Phase Completion Helper *)

Definition mbar_maybe_complete (st : epoch_state) (m : mbar_id) (mb : mbar_record)
  : epoch_state :=
  if (mb_arrived mb =? mb_init_arrivals mb) &&
     (mb_pending_tx mb =? 0) &&
     (mb_completed_tmas mb =? mb_issued_tmas mb) then
    let p := mb_phase mb in
    let env_r := role_env st in
    let env_rs := es_roles st env_r in
    let env_epoch := S (rs_vc env_rs env_r) in
    let env_rs' := set_role_vc env_rs (vc_set env_r env_epoch (rs_vc env_rs)) in
    let completed_vc := vc_set env_r env_epoch (mb_phase_vc mb) in
    let completed_vcs' :=
      fun p' => if Nat.eqb p' p then Some completed_vc else mb_completed_vcs mb p' in
    let mb' :=
      mk_mbar_record
        (mb_init_arrivals mb) (mb_init_role mb)
        (mb_init_vc mb) (mb_fenced_init mb)
        (S p) 0 0 0 0 vc_empty [] completed_vcs' in
    let st1 := upd_mbar (upd_role st env_r env_rs') m mb' in
    fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         match sl_owner sl with
         | OwnerTma m' p' =>
             if Nat.eqb m' m && Nat.eqb p' p
             then upd_slot acc s
                    (mk_slot_record (Some (env_r, env_epoch)) [] VisBoth OwnerNone)
             else acc
         | _ => acc
         end)
      (mb_phase_slots mb)
      st1
  else
    upd_mbar st m mb.

(** ** Action Well-Formedness

    Every action is checked against the state's declared shape before it is
    interpreted: each role it names is a user role ([r < es_n_roles st], so the
    dedicated environment role [role_env st] and out-of-range roles are
    rejected), each slot it names is a declared slot ([s < es_n_slots st]),
    and a barrier names a non-empty, duplicate-free set of user roles whose
    total thread count equals the barrier instruction's thread count.

    Thread layout (hardware assumption, matching the printer's layout in
    [AsyncOpConsistency]): user roles occupy consecutive thread ranges in
    role-id order, role [r] owning threads
    [[role_start st r, role_start st r + es_role_threads st r)] with
    [role_start st r = role_threads_sum st (seq 0 r)].  [act_wf] requires,
    for EVERY action, that the layout is warp-aligned ([layout_okb]: every
    user role's size is a positive multiple of 32, so every start is a
    multiple of 32 too).  [bar.sync] counts whole arriving warps; with
    warp-aligned roles the per-thread sum [role_threads_sum] equals
    32 x (number of warps) ([role_threads_sum_warp_exact]), so the
    barrier-count check below is warp-exact.  [wgmma] actions additionally
    require the issuing role to be warpgroup-aligned ([role_wg_okb]: size and
    start multiples of 128). *)

Definition role_ok (st : epoch_state) (r : role_id) : bool :=
  r <? es_n_roles st.

Definition slot_ok (st : epoch_state) (s : slot_id) : bool :=
  s <? es_n_slots st.

Fixpoint nodupb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (nat_in_list x rest) && nodupb rest
  end.

Definition role_threads_sum (st : epoch_state) (rs : list role_id) : nat :=
  fold_right (fun r acc => es_role_threads st r + acc) 0 rs.

(** First thread of role [r] under the consecutive role-id-order layout. *)
Definition role_start (st : epoch_state) (r : role_id) : nat :=
  role_threads_sum st (seq 0 r).

(** Warp-aligned layout of [n] user roles with per-role sizes [threads]. *)
Definition layout_okb (n : nat) (threads : role_id -> nat) : bool :=
  forallb (fun r => negb (threads r =? 0) && (threads r mod 32 =? 0)) (seq 0 n).

Definition roles_layout_ok (st : epoch_state) : bool :=
  layout_okb (es_n_roles st) (es_role_threads st).

(** Warpgroup alignment of a [wgmma]-issuing role. *)
Definition role_wg_okb (st : epoch_state) (r : role_id) : bool :=
  (es_role_threads st r mod 128 =? 0) && (role_start st r mod 128 =? 0).

(** Per-action shape check (everything [act_wf] checks except the global
    warp-aligned layout). *)
Definition act_shape_ok (st : epoch_state) (act : epoch_action) : bool :=
  match act with
  | ActGenericWrite r s | ActGenericRead r s | ActCpAsyncIssue r s =>
      role_ok st r && slot_ok st s
  | ActScalarRegRead r _ | ActScalarRegWrite r _
  | ActCpAsyncCommit r | ActCpAsyncWait r _
  | ActFenceProxyAsync r _
  | ActBulkCommit r | ActBulkWait r _
  | ActMbarInit r _ _ | ActFenceMbarInit r
  | ActMbarExpectTx r _ _ _ | ActMbarArrive r _ _ _
  | ActMbarTryWait r _ _ _ =>
      role_ok st r
  | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _ =>
      role_ok st r && role_wg_okb st r
  | ActWgmmaIssue r smem _ =>
      role_ok st r && role_wg_okb st r && forallb (slot_ok st) smem
  | ActBulkStoreIssue r slots | ActMbarTmaIssue r _ slots =>
      role_ok st r && forallb (slot_ok st) slots
  | ActBarSync b participants threads =>
      negb (match participants with [] => true | _ => false end) &&
      forallb (role_ok st) participants &&
      nodupb participants &&
      (role_threads_sum st participants =? threads) &&
      (b <? 16) (* a CTA has 16 named barriers *)
  | ActMbarTmaComplete _ => true
  | ActVoteStore r s warps _ elected =>
      (* [vote.sync] waits for every thread of its member mask, so all
         threads of the role must execute it *)
      role_ok st r && slot_ok st s && (es_role_threads st r =? warps * 32) && negb elected
  | ActVoteRead r s _ _ => role_ok st r && slot_ok st s
  | ActMbarArriveWarps r _ => role_ok st r
  (* every role of the launch takes part *)
  | ActClusterSync participants threads =>
      forallb (role_ok st) participants && nodupb participants &&
      (length participants =? es_n_roles st) && (role_threads_sum st participants =? threads)
  end.

Definition act_wf (st : epoch_state) (act : epoch_action) : bool :=
  roles_layout_ok st && act_shape_ok st act.

(** [act_wf] from the layout facts of the state: the layout is a function of
    [(es_n_roles st, es_role_threads st)] only, so a downstream proof can fix
    it once ([layout_okb n f = true] by [vm_compute]) and then discharge only
    the per-action [act_shape_ok]. *)
Lemma act_wf_of_layout : forall st act n f,
  es_n_roles st = n ->
  es_role_threads st = f ->
  layout_okb n f = true ->
  act_shape_ok st act = true ->
  act_wf st act = true.
Proof.
  intros st act n f Hn Hf Hl Hs. unfold act_wf, roles_layout_ok.
  rewrite Hn, Hf, Hl, Hs. reflexivity.
Qed.

Lemma act_wf_split : forall st act,
  act_wf st act = true <->
  roles_layout_ok st = true /\ act_shape_ok st act = true.
Proof.
  intros st act. unfold act_wf. apply andb_true_iff.
Qed.

Lemma act_wf_layout : forall st act,
  act_wf st act = true -> roles_layout_ok st = true.
Proof. intros st act H. apply act_wf_split in H. tauto. Qed.

(** Every user role of a warp-aligned layout has a positive size that is a
    multiple of 32. *)
Lemma layout_okb_role : forall n f r,
  layout_okb n f = true -> r < n -> f r <> 0 /\ f r mod 32 = 0.
Proof.
  intros n f r H Hr. unfold layout_okb in H. rewrite forallb_forall in H.
  specialize (H r ltac:(apply in_seq; lia)).
  apply andb_prop in H as [H1 H2]. apply negb_true_iff, Nat.eqb_neq in H1.
  apply Nat.eqb_eq in H2. split; assumption.
Qed.

(** Number of warps of a role list. *)
Definition role_warps_sum (st : epoch_state) (rs : list role_id) : nat :=
  fold_right (fun r acc => es_role_threads st r / 32 + acc) 0 rs.

(** Under a warp-aligned layout the per-thread sum of user roles is exactly
    32 x their number of warps: the [bar.sync] count check is warp-exact. *)
Lemma role_threads_sum_warp_exact : forall st rs,
  roles_layout_ok st = true ->
  forallb (role_ok st) rs = true ->
  role_threads_sum st rs = 32 * role_warps_sum st rs.
Proof.
  intros st rs Hl Hrs. induction rs as [|r rest IH]; [reflexivity|].
  cbn [forallb] in Hrs.
  apply andb_prop in Hrs as [Hr Hrest]. unfold role_ok in Hr. apply Nat.ltb_lt in Hr.
  destruct (layout_okb_role _ _ r Hl Hr) as [_ Hm].
  unfold role_threads_sum, role_warps_sum in *. cbn [fold_right].
  rewrite (IH Hrest).
  pose proof (Nat.div_mod (es_role_threads st r) 32 ltac:(lia)) as Hd.
  rewrite Hm, Nat.add_0_r in Hd. lia.
Qed.

(** Every role start of a warp-aligned layout is warp-aligned. *)
Lemma role_start_warp_aligned : forall st r,
  roles_layout_ok st = true ->
  r <= es_n_roles st ->
  role_start st r mod 32 = 0.
Proof.
  intros st r Hl Hr. unfold role_start.
  rewrite role_threads_sum_warp_exact; [| exact Hl |].
  - rewrite Nat.mul_comm. apply Nat.Div0.mod_mul.
  - apply forallb_forall. intros x Hx. apply in_seq in Hx.
    apply Nat.ltb_lt. lia.
Qed.

(** ** Named-Barrier Record Discipline (see [es_bars])

    [role_set_eqb] is set equality on duplicate-free lists (both lists are
    duplicate-free whenever [act_wf] holds): same length and every element
    of the first occurs in the second.  [bar_ok] holds when barrier [b] is
    unbound or bound to the same set and count; [bar_bind] binds [b] on
    first use and leaves the state unchanged afterwards. *)

Definition role_set_eqb (xs ys : list role_id) : bool :=
  (length xs =? length ys) && forallb (fun x => nat_in_list x ys) xs.

Definition bar_rec_matches (br : bar_record) (participants : list role_id)
    (threads : nat) : bool :=
  role_set_eqb (fst br) participants && (snd br =? threads).

Definition bar_ok (st : epoch_state) (b : bar_id) (participants : list role_id)
    (threads : nat) : bool :=
  match es_bars st b with
  | None => true
  | Some br => bar_rec_matches br participants threads
  end.

Definition bar_bind (st : epoch_state) (b : bar_id) (participants : list role_id)
    (threads : nat) : epoch_state :=
  match es_bars st b with
  | None => upd_bar st b (participants, threads)
  | Some _ => st
  end.

Lemma role_set_eqb_refl : forall xs, role_set_eqb xs xs = true.
Proof.
  intros xs. unfold role_set_eqb. rewrite Nat.eqb_refl. simpl.
  apply forallb_forall. intros x Hx. apply nat_in_list_true_iff. exact Hx.
Qed.

Lemma bar_rec_matches_refl : forall ps n, bar_rec_matches (ps, n) ps n = true.
Proof.
  intros ps n. unfold bar_rec_matches. simpl.
  rewrite role_set_eqb_refl, Nat.eqb_refl. reflexivity.
Qed.

Lemma bar_ok_fresh : forall st b ps n, es_bars st b = None -> bar_ok st b ps n = true.
Proof. intros st b ps n H. unfold bar_ok. rewrite H. reflexivity. Qed.

Lemma bar_ok_bound_same : forall st b ps n,
  es_bars st b = Some (ps, n) -> bar_ok st b ps n = true.
Proof. intros st b ps n H. unfold bar_ok. rewrite H. apply bar_rec_matches_refl. Qed.

Lemma bar_bind_fresh : forall st b ps n,
  es_bars st b = None -> bar_bind st b ps n = upd_bar st b (ps, n).
Proof. intros st b ps n H. unfold bar_bind. rewrite H. reflexivity. Qed.

Lemma bar_bind_bound : forall st b ps n br,
  es_bars st b = Some br -> bar_bind st b ps n = st.
Proof. intros st b ps n br H. unfold bar_bind. rewrite H. reflexivity. Qed.

(** After [bar_bind], barrier [b] is bound and other ids are unchanged. *)
Lemma bar_bind_bars : forall st b ps n b',
  es_bars (bar_bind st b ps n) b' =
  if Nat.eqb b' b
  then match es_bars st b with None => Some (ps, n) | Some br => Some br end
  else es_bars st b'.
Proof.
  intros st b ps n b'. unfold bar_bind.
  destruct (es_bars st b) as [br|] eqn:E.
  - destruct (Nat.eqb_spec b' b); [subst; exact E | reflexivity].
  - simpl. destruct (Nat.eqb_spec b' b); reflexivity.
Qed.

(** Clock merge of a barrier across its participants, and its record in
    [es_syncs] (the effect of a successful [ActBarSync] after [bar_bind]). *)
Definition bar_sync_apply (st : epoch_state) (participants : list role_id)
  : epoch_state :=
  let st1 :=
    fold_left
      (fun acc r =>
         let rs := es_roles acc r in
         upd_role acc r (set_role_vc rs (vc_inc r (rs_vc rs))))
      participants
      (log_sync st participants) in
  let merged :=
    fold_left
      (fun acc r => vc_join acc (rs_vc (es_roles st1 r)))
      participants
      vc_empty in
  fold_left
    (fun acc r =>
       let rs := es_roles acc r in
       upd_role acc r (set_role_vc rs merged))
    participants
    st1.

(** ** Single-Step Transition Function *)

(** [epoch_step_core] interprets a well-formed action; [epoch_step] is the
    public transition and rejects any action failing [act_wf]. *)
(** No TMA is in flight on any mbarrier (#1702 Part 2): a CTA of a cluster may exit, and its peer stop writing
    into it, only after every multicast into it has landed. *)
Definition tma_quiet (st : epoch_state) : bool :=
  forallb (fun m => match es_mbars st m with
                    | Some mb => mb_completed_tmas mb =? mb_issued_tmas mb
                    | None => true
                    end) (es_mbar_ids st).
(** ** Generic reads not yet proxy-fenced (KCert #1702 Part 2 finding; user decision 2026-12-08, Option A)

    [ActGenericRead r s] records [(r, s)] in [es_unfenced]; [ActFenceProxyAsync r false] (every thread of [r]
    fences) clears [r]'s entries; [ActMbarTmaIssue] refuses a slot with an entry left.  An elected fence clears
    nothing: one thread's fence does not order the other threads' reads.  Because the monitor must accept every
    schedule, the fence has to be ordered before the TMA by the synchronisation the program has (in practice: before
    the arrival that releases the slot), which is what the PTX proxy rule asks: generic-proxy accesses are ordered
    before async-proxy accesses of the same location only through [fence.proxy.async].  [wgmma] reads are in the
    async proxy and are not recorded here. *)
Definition set_unfenced (st : epoch_state) (l : list (role_id * slot_id)) : epoch_state :=
  mk_epoch_state (es_n_roles st) (es_n_slots st) (es_role_threads st) (es_roles st) (es_slots st)
    (es_mbars st) (es_mbar_ids st) (es_bars st) (es_syncs st) l.
Definition unfenced_add (r : role_id) (s : slot_id) (l : list (role_id * slot_id)) : list (role_id * slot_id) :=
  if existsb (fun '(r', s') => Nat.eqb r' r && Nat.eqb s' s) l then l else (r, s) :: l.
Definition unfenced_clear (r : role_id) (l : list (role_id * slot_id)) : list (role_id * slot_id) :=
  filter (fun '(r', _) => negb (Nat.eqb r' r)) l.
Definition slot_reads_fenced (st : epoch_state) (s : slot_id) : bool :=
  forallb (fun '(_, s') => negb (Nat.eqb s' s)) (es_unfenced st).

(** A generic store (or a [cp.async] landing, also in the generic proxy) not yet proxy-fenced: the slot's last writer is
    a role and its proxy is still [VisGeneric].  [ActMbarTmaIssue] refuses such a slot (KCert #1702 Part 2; user decision
    2026-12-08): the store could land after the TMA write.  Only [ActFenceProxyAsync r false] by the writer, ordered
    after the write ([vc_happens_after]), or a TMA completion clears [VisGeneric]; a later store sets it again, so an
    earlier fence never covers it.  ([VisGeneric] arises only with a role writer, so on reachable states this is
    [sl_proxy <> VisGeneric].) *)
Definition slot_store_fenced (st : epoch_state) (s : slot_id) : bool :=
  match sl_writer (es_slots st s), sl_proxy (es_slots st s) with
  | Some (q, _), VisGeneric => Nat.eqb q (role_env st)
  | _, _ => true
  end.

Definition epoch_step_core (st : epoch_state) (act : epoch_action)
  : option epoch_state :=
  match act with
  | ActGenericWrite r s =>
      let rs := es_roles st r in
      let sl := es_slots st s in
      if slot_writable_by (rs_vc rs) sl then
        let vc' := vc_inc r (rs_vc rs) in
        let sl' := mk_slot_record (Some (r, vc' r)) [] VisGeneric OwnerNone in
        Some (upd_slot (upd_role st r (set_role_vc rs vc')) s sl')
      else None

  | ActGenericRead r s =>
      let rs := es_roles st r in
      let sl := es_slots st s in
      if proxy_generic_ok (sl_proxy sl) &&
         slot_owner_allows_generic_read (sl_owner sl) &&
         slot_has_visible_writer (rs_vc rs) sl then
        let vc' := vc_inc r (rs_vc rs) in
        let sl' := mk_slot_record
                     (sl_writer sl)
                     (epoch_pair_add r (vc' r) (sl_readers sl))
                     (sl_proxy sl)
                     (sl_owner sl) in
        Some (upd_slot (upd_role (set_unfenced st (unfenced_add r s (es_unfenced st))) r (set_role_vc rs vc')) s sl')
      else None

  | ActScalarRegRead r reg =>
      let rs := es_roles st r in
      if reg_in_flight rs reg then None else Some st

  | ActScalarRegWrite r reg =>
      let rs := es_roles st r in
      if reg_in_flight rs reg then None
      else
        let rs' := mk_role_state
                     (rs_vc rs)
                     (rs_cp_queue rs) (rs_cp_pending rs)
                     (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                     (rs_wgmma_pending_regs rs)
                     (nat_list_add reg (rs_wgmma_touched_regs rs))
                     (rs_bulk_queue rs) (rs_bulk_pending rs) in
        Some (upd_role st r rs')

  | ActCpAsyncIssue r s =>
      let rs := es_roles st r in
      let sl := es_slots st s in
      if slot_writable_by (rs_vc rs) sl then
        let sl' := mk_slot_record (sl_writer sl) (sl_readers sl) VisNone (OwnerCpAsync r) in
        let rs' := mk_role_state
                     (rs_vc rs)
                     (rs_cp_queue rs) (s :: rs_cp_pending rs)
                     (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                     (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                     (rs_bulk_queue rs) (rs_bulk_pending rs) in
        Some (upd_slot (upd_role st r rs') s sl')
      else None

  | ActCpAsyncCommit r =>
      let rs := es_roles st r in
      let rs' := mk_role_state
                   (rs_vc rs)
                   (rs_cp_queue rs ++ [rs_cp_pending rs]) []
                   (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                   (rs_bulk_queue rs) (rs_bulk_pending rs) in
      Some (upd_role st r rs')

  | ActCpAsyncWait r keep =>
      let rs := es_roles st r in
      let q := rs_cp_queue rs in
      let retire_n := length q - keep in
      let retired := concat (firstn retire_n q) in
      let kept := skipn retire_n q in
      let still := rs_cp_pending rs ++ concat kept in
      let vc' := vc_inc r (rs_vc rs) in
      let rs' := mk_role_state
                   vc'
                   kept (rs_cp_pending rs)
                   (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                   (rs_bulk_queue rs) (rs_bulk_pending rs) in
      let st1 := upd_role st r rs' in
      Some (fold_left
              (fun acc s =>
                 if nat_in_list s still then acc
                 else
                   match sl_owner (es_slots acc s) with
                   | OwnerCpAsync r' =>
                       if Nat.eqb r' r
                       then upd_slot acc s
                              (mk_slot_record (Some (r, vc' r)) [] VisGeneric OwnerNone)
                       else acc
                   | _ => acc
                   end)
              retired
              st1)

  (* One thread's fence orders only that thread's own stores, and every store of the model is a role's
     ([ActGenericWrite]): an elected fence makes no slot visible. *)
  | ActFenceProxyAsync r elected =>
      let vc := rs_vc (es_roles st r) in
      if elected then Some st else
      Some (set_unfenced (fold_left
              (fun acc s =>
                 let sl := es_slots acc s in
                 match sl_proxy sl, sl_writer sl with
                 | VisGeneric, Some (wr, we) =>
                     if Nat.eqb wr r && vc_happens_after vc wr we then
                       upd_slot acc s
                         (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
                     else acc
                 | _, _ => acc
                 end)
              (seq 0 (es_n_slots st))
              st) (unfenced_clear r (es_unfenced st)))

  | ActBarSync b participants threads =>
      match participants with
      | [] => None
      | _ =>
          if bar_ok st b participants threads
          then Some (bar_sync_apply (bar_bind st b participants threads) participants)
          else None
      end

  | ActWgmmaFence r =>
      let rs := es_roles st r in
      let rs' := mk_role_state
                   (rs_vc rs)
                   (rs_cp_queue rs) (rs_cp_pending rs)
                   (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) []
                   (rs_bulk_queue rs) (rs_bulk_pending rs) in
      Some (upd_role st r rs')

  | ActWgmmaIssue r smem regs =>
      let rs := es_roles st r in
      let vc := rs_vc rs in
      let regs_ok :=
        forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs rs))) regs in
      let smem_ok :=
        forallb
          (fun s =>
             let sl := es_slots st s in
             proxy_async_ok (sl_proxy sl) &&
             slot_owner_allows_wgmma (sl_owner sl) &&
             slot_has_visible_writer vc sl)
          smem in
      if regs_ok && smem_ok then
        let rs' := mk_role_state
                     vc
                     (rs_cp_queue rs) (rs_cp_pending rs)
                     (rs_wgmma_queue rs)
                     (smem ++ rs_wgmma_pending_smem rs)
                     (regs ++ rs_wgmma_pending_regs rs)
                     (rs_wgmma_touched_regs rs)
                     (rs_bulk_queue rs) (rs_bulk_pending rs) in
        let st1 := upd_role st r rs' in
        Some (fold_left
                (fun acc s =>
                   let sl := es_slots acc s in
                   upd_slot acc s
                     (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl)
                        (add_wgmma_owner r (sl_owner sl))))
                smem
                st1)
      else None

  | ActWgmmaCommit r =>
      let rs := es_roles st r in
      let grp := mk_wgmma_group (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) in
      let rs' := mk_role_state
                   (rs_vc rs)
                   (rs_cp_queue rs) (rs_cp_pending rs)
                   (rs_wgmma_queue rs ++ [grp]) [] []
                   (rs_wgmma_touched_regs rs)
                   (rs_bulk_queue rs) (rs_bulk_pending rs) in
      Some (upd_role st r rs')

  | ActWgmmaWait r keep =>
      let rs := es_roles st r in
      let q := rs_wgmma_queue rs in
      let retire_n := length q - keep in
      let retired_smem := concat (map wg_smem_slots (firstn retire_n q)) in
      let kept := skipn retire_n q in
      let vc' := vc_inc r (rs_vc rs) in
      let rs' := mk_role_state
                   vc'
                   (rs_cp_queue rs) (rs_cp_pending rs)
                   kept (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                   (rs_bulk_queue rs) (rs_bulk_pending rs) in
      let st1 := upd_role st r rs' in
      Some (fold_left
              (fun acc s =>
                 let sl := es_slots acc s in
                 upd_slot acc s
                   (mk_slot_record
                      (sl_writer sl)
                      (epoch_pair_add r (vc' r) (sl_readers sl))
                      (sl_proxy sl)
                      (release_wgmma_owner r (sl_owner sl))))
              retired_smem
              st1)

  | ActBulkStoreIssue r slots =>
      let rs := es_roles st r in
      let vc := rs_vc rs in
      let slots_ok :=
        forallb
          (fun s =>
             let sl := es_slots st s in
             proxy_async_ok (sl_proxy sl) &&
             slot_owner_allows_bulk_store r (sl_owner sl) &&
             slot_has_visible_writer vc sl)
          slots in
      if slots_ok then
        let rs' := mk_role_state
                     vc
                     (rs_cp_queue rs) (rs_cp_pending rs)
                     (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                     (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                     (rs_bulk_queue rs) (slots ++ rs_bulk_pending rs) in
        let st1 := upd_role st r rs' in
        Some (fold_left
                (fun acc s =>
                   let sl := es_slots acc s in
                   upd_slot acc s
                     (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl)
                        (OwnerBulkStore r)))
                slots
                st1)
      else None

  | ActBulkCommit r =>
      let rs := es_roles st r in
      let rs' := mk_role_state
                   (rs_vc rs)
                   (rs_cp_queue rs) (rs_cp_pending rs)
                   (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                   (rs_bulk_queue rs ++ [rs_bulk_pending rs]) [] in
      Some (upd_role st r rs')

  | ActBulkWait r keep =>
      let rs := es_roles st r in
      let q := rs_bulk_queue rs in
      let retire_n := length q - keep in
      let retired := concat (firstn retire_n q) in
      let kept := skipn retire_n q in
      let still := rs_bulk_pending rs ++ concat kept in
      let vc' := vc_inc r (rs_vc rs) in
      let rs' := mk_role_state
                   vc'
                   (rs_cp_queue rs) (rs_cp_pending rs)
                   (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                   (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                   kept (rs_bulk_pending rs) in
      let st1 := upd_role st r rs' in
      Some (fold_left
              (fun acc s =>
                 if nat_in_list s still then acc
                 else
                   let sl := es_slots acc s in
                   match sl_owner sl with
                   | OwnerBulkStore r' =>
                       if Nat.eqb r' r
                       then upd_slot acc s
                              (mk_slot_record
                                 (sl_writer sl)
                                 (epoch_pair_add r (vc' r) (sl_readers sl))
                                 (sl_proxy sl)
                                 OwnerNone)
                       else acc
                   | _ => acc
                   end)
              retired
              st1)

  | ActMbarInit r m arrivals =>
      if Nat.eqb arrivals 0 then None
      else
        match es_mbars st m with
        | Some _ => None
        | None =>
            let rs := es_roles st r in
            let vc' := vc_inc r (rs_vc rs) in
            let mb := mk_mbar_record arrivals r vc' false 0 0 0 0 0 vc_empty [] (fun _ => None) in
            Some (upd_mbar (upd_role st r (set_role_vc rs vc')) m mb)
        end

  | ActFenceMbarInit r =>
      let vc := rs_vc (es_roles st r) in
      Some (mk_epoch_state
              (es_n_roles st)
              (es_n_slots st)
              (es_role_threads st)
              (es_roles st)
              (es_slots st)
              (fun m =>
                 match es_mbars st m with
                 | Some mb =>
                     if Nat.eqb (mb_init_role mb) r
                     then Some (mk_mbar_record
                                  (mb_init_arrivals mb) (mb_init_role mb)
                                  vc true
                                  (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb)
                                  (mb_issued_tmas mb) (mb_completed_tmas mb)
                                  (mb_phase_vc mb) (mb_phase_slots mb)
                                  (mb_completed_vcs mb))
                     else Some mb
                 | None => None
                 end)
              (es_mbar_ids st)
              (es_bars st)
              (es_syncs st)
              (es_unfenced st))

  | ActMbarExpectTx r m tokens elected =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          let vc := rs_vc (es_roles st r) in
          let delta := if elected then 1 else es_role_threads st r in
          if negb (Nat.eqb delta 0) &&
             mbar_visible_to vc r mb &&
             (mb_arrived mb + delta <=? mb_init_arrivals mb) then
            let mb1 :=
              mk_mbar_record
                (mb_init_arrivals mb) (mb_init_role mb)
                (mb_init_vc mb) (mb_fenced_init mb)
                (mb_phase mb)
                (mb_arrived mb + delta)
                (mb_pending_tx mb + tokens)
                (mb_issued_tmas mb)
                (mb_completed_tmas mb)
                (vc_join (mb_phase_vc mb) vc)
                (mb_phase_slots mb)
                (mb_completed_vcs mb) in
            Some (mbar_maybe_complete st m mb1)
          else None
      end

  | ActMbarTmaIssue r m slots =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          let vc := rs_vc (es_roles st r) in
          let slots_ok :=
            forallb (fun s => slot_writable_by vc (es_slots st s) && slot_reads_fenced st s && slot_store_fenced st s) slots in
          if mbar_visible_to vc r mb && slots_ok then
            let mb1 :=
              mk_mbar_record
                (mb_init_arrivals mb) (mb_init_role mb)
                (mb_init_vc mb) (mb_fenced_init mb)
                (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb)
                (S (mb_issued_tmas mb)) (mb_completed_tmas mb)
                (mb_phase_vc mb)
                (nat_list_union (mb_phase_slots mb) slots)
                (mb_completed_vcs mb) in
            let st1 := upd_mbar st m mb1 in
            Some (fold_left
                    (fun acc s =>
                       let sl := es_slots acc s in
                       upd_slot acc s
                         (mk_slot_record (sl_writer sl) (sl_readers sl) VisNone
                            (OwnerTma m (mb_phase mb))))
                    slots
                    st1)
          else None
      end

  | ActMbarTmaComplete m =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          match mb_pending_tx mb with
          | 0 => None
          | S tx' =>
              if mb_completed_tmas mb <? mb_issued_tmas mb then
                let mb1 :=
                  mk_mbar_record
                    (mb_init_arrivals mb) (mb_init_role mb)
                    (mb_init_vc mb) (mb_fenced_init mb)
                    (mb_phase mb) (mb_arrived mb) tx'
                    (mb_issued_tmas mb) (S (mb_completed_tmas mb))
                    (mb_phase_vc mb) (mb_phase_slots mb)
                    (mb_completed_vcs mb) in
                Some (mbar_maybe_complete st m mb1)
              else None
          end
      end

  | ActMbarArrive r m count elected =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          let vc := rs_vc (es_roles st r) in
          let delta := if elected then count else es_role_threads st r * count in
          if negb (Nat.eqb delta 0) &&
             mbar_visible_to vc r mb &&
             (mb_arrived mb + delta <=? mb_init_arrivals mb) then
            let mb1 :=
              mk_mbar_record
                (mb_init_arrivals mb) (mb_init_role mb)
                (mb_init_vc mb) (mb_fenced_init mb)
                (mb_phase mb)
                (mb_arrived mb + delta)
                (mb_pending_tx mb)
                (mb_issued_tmas mb)
                (mb_completed_tmas mb)
                (vc_join (mb_phase_vc mb) vc)
                (mb_phase_slots mb)
                (mb_completed_vcs mb) in
            Some (mbar_maybe_complete st m mb1)
          else None
      end

  | ActMbarTryWait r m parity _ =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          let rs := es_roles st r in
          if mbar_visible_to (rs_vc rs) r mb then
            if Bool.eqb (Nat.odd (mb_phase mb)) parity then
              None
            else
              match mb_phase mb with
              | 0 => Some st
              | S prev =>
                  match mb_completed_vcs mb prev with
                  | None => None
                  | Some cvc =>
                      Some (upd_role st r (set_role_vc rs (vc_join (rs_vc rs) cvc)))
                  end
              end
          else None
      end

  (* Every warp of [r] runs [vote.sync all] over its 32 threads and its lane 0
     stores the result in the warp's word of bank [s]. *)
  | ActVoteStore r s _ gen _ =>
      match vote_store_ok (es_syncs st) r gen (es_slots st s) with
      | None => None
      | Some rds => Some (upd_slot st s (flag_slot (mk_flag_bank r gen (length (es_syncs st)) rds)))
      end

  (* Every thread of [r] loads all [warps] words of bank [s]: they hold the
     votes of evaluation [gen], and their store is barrier-ordered before
     [r].  Their conjunction (over one or more banks) is the decision. *)
  | ActVoteRead r s warps gen =>
      match sl_owner (es_slots st s) with
      | OwnerFlag fb =>
          if (es_role_threads st (fb_role fb) =? warps * 32) && (fb_gen fb =? gen) &&
             synced_since (es_syncs st) (fb_stamp fb) (fb_role fb) r
          then Some (upd_slot st s (flag_slot
                       (mk_flag_bank (fb_role fb) (fb_gen fb) (fb_stamp fb)
                          ((r, length (es_syncs st)) :: fb_readers fb))))
          else None
      | _ => None
      end

  (* One arrival per warp of [r]; [bar.warp.sync] orders each warp's lanes before its leader's arrival, so the
     arrivals release the whole role, as a role-wide arrive does. *)
  | ActMbarArriveWarps r m =>
      match es_mbars st m with
      | None => None
      | Some mb =>
          let vc := rs_vc (es_roles st r) in
          let delta := es_role_threads st r / 32 in
          if negb (Nat.eqb delta 0) &&
             mbar_visible_to vc r mb &&
             (mb_arrived mb + delta <=? mb_init_arrivals mb) then
            let mb1 :=
              mk_mbar_record
                (mb_init_arrivals mb) (mb_init_role mb)
                (mb_init_vc mb) (mb_fenced_init mb)
                (mb_phase mb)
                (mb_arrived mb + delta)
                (mb_pending_tx mb)
                (mb_issued_tmas mb)
                (mb_completed_tmas mb)
                (vc_join (mb_phase_vc mb) vc)
                (mb_phase_slots mb)
                (mb_completed_vcs mb) in
            Some (mbar_maybe_complete st m mb1)
          else None
      end

  (* The cluster barrier orders every role with every other, like [bar.sync] over all of them; it has no barrier
     id of either CTA.  It also requires that no TMA is in flight. *)
  | ActClusterSync participants _ =>
      match participants with
      | [] => None
      | _ => if tma_quiet st then Some (bar_sync_apply st participants) else None
      end
  end.

Definition epoch_step (st : epoch_state) (act : epoch_action)
  : option epoch_state :=
  if act_wf st act then epoch_step_core st act else None.

Lemma epoch_step_wf : forall st act st',
  epoch_step st act = Some st' -> act_wf st act = true.
Proof.
  intros st act st' H. unfold epoch_step in H.
  destruct (act_wf st act); [reflexivity | discriminate].
Qed.

Lemma epoch_step_unfold_wf : forall st act,
  act_wf st act = true -> epoch_step st act = epoch_step_core st act.
Proof.
  intros st act H. unfold epoch_step. rewrite H. reflexivity.
Qed.

Inductive step_outcome : Type :=
| StepOk (st : epoch_state)
| StepBlocked
| StepErr.

(** Outcome-typed step: an ill-formed action is an error; an incomplete
    [try_wait] is [StepBlocked]; every other failure is [StepErr]. *)
Definition epoch_step_outcome (st : epoch_state) (act : epoch_action)
  : step_outcome :=
  if negb (act_wf st act) then StepErr else
  match act with
  | ActMbarTryWait r m parity _ =>
      match es_mbars st m with
      | None => StepErr
      | Some mb =>
          let rs := es_roles st r in
          if mbar_visible_to (rs_vc rs) r mb then
            if Bool.eqb (Nat.odd (mb_phase mb)) parity then
              StepBlocked
            else
              match mb_phase mb with
              | 0 => StepOk st
              | S prev =>
                  match mb_completed_vcs mb prev with
                  | None => StepErr
                  | Some cvc =>
                      StepOk (upd_role st r (set_role_vc rs (vc_join (rs_vc rs) cvc)))
                  end
              end
          else StepErr
      end
  | _ =>
      match epoch_step_core st act with
      | Some st' => StepOk st'
      | None => StepErr
      end
  end.

Lemma epoch_step_outcome_compat : forall st act,
  epoch_step st act =
  match epoch_step_outcome st act with
  | StepOk st' => Some st'
  | StepBlocked | StepErr => None
  end.
Proof.
  intros st act. unfold epoch_step, epoch_step_outcome.
  destruct (act_wf st act); simpl; [|reflexivity].
  destruct act; try (destruct (epoch_step_core st _); reflexivity).
  simpl.
  destruct (es_mbars st m) as [mb|]; [|reflexivity].
  destruct (mbar_visible_to (rs_vc (es_roles st r)) r mb); [|reflexivity].
  destruct (Bool.eqb (Nat.odd (mb_phase mb)) parity); [reflexivity|].
  destruct (mb_phase mb) as [|prev]; [reflexivity|].
  destruct (mb_completed_vcs mb prev); reflexivity.
Qed.

Fixpoint run_actions (st : epoch_state) (acts : list epoch_action)
  : option epoch_state :=
  match acts with
  | [] => Some st
  | a :: rest =>
      match epoch_step st a with
      | Some st' => run_actions st' rest
      | None => None
      end
  end.

(** Peels the [act_wf] guard off [epoch_step]: the ill-formed case is [None]
    outright, leaving the [epoch_step_core] goal. *)
Ltac peel_wf :=
  unfold epoch_step;
  match goal with
  | |- context [act_wf ?st ?a] => destruct (act_wf st a); [| reflexivity]
  end.

(** ** Frame Lemmas: Shape and Barrier Records

    [es_frame] collects the parts of the state that no action changes except
    [ActBarSync], which may bind its barrier id ([bar_bind]).  Downstream
    composites carry an invariant on [es_bars] (e.g. [es_bars st 0 = Some
    ([0; 1; 2], 384) /\ es_bars st 1 = Some ([1; 2], 256)], or [None] before
    first use) and re-establish it with [epoch_step_bars] /
    [epoch_step_bars_nonbar]. *)

Definition es_frame (st : epoch_state)
  : nat * nat * (role_id -> nat) * (bar_id -> option bar_record) :=
  (es_n_roles st, es_n_slots st, es_role_threads st, es_bars st).

Lemma fold_left_frame : forall A (f : epoch_state -> A -> epoch_state) xs st,
  (forall acc x, es_frame (f acc x) = es_frame acc) ->
  es_frame (fold_left f xs st) = es_frame st.
Proof.
  intros A f xs st Hf.
  induction xs as [|x rest IH] in st |- *; simpl; [reflexivity|].
  rewrite IH. apply Hf.
Qed.

Lemma bar_sync_apply_frame : forall st ps,
  es_frame (bar_sync_apply st ps) = es_frame st.
Proof.
  intros st ps. unfold bar_sync_apply.
  rewrite fold_left_frame by reflexivity.
  rewrite fold_left_frame by reflexivity. reflexivity.
Qed.

Lemma bar_bind_frame_shape : forall st b ps n,
  es_n_roles (bar_bind st b ps n) = es_n_roles st /\
  es_n_slots (bar_bind st b ps n) = es_n_slots st /\
  es_role_threads (bar_bind st b ps n) = es_role_threads st.
Proof.
  intros st b ps n. unfold bar_bind. destruct (es_bars st b); repeat split.
Qed.

Lemma mbar_maybe_complete_frame : forall st m mb,
  es_frame (mbar_maybe_complete st m mb) = es_frame st.
Proof.
  intros st m mb. unfold mbar_maybe_complete.
  destruct (_ && _); [|reflexivity].
  rewrite fold_left_frame; [reflexivity|].
  intros acc s. destruct (sl_owner (es_slots acc s)); try reflexivity.
  destruct (_ && _); reflexivity.
Qed.

Ltac frame_fold_tac :=
  intros ? ?;
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         | |- context [match ?e with _ => _ end] => destruct e
         end;
  reflexivity.

Lemma set_unfenced_frame : forall st l, es_frame (set_unfenced st l) = es_frame st.
Proof. reflexivity. Qed.

(** Frame of a successful core step. *)
Lemma epoch_step_core_frame : forall st act st',
  epoch_step_core st act = Some st' ->
  es_frame st' =
  match act with
  | ActBarSync b ps n => es_frame (bar_bind st b ps n)
  | _ => es_frame st
  end.
Proof.
  intros st act st' Hstep.
  destruct act; simpl in Hstep;
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate
    | H : match ?x with Some _ => _ | None => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match ?x with [] => _ | _ :: _ => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match ?x with 0 => _ | S _ => _ end = Some _ |- _ => destruct x; try discriminate
    | H : match sl_owner ?x with _ => _ end = Some _ |- _ => destruct (sl_owner x); try discriminate
    end;
    inversion Hstep; subst; clear Hstep;
    repeat first
      [ rewrite set_unfenced_frame
      | rewrite mbar_maybe_complete_frame
      | rewrite bar_sync_apply_frame
      | rewrite fold_left_frame; [|frame_fold_tac] ];
    reflexivity.
Qed.

Lemma epoch_step_frame : forall st act st',
  epoch_step st act = Some st' ->
  es_frame st' =
  match act with
  | ActBarSync b ps n => es_frame (bar_bind st b ps n)
  | _ => es_frame st
  end.
Proof.
  intros st act st' H. unfold epoch_step in H.
  destruct (act_wf st act); [|discriminate]. eapply epoch_step_core_frame; eauto.
Qed.

(** Shape ([es_n_roles], [es_n_slots], [es_role_threads]) is preserved by
    every step, so [roles_layout_ok] is an invariant. *)
Lemma epoch_step_shape : forall st act st',
  epoch_step st act = Some st' ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof.
  intros st act st' H. apply epoch_step_frame in H. unfold es_frame in H.
  destruct act; try (inversion H; repeat split; reflexivity).
  destruct (bar_bind_frame_shape st b participants threads) as [A [B C]].
  unfold es_frame in H. inversion H. repeat split; congruence.
Qed.

Lemma epoch_step_layout : forall st act st',
  epoch_step st act = Some st' ->
  roles_layout_ok st' = roles_layout_ok st.
Proof.
  intros st act st' H. destruct (epoch_step_shape _ _ _ H) as [A [_ C]].
  unfold roles_layout_ok. rewrite A, C. reflexivity.
Qed.

(** Barrier records after a step: a non-barrier action leaves [es_bars]
    unchanged; [ActBarSync b ps n] leaves it as [bar_bind] does. *)
Lemma epoch_step_bars : forall st act st',
  epoch_step st act = Some st' ->
  es_bars st' =
  match act with
  | ActBarSync b ps n => es_bars (bar_bind st b ps n)
  | _ => es_bars st
  end.
Proof.
  intros st act st' H. apply epoch_step_frame in H. unfold es_frame in H.
  destruct act; inversion H; reflexivity.
Qed.

Lemma epoch_step_bars_nonbar : forall st act st',
  epoch_step st act = Some st' ->
  (forall b ps n, act <> ActBarSync b ps n) ->
  es_bars st' = es_bars st.
Proof.
  intros st act st' H Hnb. rewrite (epoch_step_bars _ _ _ H).
  destruct act; try reflexivity. exfalso. eapply Hnb. reflexivity.
Qed.

(** A barrier on an id already bound to the same set/count leaves [es_bars]
    unchanged. *)
Lemma epoch_step_bars_bound : forall st b ps n br st',
  es_bars st b = Some br ->
  epoch_step st (ActBarSync b ps n) = Some st' ->
  es_bars st' = es_bars st.
Proof.
  intros st b ps n br st' Hb H. rewrite (epoch_step_bars _ _ _ H).
  rewrite (bar_bind_bound _ _ _ _ _ Hb). reflexivity.
Qed.

Lemma run_actions_shape : forall st acts st',
  run_actions st acts = Some st' ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof.
  intros st acts. induction acts as [|a rest IH] in st |- *; intros st' Hr; simpl in Hr.
  - inversion Hr; subst; repeat split.
  - destruct (epoch_step st a) as [sm|] eqn:Es; [|discriminate].
    destruct (epoch_step_shape _ _ _ Es) as [A1 [A2 A3]].
    destruct (IH _ _ Hr) as [B1 [B2 B3]]. repeat split; congruence.
Qed.

(** [run_actions] over barrier-free actions leaves [es_bars] unchanged. *)
Lemma run_actions_bars_nonbar : forall st acts st',
  run_actions st acts = Some st' ->
  (forall a, In a acts -> forall b ps n, a <> ActBarSync b ps n) ->
  es_bars st' = es_bars st.
Proof.
  intros st acts. induction acts as [|a rest IH] in st |- *; intros st' Hr Hnb;
    simpl in Hr.
  - inversion Hr; reflexivity.
  - destruct (epoch_step st a) as [sm|] eqn:Es; [|discriminate].
    rewrite (IH _ _ Hr (fun a' Ha' => Hnb a' (or_intror Ha'))).
    apply (epoch_step_bars_nonbar _ _ _ Es (Hnb a (or_introl eq_refl))).
Qed.

(** *** [ActBarSync] step characterisation *)

(** A barrier whose record disagrees with the action is rejected. *)
Lemma epoch_step_bar_mismatch : forall st b ps n br,
  es_bars st b = Some br ->
  bar_rec_matches br ps n = false ->
  epoch_step st (ActBarSync b ps n) = None.
Proof.
  intros st b ps n br Hb Hm. peel_wf. simpl.
  destruct ps; [reflexivity|]. unfold bar_ok. rewrite Hb, Hm. reflexivity.
Qed.

(** A well-formed barrier on an id bound to the same set/count succeeds and
    only merges clocks. *)
Lemma epoch_step_bar_bound : forall st b ps n br,
  act_wf st (ActBarSync b ps n) = true ->
  es_bars st b = Some br ->
  bar_rec_matches br ps n = true ->
  epoch_step st (ActBarSync b ps n) = Some (bar_sync_apply st ps).
Proof.
  intros st b ps n br Hwf Hb Hm. rewrite epoch_step_unfold_wf by exact Hwf.
  simpl. destruct ps as [|p ps'].
  - apply act_wf_split in Hwf as [_ Hs]. simpl in Hs. discriminate.
  - unfold bar_ok. rewrite Hb, Hm. rewrite (bar_bind_bound _ _ _ _ _ Hb). reflexivity.
Qed.

Lemma epoch_step_bar_bound_same : forall st b ps n,
  act_wf st (ActBarSync b ps n) = true ->
  es_bars st b = Some (ps, n) ->
  epoch_step st (ActBarSync b ps n) = Some (bar_sync_apply st ps).
Proof.
  intros st b ps n Hwf Hb. eapply epoch_step_bar_bound; eauto.
  apply bar_rec_matches_refl.
Qed.

(** First use of a barrier id binds it. *)
Lemma epoch_step_bar_fresh : forall st b ps n,
  act_wf st (ActBarSync b ps n) = true ->
  es_bars st b = None ->
  epoch_step st (ActBarSync b ps n) = Some (bar_sync_apply (upd_bar st b (ps, n)) ps).
Proof.
  intros st b ps n Hwf Hb. rewrite epoch_step_unfold_wf by exact Hwf.
  simpl. destruct ps as [|p ps'].
  - apply act_wf_split in Hwf as [_ Hs]. simpl in Hs. discriminate.
  - unfold bar_ok. rewrite Hb. rewrite (bar_bind_fresh _ _ _ _ Hb). reflexivity.
Qed.

(** The barrier step after [bar_bind]: a successful [ActBarSync] equals
    [bar_sync_apply] of the bound state. *)
Lemma epoch_step_bar_inv : forall st b ps n st',
  epoch_step st (ActBarSync b ps n) = Some st' ->
  bar_ok st b ps n = true /\ st' = bar_sync_apply (bar_bind st b ps n) ps.
Proof.
  intros st b ps n st' H. unfold epoch_step in H.
  destruct (act_wf st _); [|discriminate]. simpl in H.
  destruct ps; [discriminate|].
  destruct (bar_ok st b _ n) eqn:E; [|discriminate].
  inversion H; subst. split; reflexivity.
Qed.

(** ** Core Hazard Theorems *)

Theorem wgmma_reg_read_blocked : forall st r reg,
  reg_in_flight (es_roles st r) reg = true ->
  epoch_step st (ActScalarRegRead r reg) = None.
Proof.
  intros st r reg H. peel_wf. simpl. rewrite H. reflexivity.
Qed.

Theorem wgmma_reg_write_blocked : forall st r reg,
  reg_in_flight (es_roles st r) reg = true ->
  epoch_step st (ActScalarRegWrite r reg) = None.
Proof.
  intros st r reg H. peel_wf. simpl. rewrite H. reflexivity.
Qed.

Theorem generic_write_racy_blocked : forall st r s,
  (sl_owner (es_slots st s) <> OwnerNone \/
   (exists wr we,
      sl_writer (es_slots st s) = Some (wr, we) /\
      vc_happens_after (rs_vc (es_roles st r)) wr we = false) \/
   (exists rr re,
      In (rr, re) (sl_readers (es_slots st s)) /\
      vc_happens_after (rs_vc (es_roles st r)) rr re = false)) ->
  epoch_step st (ActGenericWrite r s) = None.
Proof.
  intros st r s Hcase. peel_wf.
  destruct Hcase as [Hown | [[wr [we [Hw Hha]]] | [rr [re [Hin Hha]]]]].
  - simpl. unfold slot_writable_by, slot_owner_is_none.
    destruct (sl_owner (es_slots st s)); try contradiction; reflexivity.
  - simpl. unfold slot_writable_by, slot_writer_happens_before.
    rewrite Hw, Hha, andb_false_r. reflexivity.
  - simpl. unfold slot_writable_by, slot_readers_happen_before.
    assert (Hfb : forallb (fun '(rr0, re0) =>
                   vc_happens_after (rs_vc (es_roles st r)) rr0 re0)
                  (sl_readers (es_slots st s)) = false).
    { destruct (forallb _ (sl_readers (es_slots st s))) eqn:E; [|reflexivity].
      rewrite forallb_forall in E. specialize (E (rr, re) Hin). simpl in E.
      rewrite Hha in E. discriminate. }
    rewrite Hfb, andb_false_r. reflexivity.
Qed.

Theorem tma_read_without_try_wait_blocked : forall st r s,
  ((exists m p, sl_owner (es_slots st s) = OwnerTma m p) \/
   (exists e,
      sl_writer (es_slots st s) = Some (role_env st, e) /\
      vc_happens_after (rs_vc (es_roles st r)) (role_env st) e = false)) ->
  epoch_step st (ActGenericRead r s) = None.
Proof.
  intros st r s Hcase. peel_wf.
  destruct Hcase as [[m [p Hown]] | [e [Hw Hha]]].
  - simpl. rewrite Hown. unfold slot_owner_allows_generic_read.
    rewrite andb_false_r. reflexivity.
  - simpl. unfold slot_has_visible_writer. rewrite Hw, Hha, andb_false_r.
    reflexivity.
Qed.

Theorem bulk_store_requires_proxy_fence : forall st r slots s,
  In s slots ->
  proxy_async_ok (sl_proxy (es_slots st s)) = false ->
  epoch_step st (ActBulkStoreIssue r slots) = None.
Proof.
  intros st r slots s Hin Hproxy.
  peel_wf.
  simpl.
  destruct (forallb _ slots) eqn:E; [|reflexivity].
  rewrite forallb_forall in E. specialize (E s Hin).
  rewrite Hproxy in E. discriminate.
Qed.

Theorem over_arrival_rejected : forall st r m mb count (elected : bool),
  es_mbars st m = Some mb ->
  mb_arrived mb + (if elected then count else es_role_threads st r * count) >
    mb_init_arrivals mb ->
  epoch_step st (ActMbarArrive r m count elected) = None.
Proof.
  intros st r m mb count elected Hmb Hgt.
  peel_wf.
  simpl. rewrite Hmb.
  assert (Hleb : (mb_arrived mb +
                  (if elected then count else es_role_threads st r * count)
                  <=? mb_init_arrivals mb) = false).
  { apply Nat.leb_gt. lia. }
  rewrite Hleb, andb_false_r. reflexivity.
Qed.

Theorem expect_tx_over_arrival_rejected : forall st r m mb tokens (elected : bool),
  es_mbars st m = Some mb ->
  mb_arrived mb + (if elected then 1 else es_role_threads st r) >
    mb_init_arrivals mb ->
  epoch_step st (ActMbarExpectTx r m tokens elected) = None.
Proof.
  intros st r m mb tokens elected Hmb Hgt.
  peel_wf.
  simpl. rewrite Hmb.
  assert (Hleb : (mb_arrived mb +
                  (if elected then 1 else es_role_threads st r)
                  <=? mb_init_arrivals mb) = false).
  { apply Nat.leb_gt. lia. }
  rewrite Hleb, andb_false_r. reflexivity.
Qed.

(** ** Adversarial Regression Suite *)

Section RegressionSuite.

  Let RoleProd : role_id := 0.
  Let RoleCons0 : role_id := 1.
  Let RoleCons1 : role_id := 2.

  (** Warp-aligned thread map: every role is one 128-thread warpgroup
      (producer threads 0-127, consumers 128-255 and 256-383). *)
  Let threads_wgmma_wide (r : role_id) : nat :=
    match r with
    | 0 => 128
    | 1 => 128
    | 2 => 128
    | _ => 128
    end.

  Let init3 := init_epoch_state 3 4 threads_wgmma_wide.

  (** 1. TMA issue + env complete + consumer read WITHOUT [try_wait] = [None]. *)
  Theorem cex_tma_read_without_try_wait :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActFenceMbarInit RoleProd;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActMbarExpectTx RoleProd 0 1 true;
        ActMbarTmaIssue RoleProd 0 [0];
        ActMbarTmaComplete 0;
        ActGenericRead RoleCons0 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 2. Role 0 [cp.async] + [commit] + [wait 0], then Role 1 read
         WITHOUT [ActBarSync] = [None]. *)
  Theorem cex_deleted_barrier_after_cp_async_wait :
    run_actions init3
      [ ActCpAsyncIssue RoleProd 0;
        ActCpAsyncCommit RoleProd;
        ActCpAsyncWait RoleProd 0;
        ActGenericRead RoleCons0 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 3. [RoleCons0] and [RoleCons1] both issue [wgmma] on slot 0;
         [RoleCons0] waits and overwrites slot 0 WITHOUT
         [ActBarSync [RoleCons0; RoleCons1]] = [None]. *)
  Theorem cex_wgmma_r2_no_named_barrier :
    run_actions init3
      [ ActGenericWrite RoleProd 0;
        ActFenceProxyAsync RoleProd false;
        ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384;
        ActWgmmaFence RoleCons0;
        ActWgmmaFence RoleCons1;
        ActWgmmaIssue RoleCons0 [0] [0];
        ActWgmmaIssue RoleCons1 [0] [1];
        ActWgmmaCommit RoleCons0;
        ActWgmmaCommit RoleCons1;
        ActWgmmaWait RoleCons0 0;
        ActGenericWrite RoleCons0 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 4. Double arrival on a 1-arrival mbarrier ([expect_tx] counts as 1 arrival,
         so a subsequent [arrive] over-arrives) = [None]. *)
  Theorem cex_double_arrival :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActMbarExpectTx RoleProd 0 1 true;
        ActMbarArrive RoleProd 0 1 true ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 5. Stale parity aliasing: phase 0 completes ([mb_phase = 1]), producer
         writes slot 1 after phase 0, consumer calls [try_wait] with stale
         parity [false] (1 behind), receives only [mb_completed_vcs 0], and
         reading newly-written slot 1 is rejected ([None]). *)
  Theorem cex_stale_parity_aliasing :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActFenceMbarInit RoleProd;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActMbarExpectTx RoleProd 0 1 true;
        ActMbarTmaIssue RoleProd 0 [0];
        ActMbarTmaComplete 0;
        ActGenericWrite RoleProd 1;
        ActMbarTryWait RoleCons0 0 false false;
        ActGenericRead RoleCons0 1 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 6. Scalar ALU read or write of in-flight [wgmma] register before
         [wait_group] = [None]. *)
  Theorem cex_wgmma_reg_clobber :
    run_actions init3
      [ ActGenericWrite RoleProd 0;
        ActFenceProxyAsync RoleProd false;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActWgmmaFence RoleCons0;
        ActWgmmaIssue RoleCons0 [0] [7];
        ActWgmmaCommit RoleCons0;
        ActScalarRegWrite RoleCons0 7 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem cex_wgmma_reg_clobber_read :
    run_actions init3
      [ ActGenericWrite RoleProd 0;
        ActFenceProxyAsync RoleProd false;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActWgmmaFence RoleCons0;
        ActWgmmaIssue RoleCons0 [0] [7];
        ActWgmmaCommit RoleCons0;
        ActScalarRegRead RoleCons0 7 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 7. [cp.async] lands in the generic proxy ([VisGeneric]): feeding it into
         [wgmma] WITHOUT [ActFenceProxyAsync] is rejected ([None]). *)
  Theorem cex_cp_async_to_wgmma_without_fence :
    run_actions init3
      [ ActCpAsyncIssue RoleProd 0;
        ActCpAsyncCommit RoleProd;
        ActCpAsyncWait RoleProd 0;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActWgmmaFence RoleCons0;
        ActWgmmaIssue RoleCons0 [0] [0] ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 8. [ActFenceProxyAsync] promotes ONLY the fencing role's own writes:
         [RoleCons0] cannot proxy-fence [RoleProd]'s generic write. *)
  Theorem cex_fence_proxy_other_role_rejected :
    run_actions init3
      [ ActGenericWrite RoleProd 0;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActFenceProxyAsync RoleCons0 false;
        ActWgmmaFence RoleCons0;
        ActWgmmaIssue RoleCons0 [0] [0] ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 9. Re-initializing an already-initialized mbarrier is rejected ([None]). *)
  Theorem cex_mbar_reinit_rejected :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActMbarInit RoleProd 0 1 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 10. Completing a TMA without a matching [ActMbarTmaIssue] is rejected ([None]). *)
  Theorem cex_tma_complete_without_issue_rejected :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActMbarExpectTx RoleProd 0 1 true;
        ActMbarTmaComplete 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 11. Non-elected [ActMbarExpectTx] by 128-thread role on a 1-arrival
          mbarrier over-arrives and is rejected ([None]). *)
  Theorem cex_expect_tx_non_elected_over_arrival :
    run_actions init3
      [ ActMbarInit RoleProd 0 1;
        ActFenceMbarInit RoleProd;
        ActBarSync 0 [RoleProd; RoleCons0] 256;
        ActMbarExpectTx RoleCons0 0 1 false ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 12. [try_wait.parity 0] on fresh phase 0 returns [StepBlocked] (not [StepErr]). *)
  Theorem ok_try_wait_parity0_phase0_blocked :
    match epoch_step init3 (ActMbarInit RoleProd 0 1) with
    | Some st1 => epoch_step_outcome st1 (ActMbarTryWait RoleProd 0 false false) = StepBlocked
    | None => False
    end.
  Proof. vm_compute. reflexivity. Qed.


  (** ** Warp-Vote Regressions (#1702)

      One 128-thread role is four warps, so a flag bank is already a
      cross-thread channel inside one role: its vector clock says nothing
      about it, and only a barrier orders the words. *)

  (** Vote read before the flag store is barrier-ordered, by another role. *)
  Theorem cex_vote_read_without_barrier :
    run_actions init3
      [ ActVoteStore RoleCons0 0 4 0 false;
        ActVoteRead RoleCons1 0 4 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** The same inside one role: the role's own clock does not help. *)
  Theorem cex_vote_read_without_barrier_same_role :
    run_actions init3
      [ ActVoteStore RoleCons0 0 4 0 false;
        ActGenericWrite RoleCons0 1;
        ActVoteRead RoleCons0 0 4 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** A barrier before the store, or one the writer takes no part in, orders
      nothing. *)
  Theorem cex_vote_read_wrong_barrier :
    run_actions init3
      [ ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteStore RoleCons0 0 4 0 false;
        ActBarSync 2 [RoleProd; RoleCons1] 256;
        ActVoteRead RoleCons1 0 4 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** A bank nobody voted in (the printers do not initialise the words). *)
  Theorem cex_vote_read_unwritten :
    run_actions init3
      [ ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteRead RoleCons0 0 4 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** Words left over from an earlier evaluation. *)
  Theorem cex_vote_read_stale_generation :
    run_actions init3
      [ ActVoteStore RoleCons0 0 4 0 false;
        ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteRead RoleCons0 0 4 0;
        ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteRead RoleCons0 0 4 1 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** A read of only some of the role's warps is not the role's decision. *)
  Theorem cex_vote_read_partial :
    run_actions init3
      [ ActVoteStore RoleCons0 0 4 0 false;
        ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteRead RoleCons0 0 3 0 ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** The next vote overwrites the words while another role may still be
      reading them. *)
  Theorem cex_vote_overwrite_before_readers_done :
    run_actions init3
      [ ActVoteStore RoleCons0 0 4 0 false;
        ActBarSync 1 [RoleCons0; RoleCons1] 256;
        ActVoteRead RoleCons1 0 4 0;
        ActVoteStore RoleCons0 0 4 1 false ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** [vote.sync] over the whole warp, reached by the elected thread only. *)
  Theorem cex_vote_elected_rejected :
    run_actions init3 [ ActVoteStore RoleCons0 0 4 0 true ] = None.
  Proof. vm_compute. reflexivity. Qed.

  (** A bank has one voting role; it is not a data slot, and a data slot is
      not a bank. *)
  Theorem cex_vote_bank_mix_rejected :
    run_actions init3 [ ActVoteStore RoleCons0 0 4 0 false; ActVoteStore RoleCons1 0 4 1 false ] = None /\
    run_actions init3 [ ActVoteStore RoleCons0 0 4 0 false; ActGenericWrite RoleCons0 0 ] = None /\
    run_actions init3 [ ActVoteStore RoleCons0 0 4 0 false; ActGenericRead RoleCons0 0 ] = None /\
    run_actions init3 [ ActGenericWrite RoleCons0 0; ActVoteStore RoleCons0 0 4 0 false ] = None.
  Proof. vm_compute. repeat split. Qed.

  (** The production protocols.  One bank, with a second barrier before its
      next use ([WgmmaTf32GemmPrinter] [wg_vote], [Tf32MmaGemmPrinter]
      [tm_vote]). *)
  Theorem ok_vote_single_bank :
    match run_actions init3
        (concat (map (fun t =>
           [ ActVoteStore RoleCons0 0 4 t false;
             ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384;
             ActVoteRead RoleProd 0 4 t;
             ActVoteRead RoleCons0 0 4 t;
             ActVoteRead RoleCons1 0 4 t;
             ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384 ]) (seq 0 4)))
    with Some _ => true | None => false end = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Banks double-buffered by tile parity, one barrier per tile
      ([WgmmaWideGemmPrinter], [WgmmaPresplitGemmPrinter],
      [WgmmaConvPrinter]): consumer [j] stores its B votes in bank
      [2 j + t mod 2], and both consumers read both. *)
  Theorem ok_vote_double_buffered :
    match run_actions init3
        (concat (map (fun t =>
           let b0 := t mod 2 in let b1 := 2 + t mod 2 in
           [ ActVoteStore RoleCons0 b0 4 t false;
             ActVoteStore RoleCons1 b1 4 t false;
             ActBarSync 1 [RoleCons0; RoleCons1] 256;
             ActVoteRead RoleCons0 b0 4 t;
             ActVoteRead RoleCons0 b1 4 t;
             ActVoteRead RoleCons1 b0 4 t;
             ActVoteRead RoleCons1 b1 4 t ]) (seq 0 6)))
    with Some _ => true | None => false end = true.
  Proof. vm_compute. reflexivity. Qed.

  (** ** Barrier-Record and Layout Regressions *)

  (** Probe D: role 0 writes slot 0; [{2,3}] and then [{0,1}] both use
      barrier id 0 with count 256.  On hardware any 256 arrivals release
      barrier 0, so role 1 could pair with role 2 and read before the write.
      The first use binds id 0 to [{2,3}]; the second, disjoint group is
      rejected (and so is the whole probe). *)
  Let threads4 (_ : role_id) : nat := 128.
  Let init4 := init_epoch_state 4 4 threads4.

  Theorem cex_barrier_id_reuse_rejected :
    (exists st,
       run_actions init4 [ ActGenericWrite 0 0; ActBarSync 0 [2; 3] 256 ] = Some st /\
       es_bars st 0 = Some ([2; 3], 256) /\
       epoch_step st (ActBarSync 0 [0; 1] 256) = None /\
       epoch_step_outcome st (ActBarSync 0 [0; 1] 256) = StepErr) /\
    run_actions init4
      [ ActGenericWrite 0 0;
        ActBarSync 0 [2; 3] 256;
        ActBarSync 0 [0; 1] 256;
        ActGenericRead 1 0 ] = None.
  Proof.
    split; [|vm_compute; reflexivity].
    eexists. split; [vm_compute; reflexivity|].
    split; [reflexivity|]. split; vm_compute; reflexivity.
  Qed.

  (** Probe E: a 1-thread role next to two 128-thread roles (threads 1-256
      span nine warps).  The layout is not warp-aligned, so every action,
      in particular [ActBarSync 1 [1; 2] 256], is rejected. *)
  Let threads_unaligned (r : role_id) : nat :=
    match r with
    | 0 => 1
    | _ => 128
    end.
  Let init_unaligned := init_epoch_state 3 4 threads_unaligned.

  Theorem cex_barrier_not_warp_aligned_rejected :
    roles_layout_ok init_unaligned = false /\
    epoch_step init_unaligned (ActBarSync 1 [1; 2] 256) = None /\
    epoch_step_outcome init_unaligned (ActBarSync 1 [1; 2] 256) = StepErr.
  Proof. vm_compute. repeat split. Qed.

  (** A [wgmma] role that is warp- but not warpgroup-aligned (role 1 starts
      at thread 64) is rejected. *)
  Let threads_64 (_ : role_id) : nat := 64.
  Let init_64 := init_epoch_state 2 4 threads_64.

  Theorem cex_wgmma_not_warpgroup_aligned_rejected :
    roles_layout_ok init_64 = true /\
    epoch_step init_64 (ActWgmmaFence 1) = None.
  Proof. vm_compute. split; reflexivity. Qed.

  (** The same group reusing id 1 (also listed in a different order) is
      accepted; the record is unchanged after the first use; a different
      count or a different group on id 1 is rejected. *)
  Theorem ok_barrier_same_group_reuse :
    (exists st,
       run_actions init3
         [ ActBarSync 1 [RoleCons0; RoleCons1] 256;
           ActBarSync 1 [RoleCons0; RoleCons1] 256;
           ActBarSync 1 [RoleCons1; RoleCons0] 256 ] = Some st /\
       es_bars st 1 = Some ([RoleCons0; RoleCons1], 256) /\
       es_bars st 0 = None /\
       epoch_step st (ActBarSync 1 [RoleCons0; RoleCons1] 128) = None /\
       epoch_step st (ActBarSync 1 [RoleProd; RoleCons1] 256) = None).
  Proof.
    eexists. split; [vm_compute; reflexivity|].
    repeat split; vm_compute; reflexivity.
  Qed.

  (** ** Positive Examples *)

  (** [try_wait.parity 1] ([parity = true]) on fresh phase 0 succeeds immediately. *)
  Theorem ok_try_wait_parity1_phase0 :
    exists st',
      run_actions init3
        [ ActMbarInit RoleProd 0 1;
          ActMbarTryWait RoleProd 0 true false ] = Some st'.
  Proof. eexists. vm_compute. reflexivity. Qed.

  (** Real [WgmmaWide] two-ring step:
      Producer (128 threads, elected ops) issues 2 TMAs (1 arrival, 2 tokens) + env completes x2;
      Consumer0 (128 threads) & Consumer1 (128 threads) [try_wait] full mbar,
      read raw slots, write operand slots, arrive on empty mbar (128+128=256),
      [fence.proxy.async], [bar.sync 1 [RoleCons0; RoleCons1]], [wgmma.fence],
      [wgmma.issue], [wgmma.commit], [wgmma.wait 0], [bar.sync 1 [RoleCons0; RoleCons1]]. *)
  Theorem ok_wgmma_wide_two_ring_step :
    exists st',
      run_actions init3
        [ ActMbarInit RoleProd 0 1;
          ActMbarInit RoleProd 1 256;
          ActFenceMbarInit RoleProd;
          ActBarSync 0 [RoleProd; RoleCons0; RoleCons1] 384;
          ActMbarExpectTx RoleProd 0 2 true;
          ActMbarTmaIssue RoleProd 0 [0];
          ActMbarTmaIssue RoleProd 0 [1];
          ActMbarTmaComplete 0;
          ActMbarTmaComplete 0;
          ActMbarTryWait RoleCons0 0 false false;
          ActMbarTryWait RoleCons1 0 false false;
          ActGenericRead RoleCons0 0;
          ActGenericRead RoleCons1 1;
          ActGenericWrite RoleCons0 2;
          ActGenericWrite RoleCons1 3;
          ActMbarArrive RoleCons0 1 1 false;
          ActMbarArrive RoleCons1 1 1 false;
          ActFenceProxyAsync RoleCons0 false;
          ActFenceProxyAsync RoleCons1 false;
          ActBarSync 1 [RoleCons0; RoleCons1] 256;
          ActWgmmaFence RoleCons0;
          ActWgmmaFence RoleCons1;
          ActWgmmaIssue RoleCons0 [2; 3] [0; 1];
          ActWgmmaIssue RoleCons1 [2; 3] [2; 3];
          ActWgmmaCommit RoleCons0;
          ActWgmmaCommit RoleCons1;
          ActWgmmaWait RoleCons0 0;
          ActWgmmaWait RoleCons1 0;
          ActBarSync 1 [RoleCons0; RoleCons1] 256;
          ActMbarTryWait RoleProd 1 false false ] = Some st'.
  Proof. eexists. vm_compute. reflexivity. Qed.

  (** TMA -> env complete -> [try_wait] -> [wgmma] succeeds WITHOUT a spurious
      [ActFenceProxyAsync]. *)
  Theorem ok_tma_to_wgmma_no_proxy_fence :
    exists st',
      run_actions init3
        [ ActMbarInit RoleProd 0 1;
          ActFenceMbarInit RoleProd;
          ActBarSync 0 [RoleProd; RoleCons0] 256;
          ActMbarExpectTx RoleProd 0 1 true;
          ActMbarTmaIssue RoleProd 0 [0];
          ActMbarTmaComplete 0;
          ActMbarTryWait RoleCons0 0 false false;
          ActWgmmaFence RoleCons0;
          ActWgmmaIssue RoleCons0 [0] [0];
          ActWgmmaCommit RoleCons0;
          ActWgmmaWait RoleCons0 0 ] = Some st'.
  Proof. eexists. vm_compute. reflexivity. Qed.

End RegressionSuite.

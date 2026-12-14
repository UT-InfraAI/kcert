(** * Abstract Epoch State for Async GPU Staging (KCert #1649, Phase 2 v2)

    Pure-Stdlib state representation for the multi-role, vector-clock,
    async-ownership, proxy-visibility, mbarrier-phase, and named-barrier
    record ([es_bars]) state machine.
    Contains sub-records, get/set update helpers with rewrite lemmas,
    and list/set helper lemmas. Branch reconvergence is handled path-sensitively
    by [AsyncProtocolChecker.async_check] (no abstract join). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(** ** Abstract Identifiers *)

Definition role_id := nat.
Definition slot_id := nat.
Definition reg_id := nat.
Definition mbar_id := nat.
Definition bar_id := nat.

(** ** Vector Clocks *)

Definition vclock := role_id -> nat.

Definition vc_empty : vclock := fun _ => 0.

Definition vc_inc (r : role_id) (vc : vclock) : vclock :=
  fun r' => if Nat.eqb r' r then S (vc r) else vc r'.

Definition vc_set (r : role_id) (e : nat) (vc : vclock) : vclock :=
  fun r' => if Nat.eqb r' r then e else vc r'.

Definition vc_join (vc1 vc2 : vclock) : vclock :=
  fun r => Nat.max (vc1 r) (vc2 r).

Definition vc_meet (vc1 vc2 : vclock) : vclock :=
  fun r => Nat.min (vc1 r) (vc2 r).

Definition vc_le (n_roles : nat) (vc1 vc2 : vclock) : bool :=
  forallb (fun r => vc1 r <=? vc2 r) (seq 0 (S n_roles)).

Definition vc_happens_after (vc : vclock) (w_role : role_id) (w_epoch : nat) : bool :=
  w_epoch <=? vc w_role.

Lemma vc_inc_same : forall r vc,
  vc_inc r vc r = S (vc r).
Proof.
  intros r vc. unfold vc_inc. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma vc_inc_other : forall r r' vc,
  r' <> r -> vc_inc r vc r' = vc r'.
Proof.
  intros r r' vc Hne. unfold vc_inc.
  destruct (Nat.eqb_spec r' r); [contradiction | reflexivity].
Qed.

Lemma vc_set_same : forall r e vc,
  vc_set r e vc r = e.
Proof.
  intros r e vc. unfold vc_set. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma vc_set_other : forall r r' e vc,
  r' <> r -> vc_set r e vc r' = vc r'.
Proof.
  intros r r' e vc Hne. unfold vc_set.
  destruct (Nat.eqb_spec r' r); [contradiction | reflexivity].
Qed.

Lemma vc_happens_after_join_l : forall vc1 vc2 r e,
  vc_happens_after vc1 r e = true ->
  vc_happens_after (vc_join vc1 vc2) r e = true.
Proof.
  intros vc1 vc2 r e H.
  unfold vc_happens_after, vc_join in *.
  apply Nat.leb_le in H. apply Nat.leb_le. lia.
Qed.

Lemma vc_happens_after_join_r : forall vc1 vc2 r e,
  vc_happens_after vc2 r e = true ->
  vc_happens_after (vc_join vc1 vc2) r e = true.
Proof.
  intros vc1 vc2 r e H.
  unfold vc_happens_after, vc_join in *.
  apply Nat.leb_le in H. apply Nat.leb_le. lia.
Qed.

(** ** Proxy Visibility *)

Inductive proxy_vis : Type :=
| VisNone
| VisGeneric
| VisAsync
| VisBoth.

Definition proxy_generic_ok (p : proxy_vis) : bool :=
  match p with
  | VisGeneric | VisBoth => true
  | VisNone | VisAsync => false
  end.

Definition proxy_async_ok (p : proxy_vis) : bool :=
  match p with
  | VisAsync | VisBoth => true
  | VisNone | VisGeneric => false
  end.

Definition proxy_meet (p1 p2 : proxy_vis) : proxy_vis :=
  match p1, p2 with
  | VisBoth, p => p
  | p, VisBoth => p
  | VisGeneric, VisGeneric => VisGeneric
  | VisAsync, VisAsync => VisAsync
  | _, _ => VisNone
  end.

Definition proxy_le (p1 p2 : proxy_vis) : bool :=
  implb (proxy_generic_ok p1) (proxy_generic_ok p2) &&
  implb (proxy_async_ok p1) (proxy_async_ok p2).

Lemma proxy_meet_le_l : forall p1 p2,
  proxy_le (proxy_meet p1 p2) p1 = true.
Proof.
  destruct p1, p2; reflexivity.
Qed.

Lemma proxy_meet_le_r : forall p1 p2,
  proxy_le (proxy_meet p1 p2) p2 = true.
Proof.
  destruct p1, p2; reflexivity.
Qed.

(** ** Vote-Flag Banks (KCert #1702)

    A guard-carrying kernel turns a per-thread guard into one decision by a
    warp vote ([vote.sync all]), one shared-memory flag word per warp (lane 0
    stores the warp's vote), a [bar.sync], and a conjunction of the flag words
    every thread loads.  A flag bank is a slot holding the flag words of ONE
    role's warps.

    Stamps count the named-barrier syncs completed before an access
    ([es_syncs]).  They are needed because a role's vector clock cannot order
    two threads of the SAME role, and a flag word written by one warp of a
    role is read by the role's other warps.  [fb_gen] is the evaluation (loop
    iteration) the words were voted in. *)

Record flag_bank : Type := mk_flag_bank {
  fb_role : role_id;                     (* the role whose warps vote *)
  fb_gen : nat;                          (* evaluation of the last store *)
  fb_stamp : nat;                        (* stamp of the last store *)
  fb_readers : list (role_id * nat)      (* reading role, stamp *)
}.

(** ** Async Slot Ownership

    A slot becomes [OwnerFlag] at its first vote store and stays one: every
    other action on it is rejected by the ownership checks. *)

Inductive async_owner : Type :=
| OwnerNone
| OwnerCpAsync (r : role_id)
| OwnerTma (m : mbar_id) (phase : nat)
| OwnerWgmma (readers : list (role_id * nat))
| OwnerBulkStore (r : role_id)
| OwnerFlag (fb : flag_bank).

(** ** Per-Slot Record *)

Record slot_record : Type := mk_slot_record {
  sl_writer : option (role_id * nat);
  sl_readers : list (role_id * nat);
  sl_proxy : proxy_vis;
  sl_owner : async_owner
}.

Definition empty_slot_record : slot_record :=
  mk_slot_record None [] VisNone OwnerNone.

(** ** Mbarrier Record *)

Record mbar_record : Type := mk_mbar_record {
  mb_init_arrivals : nat;
  mb_init_role : role_id;
  mb_init_vc : vclock;
  mb_fenced_init : bool;
  mb_phase : nat;
  mb_arrived : nat;
  mb_pending_tx : nat;
  mb_issued_tmas : nat;
  mb_completed_tmas : nat;
  mb_phase_vc : vclock;
  mb_phase_slots : list slot_id;
  mb_completed_vcs : nat -> option vclock
}.

(** ** Per-Role Queues & [wgmma] State *)

Record wgmma_group : Type := mk_wgmma_group {
  wg_smem_slots : list slot_id;
  wg_regs : list reg_id
}.

Record role_state : Type := mk_role_state {
  rs_vc : vclock;
  rs_cp_queue : list (list slot_id);
  rs_cp_pending : list slot_id;
  rs_wgmma_queue : list wgmma_group;
  rs_wgmma_pending_smem : list slot_id;
  rs_wgmma_pending_regs : list reg_id;
  rs_wgmma_touched_regs : list reg_id;
  rs_bulk_queue : list (list slot_id);
  rs_bulk_pending : list slot_id
}.

Definition empty_role_state : role_state :=
  mk_role_state vc_empty [] [] [] [] [] [] [] [].

(** ** List & Set Helpers *)

Definition nat_in_list (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Definition nat_list_add (x : nat) (xs : list nat) : list nat :=
  if nat_in_list x xs then xs else x :: xs.

Fixpoint nat_list_union (xs ys : list nat) : list nat :=
  match xs with
  | [] => ys
  | x :: rest => nat_list_add x (nat_list_union rest ys)
  end.

Fixpoint epoch_pair_add (r : role_id) (e : nat)
    (ps : list (role_id * nat)) : list (role_id * nat) :=
  match ps with
  | [] => [(r, e)]
  | (r', e') :: rest =>
      if Nat.eqb r' r
      then (r, Nat.max e e') :: rest
      else (r', e') :: epoch_pair_add r e rest
  end.

Fixpoint epoch_pair_union (ps1 ps2 : list (role_id * nat))
  : list (role_id * nat) :=
  match ps1 with
  | [] => ps2
  | (r, e) :: rest => epoch_pair_add r e (epoch_pair_union rest ps2)
  end.

(** ** Named-Barrier Records

    A hardware named barrier ([bar.sync id, count]) releases as soon as
    [count] threads (counted per arriving warp) have arrived at [id],
    regardless of which roles they belong to.  The epoch machine therefore
    binds every barrier id to ONE participant set and thread count: the
    first [ActBarSync id ps n] stores [(ps, n)] in [es_bars], and every later
    use of [id] must name the same set of roles (up to order, see
    [role_set_eqb]) and the same count.  [gpu.barrier] is hardware barrier 0
    with all roles, so it binds/uses [es_bars st 0]. *)

Definition bar_record : Type := (list role_id * nat)%type.

(** ** Top-Level Epoch State

    [es_syncs] lists the participant sets of the completed named-barrier
    syncs, newest first.  Only the vote-flag actions read it.

    [es_unfenced] lists the generic reads [(r, s)] (role [r] read slot [s] with [ld.shared]) that [r] has not yet
    followed by a [fence.proxy.async] of all its threads.  A TMA may not write a slot with such a read pending: the
    PTX memory model orders generic-proxy accesses before async-proxy ones only through a proxy fence, and GH200
    reads still in flight at the release do return the next box (KCert #1702 Part 2 finding, one-CTA litmus,
    user decision 2026-12-08: Option A). *)

Record epoch_state : Type := mk_epoch_state {
  es_n_roles : nat;
  es_n_slots : nat;
  es_role_threads : role_id -> nat;
  es_roles : role_id -> role_state;
  es_slots : slot_id -> slot_record;
  es_mbars : mbar_id -> option mbar_record;
  es_mbar_ids : list mbar_id;
  es_bars : bar_id -> option bar_record;
  es_syncs : list (list role_id);
  es_unfenced : list (role_id * slot_id)
}.

(** Dedicated environment role ID used for async TMA completion epochs,
    disjoint from all user roles [0 .. es_n_roles st - 1]. *)
Definition role_env (st : epoch_state) : role_id :=
  es_n_roles st.

Definition init_epoch_state (n_roles n_slots : nat)
    (role_threads : role_id -> nat) : epoch_state :=
  mk_epoch_state
    n_roles
    n_slots
    role_threads
    (fun _ => empty_role_state)
    (fun _ => empty_slot_record)
    (fun _ => None)
    []
    (fun _ => None)
    []
    [].

(** ** Update Helpers & Get/Set Rewrite Lemmas *)

Definition upd_role (st : epoch_state) (r : role_id) (rs : role_state)
  : epoch_state :=
  mk_epoch_state
    (es_n_roles st)
    (es_n_slots st)
    (es_role_threads st)
    (fun r' => if Nat.eqb r' r then rs else es_roles st r')
    (es_slots st)
    (es_mbars st)
    (es_mbar_ids st)
    (es_bars st)
    (es_syncs st)
    (es_unfenced st).

Definition upd_slot (st : epoch_state) (s : slot_id) (sl : slot_record)
  : epoch_state :=
  mk_epoch_state
    (es_n_roles st)
    (es_n_slots st)
    (es_role_threads st)
    (es_roles st)
    (fun s' => if Nat.eqb s' s then sl else es_slots st s')
    (es_mbars st)
    (es_mbar_ids st)
    (es_bars st)
    (es_syncs st)
    (es_unfenced st).

Definition upd_mbar (st : epoch_state) (m : mbar_id) (mb : mbar_record)
  : epoch_state :=
  mk_epoch_state
    (es_n_roles st)
    (es_n_slots st)
    (es_role_threads st)
    (es_roles st)
    (es_slots st)
    (fun m' => if Nat.eqb m' m then Some mb else es_mbars st m')
    (nat_list_add m (es_mbar_ids st))
    (es_bars st)
    (es_syncs st)
    (es_unfenced st).

Definition upd_bar (st : epoch_state) (b : bar_id) (br : bar_record)
  : epoch_state :=
  mk_epoch_state
    (es_n_roles st)
    (es_n_slots st)
    (es_role_threads st)
    (es_roles st)
    (es_slots st)
    (es_mbars st)
    (es_mbar_ids st)
    (fun b' => if Nat.eqb b' b then Some br else es_bars st b')
    (es_syncs st)
    (es_unfenced st).

(** Record a completed barrier sync of [participants]. *)
Definition log_sync (st : epoch_state) (participants : list role_id)
  : epoch_state :=
  mk_epoch_state
    (es_n_roles st)
    (es_n_slots st)
    (es_role_threads st)
    (es_roles st)
    (es_slots st)
    (es_mbars st)
    (es_mbar_ids st)
    (es_bars st)
    (participants :: es_syncs st)
    (es_unfenced st).

Lemma upd_slot_same : forall st s sl,
  es_slots (upd_slot st s sl) s = sl.
Proof.
  intros st s sl. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma upd_slot_other : forall st s s' sl,
  s' <> s -> es_slots (upd_slot st s sl) s' = es_slots st s'.
Proof.
  intros st s s' sl Hne. simpl.
  destruct (Nat.eqb_spec s' s); [contradiction | reflexivity].
Qed.

Lemma upd_role_same : forall st r rs,
  es_roles (upd_role st r rs) r = rs.
Proof.
  intros st r rs. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma upd_role_other : forall st r r' rs,
  r' <> r -> es_roles (upd_role st r rs) r' = es_roles st r'.
Proof.
  intros st r r' rs Hne. simpl.
  destruct (Nat.eqb_spec r' r); [contradiction | reflexivity].
Qed.

Lemma upd_mbar_same : forall st m mb,
  es_mbars (upd_mbar st m mb) m = Some mb.
Proof.
  intros st m mb. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma upd_mbar_other : forall st m m' mb,
  m' <> m -> es_mbars (upd_mbar st m mb) m' = es_mbars st m'.
Proof.
  intros st m m' mb Hne. simpl.
  destruct (Nat.eqb_spec m' m); [contradiction | reflexivity].
Qed.

Lemma upd_bar_same : forall st b br,
  es_bars (upd_bar st b br) b = Some br.
Proof.
  intros st b br. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma upd_bar_other : forall st b b' br,
  b' <> b -> es_bars (upd_bar st b br) b' = es_bars st b'.
Proof.
  intros st b b' br Hne. simpl.
  destruct (Nat.eqb_spec b' b); [contradiction | reflexivity].
Qed.

(** [es_bars] is untouched by the role / slot / mbarrier updates. *)
Lemma upd_role_bars : forall st r rs, es_bars (upd_role st r rs) = es_bars st.
Proof. reflexivity. Qed.

Lemma upd_slot_bars : forall st s sl, es_bars (upd_slot st s sl) = es_bars st.
Proof. reflexivity. Qed.

Lemma upd_mbar_bars : forall st m mb, es_bars (upd_mbar st m mb) = es_bars st.
Proof. reflexivity. Qed.

Lemma init_epoch_state_bars : forall n_roles n_slots role_threads b,
  es_bars (init_epoch_state n_roles n_slots role_threads) b = None.
Proof. reflexivity. Qed.

(** ** List & Set Helper Lemmas *)

Lemma nat_in_list_true_iff : forall x xs,
  nat_in_list x xs = true <-> In x xs.
Proof.
  intros x xs. unfold nat_in_list.
  rewrite existsb_exists. split.
  - intros [y [Hin Heq]]. apply Nat.eqb_eq in Heq. subst. exact Hin.
  - intros Hin. exists x. split; [exact Hin | apply Nat.eqb_refl].
Qed.

Lemma nat_list_add_in_self : forall x xs,
  In x (nat_list_add x xs).
Proof.
  intros x xs. unfold nat_list_add.
  destruct (nat_in_list x xs) eqn:E.
  - apply nat_in_list_true_iff. exact E.
  - left. reflexivity.
Qed.

Lemma nat_list_add_in_old : forall x y xs,
  In y xs -> In y (nat_list_add x xs).
Proof.
  intros x y xs Hin. unfold nat_list_add.
  destruct (nat_in_list x xs); [exact Hin | right; exact Hin].
Qed.

Lemma nat_list_union_in_l : forall x xs ys,
  In x xs -> In x (nat_list_union xs ys).
Proof.
  intros x xs ys. induction xs as [|a rest IH]; intros Hin.
  - inversion Hin.
  - simpl in Hin. simpl. destruct Hin as [Heq | Hin].
    + subst. apply nat_list_add_in_self.
    + apply nat_list_add_in_old. apply IH. exact Hin.
Qed.

Lemma nat_list_union_in_r : forall x xs ys,
  In x ys -> In x (nat_list_union xs ys).
Proof.
  intros x xs ys Hin. induction xs as [|a rest IH]; simpl.
  - exact Hin.
  - apply nat_list_add_in_old. exact IH.
Qed.

Lemma epoch_pair_add_in_new : forall r e ps,
  exists e', e <= e' /\ In (r, e') (epoch_pair_add r e ps).
Proof.
  intros r e ps. induction ps as [|[r0 e0] rest IH]; simpl.
  - exists e. split; [lia | left; reflexivity].
  - destruct (Nat.eqb_spec r0 r).
    + subst. exists (Nat.max e e0). split; [lia | left; reflexivity].
    + destruct IH as [e' [Hle Hin]]. exists e'. split; [exact Hle | right; exact Hin].
Qed.

Lemma epoch_pair_add_in_old : forall r e r0 e0 ps,
  In (r0, e0) ps ->
  exists e', e0 <= e' /\ In (r0, e') (epoch_pair_add r e ps).
Proof.
  intros r e r0 e0 ps. induction ps as [|[r1 e1] rest IH]; intros Hin.
  - inversion Hin.
  - simpl in Hin. simpl. destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      destruct (Nat.eqb_spec r0 r).
      * subst. exists (Nat.max e e0). split; [lia | left; reflexivity].
      * exists e0. split; [lia | left; reflexivity].
    + destruct (Nat.eqb_spec r1 r).
      * subst. exists e0. split; [lia | right; exact Hin].
      * destruct (IH Hin) as [e' [Hle Hin']].
        exists e'. split; [exact Hle | right; exact Hin'].
Qed.

Lemma epoch_pair_union_in_l : forall r e ps1 ps2,
  In (r, e) ps1 ->
  exists e', e <= e' /\ In (r, e') (epoch_pair_union ps1 ps2).
Proof.
  intros r e ps1 ps2. induction ps1 as [|[r1 e1] rest IH]; intros Hin.
  - inversion Hin.
  - simpl in Hin. simpl. destruct Hin as [Heq | Hin].
    + inversion Heq; subst. apply epoch_pair_add_in_new.
    + destruct (IH Hin) as [e' [Hle Hin']].
      destruct (epoch_pair_add_in_old r1 e1 r e' _ Hin') as [e'' [Hle' Hin'']].
      exists e''. split; [lia | exact Hin''].
Qed.

Lemma epoch_pair_union_in_r : forall r e ps1 ps2,
  In (r, e) ps2 ->
  exists e', e <= e' /\ In (r, e') (epoch_pair_union ps1 ps2).
Proof.
  intros r e ps1 ps2 Hin. induction ps1 as [|[r1 e1] rest IH]; simpl.
  - exists e. split; [lia | exact Hin].
  - destruct IH as [e' [Hle Hin']].
    destruct (epoch_pair_add_in_old r1 e1 r e' _ Hin') as [e'' [Hle' Hin'']].
    exists e''. split; [lia | exact Hin''].
Qed.


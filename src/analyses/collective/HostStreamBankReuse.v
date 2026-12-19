(** * Cross-Launch Host-Stream 2-Bank Ping-Pong WAR-Freedom & Anti-ABA Safety

    Standalone Layer 1 ([Kcert.Analyses]) module formally proving the
    host-stream multi-launch safety invariants matching KCert's persistent
    2-bank symmetric IPC pool protocol ([kcert/distributed.py],
    [runtime/launch/multigpu_ipc.py], [SignalEpochManager]):

    1. **Operational model of host-enqueued multi-GPU stream calls**
       ([stream_call]): bank index, monotonic epoch base, barrier count,
       per-rank CUDA stream ID, full-group coverage flag, cross-stream
       [cudaEvent] bridge flag, and async D2D copy-out flag.

    2. **Event & Happens-Before Model** ([stream_event], [stream_hb_step],
       [stream_hb]):
       - Intra-call stream FIFO on each rank [r < W]
         ([EvKernelWrite k r -> EvAllPeerBarrier k r -> EvCopyOutRead k r]
         and [EvKernelWrite k r -> EvCopyOutRead k r]).
       - Cross-call intra-rank stream FIFO on rank [r < W]
         ([EvCopyOutRead k r -> EvKernelWrite (S k) r]) when the next call
         is enqueued on the same CUDA stream or bridged by a [cudaEvent].
       - Cross-GPU all-peer [.sys] barrier synchronization at call [k]
         ([EvAllPeerBarrier k r1 -> EvCopyOutRead k r2]) whenever call [k]
         executes at least one [.sys] barrier covering all [W] ranks.
         Crucially, call [k]'s barrier synchronizes pre-barrier work with
         post-barrier work, and does NOT falsely order [EvCopyOutRead k r1]
         (post-barrier) before [EvKernelWrite (S k) r2] for [r1 <> r2].

    3. **Core Safety Theorems & Mechanized Negative Counterexamples**:
       - [epoch_monotonic_no_aba]: monotonic epoch bases yield strictly
         increasing, pairwise-disjoint epoch ranges across launches [k1 < k2].
       - [two_bank_pingpong_war_free]: for all [W >= 1], [B >= 2], and
         [k1 < k2] with [k1 mod B = k2 mod B], every rank's copy-out read
         from call [k1] happens-before every rank's kernel write in call [k2].
       - [neg_single_bank_war_hazard]: for [W = 2, B = 1], [EvCopyOutRead 0 0]
         is NOT ordered before [EvKernelWrite 1 1] (real cross-GPU WAR hazard).
       - [neg_stream_switch_without_event_war_hazard]: for [W = 2, B = 2],
         switching CUDA stream at call [1] without a [cudaEvent] breaks the
         happens-before chain from [EvCopyOutRead 0 0] to [EvKernelWrite 2 1].
       - [neg_missing_intervening_barrier_war_hazard] and
         [neg_partial_group_intervening_barrier_war_hazard]: for [W = 2, B = 2],
         omitting the intervening all-peer [.sys] barrier (or executing it only
         on a strict subgroup) breaks cross-GPU WAR-freedom at call [2].

    4. **Small Executable Certified State Machine / Checker**:
       - [host_pool_state], [host_bank_step_ok], [host_bank_step_advance],
         and [host_stream_plan_ok].
       - [host_stream_plan_ok_sound]: connects the boolean checker directly
         to [epoch_monotonic_no_aba] and [two_bank_pingpong_war_free].
       - Executable negative proofs via [vm_compute; reflexivity] for single
         bank, unbridged stream switch, missing barrier, and epoch reuse.

    Minimal TCB: imports only Rocq [Stdlib]. Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.
Open Scope nat_scope.

(** ** Part 1: Operational Model of Host-Enqueued Multi-GPU Stream Calls *)

Record stream_call : Type := mk_stream_call {
  sc_bank : nat;
  sc_epoch_base : nat;
  sc_num_syncs : nat;
  sc_stream : nat -> nat;
  sc_covers_all_ranks : bool;
  sc_stream_event_from_prev : bool;
  sc_has_copyout : bool
}.

(** Shifted signal epochs consumed by call [c]:
    1-based offsets [1 .. sc_num_syncs c] added to [sc_epoch_base c],
    matching KCert's [SignalEpochManager] where initial signal memory is [0]
    and launch [k] signals epochs [base + 1, ..., base + num_syncs]. *)
Definition call_epoch_in_range (c : stream_call) (ep : nat) : Prop :=
  sc_epoch_base c < ep /\ ep <= sc_epoch_base c + sc_num_syncs c.

(** ** Part 2: Event & Happens-Before Model *)

Inductive stream_event : Type :=
| EvKernelWrite (k r : nat)
| EvAllPeerBarrier (k r : nat)
| EvCopyOutRead (k r : nat).

Definition ev_call (e : stream_event) : nat :=
  match e with
  | EvKernelWrite k _ | EvAllPeerBarrier k _ | EvCopyOutRead k _ => k
  end.

Definition ev_gpu (e : stream_event) : nat :=
  match e with
  | EvKernelWrite _ r | EvAllPeerBarrier _ r | EvCopyOutRead _ r => r
  end.

Definition ev_phase (e : stream_event) : nat :=
  match e with
  | EvKernelWrite _ _ => 0
  | EvAllPeerBarrier _ _ => 1
  | EvCopyOutRead _ _ => 2
  end.

Definition ev_rank (e : stream_event) : nat :=
  3 * ev_call e + ev_phase e.

(** Direct happens-before edges induced by CUDA stream FIFO order,
    explicit cross-stream [cudaEvent] bridges, and all-peer [.sys] barriers. *)
Inductive stream_hb_step (W : nat) (tr : nat -> stream_call)
    : stream_event -> stream_event -> Prop :=
| SHB_KernelToBarrier : forall k r,
    r < W ->
    1 <= sc_num_syncs (tr k) ->
    stream_hb_step W tr (EvKernelWrite k r) (EvAllPeerBarrier k r)
| SHB_BarrierToCopyOut : forall k r,
    r < W ->
    1 <= sc_num_syncs (tr k) ->
    stream_hb_step W tr (EvAllPeerBarrier k r) (EvCopyOutRead k r)
| SHB_KernelToCopyOut : forall k r,
    r < W ->
    stream_hb_step W tr (EvKernelWrite k r) (EvCopyOutRead k r)
| SHB_StreamNext : forall k r,
    r < W ->
    (sc_stream (tr k) r = sc_stream (tr (S k)) r \/
     sc_stream_event_from_prev (tr (S k)) = true) ->
    stream_hb_step W tr (EvCopyOutRead k r) (EvKernelWrite (S k) r)
| SHB_AllPeerBarrier : forall k r1 r2,
    r1 < W ->
    r2 < W ->
    1 <= sc_num_syncs (tr k) ->
    sc_covers_all_ranks (tr k) = true ->
    stream_hb_step W tr (EvAllPeerBarrier k r1) (EvCopyOutRead k r2).

(** Transitive happens-before closure (non-empty paths of [stream_hb_step]). *)
Inductive stream_hb (W : nat) (tr : nat -> stream_call)
    : stream_event -> stream_event -> Prop :=
| SHBStep : forall e1 e2,
    stream_hb_step W tr e1 e2 ->
    stream_hb W tr e1 e2
| SHBTrans : forall e1 e2 e3,
    stream_hb W tr e1 e2 ->
    stream_hb W tr e2 e3 ->
    stream_hb W tr e1 e3.

(** *** Structural Properties of [stream_hb] *)

Lemma stream_hb_step_rank_lt : forall W tr e1 e2,
  stream_hb_step W tr e1 e2 ->
  ev_rank e1 < ev_rank e2.
Proof.
  intros W tr e1 e2 Hstep.
  inversion Hstep; subst; unfold ev_rank, ev_call, ev_phase; lia.
Qed.

Lemma stream_hb_rank_lt : forall W tr e1 e2,
  stream_hb W tr e1 e2 ->
  ev_rank e1 < ev_rank e2.
Proof.
  intros W tr e1 e2 Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 _ IH1 _ IH2].
  - apply (stream_hb_step_rank_lt W tr e1 e2 Hstep).
  - lia.
Qed.

Lemma stream_hb_irrefl : forall W tr e,
  ~ stream_hb W tr e e.
Proof.
  intros W tr e Hhb.
  pose proof (stream_hb_rank_lt W tr e e Hhb). lia.
Qed.

Lemma stream_hb_first_step : forall W tr e1 e2,
  stream_hb W tr e1 e2 ->
  exists em, stream_hb_step W tr e1 em /\ (em = e2 \/ stream_hb W tr em e2).
Proof.
  intros W tr e1 e2 Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 H1 IH1 H2 _].
  - exists e2. split; [exact Hstep | left; reflexivity].
  - destruct IH1 as [em [Hstep [-> | Hrest]]].
    + exists e2. split; [exact Hstep | right; exact H2].
    + exists em. split; [exact Hstep | right; eapply SHBTrans; eassumption].
Qed.

Lemma stream_hb_preserve : forall W tr (P : stream_event -> Prop) e1 e2,
  (forall a b, P a -> stream_hb_step W tr a b -> P b) ->
  P e1 ->
  stream_hb W tr e1 e2 ->
  P e2.
Proof.
  intros W tr P e1 e2 Hpres HP Hhb.
  induction Hhb as [a b Hstep | a b c _ IH1 _ IH2].
  - exact (Hpres a b HP Hstep).
  - exact (IH2 (IH1 HP)).
Qed.

(** ** Part 3: Core Safety Theorems *)

(** *** 3.1 Monotonic-Epoch Anti-ABA Safety *)

Lemma epoch_base_mono_range : forall tr k1 d,
  (forall k, k1 <= k < k1 + d ->
     sc_epoch_base (tr k) + sc_num_syncs (tr k) <= sc_epoch_base (tr (S k))) ->
  1 <= d ->
  sc_epoch_base (tr k1) + sc_num_syncs (tr k1) <= sc_epoch_base (tr (k1 + d)).
Proof.
  intros tr k1 d. induction d as [|d IH]; intros Hmono Hd; [lia |].
  destruct d as [|d'].
  - replace (k1 + 1) with (S k1) by lia.
    apply Hmono. lia.
  - assert (Hprev : sc_epoch_base (tr k1) + sc_num_syncs (tr k1) <=
                    sc_epoch_base (tr (k1 + S d'))).
    { apply IH; [| lia]. intros k Hk. apply Hmono. lia. }
    assert (Hstep : sc_epoch_base (tr (k1 + S d')) + sc_num_syncs (tr (k1 + S d')) <=
                    sc_epoch_base (tr (S (k1 + S d')))).
    { apply Hmono. lia. }
    replace (k1 + S (S d')) with (S (k1 + S d')) by lia.
    lia.
Qed.

Theorem epoch_monotonic_no_aba : forall tr k1 k2 ep1 ep2,
  (forall k, k1 <= k < k2 ->
     sc_epoch_base (tr k) + sc_num_syncs (tr k) <= sc_epoch_base (tr (S k))) ->
  k1 < k2 ->
  call_epoch_in_range (tr k1) ep1 ->
  call_epoch_in_range (tr k2) ep2 ->
  ep1 < ep2.
Proof.
  intros tr k1 k2 ep1 ep2 Hmono Hlt [H1lo H1hi] [H2lo H2hi].
  assert (Hgap : sc_epoch_base (tr k1) + sc_num_syncs (tr k1) <= sc_epoch_base (tr k2)).
  { replace k2 with (k1 + (k2 - k1)) by lia.
    apply epoch_base_mono_range; [| lia].
    intros k Hk. apply Hmono. lia. }
  lia.
Qed.

Corollary epoch_monotonic_disjoint : forall tr k1 k2 ep1 ep2,
  (forall k, k1 <= k < k2 ->
     sc_epoch_base (tr k) + sc_num_syncs (tr k) <= sc_epoch_base (tr (S k))) ->
  k1 < k2 ->
  call_epoch_in_range (tr k1) ep1 ->
  call_epoch_in_range (tr k2) ep2 ->
  ep1 <> ep2.
Proof.
  intros tr k1 k2 ep1 ep2 Hmono Hlt H1 H2.
  pose proof (epoch_monotonic_no_aba tr k1 k2 ep1 ep2 Hmono Hlt H1 H2).
  lia.
Qed.

(** *** 3.2 Two-Bank Ping-Pong Cross-GPU WAR-Freedom *)

Lemma lt_same_mod_add_le : forall B a b,
  1 <= B -> a < b -> a mod B = b mod B -> a + B <= b.
Proof.
  intros B a b HB Hlt Hmod.
  pose proof (Nat.div_mod a B ltac:(lia)) as Ha.
  pose proof (Nat.div_mod b B ltac:(lia)) as Hb.
  assert (Hq : a / B < b / B) by nia.
  nia.
Qed.

Lemma stream_hb_advance_kernel : forall W tr r m d,
  r < W ->
  (forall k, m <= k < m + d ->
     sc_stream (tr k) r = sc_stream (tr (S k)) r \/
     sc_stream_event_from_prev (tr (S k)) = true) ->
  1 <= d ->
  stream_hb W tr (EvKernelWrite m r) (EvKernelWrite (m + d) r).
Proof.
  intros W tr r m d Hr. induction d as [|d IH]; intros Hord Hd; [lia |].
  destruct d as [|d'].
  - replace (m + 1) with (S m) by lia.
    eapply SHBTrans.
    + apply SHBStep, SHB_KernelToCopyOut; exact Hr.
    + apply SHBStep, SHB_StreamNext; [exact Hr | apply Hord; lia].
  - assert (Hprev : stream_hb W tr (EvKernelWrite m r) (EvKernelWrite (m + S d') r)).
    { apply IH; [| lia]. intros k Hk. apply Hord. lia. }
    replace (m + S (S d')) with (S (m + S d')) by lia.
    eapply SHBTrans; [exact Hprev |].
    eapply SHBTrans.
    + apply SHBStep, SHB_KernelToCopyOut; exact Hr.
    + apply SHBStep, SHB_StreamNext; [exact Hr | apply Hord; lia].
Qed.

Theorem two_bank_pingpong_war_free : forall W B tr k1 k2 r1 r2,
  1 <= W ->
  2 <= B ->
  k1 < k2 ->
  k1 mod B = k2 mod B ->
  (forall k, k1 <= k <= k2 -> sc_covers_all_ranks (tr k) = true) ->
  (forall k, k1 <= k <= k2 -> 1 <= sc_num_syncs (tr k)) ->
  (forall k r, k1 <= k < k2 -> r < W ->
     sc_stream (tr k) r = sc_stream (tr (S k)) r \/
     sc_stream_event_from_prev (tr (S k)) = true) ->
  r1 < W ->
  r2 < W ->
  stream_hb W tr (EvCopyOutRead k1 r1) (EvKernelWrite k2 r2).
Proof.
  intros W B tr k1 k2 r1 r2 HW HB Hlt Hmod Hcov Hsync Hord Hr1 Hr2.
  assert (Hgap : k1 + B <= k2) by (apply lt_same_mod_add_le; lia).
  assert (Hge2 : S (S k1) <= k2) by lia.
  (* 2-call cross-GPU bridge through call (S k1)'s all-peer .sys barrier:
       EvCopyOutRead k1 r1
       -> EvKernelWrite (S k1) r1         (stream FIFO / event on r1)
       -> EvAllPeerBarrier (S k1) r1      (intra-call FIFO on r1)
       -> EvCopyOutRead (S k1) r2         (all-peer .sys barrier at S k1)
       -> EvKernelWrite (S (S k1)) r2     (stream FIFO / event on r2) *)
  assert (Hbridge : stream_hb W tr (EvCopyOutRead k1 r1) (EvKernelWrite (S (S k1)) r2)).
  { eapply SHBTrans.
    - apply SHBStep, SHB_StreamNext; [exact Hr1 | apply Hord; lia].
    - eapply SHBTrans.
      + apply SHBStep, SHB_KernelToBarrier; [exact Hr1 | apply Hsync; lia].
      + eapply SHBTrans.
        * apply SHBStep, SHB_AllPeerBarrier;
            [exact Hr1 | exact Hr2 | apply Hsync; lia | apply Hcov; lia].
        * apply SHBStep, SHB_StreamNext; [exact Hr2 | apply Hord; lia]. }
  destruct (Nat.eq_dec (S (S k1)) k2) as [<- | Hneq].
  - exact Hbridge.
  - eapply SHBTrans; [exact Hbridge |].
    replace k2 with (S (S k1) + (k2 - S (S k1))) by lia.
    apply stream_hb_advance_kernel; [exact Hr2 | | lia].
    intros k Hk. apply Hord; lia.
Qed.

Corollary two_bank_same_bank_war_free : forall W B tr k1 k2 r1 r2,
  1 <= W ->
  2 <= B ->
  k1 < k2 ->
  sc_bank (tr k1) = k1 mod B ->
  sc_bank (tr k2) = k2 mod B ->
  sc_bank (tr k1) = sc_bank (tr k2) ->
  (forall k, k1 <= k <= k2 -> sc_covers_all_ranks (tr k) = true) ->
  (forall k, k1 <= k <= k2 -> 1 <= sc_num_syncs (tr k)) ->
  (forall k r, k1 <= k < k2 -> r < W ->
     sc_stream (tr k) r = sc_stream (tr (S k)) r \/
     sc_stream_event_from_prev (tr (S k)) = true) ->
  r1 < W ->
  r2 < W ->
  stream_hb W tr (EvCopyOutRead k1 r1) (EvKernelWrite k2 r2).
Proof.
  intros W B tr k1 k2 r1 r2 HW HB Hlt Hb1 Hb2 Hsame Hcov Hsync Hord Hr1 Hr2.
  eapply two_bank_pingpong_war_free; eauto.
  lia.
Qed.

(** ** Part 4: Mechanized Negative Counterexamples (Same [stream_hb] Relation) *)

(** *** General Impossibility Lemmas *)

Lemma no_hb_single_step_cross_rank : forall W tr k r1 r2,
  r1 <> r2 ->
  ~ stream_hb W tr (EvCopyOutRead k r1) (EvKernelWrite (S k) r2).
Proof.
  intros W tr k r1 r2 Hneq Hhb.
  destruct (stream_hb_first_step W tr _ _ Hhb) as [em [Hstep [-> | Hrest]]].
  - inversion Hstep; subst. apply Hneq. reflexivity.
  - pose proof (stream_hb_step_rank_lt W tr _ _ Hstep) as Hlt1.
    pose proof (stream_hb_rank_lt W tr _ _ Hrest) as Hlt2.
    unfold ev_rank, ev_call, ev_phase in Hlt1, Hlt2. lia.
Qed.

Lemma no_hb_after_unbridged_stream_switch : forall W tr k r1 e2,
  sc_stream (tr k) r1 <> sc_stream (tr (S k)) r1 ->
  sc_stream_event_from_prev (tr (S k)) = false ->
  ~ stream_hb W tr (EvCopyOutRead k r1) e2.
Proof.
  intros W tr k r1 e2 Hsw Hnoev Hhb.
  destruct (stream_hb_first_step W tr _ _ Hhb) as [em [Hstep _]].
  inversion Hstep as [| | | k' r' _ Hord |]; subst.
  destruct Hord as [Heq | Hev].
  - exact (Hsw Heq).
  - rewrite Hnoev in Hev. discriminate.
Qed.

Lemma no_hb_two_calls_without_intervening_barrier : forall W tr k r1 r2,
  r1 <> r2 ->
  (sc_num_syncs (tr (S k)) = 0 \/ sc_covers_all_ranks (tr (S k)) = false) ->
  ~ stream_hb W tr (EvCopyOutRead k r1) (EvKernelWrite (S (S k)) r2).
Proof.
  intros W tr k r1 r2 Hneq Hnobar Hhb.
  set (P := fun e =>
    3 * k + 2 <= ev_rank e /\
    (ev_rank e <= 3 * (S (S k)) -> ev_gpu e = r1)).
  assert (HP : P (EvKernelWrite (S (S k)) r2)).
  { eapply (stream_hb_preserve W tr P (EvCopyOutRead k r1)); [| | exact Hhb].
    - intros a b [Ha_lo Ha_gpu] Hstep.
      pose proof (stream_hb_step_rank_lt W tr a b Hstep) as Hlt.
      split; [lia |].
      intros Hb_hi.
      assert (Ha_r1 : ev_gpu a = r1) by (apply Ha_gpu; lia).
      destruct Hstep as [k0 r0 _ _ | k0 r0 _ _ | k0 r0 _ | k0 r0 _ _ | k0 ra rb _ _ Hsync Hcov];
        cbn [ev_gpu] in *; try exact Ha_r1.
      (* Only [SHB_AllPeerBarrier] can change GPU rank; its call index must be [S k]. *)
      unfold ev_rank, ev_call, ev_phase in Ha_lo, Hb_hi.
      assert (Hk0 : k0 = S k) by lia. subst k0.
      destruct Hnobar as [Hz | Hf].
      + lia.
      + rewrite Hf in Hcov. discriminate.
    - unfold P, ev_rank, ev_call, ev_phase, ev_gpu. split; [lia | intros _; reflexivity]. }
  destruct HP as [_ Hfin].
  unfold ev_rank, ev_call, ev_phase, ev_gpu in Hfin.
  apply Hneq. symmetry. apply Hfin. lia.
Qed.

(** *** Counterexample 1: Single-Bank ([B = 1]) Reuse Has a Cross-GPU WAR Hazard *)

Definition tr_b1 (k : nat) : stream_call :=
  mk_stream_call (k mod 1) k 1 (fun _ => 0) true false true.

Theorem neg_single_bank_war_hazard :
  ~ stream_hb 2 tr_b1 (EvCopyOutRead 0 0) (EvKernelWrite 1 1).
Proof.
  apply no_hb_single_step_cross_rank. discriminate.
Qed.

(** *** Counterexample 2: Stream Switch Without [cudaEvent] Breaks WAR-Freedom *)

Definition tr_sw (k : nat) : stream_call :=
  mk_stream_call (k mod 2) k 1 (fun _ => if k =? 0 then 0 else 1) true false true.

Theorem neg_stream_switch_without_event_war_hazard :
  ~ stream_hb 2 tr_sw (EvCopyOutRead 0 0) (EvKernelWrite 2 1).
Proof.
  apply no_hb_after_unbridged_stream_switch; cbn; [discriminate | reflexivity].
Qed.

(** *** Counterexample 3: Missing Intervening Barrier (or Partial Subgroup) Breaks WAR-Freedom *)

Definition tr_nobar (k : nat) : stream_call :=
  mk_stream_call (k mod 2) k (if k =? 1 then 0 else 1) (fun _ => 0) true false true.

Theorem neg_missing_intervening_barrier_war_hazard :
  ~ stream_hb 2 tr_nobar (EvCopyOutRead 0 0) (EvKernelWrite 2 1).
Proof.
  apply no_hb_two_calls_without_intervening_barrier; [discriminate |].
  left. reflexivity.
Qed.

Definition tr_partial (k : nat) : stream_call :=
  mk_stream_call (k mod 2) k 1 (fun _ => 0) (negb (k =? 1)) false true.

Theorem neg_partial_group_intervening_barrier_war_hazard :
  ~ stream_hb 2 tr_partial (EvCopyOutRead 0 0) (EvKernelWrite 2 1).
Proof.
  apply no_hb_two_calls_without_intervening_barrier; [discriminate |].
  right. reflexivity.
Qed.

(** ** Part 5: Executable Certified State Machine & Plan Checker *)

Record host_pool_state : Type := mk_host_pool_state {
  hps_num_banks : nat;
  hps_call_idx : nat;
  hps_next_epoch : nat;
  hps_last_stream : nat
}.

Definition host_pool_init (num_banks : nat) : host_pool_state :=
  mk_host_pool_state num_banks 0 0 0.

Definition host_bank_step_ok
    (st : host_pool_state)
    (bank ep num_syncs stream : nat)
    (covers_all has_event_bridge : bool) : bool :=
  (2 <=? hps_num_banks st) &&
  (bank =? hps_call_idx st mod hps_num_banks st) &&
  (hps_next_epoch st <=? ep) &&
  (1 <=? num_syncs) &&
  covers_all &&
  ((hps_call_idx st =? 0) || (stream =? hps_last_stream st) || has_event_bridge).

Definition host_bank_step_advance
    (st : host_pool_state)
    (ep num_syncs stream : nat) : host_pool_state :=
  mk_host_pool_state
    (hps_num_banks st)
    (S (hps_call_idx st))
    (ep + num_syncs)
    stream.

Record host_launch_desc : Type := mk_host_launch_desc {
  hld_bank : nat;
  hld_epoch_base : nat;
  hld_num_syncs : nat;
  hld_stream : nat;
  hld_covers_all_ranks : bool;
  hld_stream_event_from_prev : bool;
  hld_has_copyout : bool
}.

Definition default_launch_desc : host_launch_desc :=
  mk_host_launch_desc 0 0 0 0 false false false.

Definition desc_to_stream_call (d : host_launch_desc) : stream_call :=
  mk_stream_call
    (hld_bank d)
    (hld_epoch_base d)
    (hld_num_syncs d)
    (fun _ => hld_stream d)
    (hld_covers_all_ranks d)
    (hld_stream_event_from_prev d)
    (hld_has_copyout d).

Definition plan_trace (plan : list host_launch_desc) (k : nat) : stream_call :=
  desc_to_stream_call (nth k plan default_launch_desc).

Fixpoint host_stream_plan_ok_from
    (st : host_pool_state) (plan : list host_launch_desc) : bool :=
  match plan with
  | [] => true
  | d :: rest =>
      if host_bank_step_ok st
           (hld_bank d) (hld_epoch_base d) (hld_num_syncs d) (hld_stream d)
           (hld_covers_all_ranks d) (hld_stream_event_from_prev d)
      then host_stream_plan_ok_from
             (host_bank_step_advance st (hld_epoch_base d) (hld_num_syncs d) (hld_stream d))
             rest
      else false
  end.

Definition host_stream_plan_ok (num_banks : nat) (plan : list host_launch_desc) : bool :=
  (2 <=? num_banks) &&
  host_stream_plan_ok_from (host_pool_init num_banks) plan.

(** *** Soundness of the Executable Plan Checker *)

Lemma host_bank_step_ok_iff :
  forall st bank ep num_syncs stream covers_all has_event_bridge,
    host_bank_step_ok st bank ep num_syncs stream covers_all has_event_bridge = true <->
    2 <= hps_num_banks st /\
    bank = hps_call_idx st mod hps_num_banks st /\
    hps_next_epoch st <= ep /\
    1 <= num_syncs /\
    covers_all = true /\
    (hps_call_idx st = 0 \/ stream = hps_last_stream st \/ has_event_bridge = true).
Proof.
  intros st bank ep num_syncs stream covers_all has_event_bridge.
  unfold host_bank_step_ok.
  rewrite !andb_true_iff, !orb_true_iff, !Nat.leb_le, !Nat.eqb_eq.
  tauto.
Qed.

Lemma host_stream_plan_ok_from_inv : forall plan st,
  host_stream_plan_ok_from st plan = true ->
  (forall i, i < length plan ->
     let d := nth i plan default_launch_desc in
     hld_bank d = (hps_call_idx st + i) mod hps_num_banks st /\
     1 <= hld_num_syncs d /\
     hld_covers_all_ranks d = true) /\
  (0 < length plan ->
     let d0 := nth 0 plan default_launch_desc in
     hps_next_epoch st <= hld_epoch_base d0 /\
     (hps_call_idx st = 0 \/
      hld_stream d0 = hps_last_stream st \/
      hld_stream_event_from_prev d0 = true)) /\
  (forall i, S i < length plan ->
     let di := nth i plan default_launch_desc in
     let dj := nth (S i) plan default_launch_desc in
     hld_epoch_base di + hld_num_syncs di <= hld_epoch_base dj /\
     (hld_stream di = hld_stream dj \/ hld_stream_event_from_prev dj = true)).
Proof.
  induction plan as [|d rest IH]; intros st Hok.
  - cbn [length]. repeat split; intros; lia.
  - cbn [host_stream_plan_ok_from] in Hok.
    destruct (host_bank_step_ok st (hld_bank d) (hld_epoch_base d)
                (hld_num_syncs d) (hld_stream d)
                (hld_covers_all_ranks d) (hld_stream_event_from_prev d)) eqn:Hstep;
      [| discriminate].
    apply host_bank_step_ok_iff in Hstep
      as [HB [Hbank [Hep [Hsync [Hcov Hstr]]]]].
    destruct (IH (host_bank_step_advance st (hld_epoch_base d) (hld_num_syncs d) (hld_stream d))
                 Hok)
      as [Hitem [Hhead Hadj]].
    cbn [host_bank_step_advance hps_num_banks hps_call_idx hps_next_epoch hps_last_stream]
      in Hitem, Hhead, Hadj.
    split; [| split].
    + intros i Hi. cbn [length] in Hi.
      destruct i as [|j].
      * cbn [nth]. replace (hps_call_idx st + 0) with (hps_call_idx st) by lia.
        repeat split; assumption.
      * cbn [nth].
        destruct (Hitem j ltac:(lia)) as [Hb [Hs Hc]].
        replace (hps_call_idx st + S j) with (S (hps_call_idx st) + j) by lia.
        repeat split; assumption.
    + intros _. cbn [nth]. split; [exact Hep | exact Hstr].
    + intros i Hi. cbn [length] in Hi.
      destruct i as [|j].
      * cbn [nth].
        destruct (Hhead ltac:(lia)) as [Hep0 Hstr0].
        split; [exact Hep0 |].
        destruct Hstr0 as [Hcontra | [Heq | Hev]].
        -- discriminate.
        -- left. symmetry. exact Heq.
        -- right. exact Hev.
      * cbn [nth]. apply Hadj. lia.
Qed.

Theorem host_stream_plan_ok_sound :
  forall W B plan,
    1 <= W ->
    host_stream_plan_ok B plan = true ->
    2 <= B /\
    (forall k, k < length plan ->
       sc_bank (plan_trace plan k) = k mod B /\
       sc_bank (plan_trace plan k) < B) /\
    (forall k1 k2 ep1 ep2,
       k1 < k2 -> k2 < length plan ->
       call_epoch_in_range (plan_trace plan k1) ep1 ->
       call_epoch_in_range (plan_trace plan k2) ep2 ->
       ep1 < ep2) /\
    (forall k1 k2 r1 r2,
       k1 < k2 -> k2 < length plan ->
       sc_bank (plan_trace plan k1) = sc_bank (plan_trace plan k2) ->
       r1 < W -> r2 < W ->
       stream_hb W (plan_trace plan) (EvCopyOutRead k1 r1) (EvKernelWrite k2 r2)).
Proof.
  intros W B plan HW Hok.
  unfold host_stream_plan_ok in Hok.
  apply andb_true_iff in Hok as [HB Hfrom].
  apply Nat.leb_le in HB.
  destruct (host_stream_plan_ok_from_inv plan (host_pool_init B) Hfrom)
    as [Hitem [_ Hadj]].
  cbn [host_pool_init hps_num_banks hps_call_idx] in Hitem, Hadj.
  split; [| split; [| split]].
  - exact HB.
  - intros k Hk.
    unfold plan_trace, desc_to_stream_call; cbn [sc_bank].
    destruct (Hitem k Hk) as [Hb _].
    rewrite Nat.add_0_l in Hb. rewrite Hb.
    split; [reflexivity | apply Nat.mod_upper_bound; lia].
  - intros k1 k2 ep1 ep2 Hlt Hk2 Hep1 Hep2.
    eapply epoch_monotonic_no_aba; [| exact Hlt | exact Hep1 | exact Hep2].
    intros k Hk.
    unfold plan_trace, desc_to_stream_call; cbn [sc_epoch_base sc_num_syncs].
    destruct (Hadj k ltac:(lia)) as [Hmono _]. exact Hmono.
  - intros k1 k2 r1 r2 Hlt Hk2 Hsame Hr1 Hr2.
    destruct (Hitem k1 ltac:(lia)) as [Hb1 _].
    destruct (Hitem k2 ltac:(lia)) as [Hb2 _].
    rewrite Nat.add_0_l in Hb1, Hb2.
    eapply two_bank_same_bank_war_free with (B := B);
      [exact HW | exact HB | exact Hlt | exact Hb1 | exact Hb2 | exact Hsame
      | | | | exact Hr1 | exact Hr2].
    + intros k Hk.
      unfold plan_trace, desc_to_stream_call; cbn [sc_covers_all_ranks].
      destruct (Hitem k ltac:(lia)) as [_ [_ Hc]]. exact Hc.
    + intros k Hk.
      unfold plan_trace, desc_to_stream_call; cbn [sc_num_syncs].
      destruct (Hitem k ltac:(lia)) as [_ [Hs _]]. exact Hs.
    + intros k r Hk _.
      unfold plan_trace, desc_to_stream_call; cbn [sc_stream sc_stream_event_from_prev].
      destruct (Hadj k ltac:(lia)) as [_ Hord]. exact Hord.
Qed.

(** *** Executable Positive & Negative Checker Proofs ([vm_compute]) *)

Theorem host_stream_plan_accepts_valid_pingpong :
  host_stream_plan_ok 2
    [ mk_host_launch_desc 0 0 2 10 true false true;
      mk_host_launch_desc 1 2 1 10 true false true;
      mk_host_launch_desc 0 3 2 20 true true  true;
      mk_host_launch_desc 1 5 1 20 true false true ] = true.
Proof. vm_compute; reflexivity. Qed.

Theorem host_stream_plan_rejects_single_bank :
  host_stream_plan_ok 1
    [ mk_host_launch_desc 0 0 1 0 true false true;
      mk_host_launch_desc 0 1 1 0 true false true ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem host_stream_plan_rejects_unbridged_stream_switch :
  host_stream_plan_ok 2
    [ mk_host_launch_desc 0 0 1 0 true false true;
      mk_host_launch_desc 1 1 1 1 true false true;
      mk_host_launch_desc 0 2 1 1 true false true ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem host_stream_plan_rejects_missing_barrier :
  host_stream_plan_ok 2
    [ mk_host_launch_desc 0 0 1 0 true false true;
      mk_host_launch_desc 1 1 0 0 true false true;
      mk_host_launch_desc 0 1 1 0 true false true ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem host_stream_plan_rejects_epoch_reuse :
  host_stream_plan_ok 2
    [ mk_host_launch_desc 0 0 2 0 true false true;
      mk_host_launch_desc 1 1 1 0 true false true ] = false.
Proof. vm_compute; reflexivity. Qed.

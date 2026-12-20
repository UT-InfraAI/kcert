(** * CUDA-Graph-Replayable Per-CTA Disjoint Device-Resident Monotonic Epoch
      & 2-Bank Ping-Pong Reuse (Layer 1 — Kcert.Analyses, Stdlib-only, 0 TCB)

    Formalizes KCert's CUDA-Graph-replayable collective synchronization protocol
    where kernel scalar arguments are frozen at [torch.cuda.CUDAGraph] capture
    time, requiring epoch state to reside in GPU device memory:

    1. **Why per-CTA disjoint [dev_epoch[r][b]] ([0 <= b < blocks]) is required**:
       In a non-cooperative [SettleCta] multi-CTA collective ([blocks > 1]),
       CTA 0 can finish its exit barrier and advance its epoch BEFORE CTA 1
       even executes its prologue epoch load. A single shared device epoch cell
       has an intra-replay data race ([neg_shared_epoch_cta0_mutates_before_cta1_reads]).
       Giving each CTA [b < blocks] its own disjoint cell [dev_epoch[r][b]]
       eliminates intra-replay races without requiring a cooperative grid barrier.

    2. **Operational & Happens-Before Model** ([graph_event], [graph_hb_step],
       [graph_hb], [dev_epoch_at_replay]):
       - Intra-CTA [SettleCta] ([bar.sync 0]) order:
         [EvCtaReadEpoch k r b -> EvCtaWriteBank k r b -> EvCtaAllPeerSync k r b
          -> EvCtaReadBankCopyOut k r b -> EvCtaAdvanceEpoch k r b].
       - Cross-GPU per-CTA channel all-peer [.sys] barrier:
         [EvCtaAllPeerSync k r1 b -> EvCtaReadBankCopyOut k r2 b].
       - CUDA Graph kernel-node boundary on rank [r]:
         completion of all CTAs [b1 < blocks] at replay [k] happens-before
         start of all CTAs [b2 < blocks] at replay [S k]:
         [EvCtaAdvanceEpoch k r b1 -> EvCtaReadEpoch (S k) r b2].
       - 2-bank ping-pong staging: [bank_of_epoch stride ep = (ep / stride) mod 2].
       - Graph-exclusive channel/staging isolation ([slot_is_graph_exclusive = true])
         and explicit [u32] non-wrap bound ([ep_init + N * stride <= u32_cap]).

    3. **Core Soundness Theorems & Mechanized Negative Counterexamples**:
       - [graph_hb_irrefl]
       - [per_cta_epoch_value_at_replay]
       - [per_cta_epoch_no_intra_replay_race]
       - [graph_replay_two_bank_war_free]
       - [neg_shared_epoch_cta0_mutates_before_cta1_reads]
       - [neg_shared_eager_and_graph_slot_aba]
       - Executable plan checker [graph_epoch_plan_ok], soundness theorem
         [graph_epoch_plan_ok_sound], and [vm_compute] positive/negative controls.

    Strictly Layer 1 ([Kcert.Analyses], 0 TCB). 100% [Stdlib]-only and
    [Reals]-free. Zero hardware premises. Zero custom axioms. Zero [Admitted]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.
Open Scope nat_scope.

(** ** Part 1: Device Epoch State, 2-Bank Mapping & Replay Ranges *)

Definition dev_epoch_mem : Type := nat -> nat -> nat.

Definition dev_epoch_init (ep_init : nat) : dev_epoch_mem :=
  fun _ _ => ep_init.

Definition dev_epoch_upd (mem : dev_epoch_mem) (r b v : nat) : dev_epoch_mem :=
  fun r' b' => if (r' =? r) && (b' =? b) then v else mem r' b'.

(** Per-CTA epoch advance executed by CTA leader ([tid == 0]) after exit [bar.sync 0]. *)
Definition cta_advance_epoch (stride : nat) (mem : dev_epoch_mem) (r b : nat)
    : dev_epoch_mem :=
  dev_epoch_upd mem r b (mem r b + stride).

Lemma cta_advance_epoch_comm : forall stride mem r1 b1 r2 b2,
  (r1 <> r2 \/ b1 <> b2) ->
  forall r b,
    cta_advance_epoch stride (cta_advance_epoch stride mem r1 b1) r2 b2 r b =
    cta_advance_epoch stride (cta_advance_epoch stride mem r2 b2) r1 b1 r b.
Proof.
  intros stride mem r1 b1 r2 b2 Hneq r b.
  unfold cta_advance_epoch, dev_epoch_upd.
  destruct (Nat.eqb_spec r r2); destruct (Nat.eqb_spec b b2);
    destruct (Nat.eqb_spec r r1); destruct (Nat.eqb_spec b b1);
    subst; cbn;
    repeat match goal with
    | |- context [?x =? ?y] => destruct (Nat.eqb_spec x y); subst; cbn
    end;
    try reflexivity;
    try (destruct Hneq; contradiction).
Qed.

(** One full replay updates [dev_epoch[r][b]] by [+ stride] for every
    rank [r < W] and CTA [b < blocks]. *)
Definition replay_advance_ctas_on_rank (stride blocks r : nat) (mem : dev_epoch_mem)
    : dev_epoch_mem :=
  fold_left (fun m b => cta_advance_epoch stride m r b) (seq 0 blocks) mem.

Definition replay_advance_all (stride W blocks : nat) (mem : dev_epoch_mem)
    : dev_epoch_mem :=
  fold_left (fun m r => replay_advance_ctas_on_rank stride blocks r m) (seq 0 W) mem.

Fixpoint dev_epoch_at_replay (ep_init stride W blocks k : nat) : dev_epoch_mem :=
  match k with
  | 0 => dev_epoch_init ep_init
  | S k' => replay_advance_all stride W blocks (dev_epoch_at_replay ep_init stride W blocks k')
  end.

Lemma fold_cta_advance_seq : forall stride r start len mem r' b',
  fold_left (fun m b => cta_advance_epoch stride m r b) (seq start len) mem r' b' =
  if (r' =? r) && (start <=? b') && (b' <? start + len)
  then mem r' b' + stride
  else mem r' b'.
Proof.
  intros stride r start len. revert start.
  induction len as [|len IH]; intros start mem r' b'; cbn [seq fold_left].
  - destruct (r' =? r) eqn:Hr; cbn [andb]; [| reflexivity].
    destruct (start <=? b') eqn:Hlo; cbn [andb]; [| reflexivity].
    replace (b' <? start + 0) with false by (symmetry; apply Nat.ltb_ge; apply Nat.leb_le in Hlo; lia).
    reflexivity.
  - rewrite IH.
    unfold cta_advance_epoch, dev_epoch_upd.
    destruct (Nat.eqb_spec r' r); subst; cbn [andb]; [| reflexivity].
    destruct (Nat.leb_spec (S start) b'); destruct (Nat.ltb_spec b' (S start + len));
      destruct (Nat.leb_spec start b'); destruct (Nat.ltb_spec b' (start + S len));
      destruct (Nat.eqb_spec b' start); subst;
      cbn [andb]; try lia; reflexivity.
Qed.

Lemma fold_replay_advance_seq : forall stride blocks start len mem r' b',
  fold_left (fun m r => replay_advance_ctas_on_rank stride blocks r m) (seq start len) mem r' b' =
  if (start <=? r') && (r' <? start + len) && (b' <? blocks)
  then mem r' b' + stride
  else mem r' b'.
Proof.
  intros stride blocks start len. revert start.
  induction len as [|len IH]; intros start mem r' b'; cbn [seq fold_left].
  - destruct (start <=? r') eqn:Hlo; cbn [andb]; [| reflexivity].
    replace (r' <? start + 0) with false by (symmetry; apply Nat.ltb_ge; apply Nat.leb_le in Hlo; lia).
    reflexivity.
  - rewrite IH.
    unfold replay_advance_ctas_on_rank.
    rewrite fold_cta_advance_seq.
    replace (0 + blocks) with blocks by lia.
    destruct (Nat.leb_spec (S start) r'); destruct (Nat.ltb_spec r' (S start + len));
      destruct (Nat.leb_spec start r'); destruct (Nat.ltb_spec r' (start + S len));
      destruct (Nat.eqb_spec r' start); destruct (Nat.ltb_spec b' blocks); subst;
      cbn [andb Nat.leb]; try lia; reflexivity.
Qed.

Lemma replay_advance_all_spec : forall stride W blocks mem r b,
  replay_advance_all stride W blocks mem r b =
  if (r <? W) && (b <? blocks) then mem r b + stride else mem r b.
Proof.
  intros stride W blocks mem r b.
  unfold replay_advance_all.
  rewrite fold_replay_advance_seq.
  cbn [Nat.leb andb].
  replace (0 + W) with W by lia.
  reflexivity.
Qed.

(** 2-bank symmetric staging index computed from the CTA's device epoch. *)
Definition bank_of_epoch (stride ep : nat) : nat :=
  (ep / stride) mod 2.

Lemma bank_of_epoch_linear : forall stride ep_init k,
  1 <= stride ->
  bank_of_epoch stride (ep_init + k * stride) = (ep_init / stride + k) mod 2.
Proof.
  intros stride ep_init k Hs.
  unfold bank_of_epoch.
  rewrite Nat.div_add by lia.
  reflexivity.
Qed.

Lemma bank_of_epoch_eq_iff_mod2 : forall stride ep_init k1 k2,
  1 <= stride ->
  bank_of_epoch stride (ep_init + k1 * stride) =
  bank_of_epoch stride (ep_init + k2 * stride) <->
  k1 mod 2 = k2 mod 2.
Proof.
  intros stride ep_init k1 k2 Hs.
  rewrite !bank_of_epoch_linear by exact Hs.
  pose proof (Nat.div_mod (ep_init / stride) 2 ltac:(lia)) as Hq.
  pose proof (Nat.div_mod k1 2 ltac:(lia)) as H1.
  pose proof (Nat.div_mod k2 2 ltac:(lia)) as H2.
  pose proof (Nat.mod_upper_bound (ep_init / stride) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound k1 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound k2 2 ltac:(lia)).
  rewrite <- (Nat.Div0.add_mod_idemp_l (ep_init / stride) k1 2).
  rewrite <- (Nat.Div0.add_mod_idemp_r _ k1 2).
  rewrite <- (Nat.Div0.add_mod_idemp_l (ep_init / stride) k2 2).
  rewrite <- (Nat.Div0.add_mod_idemp_r _ k2 2).
  destruct ((ep_init / stride) mod 2) as [|[|?]]; try lia;
    destruct (k1 mod 2) as [|[|?]]; try lia;
    destruct (k2 mod 2) as [|[|?]]; try lia;
    cbn; split; intro Hmod; try reflexivity; discriminate.
Qed.

(** Sync signal epochs consumed by replay [k]:
    1-based offsets [1 .. stride] added to [ep_init + k * stride]. *)
Definition replay_epoch_in_range (ep_init stride k ep : nat) : Prop :=
  ep_init + k * stride < ep /\ ep <= ep_init + (S k) * stride.

(** Explicit graph-exclusive channel isolation & [u32] non-wrap contract. *)
Record graph_epoch_contract : Type := mk_graph_epoch_contract {
  gec_world_size : nat;
  gec_blocks : nat;
  gec_stride : nat;
  gec_max_replays : nat;
  gec_ep_init : nat;
  gec_u32_cap : nat;
  gec_slot_is_graph_exclusive : bool
}.

Definition graph_epoch_contract_ok (C : graph_epoch_contract) : Prop :=
  2 <= gec_world_size C /\
  1 <= gec_blocks C /\
  1 <= gec_stride C /\
  1 <= gec_max_replays C /\
  gec_ep_init C + gec_max_replays C * gec_stride C <= gec_u32_cap C /\
  gec_slot_is_graph_exclusive C = true.

(** ** Part 2: Event & Happens-Before Model ([graph_hb]) *)

Inductive graph_event : Type :=
| EvCtaReadEpoch (k r b : nat)
| EvCtaWriteBank (k r b : nat)
| EvCtaAllPeerSync (k r b : nat)
| EvCtaReadBankCopyOut (k r b : nat)
| EvCtaAdvanceEpoch (k r b : nat).

Definition gev_replay (e : graph_event) : nat :=
  match e with
  | EvCtaReadEpoch k _ _
  | EvCtaWriteBank k _ _
  | EvCtaAllPeerSync k _ _
  | EvCtaReadBankCopyOut k _ _
  | EvCtaAdvanceEpoch k _ _ => k
  end.

Definition gev_rank_id (e : graph_event) : nat :=
  match e with
  | EvCtaReadEpoch _ r _
  | EvCtaWriteBank _ r _
  | EvCtaAllPeerSync _ r _
  | EvCtaReadBankCopyOut _ r _
  | EvCtaAdvanceEpoch _ r _ => r
  end.

Definition gev_cta (e : graph_event) : nat :=
  match e with
  | EvCtaReadEpoch _ _ b
  | EvCtaWriteBank _ _ b
  | EvCtaAllPeerSync _ _ b
  | EvCtaReadBankCopyOut _ _ b
  | EvCtaAdvanceEpoch _ _ b => b
  end.

Definition gev_phase (e : graph_event) : nat :=
  match e with
  | EvCtaReadEpoch _ _ _ => 0
  | EvCtaWriteBank _ _ _ => 1
  | EvCtaAllPeerSync _ _ _ => 2
  | EvCtaReadBankCopyOut _ _ _ => 3
  | EvCtaAdvanceEpoch _ _ _ => 4
  end.

Definition gev_order_rank (e : graph_event) : nat :=
  5 * gev_replay e + gev_phase e.

(** Direct happens-before edges in a non-cooperative [SettleCta] CUDA Graph replay:
    - Intra-CTA [bar.sync 0] order within CTA [b] on rank [r] at replay [k].
    - Cross-GPU per-CTA channel all-peer [.sys] barrier on channel [b].
    - CUDA Graph kernel-node boundary on rank [r]: replay [k] completion of
      every CTA [b1 < blocks] happens-before replay [S k] start of every CTA
      [b2 < blocks].
    Crucially, there is NO intra-replay cross-CTA barrier (no [SettleGrid]). *)
Inductive graph_hb_step (W blocks : nat) : graph_event -> graph_event -> Prop :=
| GHB_ReadToWrite : forall k r b,
    r < W -> b < blocks ->
    graph_hb_step W blocks (EvCtaReadEpoch k r b) (EvCtaWriteBank k r b)
| GHB_WriteToSync : forall k r b,
    r < W -> b < blocks ->
    graph_hb_step W blocks (EvCtaWriteBank k r b) (EvCtaAllPeerSync k r b)
| GHB_SyncToReadBank : forall k r b,
    r < W -> b < blocks ->
    graph_hb_step W blocks (EvCtaAllPeerSync k r b) (EvCtaReadBankCopyOut k r b)
| GHB_ReadBankToAdvance : forall k r b,
    r < W -> b < blocks ->
    graph_hb_step W blocks (EvCtaReadBankCopyOut k r b) (EvCtaAdvanceEpoch k r b)
| GHB_AllPeerSync : forall k r1 r2 b,
    r1 < W -> r2 < W -> b < blocks ->
    graph_hb_step W blocks (EvCtaAllPeerSync k r1 b) (EvCtaReadBankCopyOut k r2 b)
| GHB_GraphNodeBoundary : forall k r b1 b2,
    r < W -> b1 < blocks -> b2 < blocks ->
    graph_hb_step W blocks (EvCtaAdvanceEpoch k r b1) (EvCtaReadEpoch (S k) r b2).

(** Transitive happens-before closure (non-empty paths of [graph_hb_step]). *)
Inductive graph_hb (W blocks : nat) : graph_event -> graph_event -> Prop :=
| GHBStep : forall e1 e2,
    graph_hb_step W blocks e1 e2 ->
    graph_hb W blocks e1 e2
| GHBTrans : forall e1 e2 e3,
    graph_hb W blocks e1 e2 ->
    graph_hb W blocks e2 e3 ->
    graph_hb W blocks e1 e3.

(** ** Part 3: Core Soundness Theorems *)

Lemma graph_hb_step_rank_lt : forall W blocks e1 e2,
  graph_hb_step W blocks e1 e2 ->
  gev_order_rank e1 < gev_order_rank e2.
Proof.
  intros W blocks e1 e2 Hstep.
  inversion Hstep; subst; unfold gev_order_rank, gev_replay, gev_phase; lia.
Qed.

Lemma graph_hb_rank_lt : forall W blocks e1 e2,
  graph_hb W blocks e1 e2 ->
  gev_order_rank e1 < gev_order_rank e2.
Proof.
  intros W blocks e1 e2 Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 _ IH1 _ IH2].
  - apply (graph_hb_step_rank_lt W blocks e1 e2 Hstep).
  - lia.
Qed.

Theorem graph_hb_irrefl : forall W blocks e,
  ~ graph_hb W blocks e e.
Proof.
  intros W blocks e Hhb.
  pose proof (graph_hb_rank_lt W blocks e e Hhb). lia.
Qed.

Lemma graph_hb_preserve : forall W blocks (P : graph_event -> Prop) e1 e2,
  (forall a b, P a -> graph_hb_step W blocks a b -> P b) ->
  P e1 ->
  graph_hb W blocks e1 e2 ->
  P e2.
Proof.
  intros W blocks P e1 e2 Hpres HP Hhb.
  induction Hhb as [a b Hstep | a b c _ IH1 _ IH2].
  - exact (Hpres a b HP Hstep).
  - exact (IH2 (IH1 HP)).
Qed.

Lemma dev_epoch_at_replay_exact : forall ep_init stride W blocks k r b,
  r < W -> b < blocks ->
  dev_epoch_at_replay ep_init stride W blocks k r b = ep_init + k * stride.
Proof.
  intros ep_init stride W blocks k.
  induction k as [|k IH]; intros r b Hr Hb; cbn [dev_epoch_at_replay].
  - unfold dev_epoch_init. lia.
  - rewrite replay_advance_all_spec.
    replace (r <? W) with true by (symmetry; apply Nat.ltb_lt; exact Hr).
    replace (b <? blocks) with true by (symmetry; apply Nat.ltb_lt; exact Hb).
    cbn [andb]. rewrite IH by assumption. lia.
Qed.

(** Core Theorem 1: Per-CTA device epoch exactness, cross-rank & cross-CTA
    agreement, strict anti-ABA monotonicity, and [u32] non-overflow. *)
Theorem per_cta_epoch_value_at_replay :
  forall ep_init stride W blocks N u32_cap,
    1 <= stride ->
    ep_init + N * stride <= u32_cap ->
    (* 1. Exact epoch value and strict u32 non-overflow at every replay k < N *)
    (forall k r b,
       k < N -> r < W -> b < blocks ->
       dev_epoch_at_replay ep_init stride W blocks k r b = ep_init + k * stride /\
       dev_epoch_at_replay ep_init stride W blocks k r b < u32_cap) /\
    (* 2. Cross-rank and cross-CTA epoch agreement at every replay k < N *)
    (forall k r1 r2 b1 b2,
       k < N -> r1 < W -> r2 < W -> b1 < blocks -> b2 < blocks ->
       dev_epoch_at_replay ep_init stride W blocks k r1 b1 =
       dev_epoch_at_replay ep_init stride W blocks k r2 b2) /\
    (* 3. Strict per-channel anti-ABA monotonicity & consumed epoch u32 bound *)
    (forall k1 k2 ep1 ep2,
       k1 < k2 -> k2 < N ->
       replay_epoch_in_range ep_init stride k1 ep1 ->
       replay_epoch_in_range ep_init stride k2 ep2 ->
       ep1 < ep2 /\ ep2 <= u32_cap).
Proof.
  intros ep_init stride W blocks N u32_cap Hstride Hcap.
  split; [| split].
  - intros k r b Hk Hr Hb.
    rewrite dev_epoch_at_replay_exact by assumption.
    split; [reflexivity | nia].
  - intros k r1 r2 b1 b2 Hk Hr1 Hr2 Hb1 Hb2.
    rewrite !dev_epoch_at_replay_exact by assumption.
    reflexivity.
  - intros k1 k2 ep1 ep2 Hlt Hk2 [H1lo H1hi] [H2lo H2hi].
    split; nia.
Qed.

(** Disjoint per-CTA device epoch cell addressing [(rank, cta)]. *)
Definition per_cta_epoch_addr (r b : nat) : nat * nat := (r, b).

(** Core Theorem 2: Per-CTA device epoch cells are race-free within every replay
    (disjoint addresses for [b1 <> b2], intra-CTA [graph_hb] for [b1 = b2]) and
    strictly ordered across replays via the CUDA Graph kernel-node boundary. *)
Theorem per_cta_epoch_no_intra_replay_race :
  forall W blocks k r b1 b2,
    r < W -> b1 < blocks -> b2 < blocks ->
    (b1 <> b2 -> per_cta_epoch_addr r b1 <> per_cta_epoch_addr r b2) /\
    (b1 = b2 -> graph_hb W blocks (EvCtaReadEpoch k r b1) (EvCtaAdvanceEpoch k r b2)) /\
    graph_hb W blocks (EvCtaAdvanceEpoch k r b1) (EvCtaReadEpoch (S k) r b2).
Proof.
  intros W blocks k r b1 b2 Hr Hb1 Hb2.
  repeat split.
  - intros Hneq Heq. inversion Heq. contradiction.
  - intros ->.
    eapply GHBTrans; [apply GHBStep, GHB_ReadToWrite; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_WriteToSync; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_SyncToReadBank; assumption |].
    apply GHBStep, GHB_ReadBankToAdvance; assumption.
  - apply GHBStep, GHB_GraphNodeBoundary; assumption.
Qed.

(** Helper: advance along CUDA Graph kernel-node boundaries on the same rank [r]
    and CTA [b] for [d >= 1] replays. *)
Lemma graph_hb_advance_write_bank : forall W blocks r b m d,
  r < W -> b < blocks -> 1 <= d ->
  graph_hb W blocks (EvCtaWriteBank m r b) (EvCtaWriteBank (m + d) r b).
Proof.
  intros W blocks r b m d Hr Hb.
  induction d as [|d IH]; intro Hd; [lia |].
  destruct d as [|d'].
  - replace (m + 1) with (S m) by lia.
    eapply GHBTrans; [apply GHBStep, GHB_WriteToSync; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_SyncToReadBank; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_ReadBankToAdvance; assumption |].
    eapply GHBTrans; [apply GHBStep; eapply GHB_GraphNodeBoundary; [exact Hr | exact Hb | exact Hb] |].
    apply GHBStep, GHB_ReadToWrite; assumption.
  - assert (Hprev : graph_hb W blocks (EvCtaWriteBank m r b) (EvCtaWriteBank (m + S d') r b))
      by (apply IH; lia).
    replace (m + S (S d')) with (S (m + S d')) by lia.
    eapply GHBTrans; [exact Hprev |].
    eapply GHBTrans; [apply GHBStep, GHB_WriteToSync; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_SyncToReadBank; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_ReadBankToAdvance; assumption |].
    eapply GHBTrans; [apply GHBStep; eapply GHB_GraphNodeBoundary; [exact Hr | exact Hb | exact Hb] |].
    apply GHBStep, GHB_ReadToWrite; assumption.
Qed.

Lemma lt_same_mod2_add2_le : forall a b,
  a < b -> a mod 2 = b mod 2 -> S (S a) <= b.
Proof.
  intros a b Hlt Hmod.
  pose proof (Nat.div_mod a 2 ltac:(lia)) as Ha.
  pose proof (Nat.div_mod b 2 ltac:(lia)) as Hb.
  nia.
Qed.

(** Core Theorem 3: 2-bank ping-pong WAR-freedom across arbitrary CUDA Graph replays.
    For [k1 < k2 < N] with [bank(k1) = bank(k2)], [graph_hb] orders every rank [r1]
    and CTA [b1]'s Phase 1 read/copy-out of bank [k1 mod 2] strictly BEFORE every
    rank [r2] and CTA [b2]'s Phase 0 write to bank [k2 mod 2] at replay [k2]. *)
Theorem graph_replay_two_bank_war_free :
  forall W blocks stride ep_init N k1 k2 r1 r2 b1 b2,
    1 <= W ->
    1 <= blocks ->
    1 <= stride ->
    k1 < k2 ->
    k2 < N ->
    bank_of_epoch stride (ep_init + k1 * stride) =
    bank_of_epoch stride (ep_init + k2 * stride) ->
    r1 < W -> r2 < W ->
    b1 < blocks -> b2 < blocks ->
    graph_hb W blocks (EvCtaReadBankCopyOut k1 r1 b1) (EvCtaWriteBank k2 r2 b2).
Proof.
  intros W blocks stride ep_init N k1 k2 r1 r2 b1 b2 HW HB Hs Hlt Hk2 Hbank Hr1 Hr2 Hb1 Hb2.
  apply bank_of_epoch_eq_iff_mod2 in Hbank; [| exact Hs].
  assert (Hge2 : S (S k1) <= k2) by (apply lt_same_mod2_add2_le; assumption).
  (* Cross-GPU + cross-CTA 2-replay bridge via replay (S k1) on CTA b2:
       EvCtaReadBankCopyOut k1 r1 b1
       -> EvCtaAdvanceEpoch k1 r1 b1          (exit bar.sync 0 on r1, b1)
       -> EvCtaReadEpoch (S k1) r1 b2         (CUDA Graph kernel-node boundary on r1)
       -> EvCtaWriteBank (S k1) r1 b2         (intra-CTA bar.sync 0 on r1, b2)
       -> EvCtaAllPeerSync (S k1) r1 b2       (intra-CTA bar.sync 0 on r1, b2)
       -> EvCtaReadBankCopyOut (S k1) r2 b2   (all-peer .sys sync on CTA b2)
       -> EvCtaAdvanceEpoch (S k1) r2 b2      (exit bar.sync 0 on r2, b2)
       -> EvCtaReadEpoch (S (S k1)) r2 b2     (CUDA Graph kernel-node boundary on r2)
       -> EvCtaWriteBank (S (S k1)) r2 b2     (intra-CTA bar.sync 0 on r2, b2) *)
  assert (Hbridge : graph_hb W blocks
                      (EvCtaReadBankCopyOut k1 r1 b1)
                      (EvCtaWriteBank (S (S k1)) r2 b2)).
  { eapply GHBTrans; [apply GHBStep, GHB_ReadBankToAdvance; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_GraphNodeBoundary; [exact Hr1 | exact Hb1 | exact Hb2] |].
    eapply GHBTrans; [apply GHBStep, GHB_ReadToWrite; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_WriteToSync; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_AllPeerSync; [exact Hr1 | exact Hr2 | exact Hb2] |].
    eapply GHBTrans; [apply GHBStep, GHB_ReadBankToAdvance; assumption |].
    eapply GHBTrans; [apply GHBStep, GHB_GraphNodeBoundary; [exact Hr2 | exact Hb2 | exact Hb2] |].
    apply GHBStep, GHB_ReadToWrite; assumption. }
  destruct (Nat.eq_dec (S (S k1)) k2) as [<- | Hneq].
  - exact Hbridge.
  - eapply GHBTrans; [exact Hbridge |].
    replace k2 with (S (S k1) + (k2 - S (S k1))) by lia.
    apply graph_hb_advance_write_bank; [exact Hr2 | exact Hb2 | lia].
Qed.

(** ** Part 4: Mechanized Negative Counterexamples *)

(** Any [graph_hb] path staying within the same replay [k] preserves CTA index [b]
    because [SettleCta] collectives have no intra-replay cross-CTA barrier. *)
Lemma graph_hb_same_replay_preserves_cta : forall W blocks e1 e2,
  graph_hb W blocks e1 e2 ->
  gev_replay e1 = gev_replay e2 ->
  gev_cta e1 = gev_cta e2.
Proof.
  intros W blocks e1 e2 Hhb Hrep.
  set (k0 := gev_replay e1).
  set (b0 := gev_cta e1).
  set (P := fun e => k0 <= gev_replay e /\ (gev_replay e = k0 -> gev_cta e = b0)).
  assert (HP : P e2).
  { eapply (graph_hb_preserve W blocks P e1); [| | exact Hhb].
    - intros a b [Ha_lo Ha_cta] Hstep.
      unfold P in *; destruct Hstep; cbn [gev_replay gev_cta] in *;
        (split; [lia | intro Hk'; try lia; apply Ha_cta; lia]).
    - unfold P. split; [lia | intros _; reflexivity]. }
  destruct HP as [_ Hfin].
  symmetry. apply Hfin. symmetry. exact Hrep.
Qed.

(** Negative Counterexample 1: If [blocks >= 2] share a SINGLE device epoch cell
    ([shared_epoch_addr r _ = r]) without [SettleGrid], there is NO happens-before
    edge in either direction between CTA 0's [EvCtaAdvanceEpoch] and CTA 1's
    [EvCtaReadEpoch] in the SAME replay [k] (real intra-replay data race!). *)
Definition shared_epoch_addr (r _ : nat) : nat := r.

Theorem neg_shared_epoch_cta0_mutates_before_cta1_reads :
  forall W blocks k r,
    2 <= blocks ->
    r < W ->
    shared_epoch_addr r 0 = shared_epoch_addr r 1 /\
    ~ graph_hb W blocks (EvCtaReadEpoch k r 1) (EvCtaAdvanceEpoch k r 0) /\
    ~ graph_hb W blocks (EvCtaAdvanceEpoch k r 0) (EvCtaReadEpoch k r 1).
Proof.
  intros W blocks k r HB Hr.
  repeat split.
  - intros Hhb.
    pose proof (graph_hb_same_replay_preserves_cta W blocks _ _ Hhb eq_refl) as Hcta.
    cbn [gev_cta] in Hcta. discriminate.
  - intros Hhb.
    pose proof (graph_hb_same_replay_preserves_cta W blocks _ _ Hhb eq_refl) as Hcta.
    cbn [gev_cta] in Hcta. discriminate.
Qed.

(** Negative Counterexample 2: Interleaving an uncoordinated eager host launch
    on a non-exclusive signal slot breaks strict per-slot epoch monotonicity
    (ABA hazard: either eager epoch [<=] previous graph epoch, or eager epoch
    [>=] next graph epoch; for [stride = 1], NO eager epoch can preserve strict
    monotonicity between consecutive replays!). *)
Definition slot_epochs_strictly_mono (eps : list nat) : Prop :=
  forall i j, i < j -> j < length eps -> nth i eps 0 < nth j eps 0.

Theorem neg_shared_eager_and_graph_slot_aba :
  (forall ep_g0 stride eager_ep,
     (eager_ep <= ep_g0 \/ ep_g0 + stride <= eager_ep) ->
     ~ slot_epochs_strictly_mono [ep_g0; eager_ep; ep_g0 + stride]) /\
  (forall ep_g0 eager_ep,
     ~ slot_epochs_strictly_mono [ep_g0; eager_ep; ep_g0 + 1]).
Proof.
  split.
  - intros ep_g0 stride eager_ep [Hlo | Hhi] Hmono.
    + specialize (Hmono 0 1 ltac:(lia) ltac:(cbn; lia)). cbn in Hmono. lia.
    + specialize (Hmono 1 2 ltac:(lia) ltac:(cbn; lia)). cbn in Hmono. lia.
  - intros ep_g0 eager_ep Hmono.
    pose proof (Hmono 0 1 ltac:(lia) ltac:(cbn; lia)) as H01.
    pose proof (Hmono 1 2 ltac:(lia) ltac:(cbn; lia)) as H12.
    cbn in H01, H12. lia.
Qed.

(** ** Part 5: Executable Plan Checker & Soundness Theorem *)

Definition graph_epoch_plan_ok
    (W blocks stride max_replays u32_cap : nat)
    (exclusive_slot : bool) : bool :=
  (2 <=? W) &&
  (1 <=? blocks) &&
  (1 <=? stride) &&
  (1 <=? max_replays) &&
  (max_replays * stride <=? u32_cap) &&
  exclusive_slot.

Lemma graph_epoch_plan_ok_iff :
  forall W blocks stride max_replays u32_cap exclusive_slot,
    graph_epoch_plan_ok W blocks stride max_replays u32_cap exclusive_slot = true <->
    2 <= W /\
    1 <= blocks /\
    1 <= stride /\
    1 <= max_replays /\
    max_replays * stride <= u32_cap /\
    exclusive_slot = true.
Proof.
  intros W blocks stride max_replays u32_cap exclusive_slot.
  unfold graph_epoch_plan_ok.
  rewrite !andb_true_iff, !Nat.leb_le.
  tauto.
Qed.

Theorem graph_epoch_plan_ok_sound :
  forall W blocks stride max_replays u32_cap exclusive_slot,
    graph_epoch_plan_ok W blocks stride max_replays u32_cap exclusive_slot = true ->
    let C := mk_graph_epoch_contract W blocks stride max_replays 0 u32_cap exclusive_slot in
    graph_epoch_contract_ok C /\
    (forall k r b,
       k < max_replays -> r < W -> b < blocks ->
       dev_epoch_at_replay 0 stride W blocks k r b = k * stride /\
       dev_epoch_at_replay 0 stride W blocks k r b < u32_cap) /\
    (forall k1 k2 ep1 ep2,
       k1 < k2 -> k2 < max_replays ->
       replay_epoch_in_range 0 stride k1 ep1 ->
       replay_epoch_in_range 0 stride k2 ep2 ->
       ep1 < ep2 /\ ep2 <= u32_cap) /\
    (forall k r b1 b2,
       r < W -> b1 < blocks -> b2 < blocks ->
       (b1 <> b2 -> per_cta_epoch_addr r b1 <> per_cta_epoch_addr r b2) /\
       (b1 = b2 -> graph_hb W blocks (EvCtaReadEpoch k r b1) (EvCtaAdvanceEpoch k r b2)) /\
       graph_hb W blocks (EvCtaAdvanceEpoch k r b1) (EvCtaReadEpoch (S k) r b2)) /\
    (forall k1 k2 r1 r2 b1 b2,
       k1 < k2 -> k2 < max_replays ->
       bank_of_epoch stride (k1 * stride) = bank_of_epoch stride (k2 * stride) ->
       r1 < W -> r2 < W -> b1 < blocks -> b2 < blocks ->
       graph_hb W blocks (EvCtaReadBankCopyOut k1 r1 b1) (EvCtaWriteBank k2 r2 b2)).
Proof.
  intros W blocks stride max_replays u32_cap exclusive_slot Hok C.
  apply graph_epoch_plan_ok_iff in Hok as [HW [HB [Hs [HN [Hcap Hexcl]]]]].
  destruct (per_cta_epoch_value_at_replay 0 stride W blocks max_replays u32_cap Hs
              ltac:(lia)) as [Hval [_ Hmono]].
  split; [| split; [| split; [| split]]].
  - unfold graph_epoch_contract_ok, C; cbn. repeat split; try assumption; lia.
  - intros k r b Hk Hr Hb.
    destruct (Hval k r b Hk Hr Hb) as [Hv Hlt].
    cbn in Hv. split; assumption.
  - intros k1 k2 ep1 ep2 Hlt Hk2 H1 H2.
    apply (Hmono k1 k2 ep1 ep2 Hlt Hk2 H1 H2).
  - intros k r b1 b2 Hr Hb1 Hb2.
    apply (per_cta_epoch_no_intra_replay_race W blocks k r b1 b2 Hr Hb1 Hb2).
  - intros k1 k2 r1 r2 b1 b2 Hlt Hk2 Hbank Hr1 Hr2 Hb1 Hb2.
    eapply graph_replay_two_bank_war_free with (stride := stride) (ep_init := 0) (N := max_replays);
      [lia | exact HB | exact Hs | exact Hlt | exact Hk2 | exact Hbank
      | exact Hr1 | exact Hr2 | exact Hb1 | exact Hb2].
Qed.

(** *** Executable Positive & Negative Controls ([vm_compute]) *)

Theorem gep_pos_valid_accepted :
  graph_epoch_plan_ok 8 4 2 10 100 true = true.
Proof. vm_compute; reflexivity. Qed.

Theorem gep_neg_u32_wrap_rejected :
  graph_epoch_plan_ok 8 4 2 51 100 true = false.
Proof. vm_compute; reflexivity. Qed.

Theorem gep_neg_non_exclusive_slot_rejected :
  graph_epoch_plan_ok 8 4 2 10 100 false = false.
Proof. vm_compute; reflexivity. Qed.

Theorem gep_neg_zero_stride_rejected :
  graph_epoch_plan_ok 8 4 0 10 100 true = false.
Proof. vm_compute; reflexivity. Qed.

(** * Mode 2 Dual-Stream [(StreamComp, StreamComm)] Overlap & Async Work Handles
      (Layer 1 — Kcert.Analyses, Stdlib-only, 0 TCB)

    Formalizes KCert's physically faithful 2-tier buffer hierarchy for
    dual-stream chunked compute–communication overlap and async work handles
    ([async_op=True], [batch_isend_irecv]):

    1. **Tier 1 — Local per-rank [num_slots]-slot handoff ring
       [Y_local[c mod num_slots]] ([num_slots >= 2])**:
       Accessed ONLY on local rank [r] by [StreamComp] and [StreamComm],
       synchronized via CUDA events:
       - Producer -> Comm ([DsoProducerToComm]):
         * RAW-freedom:
           [EvCompWriteLocal c r -> EvRecordReady c r -> EvWaitReady c r -> EvCommReadLocal c r]
         * Local [num_slots]-slot WAR-freedom (backpressure):
           [EvCommReadLocal c r -> ... -> EvRecordDone c r -> EvWaitDone (c + num_slots) r -> EvCompWriteLocal (c + num_slots) r]
       - Comm -> Consumer ([DsoCommToConsumer], [async_op=True], [batch_isend_irecv]):
         * RAW-freedom:
           [EvCommWriteLocal c r -> EvRecordDone c r -> EvWaitDone c r -> EvCompReadLocal c r]
         * Local [num_slots]-slot WAR-freedom (backpressure):
           [EvCompReadLocal c r -> EvRecordReady (c + num_slots) r -> EvWaitReady (c + num_slots) r -> EvCommWriteLocal (c + num_slots) r]

    2. **Tier 2 — Symmetric cross-GPU staging banks [Stg_sym[c mod B]] ([B >= 2])**:
       Accessed EXCLUSIVELY on [StreamComm], which copies between
       [Y_local[c mod num_slots]] and [Stg_sym[c mod B]] and executes the
       all-peer [.sys] collective barrier on [StreamComm]. Cross-GPU
       [Stg_sym] WAR-freedom is discharged directly by embedding
       [HostStreamBankReuse.two_bank_pingpong_war_free] on [StreamComm]
       ([stream_hb_embeds_into_dso]). Crucially, [StreamComp] never reads or
       writes remote-writable symmetric staging banks directly.

    3. **Core Safety Theorems & Mechanized Negative Counterexamples**:
       - [dual_stream_producer_raw_and_war_free]
       - [dual_stream_consumer_raw_and_war_free]
       - [neg_dual_stream_missing_ready_event_race]
       - [neg_dual_stream_missing_done_wait_race]
       - [neg_dual_stream_missing_backpressure_war_race]
       - Executable plan checker [dual_stream_plan_ok], soundness theorem
         [dual_stream_plan_ok_sound], and executable negative proofs
         [dso_neg_missing_ready_rejected], [dso_neg_missing_done_rejected].

    Strictly Layer 1 ([Kcert.Analyses], 0 TCB). 100% [Reals]-free and
    [Stdlib]-only. Zero imports from [Kcert.Emit], [Flocq], or hardware
    premises. Zero custom axioms. Zero [Admitted]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Analyses.collective Require Import
  CollectiveProtocolLib HostStreamBankReuse.
Import ListNotations.
Open Scope nat_scope.

(** ** Part 1: Dual-Stream Operational Model & Projection to [StreamComm] *)

Inductive dso_direction : Type :=
  | DsoProducerToComm
  | DsoCommToConsumer.

Record dso_chunk_call : Type := mk_dso_chunk_call {
  dcc_local_slot : nat;
  dcc_sym_bank : nat;
  dcc_epoch_base : nat;
  dcc_num_syncs : nat;
  dcc_comp_stream : nat -> nat;
  dcc_comm_stream : nat -> nat;
  dcc_covers_all_ranks : bool;
  dcc_has_ready_event : bool;
  dcc_has_done_event : bool;
  dcc_comp_fifo_from_prev : bool;
  dcc_comm_fifo_from_prev : bool
}.

(** Projection of a dual-stream chunk call onto the [StreamComm] symmetric
    staging trace of [HostStreamBankReuse]. *)
Definition dso_to_comm_stream_call (d : dso_chunk_call) : stream_call :=
  mk_stream_call
    (dcc_sym_bank d)
    (dcc_epoch_base d)
    (dcc_num_syncs d)
    (dcc_comm_stream d)
    (dcc_covers_all_ranks d)
    (dcc_comm_fifo_from_prev d)
    true.

Definition dso_comm_trace (tr : nat -> dso_chunk_call) (c : nat) : stream_call :=
  dso_to_comm_stream_call (tr c).

(** ** Part 2: Dual-Stream Events & Happens-Before Relation *)

Inductive dso_event : Type :=
  | EvCompWriteLocal (c r : nat)
  | EvCompReadLocal (c r : nat)
  | EvCommReadLocal (c r : nat)
  | EvCommWriteLocal (c r : nat)
  | EvRecordReady (c r : nat)
  | EvWaitReady (c r : nat)
  | EvRecordDone (c r : nat)
  | EvWaitDone (c r : nat)
  | EvSymKernelWrite (c r : nat)
  | EvSymAllPeerBarrier (c r : nat)
  | EvSymCopyOutRead (c r : nat).

Definition embed_sym_event (e : stream_event) : dso_event :=
  match e with
  | EvKernelWrite k r => EvSymKernelWrite k r
  | EvAllPeerBarrier k r => EvSymAllPeerBarrier k r
  | EvCopyOutRead k r => EvSymCopyOutRead k r
  end.

(** Direct happens-before edges induced by:
    - [StreamComp] FIFO order and [StreamComm] FIFO order (with explicit
      cross-stream event bridges when stream IDs change),
    - explicit GPU event record/wait bridges ([EvRecordReady -> EvWaitReady],
      [EvRecordDone -> EvWaitDone]),
    - all-peer [.sys] collective barriers on [StreamComm].

    Parameter [num_slots] is the local handoff ring depth [S >= 2] for
    [Y_local[c mod num_slots]]. *)
Inductive dso_hb_step (dir : dso_direction) (W num_slots : nat)
    (tr : nat -> dso_chunk_call) : dso_event -> dso_event -> Prop :=
  (* Shared Tier-2 symmetric staging edges on [StreamComm] *)
  | DSO_SymKernelToBarrier : forall c r,
      r < W ->
      1 <= dcc_num_syncs (tr c) ->
      dso_hb_step dir W num_slots tr (EvSymKernelWrite c r) (EvSymAllPeerBarrier c r)
  | DSO_SymBarrierToCopyOut : forall c r,
      r < W ->
      1 <= dcc_num_syncs (tr c) ->
      dso_hb_step dir W num_slots tr (EvSymAllPeerBarrier c r) (EvSymCopyOutRead c r)
  | DSO_SymKernelToCopyOut : forall c r,
      r < W ->
      dso_hb_step dir W num_slots tr (EvSymKernelWrite c r) (EvSymCopyOutRead c r)
  | DSO_SymAllPeerBarrier : forall c r1 r2,
      r1 < W ->
      r2 < W ->
      1 <= dcc_num_syncs (tr c) ->
      dcc_covers_all_ranks (tr c) = true ->
      dso_hb_step dir W num_slots tr (EvSymAllPeerBarrier c r1) (EvSymCopyOutRead c r2)

  (* Producer -> Comm ([DsoProducerToComm]) edges *)
  | DSO_ProdWaitDoneToWrite : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvWaitDone c r) (EvCompWriteLocal c r)
  | DSO_ProdWriteToRecordReady : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvCompWriteLocal c r) (EvRecordReady c r)
  | DSO_ProdCompFifoNext : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      (dcc_comp_stream (tr c) r = dcc_comp_stream (tr (S c)) r \/
       dcc_comp_fifo_from_prev (tr (S c)) = true) ->
      dso_hb_step dir W num_slots tr (EvRecordReady c r) (EvWaitDone (S c) r)
  | DSO_ProdReadyEvent : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dcc_has_ready_event (tr c) = true ->
      dso_hb_step dir W num_slots tr (EvRecordReady c r) (EvWaitReady c r)
  | DSO_ProdWaitReadyToRead : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvWaitReady c r) (EvCommReadLocal c r)
  | DSO_ProdReadToSymWrite : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvCommReadLocal c r) (EvSymKernelWrite c r)
  | DSO_ProdSymCopyOutToRecordDone : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvSymCopyOutRead c r) (EvRecordDone c r)
  | DSO_ProdCommFifoNext : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      (dcc_comm_stream (tr c) r = dcc_comm_stream (tr (S c)) r \/
       dcc_comm_fifo_from_prev (tr (S c)) = true) ->
      dso_hb_step dir W num_slots tr (EvRecordDone c r) (EvWaitReady (S c) r)
  | DSO_ProdDoneEvent : forall c r,
      dir = DsoProducerToComm ->
      r < W ->
      dcc_has_done_event (tr c) = true ->
      dso_hb_step dir W num_slots tr (EvRecordDone c r) (EvWaitDone (c + num_slots) r)

  (* Comm -> Consumer ([DsoCommToConsumer]) edges *)
  | DSO_ConsSymCopyOutToWaitReady : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvSymCopyOutRead c r) (EvWaitReady c r)
  | DSO_ConsWaitReadyToWrite : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvWaitReady c r) (EvCommWriteLocal c r)
  | DSO_ConsWriteToRecordDone : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvCommWriteLocal c r) (EvRecordDone c r)
  | DSO_ConsCommFifoNext : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      (dcc_comm_stream (tr c) r = dcc_comm_stream (tr (S c)) r \/
       dcc_comm_fifo_from_prev (tr (S c)) = true) ->
      dso_hb_step dir W num_slots tr (EvRecordDone c r) (EvSymKernelWrite (S c) r)
  | DSO_ConsDoneEvent : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dcc_has_done_event (tr c) = true ->
      dso_hb_step dir W num_slots tr (EvRecordDone c r) (EvWaitDone c r)
  | DSO_ConsWaitDoneToRead : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvWaitDone c r) (EvCompReadLocal c r)
  | DSO_ConsReadToRecordReady : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dso_hb_step dir W num_slots tr (EvCompReadLocal c r) (EvRecordReady (c + num_slots) r)
  | DSO_ConsCompFifoNext : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      (dcc_comp_stream (tr c) r = dcc_comp_stream (tr (S c)) r \/
       dcc_comp_fifo_from_prev (tr (S c)) = true) ->
      dso_hb_step dir W num_slots tr (EvRecordReady (c + num_slots) r) (EvWaitDone (S c) r)
  | DSO_ConsReadyEvent : forall c r,
      dir = DsoCommToConsumer ->
      r < W ->
      dcc_has_ready_event (tr (c + num_slots)) = true ->
      dso_hb_step dir W num_slots tr (EvRecordReady (c + num_slots) r) (EvWaitReady (c + num_slots) r).

(** Transitive happens-before closure (non-empty paths of [dso_hb_step]). *)
Inductive dso_hb (dir : dso_direction) (W num_slots : nat)
    (tr : nat -> dso_chunk_call) : dso_event -> dso_event -> Prop :=
  | DSO_HBStep : forall e1 e2,
      dso_hb_step dir W num_slots tr e1 e2 ->
      dso_hb dir W num_slots tr e1 e2
  | DSO_HBTrans : forall e1 e2 e3,
      dso_hb dir W num_slots tr e1 e2 ->
      dso_hb dir W num_slots tr e2 e3 ->
      dso_hb dir W num_slots tr e1 e3.

(** ** Part 3: Acyclicity Ranks, First-Step & Invariant Preservation Lemmas *)

Definition dso_ev_rank (dir : dso_direction) (num_slots : nat) (e : dso_event) : nat :=
  match dir with
  | DsoProducerToComm =>
      match e with
      | EvWaitDone c _ => 10 * c + 0
      | EvCompWriteLocal c _ => 10 * c + 1
      | EvRecordReady c _ => 10 * c + 2
      | EvWaitReady c _ => 10 * c + 3
      | EvCommReadLocal c _ => 10 * c + 4
      | EvSymKernelWrite c _ => 10 * c + 5
      | EvSymAllPeerBarrier c _ => 10 * c + 6
      | EvSymCopyOutRead c _ => 10 * c + 7
      | EvRecordDone c _ => 10 * c + 8
      | EvCommWriteLocal c _ => 10 * c + 9
      | EvCompReadLocal c _ => 10 * c + 9
      end
  | DsoCommToConsumer =>
      match e with
      | EvSymKernelWrite c _ => 10 * c + 0
      | EvSymAllPeerBarrier c _ => 10 * c + 1
      | EvSymCopyOutRead c _ => 10 * c + 2
      | EvWaitReady c _ => 10 * c + 3
      | EvCommWriteLocal c _ => 10 * c + 4
      | EvRecordDone c _ => 10 * c + 5
      | EvWaitDone c _ => 10 * c + 6
      | EvCompReadLocal c _ => 10 * c + 7
      | EvRecordReady k _ => 10 * (k - num_slots) + 8
      | EvCompWriteLocal c _ => 10 * c + 9
      | EvCommReadLocal c _ => 10 * c + 9
      end
  end.

Lemma dso_hb_step_rank_lt : forall dir W num_slots tr e1 e2,
  1 <= num_slots ->
  dso_hb_step dir W num_slots tr e1 e2 ->
  dso_ev_rank dir num_slots e1 < dso_ev_rank dir num_slots e2.
Proof.
  intros dir W num_slots tr e1 e2 HS Hstep.
  destruct Hstep; subst;
    try (destruct dir; unfold dso_ev_rank; lia);
    unfold dso_ev_rank; lia.
Qed.

Lemma dso_hb_rank_lt : forall dir W num_slots tr e1 e2,
  1 <= num_slots ->
  dso_hb dir W num_slots tr e1 e2 ->
  dso_ev_rank dir num_slots e1 < dso_ev_rank dir num_slots e2.
Proof.
  intros dir W num_slots tr e1 e2 HS Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 _ IH1 _ IH2].
  - apply (dso_hb_step_rank_lt dir W num_slots tr e1 e2 HS Hstep).
  - lia.
Qed.

Lemma dso_hb_irrefl : forall dir W num_slots tr e,
  1 <= num_slots ->
  ~ dso_hb dir W num_slots tr e e.
Proof.
  intros dir W num_slots tr e HS Hhb.
  pose proof (dso_hb_rank_lt dir W num_slots tr e e HS Hhb). lia.
Qed.

Lemma dso_hb_first_step : forall dir W num_slots tr e1 e2,
  dso_hb dir W num_slots tr e1 e2 ->
  exists em,
    dso_hb_step dir W num_slots tr e1 em /\
    (em = e2 \/ dso_hb dir W num_slots tr em e2).
Proof.
  intros dir W num_slots tr e1 e2 Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 H1 IH1 H2 _].
  - exists e2. split; [exact Hstep | left; reflexivity].
  - destruct IH1 as [em [Hstep [-> | Hrest]]].
    + exists e2. split; [exact Hstep | right; exact H2].
    + exists em. split; [exact Hstep | right; eapply DSO_HBTrans; eassumption].
Qed.

Lemma dso_hb_preserve : forall dir W num_slots tr (P : dso_event -> Prop) e1 e2,
  (forall a b, P a -> dso_hb_step dir W num_slots tr a b -> P b) ->
  P e1 ->
  dso_hb dir W num_slots tr e1 e2 ->
  P e2.
Proof.
  intros dir W num_slots tr P e1 e2 Hpres HP Hhb.
  induction Hhb as [a b Hstep | a b c _ IH1 _ IH2].
  - exact (Hpres a b HP Hstep).
  - exact (IH2 (IH1 HP)).
Qed.

(** ** Part 4: Embedding [HostStreamBankReuse.stream_hb] into [StreamComm] *)

Lemma stream_hb_step_embeds_into_dso : forall dir W num_slots tr e1 e2,
  stream_hb_step W (dso_comm_trace tr) e1 e2 ->
  dso_hb dir W num_slots tr (embed_sym_event e1) (embed_sym_event e2).
Proof.
  intros dir W num_slots tr e1 e2 Hstep.
  destruct Hstep as [k r Hr Hsync | k r Hr Hsync | k r Hr | k r Hr Hord | k r1 r2 Hr1 Hr2 Hsync Hcov];
    cbn [embed_sym_event].
  - apply DSO_HBStep, DSO_SymKernelToBarrier; assumption.
  - apply DSO_HBStep, DSO_SymBarrierToCopyOut; assumption.
  - apply DSO_HBStep, DSO_SymKernelToCopyOut; assumption.
  - unfold dso_comm_trace, dso_to_comm_stream_call in Hord.
    cbn [sc_stream sc_stream_event_from_prev] in Hord.
    destruct dir.
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ProdSymCopyOutToRecordDone; [reflexivity | exact Hr].
      * eapply DSO_HBTrans.
        -- apply DSO_HBStep, DSO_ProdCommFifoNext; [reflexivity | exact Hr | exact Hord].
        -- eapply DSO_HBTrans.
           ++ apply DSO_HBStep, DSO_ProdWaitReadyToRead; [reflexivity | exact Hr].
           ++ apply DSO_HBStep, DSO_ProdReadToSymWrite; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ConsSymCopyOutToWaitReady; [reflexivity | exact Hr].
      * eapply DSO_HBTrans.
        -- apply DSO_HBStep, DSO_ConsWaitReadyToWrite; [reflexivity | exact Hr].
        -- eapply DSO_HBTrans.
           ++ apply DSO_HBStep, DSO_ConsWriteToRecordDone; [reflexivity | exact Hr].
           ++ apply DSO_HBStep, DSO_ConsCommFifoNext; [reflexivity | exact Hr | exact Hord].
  - apply DSO_HBStep, DSO_SymAllPeerBarrier; assumption.
Qed.

Lemma stream_hb_embeds_into_dso : forall dir W num_slots tr e1 e2,
  stream_hb W (dso_comm_trace tr) e1 e2 ->
  dso_hb dir W num_slots tr (embed_sym_event e1) (embed_sym_event e2).
Proof.
  intros dir W num_slots tr e1 e2 Hhb.
  induction Hhb as [e1 e2 Hstep | e1 e2 e3 _ IH1 _ IH2].
  - apply stream_hb_step_embeds_into_dso. exact Hstep.
  - eapply DSO_HBTrans; [exact IH1 | exact IH2].
Qed.

(** ** Part 5: Main RAW-Freedom & 2-Tier WAR-Freedom Theorems *)

Lemma prod_comp_advance_write : forall W num_slots tr r m d,
  r < W ->
  (forall c, m <= c < m + d ->
     dcc_comp_stream (tr c) r = dcc_comp_stream (tr (S c)) r \/
     dcc_comp_fifo_from_prev (tr (S c)) = true) ->
  1 <= d ->
  dso_hb DsoProducerToComm W num_slots tr
    (EvCompWriteLocal m r) (EvCompWriteLocal (m + d) r).
Proof.
  intros W num_slots tr r m d Hr.
  induction d as [|d IH]; intros Hord Hd; [lia |].
  destruct d as [|d'].
  - replace (m + 1) with (S m) by lia.
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ProdWriteToRecordReady; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ProdCompFifoNext; [reflexivity | exact Hr | apply Hord; lia].
      * apply DSO_HBStep, DSO_ProdWaitDoneToWrite; [reflexivity | exact Hr].
  - assert (Hprev : dso_hb DsoProducerToComm W num_slots tr
                      (EvCompWriteLocal m r) (EvCompWriteLocal (m + S d') r)).
    { apply IH; [| lia]. intros c Hc. apply Hord. lia. }
    replace (m + S (S d')) with (S (m + S d')) by lia.
    eapply DSO_HBTrans; [exact Hprev |].
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ProdWriteToRecordReady; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ProdCompFifoNext; [reflexivity | exact Hr | apply Hord; lia].
      * apply DSO_HBStep, DSO_ProdWaitDoneToWrite; [reflexivity | exact Hr].
Qed.

Theorem dual_stream_producer_raw_and_war_free :
  forall W num_slots B tr,
    1 <= W ->
    2 <= num_slots ->
    2 <= B ->
    (forall c, dcc_has_ready_event (tr c) = true) ->
    (forall c, dcc_has_done_event (tr c) = true) ->
    (forall c, dcc_covers_all_ranks (tr c) = true) ->
    (forall c, 1 <= dcc_num_syncs (tr c)) ->
    (forall c r, r < W ->
       dcc_comp_stream (tr c) r = dcc_comp_stream (tr (S c)) r \/
       dcc_comp_fifo_from_prev (tr (S c)) = true) ->
    (forall c r, r < W ->
       dcc_comm_stream (tr c) r = dcc_comm_stream (tr (S c)) r \/
       dcc_comm_fifo_from_prev (tr (S c)) = true) ->
    (* 1. RAW-freedom on Tier-1 local handoff slot Y_local[c mod num_slots] *)
    (forall c r, r < W ->
       dso_hb DsoProducerToComm W num_slots tr
         (EvCompWriteLocal c r) (EvCommReadLocal c r)) /\
    (* 2. Local WAR-freedom on Tier-1 local handoff ring Y_local[c mod num_slots] *)
    (forall c1 c2 r,
       c1 < c2 -> c1 mod num_slots = c2 mod num_slots -> r < W ->
       dso_hb DsoProducerToComm W num_slots tr
         (EvCommReadLocal c1 r) (EvCompWriteLocal c2 r)) /\
    (* 3. Cross-GPU WAR-freedom on Tier-2 symmetric staging Stg_sym[c mod B] *)
    (forall c1 c2 r1 r2,
       c1 < c2 -> c1 mod B = c2 mod B -> r1 < W -> r2 < W ->
       dso_hb DsoProducerToComm W num_slots tr
         (EvSymCopyOutRead c1 r1) (EvSymKernelWrite c2 r2)).
Proof.
  intros W num_slots B tr HW HS HB Hready Hdone Hcov Hsync Hcomp Hcomm.
  repeat split.
  - (* 1. RAW-freedom *)
    intros c r Hr.
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ProdWriteToRecordReady; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ProdReadyEvent; [reflexivity | exact Hr | apply Hready].
      * apply DSO_HBStep, DSO_ProdWaitReadyToRead; [reflexivity | exact Hr].
  - (* 2. Local S-slot WAR-freedom *)
    intros c1 c2 r Hlt Hmod Hr.
    assert (Hgap : c1 + num_slots <= c2) by (apply lt_same_mod_add_le; lia).
    assert (Hbridge : dso_hb DsoProducerToComm W num_slots tr
                        (EvCommReadLocal c1 r) (EvCompWriteLocal (c1 + num_slots) r)).
    { eapply DSO_HBTrans.
      - apply DSO_HBStep, DSO_ProdReadToSymWrite; [reflexivity | exact Hr].
      - eapply DSO_HBTrans.
        + apply DSO_HBStep, DSO_SymKernelToCopyOut; exact Hr.
        + eapply DSO_HBTrans.
          * apply DSO_HBStep, DSO_ProdSymCopyOutToRecordDone; [reflexivity | exact Hr].
          * eapply DSO_HBTrans.
            -- apply DSO_HBStep, DSO_ProdDoneEvent; [reflexivity | exact Hr | apply Hdone].
            -- apply DSO_HBStep, DSO_ProdWaitDoneToWrite; [reflexivity | exact Hr]. }
    destruct (Nat.eq_dec (c1 + num_slots) c2) as [<- | Hneq].
    + exact Hbridge.
    + eapply DSO_HBTrans; [exact Hbridge |].
      replace c2 with ((c1 + num_slots) + (c2 - (c1 + num_slots))) by lia.
      apply prod_comp_advance_write; [exact Hr | | lia].
      intros c _. apply Hcomp. exact Hr.
  - (* 3. Cross-GPU B-bank Stg_sym WAR-freedom via HostStreamBankReuse *)
    intros c1 c2 r1 r2 Hlt Hmod Hr1 Hr2.
    change (EvSymCopyOutRead c1 r1) with (embed_sym_event (EvCopyOutRead c1 r1)).
    change (EvSymKernelWrite c2 r2) with (embed_sym_event (EvKernelWrite c2 r2)).
    apply stream_hb_embeds_into_dso.
    eapply two_bank_pingpong_war_free with (B := B);
      [exact HW | exact HB | exact Hlt | exact Hmod | | | | exact Hr1 | exact Hr2].
    + intros c _. apply Hcov.
    + intros c _. apply Hsync.
    + intros c r _ Hr. apply Hcomm. exact Hr.
Qed.

Lemma cons_comm_advance_write : forall W num_slots tr r m d,
  r < W ->
  (forall c, m <= c < m + d ->
     dcc_comm_stream (tr c) r = dcc_comm_stream (tr (S c)) r \/
     dcc_comm_fifo_from_prev (tr (S c)) = true) ->
  1 <= d ->
  dso_hb DsoCommToConsumer W num_slots tr
    (EvCommWriteLocal m r) (EvCommWriteLocal (m + d) r).
Proof.
  intros W num_slots tr r m d Hr.
  induction d as [|d IH]; intros Hord Hd; [lia |].
  destruct d as [|d'].
  - replace (m + 1) with (S m) by lia.
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ConsWriteToRecordDone; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ConsCommFifoNext; [reflexivity | exact Hr | apply Hord; lia].
      * eapply DSO_HBTrans.
        -- apply DSO_HBStep, DSO_SymKernelToCopyOut; exact Hr.
        -- eapply DSO_HBTrans.
           ++ apply DSO_HBStep, DSO_ConsSymCopyOutToWaitReady; [reflexivity | exact Hr].
           ++ apply DSO_HBStep, DSO_ConsWaitReadyToWrite; [reflexivity | exact Hr].
  - assert (Hprev : dso_hb DsoCommToConsumer W num_slots tr
                      (EvCommWriteLocal m r) (EvCommWriteLocal (m + S d') r)).
    { apply IH; [| lia]. intros c Hc. apply Hord. lia. }
    replace (m + S (S d')) with (S (m + S d')) by lia.
    eapply DSO_HBTrans; [exact Hprev |].
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ConsWriteToRecordDone; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ConsCommFifoNext; [reflexivity | exact Hr | apply Hord; lia].
      * eapply DSO_HBTrans.
        -- apply DSO_HBStep, DSO_SymKernelToCopyOut; exact Hr.
        -- eapply DSO_HBTrans.
           ++ apply DSO_HBStep, DSO_ConsSymCopyOutToWaitReady; [reflexivity | exact Hr].
           ++ apply DSO_HBStep, DSO_ConsWaitReadyToWrite; [reflexivity | exact Hr].
Qed.

Theorem dual_stream_consumer_raw_and_war_free :
  forall W num_slots B tr,
    1 <= W ->
    2 <= num_slots ->
    2 <= B ->
    (forall c, dcc_has_ready_event (tr c) = true) ->
    (forall c, dcc_has_done_event (tr c) = true) ->
    (forall c, dcc_covers_all_ranks (tr c) = true) ->
    (forall c, 1 <= dcc_num_syncs (tr c)) ->
    (forall c r, r < W ->
       dcc_comm_stream (tr c) r = dcc_comm_stream (tr (S c)) r \/
       dcc_comm_fifo_from_prev (tr (S c)) = true) ->
    (* 1. RAW-freedom on Tier-1 local handoff slot Y_local[c mod num_slots] *)
    (forall c r, r < W ->
       dso_hb DsoCommToConsumer W num_slots tr
         (EvCommWriteLocal c r) (EvCompReadLocal c r)) /\
    (* 2. Local WAR-freedom on Tier-1 local handoff ring Y_local[c mod num_slots] *)
    (forall c1 c2 r,
       c1 < c2 -> c1 mod num_slots = c2 mod num_slots -> r < W ->
       dso_hb DsoCommToConsumer W num_slots tr
         (EvCompReadLocal c1 r) (EvCommWriteLocal c2 r)) /\
    (* 3. Cross-GPU WAR-freedom on Tier-2 symmetric staging Stg_sym[c mod B] *)
    (forall c1 c2 r1 r2,
       c1 < c2 -> c1 mod B = c2 mod B -> r1 < W -> r2 < W ->
       dso_hb DsoCommToConsumer W num_slots tr
         (EvSymCopyOutRead c1 r1) (EvSymKernelWrite c2 r2)).
Proof.
  intros W num_slots B tr HW HS HB Hready Hdone Hcov Hsync Hcomm.
  repeat split.
  - (* 1. RAW-freedom *)
    intros c r Hr.
    eapply DSO_HBTrans.
    + apply DSO_HBStep, DSO_ConsWriteToRecordDone; [reflexivity | exact Hr].
    + eapply DSO_HBTrans.
      * apply DSO_HBStep, DSO_ConsDoneEvent; [reflexivity | exact Hr | apply Hdone].
      * apply DSO_HBStep, DSO_ConsWaitDoneToRead; [reflexivity | exact Hr].
  - (* 2. Local S-slot WAR-freedom *)
    intros c1 c2 r Hlt Hmod Hr.
    assert (Hgap : c1 + num_slots <= c2) by (apply lt_same_mod_add_le; lia).
    assert (Hbridge : dso_hb DsoCommToConsumer W num_slots tr
                        (EvCompReadLocal c1 r) (EvCommWriteLocal (c1 + num_slots) r)).
    { eapply DSO_HBTrans.
      - apply DSO_HBStep, DSO_ConsReadToRecordReady; [reflexivity | exact Hr].
      - eapply DSO_HBTrans.
        + apply DSO_HBStep, DSO_ConsReadyEvent; [reflexivity | exact Hr | apply Hready].
        + apply DSO_HBStep, DSO_ConsWaitReadyToWrite; [reflexivity | exact Hr]. }
    destruct (Nat.eq_dec (c1 + num_slots) c2) as [<- | Hneq].
    + exact Hbridge.
    + eapply DSO_HBTrans; [exact Hbridge |].
      replace c2 with ((c1 + num_slots) + (c2 - (c1 + num_slots))) by lia.
      apply cons_comm_advance_write; [exact Hr | | lia].
      intros c _. apply Hcomm. exact Hr.
  - (* 3. Cross-GPU B-bank Stg_sym WAR-freedom via HostStreamBankReuse *)
    intros c1 c2 r1 r2 Hlt Hmod Hr1 Hr2.
    change (EvSymCopyOutRead c1 r1) with (embed_sym_event (EvCopyOutRead c1 r1)).
    change (EvSymKernelWrite c2 r2) with (embed_sym_event (EvKernelWrite c2 r2)).
    apply stream_hb_embeds_into_dso.
    eapply two_bank_pingpong_war_free with (B := B);
      [exact HW | exact HB | exact Hlt | exact Hmod | | | | exact Hr1 | exact Hr2].
    + intros c _. apply Hcov.
    + intros c _. apply Hsync.
    + intros c r _ Hr. apply Hcomm. exact Hr.
Qed.

(** ** Part 6: Mechanized Negative Counterexamples (Same [dso_hb] Relation) *)

(** Counterexample 1: Omitting [EvWaitReady] ([dcc_has_ready_event = false])
    leaves [EvCompWriteLocal c 0] unordered with [EvCommReadLocal c 0]
    (RAW race on [Y_local[c mod num_slots]]). *)
Definition tr_missing_ready (c : nat) : dso_chunk_call :=
  mk_dso_chunk_call (c mod 2) (c mod 2) c 1
    (fun _ => 0) (fun _ => 1) true false true false false.

Theorem neg_dual_stream_missing_ready_event_race : forall c,
  ~ dso_hb DsoProducerToComm 2 2 tr_missing_ready
      (EvCompWriteLocal c 0) (EvCommReadLocal c 0).
Proof.
  intros c Hhb.
  destruct (dso_hb_first_step _ _ _ _ _ _ Hhb) as [em1 [Hstep1 [Heq1 | Hhb1]]].
  - inversion Hstep1; subst; discriminate.
  - inversion Hstep1; subst; try discriminate.
    destruct (dso_hb_first_step _ _ _ _ _ _ Hhb1) as [em2 [Hstep2 [Heq2 | Hhb2]]].
    + inversion Hstep2; subst; discriminate.
    + inversion Hstep2; subst; try discriminate.
      pose proof (dso_hb_rank_lt DsoProducerToComm 2 2 tr_missing_ready _ _
                    ltac:(lia) Hhb2) as Hlt.
      unfold dso_ev_rank in Hlt. lia.
Qed.

(** Counterexample 2: Omitting [EvWaitDone] ([dcc_has_done_event = false],
    e.g., reading output before [work.wait()]) leaves [EvCommWriteLocal c 0]
    unordered with [EvCompReadLocal c 0] (RAW race on [Y_local[c mod num_slots]]). *)
Definition tr_missing_done (c : nat) : dso_chunk_call :=
  mk_dso_chunk_call (c mod 2) (c mod 2) c 1
    (fun _ => 0) (fun _ => 1) true true false false false.

Theorem neg_dual_stream_missing_done_wait_race : forall c,
  ~ dso_hb DsoCommToConsumer 2 2 tr_missing_done
      (EvCommWriteLocal c 0) (EvCompReadLocal c 0).
Proof.
  intros c Hhb.
  destruct (dso_hb_first_step _ _ _ _ _ _ Hhb) as [em1 [Hstep1 [Heq1 | Hhb1]]].
  - inversion Hstep1; subst; discriminate.
  - inversion Hstep1; subst; try discriminate.
    destruct (dso_hb_first_step _ _ _ _ _ _ Hhb1) as [em2 [Hstep2 [Heq2 | Hhb2]]].
    + inversion Hstep2; subst; discriminate.
    + inversion Hstep2; subst; try discriminate.
      pose proof (dso_hb_rank_lt DsoCommToConsumer 2 2 tr_missing_done _ _
                    ltac:(lia) Hhb2) as Hlt.
      unfold dso_ev_rank in Hlt. lia.
Qed.

(** Counterexample 3 (bonus): Omitting [EvWaitDone] backpressure in
    [DsoProducerToComm] breaks local [num_slots]-slot WAR-freedom
    ([EvCommReadLocal 0 0] cannot reach [EvCompWriteLocal 2 0]). *)
Definition is_comm_event (e : dso_event) : Prop :=
  match e with
  | EvWaitReady _ _ | EvCommReadLocal _ _ | EvSymKernelWrite _ _
  | EvSymAllPeerBarrier _ _ | EvSymCopyOutRead _ _ | EvRecordDone _ _ => True
  | _ => False
  end.

Theorem neg_dual_stream_missing_backpressure_war_race :
  ~ dso_hb DsoProducerToComm 2 2 tr_missing_done
      (EvCommReadLocal 0 0) (EvCompWriteLocal 2 0).
Proof.
  intro Hhb.
  assert (Hcomm : is_comm_event (EvCompWriteLocal 2 0)).
  { eapply (dso_hb_preserve DsoProducerToComm 2 2 tr_missing_done is_comm_event
              (EvCommReadLocal 0 0)); [| exact I | exact Hhb].
    intros a b Ha Hstep.
    inversion Hstep; subst; try discriminate; cbn in *; try exact I; try contradiction. }
  exact Hcomm.
Qed.

(** ** Part 7: Executable Plan Checker & Soundness Theorem *)

Record dso_chunk_desc : Type := mk_dso_chunk_desc {
  dcd_local_slot : nat;
  dcd_sym_bank : nat;
  dcd_epoch_base : nat;
  dcd_num_syncs : nat;
  dcd_comp_stream : nat;
  dcd_comm_stream : nat;
  dcd_covers_all_ranks : bool;
  dcd_has_ready_event : bool;
  dcd_has_done_event : bool;
  dcd_comp_fifo_from_prev : bool;
  dcd_comm_fifo_from_prev : bool
}.

Definition default_dso_chunk_desc : dso_chunk_desc :=
  mk_dso_chunk_desc 0 0 0 0 0 0 false false false false false.

Definition dso_desc_to_call (d : dso_chunk_desc) : dso_chunk_call :=
  mk_dso_chunk_call
    (dcd_local_slot d)
    (dcd_sym_bank d)
    (dcd_epoch_base d)
    (dcd_num_syncs d)
    (fun _ => dcd_comp_stream d)
    (fun _ => dcd_comm_stream d)
    (dcd_covers_all_ranks d)
    (dcd_has_ready_event d)
    (dcd_has_done_event d)
    (dcd_comp_fifo_from_prev d)
    (dcd_comm_fifo_from_prev d).

Definition dso_plan_trace (plan : list dso_chunk_desc) (c : nat) : dso_chunk_call :=
  dso_desc_to_call (nth c plan default_dso_chunk_desc).

Record dso_plan_state : Type := mk_dso_plan_state {
  dps_num_slots : nat;
  dps_num_banks : nat;
  dps_chunk_idx : nat;
  dps_next_epoch : nat;
  dps_last_comp_stream : nat;
  dps_last_comm_stream : nat
}.

Definition dso_plan_init (num_slots num_banks : nat) : dso_plan_state :=
  mk_dso_plan_state num_slots num_banks 0 0 0 0.

Definition dso_step_ok (st : dso_plan_state) (d : dso_chunk_desc) : bool :=
  (2 <=? dps_num_slots st) &&
  (2 <=? dps_num_banks st) &&
  (dcd_local_slot d =? dps_chunk_idx st mod dps_num_slots st) &&
  (dcd_sym_bank d =? dps_chunk_idx st mod dps_num_banks st) &&
  (dps_next_epoch st <=? dcd_epoch_base d) &&
  (1 <=? dcd_num_syncs d) &&
  dcd_covers_all_ranks d &&
  dcd_has_ready_event d &&
  dcd_has_done_event d &&
  ((dps_chunk_idx st =? 0) ||
   (dcd_comp_stream d =? dps_last_comp_stream st) ||
   dcd_comp_fifo_from_prev d) &&
  ((dps_chunk_idx st =? 0) ||
   (dcd_comm_stream d =? dps_last_comm_stream st) ||
   dcd_comm_fifo_from_prev d).

Definition dso_step_advance (st : dso_plan_state) (d : dso_chunk_desc)
    : dso_plan_state :=
  mk_dso_plan_state
    (dps_num_slots st)
    (dps_num_banks st)
    (S (dps_chunk_idx st))
    (dcd_epoch_base d + dcd_num_syncs d)
    (dcd_comp_stream d)
    (dcd_comm_stream d).

Fixpoint dual_stream_plan_ok_from (st : dso_plan_state)
    (plan : list dso_chunk_desc) : bool :=
  match plan with
  | [] => true
  | d :: rest =>
      if dso_step_ok st d then
        dual_stream_plan_ok_from (dso_step_advance st d) rest
      else false
  end.

(** Executable plan checker for dual-stream chunk schedules.
    Note: [plan = []] (0 chunks) is vacuously race-free in
    [dual_stream_plan_ok_sound], while the CLI [fuse-generic-ir] enforces
    [1 <= length chunks] whenever a [dual_stream_plan] is supplied. *)
Definition dual_stream_plan_ok (num_slots num_banks : nat)
    (plan : list dso_chunk_desc) : bool :=
  (2 <=? num_slots) &&
  (2 <=? num_banks) &&
  dual_stream_plan_ok_from (dso_plan_init num_slots num_banks) plan.

Lemma dso_step_ok_iff : forall st d,
  dso_step_ok st d = true <->
  2 <= dps_num_slots st /\
  2 <= dps_num_banks st /\
  dcd_local_slot d = dps_chunk_idx st mod dps_num_slots st /\
  dcd_sym_bank d = dps_chunk_idx st mod dps_num_banks st /\
  dps_next_epoch st <= dcd_epoch_base d /\
  1 <= dcd_num_syncs d /\
  dcd_covers_all_ranks d = true /\
  dcd_has_ready_event d = true /\
  dcd_has_done_event d = true /\
  (dps_chunk_idx st = 0 \/
   dcd_comp_stream d = dps_last_comp_stream st \/
   dcd_comp_fifo_from_prev d = true) /\
  (dps_chunk_idx st = 0 \/
   dcd_comm_stream d = dps_last_comm_stream st \/
   dcd_comm_fifo_from_prev d = true).
Proof.
  intros st d. unfold dso_step_ok.
  rewrite !andb_true_iff, !orb_true_iff, !Nat.leb_le, !Nat.eqb_eq.
  tauto.
Qed.

Lemma dual_stream_plan_ok_from_inv : forall plan st,
  dual_stream_plan_ok_from st plan = true ->
  (forall i, i < length plan ->
     let d := nth i plan default_dso_chunk_desc in
     dcd_local_slot d = (dps_chunk_idx st + i) mod dps_num_slots st /\
     dcd_sym_bank d = (dps_chunk_idx st + i) mod dps_num_banks st /\
     1 <= dcd_num_syncs d /\
     dcd_covers_all_ranks d = true /\
     dcd_has_ready_event d = true /\
     dcd_has_done_event d = true) /\
  (0 < length plan ->
     let d0 := nth 0 plan default_dso_chunk_desc in
     dps_next_epoch st <= dcd_epoch_base d0 /\
     (dps_chunk_idx st = 0 \/
      dcd_comp_stream d0 = dps_last_comp_stream st \/
      dcd_comp_fifo_from_prev d0 = true) /\
     (dps_chunk_idx st = 0 \/
      dcd_comm_stream d0 = dps_last_comm_stream st \/
      dcd_comm_fifo_from_prev d0 = true)) /\
  (forall i, S i < length plan ->
     let di := nth i plan default_dso_chunk_desc in
     let dj := nth (S i) plan default_dso_chunk_desc in
     dcd_epoch_base di + dcd_num_syncs di <= dcd_epoch_base dj /\
     (dcd_comp_stream di = dcd_comp_stream dj \/ dcd_comp_fifo_from_prev dj = true) /\
     (dcd_comm_stream di = dcd_comm_stream dj \/ dcd_comm_fifo_from_prev dj = true)).
Proof.
  induction plan as [|d rest IH]; intros st Hok.
  - cbn [length]. repeat split; intros; lia.
  - cbn [dual_stream_plan_ok_from] in Hok.
    destruct (dso_step_ok st d) eqn:Hstep; [| discriminate].
    apply dso_step_ok_iff in Hstep
      as [HS [HB [Hslot [Hbank [Hep [Hsync [Hcov [Hrdy [Hdn [Hcomp Hcomm]]]]]]]]]].
    destruct (IH (dso_step_advance st d) Hok) as [Hitem [Hhead Hadj]].
    cbn [dso_step_advance dps_num_slots dps_num_banks dps_chunk_idx
         dps_next_epoch dps_last_comp_stream dps_last_comm_stream]
      in Hitem, Hhead, Hadj.
    split; [| split].
    + intros i Hi. cbn [length] in Hi.
      destruct i as [|j].
      * cbn [nth]. replace (dps_chunk_idx st + 0) with (dps_chunk_idx st) by lia.
        repeat split; assumption.
      * cbn [nth].
        destruct (Hitem j ltac:(lia)) as [Hsl [Hbk [Hsy [Hcv [Hrd Hdd]]]]].
        replace (dps_chunk_idx st + S j) with (S (dps_chunk_idx st) + j) by lia.
        repeat split; assumption.
    + intros _. cbn [nth]. repeat split; assumption.
    + intros i Hi. cbn [length] in Hi.
      destruct i as [|j].
      * cbn [nth].
        destruct (Hhead ltac:(lia)) as [Hep0 [Hcp0 Hcm0]].
        split; [exact Hep0 |].
        split.
        -- destruct Hcp0 as [Hcontra | [Heq | Hev]];
             [discriminate | left; symmetry; exact Heq | right; exact Hev].
        -- destruct Hcm0 as [Hcontra | [Heq | Hev]];
             [discriminate | left; symmetry; exact Heq | right; exact Hev].
      * cbn [nth]. apply Hadj. lia.
Qed.

Theorem dual_stream_plan_ok_sound :
  forall W num_slots B plan,
    1 <= W ->
    dual_stream_plan_ok num_slots B plan = true ->
    2 <= num_slots /\
    2 <= B /\
    (forall c, c < length plan ->
       dcc_local_slot (dso_plan_trace plan c) = c mod num_slots /\
       dcc_local_slot (dso_plan_trace plan c) < num_slots /\
       dcc_sym_bank (dso_plan_trace plan c) = c mod B /\
       dcc_sym_bank (dso_plan_trace plan c) < B) /\
    (* Anti-ABA monotonic epochs on StreamComm *)
    (forall c1 c2 ep1 ep2,
       c1 < c2 -> c2 < length plan ->
       call_epoch_in_range (dso_comm_trace (dso_plan_trace plan) c1) ep1 ->
       call_epoch_in_range (dso_comm_trace (dso_plan_trace plan) c2) ep2 ->
       ep1 < ep2) /\
    (* Producer -> Comm: RAW-free + Tier-1 local WAR-free + Tier-2 cross-GPU WAR-free *)
    (forall c r, c < length plan -> r < W ->
       dso_hb DsoProducerToComm W num_slots (dso_plan_trace plan)
         (EvCompWriteLocal c r) (EvCommReadLocal c r)) /\
    (forall c1 c2 r, c1 < c2 -> c2 < length plan ->
       c1 mod num_slots = c2 mod num_slots -> r < W ->
       dso_hb DsoProducerToComm W num_slots (dso_plan_trace plan)
         (EvCommReadLocal c1 r) (EvCompWriteLocal c2 r)) /\
    (forall c1 c2 r1 r2, c1 < c2 -> c2 < length plan ->
       c1 mod B = c2 mod B -> r1 < W -> r2 < W ->
       dso_hb DsoProducerToComm W num_slots (dso_plan_trace plan)
         (EvSymCopyOutRead c1 r1) (EvSymKernelWrite c2 r2)) /\
    (* Comm -> Consumer: RAW-free + Tier-1 local WAR-free + Tier-2 cross-GPU WAR-free *)
    (forall c r, c < length plan -> r < W ->
       dso_hb DsoCommToConsumer W num_slots (dso_plan_trace plan)
         (EvCommWriteLocal c r) (EvCompReadLocal c r)) /\
    (forall c1 c2 r, c1 < c2 -> c2 < length plan ->
       c1 mod num_slots = c2 mod num_slots -> r < W ->
       dso_hb DsoCommToConsumer W num_slots (dso_plan_trace plan)
         (EvCompReadLocal c1 r) (EvCommWriteLocal c2 r)) /\
    (forall c1 c2 r1 r2, c1 < c2 -> c2 < length plan ->
       c1 mod B = c2 mod B -> r1 < W -> r2 < W ->
       dso_hb DsoCommToConsumer W num_slots (dso_plan_trace plan)
         (EvSymCopyOutRead c1 r1) (EvSymKernelWrite c2 r2)).
Proof.
  intros W num_slots B plan HW Hok.
  unfold dual_stream_plan_ok in Hok.
  rewrite !andb_true_iff in Hok.
  destruct Hok as [[HS HB] Hfrom].
  apply Nat.leb_le in HS.
  apply Nat.leb_le in HB.
  destruct (dual_stream_plan_ok_from_inv plan (dso_plan_init num_slots B) Hfrom)
    as [Hitem [_ Hadj]].
  cbn [dso_plan_init dps_num_slots dps_num_banks dps_chunk_idx] in Hitem, Hadj.
  assert (Hsym_war : forall dir c1 c2 r1 r2,
    c1 < c2 -> c2 < length plan -> c1 mod B = c2 mod B -> r1 < W -> r2 < W ->
    dso_hb dir W num_slots (dso_plan_trace plan)
      (EvSymCopyOutRead c1 r1) (EvSymKernelWrite c2 r2)).
  { intros dir c1 c2 r1 r2 Hlt Hc2 Hmod Hr1 Hr2.
    change (EvSymCopyOutRead c1 r1) with (embed_sym_event (EvCopyOutRead c1 r1)).
    change (EvSymKernelWrite c2 r2) with (embed_sym_event (EvKernelWrite c2 r2)).
    apply stream_hb_embeds_into_dso.
    eapply two_bank_pingpong_war_free with (B := B);
      [exact HW | exact HB | exact Hlt | exact Hmod | | | | exact Hr1 | exact Hr2].
    - intros k Hk.
      unfold dso_comm_trace, dso_to_comm_stream_call, dso_plan_trace, dso_desc_to_call;
        cbn [sc_covers_all_ranks dcc_covers_all_ranks].
      destruct (Hitem k ltac:(lia)) as [_ [_ [_ [Hcov _]]]]. exact Hcov.
    - intros k Hk.
      unfold dso_comm_trace, dso_to_comm_stream_call, dso_plan_trace, dso_desc_to_call;
        cbn [sc_num_syncs dcc_num_syncs].
      destruct (Hitem k ltac:(lia)) as [_ [_ [Hsy _]]]. exact Hsy.
    - intros k r Hk _.
      unfold dso_comm_trace, dso_to_comm_stream_call, dso_plan_trace, dso_desc_to_call;
        cbn [sc_stream sc_stream_event_from_prev dcc_comm_stream dcc_comm_fifo_from_prev].
      destruct (Hadj k ltac:(lia)) as [_ [_ Hcm]]. exact Hcm. }
  split; [exact HS |].
  split; [exact HB |].
  split.
  - intros c Hc.
    unfold dso_plan_trace, dso_desc_to_call; cbn [dcc_local_slot dcc_sym_bank].
    destruct (Hitem c Hc) as [Hsl [Hbk _]].
    rewrite Nat.add_0_l in Hsl, Hbk. rewrite Hsl, Hbk.
    repeat split; try reflexivity; apply Nat.mod_upper_bound; lia.
  - split.
    + intros c1 c2 ep1 ep2 Hlt Hc2 Hep1 Hep2.
      eapply epoch_monotonic_no_aba; [| exact Hlt | exact Hep1 | exact Hep2].
      intros k Hk.
      unfold dso_comm_trace, dso_to_comm_stream_call, dso_plan_trace, dso_desc_to_call;
        cbn [sc_epoch_base sc_num_syncs dcc_epoch_base dcc_num_syncs].
      destruct (Hadj k ltac:(lia)) as [Hmono _]. exact Hmono.
    + split.
      * intros c r Hc Hr.
        destruct (Hitem c Hc) as [_ [_ [_ [_ [Hrd _]]]]].
        eapply DSO_HBTrans.
        -- apply DSO_HBStep, DSO_ProdWriteToRecordReady; [reflexivity | exact Hr].
        -- eapply DSO_HBTrans.
           ++ apply DSO_HBStep, DSO_ProdReadyEvent; [reflexivity | exact Hr | exact Hrd].
           ++ apply DSO_HBStep, DSO_ProdWaitReadyToRead; [reflexivity | exact Hr].
      * split.
        -- intros c1 c2 r Hlt Hc2 Hmod Hr.
           assert (Hgap : c1 + num_slots <= c2) by (apply lt_same_mod_add_le; lia).
           destruct (Hitem c1 ltac:(lia)) as [_ [_ [_ [_ [_ Hdn]]]]].
           assert (Hbridge : dso_hb DsoProducerToComm W num_slots (dso_plan_trace plan)
                               (EvCommReadLocal c1 r) (EvCompWriteLocal (c1 + num_slots) r)).
           { eapply DSO_HBTrans.
             - apply DSO_HBStep, DSO_ProdReadToSymWrite; [reflexivity | exact Hr].
             - eapply DSO_HBTrans.
               + apply DSO_HBStep, DSO_SymKernelToCopyOut; exact Hr.
               + eapply DSO_HBTrans.
                 * apply DSO_HBStep, DSO_ProdSymCopyOutToRecordDone; [reflexivity | exact Hr].
                 * eapply DSO_HBTrans.
                   -- apply DSO_HBStep, DSO_ProdDoneEvent; [reflexivity | exact Hr | exact Hdn].
                   -- apply DSO_HBStep, DSO_ProdWaitDoneToWrite; [reflexivity | exact Hr]. }
           destruct (Nat.eq_dec (c1 + num_slots) c2) as [<- | Hneq].
           ++ exact Hbridge.
           ++ eapply DSO_HBTrans; [exact Hbridge |].
              replace c2 with ((c1 + num_slots) + (c2 - (c1 + num_slots))) by lia.
              apply prod_comp_advance_write; [exact Hr | | lia].
              intros k Hk.
              unfold dso_plan_trace, dso_desc_to_call;
                cbn [dcc_comp_stream dcc_comp_fifo_from_prev].
              destruct (Hadj k ltac:(lia)) as [_ [Hcp _]]. exact Hcp.
        -- split.
           ++ intros c1 c2 r1 r2 Hlt Hc2 Hmod Hr1 Hr2.
              apply (Hsym_war DsoProducerToComm c1 c2 r1 r2 Hlt Hc2 Hmod Hr1 Hr2).
           ++ split.
              ** intros c r Hc Hr.
                 destruct (Hitem c Hc) as [_ [_ [_ [_ [_ Hdn]]]]].
                 eapply DSO_HBTrans.
                 --- apply DSO_HBStep, DSO_ConsWriteToRecordDone; [reflexivity | exact Hr].
                 --- eapply DSO_HBTrans.
                     +++ apply DSO_HBStep, DSO_ConsDoneEvent; [reflexivity | exact Hr | exact Hdn].
                     +++ apply DSO_HBStep, DSO_ConsWaitDoneToRead; [reflexivity | exact Hr].
              ** split.
                 --- intros c1 c2 r Hlt Hc2 Hmod Hr.
                     assert (Hgap : c1 + num_slots <= c2) by (apply lt_same_mod_add_le; lia).
                     destruct (Hitem (c1 + num_slots) ltac:(lia)) as [_ [_ [_ [_ [Hrd _]]]]].
                     assert (Hbridge : dso_hb DsoCommToConsumer W num_slots (dso_plan_trace plan)
                                         (EvCompReadLocal c1 r) (EvCommWriteLocal (c1 + num_slots) r)).
                     { eapply DSO_HBTrans.
                       - apply DSO_HBStep, DSO_ConsReadToRecordReady; [reflexivity | exact Hr].
                       - eapply DSO_HBTrans.
                         + apply DSO_HBStep, DSO_ConsReadyEvent; [reflexivity | exact Hr | exact Hrd].
                         + apply DSO_HBStep, DSO_ConsWaitReadyToWrite; [reflexivity | exact Hr]. }
                     destruct (Nat.eq_dec (c1 + num_slots) c2) as [<- | Hneq].
                     +++ exact Hbridge.
                     +++ eapply DSO_HBTrans; [exact Hbridge |].
                         replace c2 with ((c1 + num_slots) + (c2 - (c1 + num_slots))) by lia.
                         apply cons_comm_advance_write; [exact Hr | | lia].
                         intros k Hk.
                         unfold dso_plan_trace, dso_desc_to_call;
                           cbn [dcc_comm_stream dcc_comm_fifo_from_prev].
                         destruct (Hadj k ltac:(lia)) as [_ [_ Hcm]]. exact Hcm.
                 --- intros c1 c2 r1 r2 Hlt Hc2 Hmod Hr1 Hr2.
                     apply (Hsym_war DsoCommToConsumer c1 c2 r1 r2 Hlt Hc2 Hmod Hr1 Hr2).
Qed.

(** ** Part 8: Executable Positive & Negative Plan Checker Proofs ([vm_compute]) *)

Theorem dso_pos_valid_dual_stream_plan_accepted :
  dual_stream_plan_ok 2 2
    [ mk_dso_chunk_desc 0 0 0 1 10 20 true true true false false;
      mk_dso_chunk_desc 1 1 1 1 10 20 true true true false false;
      mk_dso_chunk_desc 0 0 2 1 10 20 true true true false false;
      mk_dso_chunk_desc 1 1 3 1 10 20 true true true false false ] = true.
Proof. vm_compute; reflexivity. Qed.

Theorem dso_neg_missing_ready_rejected :
  dual_stream_plan_ok 2 2
    [ mk_dso_chunk_desc 0 0 0 1 10 20 true false true false false;
      mk_dso_chunk_desc 1 1 1 1 10 20 true true  true false false ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem dso_neg_missing_done_rejected :
  dual_stream_plan_ok 2 2
    [ mk_dso_chunk_desc 0 0 0 1 10 20 true true false false false;
      mk_dso_chunk_desc 1 1 1 1 10 20 true true true  false false ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem dso_neg_single_slot_rejected :
  dual_stream_plan_ok 1 2
    [ mk_dso_chunk_desc 0 0 0 1 10 20 true true true false false;
      mk_dso_chunk_desc 0 1 1 1 10 20 true true true false false ] = false.
Proof. vm_compute; reflexivity. Qed.

Theorem dso_neg_single_bank_rejected :
  dual_stream_plan_ok 2 1
    [ mk_dso_chunk_desc 0 0 0 1 10 20 true true true false false;
      mk_dso_chunk_desc 1 0 1 1 10 20 true true true false false ] = false.
Proof. vm_compute; reflexivity. Qed.

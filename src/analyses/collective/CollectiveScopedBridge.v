(** * Collective Scoped Acquire/Release Bridge (Layer 1 Analysis)

    Closes Seam 3 between the axiomatic PTX scoped acquire/release byte-memory
    specification ([Kcert.Spec.machine.ScopedAcquireRelease]) and the coarse
    multi-GPU sync-point operational semantics ([Kcert.Spec.machine.CollectiveSyncModel]):

    1. Disjoint symmetric payload and signal byte addressing:
       - [payload_byte_addr S g off := Z.of_nat (sym_addr S g off)]
       - [signal_byte_addr W S C g ch := Z.of_nat (W * S + g * C + ch)]
       with injectivity and payload-signal disjointness proofs.
    2. Deterministic trace lowering ([lower_coarse_trace]) from coarse multi-GPU
       sync-point executions ([coarse_steps] / [cprog_steps]) into
       [ScopedAcquireRelease.scoped_event] traces where each GPU [g] runs as
       [gpu_agent g 0 0] ([st_gpu = N.of_nat g]).
    3. Cross-GPU scope soundness and impossibility:
       - [cross_gpu_sys_release_acquire_induces_scoped_sw]
       - [cross_gpu_non_sys_cannot_induce_scoped_sw]
       - [cross_gpu_hb_transitivity_visibility]
    4. Full [protocol_semantic_ok] lowered-trace theorem
       ([protocol_semantic_ok_scoped_trace_drf_ra]) proving WITHOUT any circular
       [scoped_hb] / handoff premise:
       - All signal operations are [ScopeSys],
       - Payload and signal regions are disjoint (zero payload/signal conflicts,
         zero signal/signal races, zero intra-GPU payload races),
       - Every cross-GPU [CSysAcquire] induces a morally-strong [ScopeSys]
         [scoped_sw] edge from its preceding [CSysRelease],
       - [scoped_causal_visibility] holds across all signal and payload reads,
       - [cross_gpu_payload_handoff_discipline] and global [drf_ra_race_free]
         are DERIVED directly from [protocol_semantic_ok P] + [cprog_steps] +
         [trace_channels_ok] (via [protocol_semantic_ok_cross_gpu_handoff]), and
       - Every remote read following an acquired [.sys] release after a peer
         write (with no intervening conflicting write) observes the exact value
         written by the peer.

    Strictly Rank 1 ([Kcert.Analyses]). Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.BinNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ReadFrom
  ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Analyses.staged Require Import ScopedAcquireReleaseTheory.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Payload and Signal Byte Addressing *)

Definition payload_byte_addr (S g off : nat) : Z :=
  Z.of_nat (sym_addr S g off).

Definition signal_byte_addr (W S C g ch : nat) : Z :=
  Z.of_nat (W * S + g * C + ch).

Lemma payload_byte_addr_nonneg : forall S g off,
  (0 <= payload_byte_addr S g off)%Z.
Proof.
  intros S g off. unfold payload_byte_addr. lia.
Qed.

Lemma signal_byte_addr_nonneg : forall W S C g ch,
  (0 <= signal_byte_addr W S C g ch)%Z.
Proof.
  intros W S C g ch. unfold signal_byte_addr. lia.
Qed.

Lemma payload_byte_addr_injective : forall S g1 o1 g2 o2,
  o1 < S -> o2 < S ->
  payload_byte_addr S g1 o1 = payload_byte_addr S g2 o2 ->
  g1 = g2 /\ o1 = o2.
Proof.
  intros S g1 o1 g2 o2 H1 H2 Heq.
  unfold payload_byte_addr in Heq.
  apply Nat2Z.inj in Heq.
  exact (sym_addr_injective S g1 o1 g2 o2 H1 H2 Heq).
Qed.

Lemma signal_byte_addr_injective : forall W S C g1 ch1 g2 ch2,
  ch1 < C -> ch2 < C ->
  signal_byte_addr W S C g1 ch1 = signal_byte_addr W S C g2 ch2 ->
  g1 = g2 /\ ch1 = ch2.
Proof.
  intros W S C g1 ch1 g2 ch2 H1 H2 Heq.
  unfold signal_byte_addr in Heq.
  apply Nat2Z.inj in Heq.
  assert (Hsym : sym_addr C g1 ch1 = sym_addr C g2 ch2) by (unfold sym_addr; lia).
  exact (sym_addr_injective C g1 ch1 g2 ch2 H1 H2 Hsym).
Qed.

Lemma sym_addr_lt_total : forall W S g off,
  g < W -> off < S ->
  sym_addr S g off < W * S.
Proof.
  intros W S g off Hg Hoff.
  unfold sym_addr.
  assert (Hle : (g + 1) * S <= W * S) by (apply Nat.mul_le_mono_r; lia).
  lia.
Qed.

Lemma payload_signal_byte_addr_lt : forall W S C g1 off g2 ch,
  g1 < W -> off < S ->
  (payload_byte_addr S g1 off < signal_byte_addr W S C g2 ch)%Z.
Proof.
  intros W S C g1 off g2 ch Hg Hoff.
  unfold payload_byte_addr, signal_byte_addr.
  pose proof (sym_addr_lt_total W S g1 off Hg Hoff).
  lia.
Qed.

Lemma payload_signal_byte_addr_disjoint : forall W S C g1 off g2 ch,
  g1 < W -> off < S ->
  payload_byte_addr S g1 off <> signal_byte_addr W S C g2 ch.
Proof.
  intros W S C g1 off g2 ch Hg Hoff.
  pose proof (payload_signal_byte_addr_lt W S C g1 off g2 ch Hg Hoff).
  lia.
Qed.

(** ** 2. Scoped Events, Initial Byte Memory, and Trace Lowering *)

Definition collective_alloc_id : nat := 0%nat.

Definition initial_byte_mem (W S : nat) (m0 : nat -> nat) : byte_memory :=
  fun id =>
    if id =? collective_alloc_id then
      Some {|
        allocation_domain := GlobalDomain;
        allocation_base := 0%Z;
        allocation_size := Z.of_nat (W * S);
        allocation_live := true;
        allocation_readable := true;
        allocation_writable := true;
        allocation_cells := fun a =>
          if (0 <=? a)%Z then
            if (a <? Z.of_nat (W * S))%Z
            then Some (Z.of_nat (m0 (Z.to_nat a)))
            else Some 0%Z
          else None
      |}
    else None.

Definition mk_collective_event (g : nat) (op : scoped_op) (addr : Z) (val : nat) : scoped_event :=
  {| se_thread := gpu_agent g 0 0;
     se_op := op;
     se_domain := GlobalDomain;
     se_allocation := collective_alloc_id;
     se_base := 0%Z;
     se_offset := addr;
     se_width := Store8;
     se_bytes := [Z.of_nat val] |}.

Definition mk_payload_event (g : nat) (op : scoped_op) (S owner off val : nat) : scoped_event :=
  mk_collective_event g op (payload_byte_addr S owner off) val.

Definition mk_signal_event (g : nat) (op : scoped_op) (W S C owner ch val : nat) : scoped_event :=
  mk_collective_event g op (signal_byte_addr W S C owner ch) val.

Definition probe_event (addr : Z) : scoped_event :=
  mk_collective_event 0 OpPlainLoad addr 0.

Definition coarse_next_state (S : nat) (st : coarse_state) (g : nat) (op : coarse_op) : coarse_state :=
  match op with
  | CLocalPhase reads writes stage _ =>
      let local_view := fun o => if existsb (Nat.eqb o) reads
                                 then cs_mem st (sym_addr S g o) else 0 in
      mk_coarse_state
        (apply_local_writes S g (stage local_view) writes (cs_mem st))
        (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) (cs_fault st)
  | CAsyncDrain => st
  | CGpuSettle _ _ _ => st
  | CSysRelease sc ch ep =>
      mk_coarse_state (cs_mem st)
        (nat_upd2 (cs_sig st) g ch (Nat.max (cs_sig st g ch) ep))
        (scope_upd2 (cs_sig_scope st) g ch sc)
        (cs_acq st) (cs_exited st) (cs_fault st)
  | CSysAcquire _ peer ch ep =>
      mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st)
        (nat_upd3 (cs_acq st) g peer ch (Nat.max (cs_acq st g peer ch) ep))
        (cs_exited st) (cs_fault st)
  | CRemoteCopy peer peer_off dst_off =>
      mk_coarse_state
        (mem_upd (cs_mem st) (sym_addr S g dst_off) (cs_mem st (sym_addr S peer peer_off)))
        (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
        (cs_fault st || cs_exited st peer)
  | CRemoteAdd peer peer_off local_off dst_off =>
      mk_coarse_state
        (mem_upd (cs_mem st) (sym_addr S g dst_off)
                 (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off)))
        (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
        (cs_fault st || cs_exited st peer)
  | CRemoteWrite peer local_off dst_off =>
      mk_coarse_state
        (mem_upd (cs_mem st) (sym_addr S peer dst_off) (cs_mem st (sym_addr S g local_off)))
        (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
        (cs_fault st || cs_exited st peer)
  | CExit =>
      mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st) (cs_acq st)
        (bool_upd1 (cs_exited st) g true) (cs_fault st)
  end.

Lemma coarse_step_det : forall W S st g op st',
  coarse_step W S st g op st' ->
  st' = coarse_next_state S st g op.
Proof.
  intros W S st g op st' Hstep.
  destruct Hstep; reflexivity.
Qed.

Fixpoint coarse_run_state (S : nat) (st : coarse_state) (tr : list (nat * coarse_op)) : coarse_state :=
  match tr with
  | [] => st
  | (g, op) :: rest => coarse_run_state S (coarse_next_state S st g op) rest
  end.

Lemma coarse_steps_det : forall W S st tr st',
  coarse_steps W S st tr st' ->
  st' = coarse_run_state S st tr.
Proof.
  intros W S st tr st' Hsteps.
  induction Hsteps as [st0 | st0 g op st1 rest st2 Hstep Hrest IH].
  - reflexivity.
  - cbn. rewrite <- (coarse_step_det _ _ _ _ _ _ Hstep). exact IH.
Qed.

Lemma cprog_steps_to_coarse_steps : forall W S st0 rem0 tr st1 rem1,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  coarse_steps W S st0 tr st1.
Proof.
  intros W S st0 rem0 tr st1 rem1 H.
  remember (st0, rem0) as cfg0 eqn:E0.
  remember (st1, rem1) as cfg1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction H as [cfg | cfg0 ev cfg1 rest cfg2 Hstep Hrest IH]; intros st0 rem0 st1 rem1 E0 E1.
  - rewrite E0 in E1. inversion E1; subst. constructor.
  - subst cfg0. inversion Hstep; subst.
    econstructor; [eassumption|].
    eapply IH; reflexivity.
Qed.

Definition lower_local_reads (S g : nat) (m : nat -> nat) (reads : list nat) : list scoped_event :=
  map (fun o => mk_payload_event g OpPlainLoad S g o (m (sym_addr S g o))) reads.

Definition lower_local_writes (S g : nat) (out_view : nat -> nat) (writes : list nat) : list scoped_event :=
  map (fun o => mk_payload_event g OpPlainStore S g o (out_view o)) writes.

Definition lower_coarse_op (W S C : nat) (st : coarse_state) (g : nat) (op : coarse_op)
    : list scoped_event :=
  match op with
  | CLocalPhase reads writes stage _ =>
      let local_view := fun o => if existsb (Nat.eqb o) reads
                                 then cs_mem st (sym_addr S g o) else 0 in
      lower_local_reads S g (cs_mem st) reads ++
      lower_local_writes S g (stage local_view) writes
  | CAsyncDrain => []
  | CGpuSettle _ _ _ => []
  | CSysRelease sc ch ep =>
      [mk_signal_event g (OpReleaseStore sc) W S C g ch (Nat.max (cs_sig st g ch) ep)]
  | CSysAcquire sc peer ch _ =>
      [mk_signal_event g (OpAcquireLoad sc) W S C peer ch (cs_sig st peer ch)]
  | CRemoteCopy peer peer_off dst_off =>
      [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off));
       mk_payload_event g OpPlainStore S g dst_off (cs_mem st (sym_addr S peer peer_off))]
  | CRemoteAdd peer peer_off local_off dst_off =>
      [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off));
       mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off));
       mk_payload_event g OpPlainStore S g dst_off
         (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off))]
  | CRemoteWrite peer local_off dst_off =>
      [mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off));
       mk_payload_event g OpPlainStore S peer dst_off (cs_mem st (sym_addr S g local_off))]
  | CExit => []
  end.

Fixpoint lower_coarse_trace (W S C : nat) (st : coarse_state)
    (tr : list (nat * coarse_op)) : list scoped_event :=
  match tr with
  | [] => []
  | (g, op) :: rest =>
      lower_coarse_op W S C st g op ++
      lower_coarse_trace W S C (coarse_next_state S st g op) rest
  end.

Lemma lower_coarse_trace_app : forall W S C st tr1 tr2,
  lower_coarse_trace W S C st (tr1 ++ tr2) =
  lower_coarse_trace W S C st tr1 ++
  lower_coarse_trace W S C (coarse_run_state S st tr1) tr2.
Proof.
  intros W S C st tr1. revert st.
  induction tr1 as [|[g op] rest IH]; intros st tr2; cbn.
  - reflexivity.
  - rewrite IH, app_assoc. reflexivity.
Qed.

(** Channel-bounds predicate for signal address injectivity. *)
Definition op_channel_ok (C : nat) (op : coarse_op) : Prop :=
  match op with
  | CSysRelease _ ch _ | CSysAcquire _ _ ch _ => ch < C
  | _ => True
  end.

Definition trace_channels_ok (C : nat) (tr : list (nat * coarse_op)) : Prop :=
  Forall (fun p => op_channel_ok C (snd p)) tr.

(** ** 3. Event Classification, Disjointness, and Cross-GPU Scope Theorems *)

Definition is_payload_event (W S : nat) (e : scoped_event) : Prop :=
  exists g op owner off val,
    g < W /\ owner < W /\ off < S /\
    (op = OpPlainLoad \/ op = OpPlainStore) /\
    e = mk_payload_event g op S owner off val.

Definition is_signal_event (W S C : nat) (e : scoped_event) : Prop :=
  exists g op owner ch val,
    g < W /\ owner < W /\ ch < C /\
    ((exists sc, op = OpReleaseStore sc) \/ (exists sc, op = OpAcquireLoad sc)) /\
    e = mk_signal_event g op W S C owner ch val.

Definition collective_event_ok (W S C : nat) (e : scoped_event) : Prop :=
  is_payload_event W S e \/ is_signal_event W S C e.

Lemma payload_signal_events_disjoint : forall W S C ep es,
  is_payload_event W S ep ->
  is_signal_event W S C es ->
  scoped_intervals_disjoint ep es /\ ~ scoped_byte_conflict ep es /\ ~ scoped_byte_conflict es ep.
Proof.
  intros W S C ep es
    (gp & opp & owp & offp & vp & _ & Howp & Hoffp & _ & ->)
    (gs & ops & ows & chs & vs & _ & _ & _ & _ & ->).
  pose proof (payload_signal_byte_addr_lt W S C owp offp ows chs Howp Hoffp) as Hlt.
  assert (Hdisj : scoped_intervals_disjoint
                    (mk_payload_event gp opp S owp offp vp)
                    (mk_signal_event gs ops W S C ows chs vs)).
  { left. unfold se_end, se_address, mk_payload_event, mk_signal_event, mk_collective_event; cbn.
    lia. }
  split; [exact Hdisj|].
  split.
  - intros (_ & _ & _ & Hov & _).
    exact (scoped_disjoint_not_overlap _ _ Hdisj Hov).
  - intro Hconf. apply scoped_byte_conflict_sym in Hconf.
    destruct Hconf as (_ & _ & _ & Hov & _).
    exact (scoped_disjoint_not_overlap _ _ Hdisj Hov).
Qed.

Lemma signal_events_not_plain : forall W S C e,
  is_signal_event W S C e ->
  op_is_plain (se_op e) = false.
Proof.
  intros W S C e (g & op & ow & ch & v & _ & _ & _ & [[sc ->]|[sc ->]] & ->); reflexivity.
Qed.

Lemma signal_events_no_data_race : forall W S C trace rf i j ei ej,
  nth_error trace i = Some ei ->
  nth_error trace j = Some ej ->
  is_signal_event W S C ei ->
  is_signal_event W S C ej ->
  ~ data_race trace rf i j.
Proof.
  intros W S C trace rf i j ei ej Hi Hj Hsi Hsj [_ (a & b & Ha & Hb & _ & Hpl & _)].
  rewrite Hi in Ha. inversion Ha; subst a.
  rewrite Hj in Hb. inversion Hb; subst b.
  pose proof (signal_events_not_plain _ _ _ _ Hsi) as Hpi.
  pose proof (signal_events_not_plain _ _ _ _ Hsj) as Hpj.
  destruct Hpl as [H|H]; congruence.
Qed.

Lemma same_gpu_events_no_data_race : forall trace rf i j ei ej,
  nth_error trace i = Some ei ->
  nth_error trace j = Some ej ->
  se_thread ei = se_thread ej ->
  ~ data_race trace rf i j.
Proof.
  intros trace rf i j ei ej Hi Hj Hth [Hneq (a & b & Ha & Hb & _ & _ & Hno1 & Hno2)].
  rewrite Hi in Ha. inversion Ha; subst a.
  rewrite Hj in Hb. inversion Hb; subst b.
  destruct (Nat.lt_trichotomy i j) as [Hlt|[Heq|Hgt]].
  - apply Hno1. apply HbPo. split; [exact Hlt|]. exists ei, ej. repeat split; assumption.
  - contradiction.
  - apply Hno2. apply HbPo. split; [exact Hgt|]. exists ej, ei. repeat split; [exact Hj|exact Hi|symmetry; exact Hth].
Qed.

(** Core Theorem A: A [.sys] release on [peer] observed by a [.sys] acquire on [g]
    induces a genuine [ScopedAcquireRelease.scoped_sw] (and [scoped_hb]) edge
    across distinct GPUs. *)
Theorem cross_gpu_sys_release_acquire_induces_scoped_sw :
  forall W S C trace rf i_rel i_acq peer g ch ep_rel ep_acq v_sig,
    (i_rel < i_acq)%nat ->
    ep_acq <= ep_rel ->
    ep_rel <= v_sig ->
    nth_error trace i_rel = Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v_sig) ->
    nth_error trace i_acq = Some (mk_signal_event g (OpAcquireLoad ScopeSys) W S C peer ch v_sig) ->
    rf i_rel i_acq ->
    scoped_sw trace rf i_rel i_acq /\
    scoped_hb trace rf i_rel i_acq /\
    morally_strong ScopeSys ScopeSys (gpu_agent peer 0 0) (gpu_agent g 0 0).
Proof.
  intros W S C trace rf i_rel i_acq peer g ch ep_rel ep_acq v_sig
         Hlt _ _ Hrel Hacq Hrf.
  assert (Hms : morally_strong ScopeSys ScopeSys (gpu_agent peer 0 0) (gpu_agent g 0 0))
    by apply sys_scope_morally_strong.
  assert (Hsw : scoped_sw trace rf i_rel i_acq).
  { eapply SwRelAcq; [exact Hrel|exact Hacq|reflexivity|reflexivity| |exact Hms].
    split; [exact Hlt|]. split; [exact Hrf|].
    eexists _, _.
    split; [exact Hrel|split; [exact Hacq|]].
    repeat split; reflexivity. }
  split; [exact Hsw|].
  split; [apply HbSw; exact Hsw|exact Hms].
Qed.

(** Core Theorem B: For distinct GPUs [g <> peer] and any scopes where at least one
    is not [ScopeSys], NO [scoped_sw] edge can exist between [gpu_agent peer 0 0]
    and [gpu_agent g 0 0]. *)
Theorem cross_gpu_non_sys_cannot_induce_scoped_sw :
  forall trace rf i j ei ej peer g sc1 sc2,
    g <> peer ->
    (sc1 <> ScopeSys \/ sc2 <> ScopeSys) ->
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    se_thread ei = gpu_agent peer 0 0 ->
    se_thread ej = gpu_agent g 0 0 ->
    op_scope (se_op ei) = Some sc1 ->
    op_scope (se_op ej) = Some sc2 ->
    ~ scoped_sw trace rf i j.
Proof.
  intros trace rf i j ei ej peer g sc1 sc2 Hneq Hns Hi Hj Hti Htj Hop1 Hop2 Hsw.
  destruct (scoped_sw_endpoints _ _ _ _ Hsw)
    as (ei' & ej' & sc_r & sc_a & Hi' & Hj' & Hopi' & Hopj' & Hms).
  rewrite Hi in Hi'. inversion Hi'; subst ei'.
  rewrite Hj in Hj'. inversion Hj'; subst ej'.
  rewrite Hop1 in Hopi'. inversion Hopi'; subst sc_r.
  rewrite Hop2 in Hopj'. inversion Hopj'; subst sc_a.
  rewrite Hti, Htj in Hms.
  eapply non_sys_scope_not_morally_strong_cross_gpu; [|exact Hns|exact Hms].
  lia.
Qed.

(** Core Theorem C: Composing intra-GPU [scoped_po] (payload write -> [.sys] release)
    + cross-GPU [scoped_sw] ([.sys] release -> [.sys] acquire)
    + intra-GPU [scoped_po] ([.sys] acquire -> remote payload read)
    yields full [scoped_hb], eliminates data races on the pair, and under
    [scoped_causal_visibility] + [drf_ra_race_free] + [no_intervening_payload_write]
    forces the remote read to observe the exact value written by [peer]. *)
Theorem cross_gpu_hb_transitivity_visibility :
  forall initial trace rf sources W S C peer g ch off v_w v_r v_sig
         i_pw i_rel i_acq i_pr,
    (i_pw < i_rel)%nat ->
    (i_rel < i_acq)%nat ->
    (i_acq < i_pr)%nat ->
    nth_error trace i_pw = Some (mk_payload_event peer OpPlainStore S peer off v_w) ->
    nth_error trace i_rel = Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v_sig) ->
    nth_error trace i_acq = Some (mk_signal_event g (OpAcquireLoad ScopeSys) W S C peer ch v_sig) ->
    nth_error trace i_pr = Some (mk_payload_event g OpPlainLoad S peer off v_r) ->
    rf i_rel i_acq ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    (scoped_causal_visibility initial trace rf sources ->
     drf_ra_race_free trace rf ->
     no_intervening_payload_write trace i_pw i_pr (mk_payload_event g OpPlainLoad S peer off v_r) ->
     v_r = v_w).
Proof.
  intros initial trace rf sources W S C peer g ch off v_w v_r v_sig
         i_pw i_rel i_acq i_pr Hlt1 Hlt2 Hlt3 Hpw Hrel Hacq Hpr Hrf.
  assert (Hpo1 : scoped_po trace i_pw i_rel).
  { split; [exact Hlt1|].
    exists (mk_payload_event peer OpPlainStore S peer off v_w),
           (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v_sig).
    split; [exact Hpw|split; [exact Hrel|reflexivity]]. }
  assert (Hsw : scoped_sw trace rf i_rel i_acq).
  { destruct (cross_gpu_sys_release_acquire_induces_scoped_sw
                W S C trace rf i_rel i_acq peer g ch 0 0 v_sig
                Hlt2 ltac:(lia) ltac:(lia) Hrel Hacq Hrf) as [H _].
    exact H. }
  assert (Hpo2 : scoped_po trace i_acq i_pr).
  { split; [exact Hlt3|].
    exists (mk_signal_event g (OpAcquireLoad ScopeSys) W S C peer ch v_sig),
           (mk_payload_event g OpPlainLoad S peer off v_r).
    split; [exact Hacq|split; [exact Hpr|reflexivity]]. }
  assert (Hhb : scoped_hb trace rf i_pw i_pr).
  { eapply HbTrans; [apply HbPo; exact Hpo1|eapply HbTrans; [apply HbSw; exact Hsw|apply HbPo; exact Hpo2]]. }
  destruct (hb_eliminates_data_race _ _ _ _ Hhb) as [Hnr1 Hnr2].
  repeat split; try assumption.
  intros Hvis Hdrf Hnointerv.
  assert (Hbytes : se_bytes (mk_payload_event g OpPlainLoad S peer off v_r) =
                   se_bytes (mk_payload_event peer OpPlainStore S peer off v_w)).
  { eapply drf_ra_hb_exact_bytes; try exact Hvis; try exact Hdrf;
      try exact Hpw; try exact Hpr; try exact Hhb; try exact Hnointerv;
      try reflexivity.
    repeat split; reflexivity. }
  cbn in Hbytes. inversion Hbytes as [Hz].
  exact (Nat2Z.inj _ _ Hz).
Qed.

(** ** 4. Sequential Byte Visibility and Canonical [rf] for Scoped Traces *)

Definition memory_domain_eqb (d1 d2 : memory_domain) : bool :=
  match d1, d2 with
  | GlobalDomain, GlobalDomain => true
  | WorkgroupDomain b1, WorkgroupDomain b2 => N.eqb b1 b2
  | PrivateDomain b1 t1, PrivateDomain b2 t2 => N.eqb b1 b2 && N.eqb t1 t2
  | _, _ => false
  end.

Lemma memory_domain_eqb_spec : forall d1 d2,
  memory_domain_eqb d1 d2 = true <-> d1 = d2.
Proof.
  intros [|b1|b1 t1] [|b2|b2 t2]; cbn; try (split; congruence).
  - rewrite N.eqb_eq. split; [intros ->; reflexivity|intros H; inversion H; reflexivity].
  - rewrite Bool.andb_true_iff, !N.eqb_eq.
    split; [intros [-> ->]; reflexivity|intros H; inversion H; split; reflexivity].
Qed.

Definition scoped_write_byte_value (e r : scoped_event) (byte : nat) : option Z :=
  if op_is_write (se_op e) && memory_domain_eqb (se_domain e) (se_domain r) &&
     (se_address e <=? se_address r + Z.of_nat byte)%Z &&
     (se_address r + Z.of_nat byte <? se_end e)%Z
  then nth_error (se_bytes e) (Z.to_nat (se_address r + Z.of_nat byte - se_address e))
  else None.

Lemma scoped_write_byte_value_spec : forall trace j r byte value,
  scoped_writes_byte trace j r byte value <->
  exists e, nth_error trace j = Some e /\ scoped_write_byte_value e r byte = Some value.
Proof.
  intros trace j r byte value. unfold scoped_writes_byte. split.
  - intros (w & Hw & Hisw & Hdom & Hrng & Hval).
    exists w. split; [exact Hw|].
    unfold scoped_write_byte_value.
    assert (E : (op_is_write (se_op w) && memory_domain_eqb (se_domain w) (se_domain r) &&
                 (se_address w <=? se_address r + Z.of_nat byte)%Z &&
                 (se_address r + Z.of_nat byte <? se_end w)%Z) = true).
    { rewrite !Bool.andb_true_iff, memory_domain_eqb_spec, Z.leb_le, Z.ltb_lt. tauto. }
    rewrite E. exact Hval.
  - intros (w & Hw & Hval). unfold scoped_write_byte_value in Hval.
    destruct (op_is_write (se_op w) && memory_domain_eqb (se_domain w) (se_domain r) &&
              (se_address w <=? se_address r + Z.of_nat byte)%Z &&
              (se_address r + Z.of_nat byte <? se_end w)%Z) eqn:E; [|discriminate].
    rewrite !Bool.andb_true_iff, memory_domain_eqb_spec, Z.leb_le, Z.ltb_lt in E.
    exists w. intuition.
Qed.

Lemma scoped_writes_byte_cons_succ : forall e trace j r byte value,
  scoped_writes_byte (e :: trace) (S j) r byte value <->
  scoped_writes_byte trace j r byte value.
Proof.
  intros. unfold scoped_writes_byte. reflexivity.
Qed.

Fixpoint last_scoped_write (trace : list scoped_event) (r : scoped_event) (byte : nat)
    : option (nat * Z) :=
  match trace with
  | [] => None
  | e :: rest =>
      match last_scoped_write rest r byte with
      | Some (j, v) => Some (S j, v)
      | None =>
          match scoped_write_byte_value e r byte with
          | Some v => Some (0%nat, v)
          | None => None
          end
      end
  end.

Lemma last_scoped_write_app : forall tr1 tr2 r byte,
  last_scoped_write (tr1 ++ tr2) r byte =
  match last_scoped_write tr2 r byte with
  | Some (j, v) => Some (length tr1 + j, v)
  | None => last_scoped_write tr1 r byte
  end.
Proof.
  induction tr1 as [|e rest IH]; intros tr2 r byte; cbn.
  - destruct (last_scoped_write tr2 r byte) as [[j v]|]; reflexivity.
  - rewrite IH.
    destruct (last_scoped_write tr2 r byte) as [[j v]|]; [reflexivity|].
    destruct (last_scoped_write rest r byte) as [[j v]|]; reflexivity.
Qed.

Lemma last_scoped_write_none : forall trace r byte,
  last_scoped_write trace r byte = None ->
  forall j value, ~ scoped_writes_byte trace j r byte value.
Proof.
  induction trace as [|e rest IH]; intros r byte H j value Hw.
  - destruct Hw as [w [Hw _]]. destruct j; discriminate.
  - cbn in H. destruct (last_scoped_write rest r byte) as [[k v]|] eqn:E; [discriminate|].
    destruct (scoped_write_byte_value e r byte) eqn:Ev; [discriminate|].
    destruct j.
    + apply scoped_write_byte_value_spec in Hw as [a [Ha Hv]].
      cbn in Ha. inversion Ha; subst a. congruence.
    + apply scoped_writes_byte_cons_succ in Hw. eapply IH; eauto.
Qed.

Lemma last_scoped_write_some : forall trace r byte j value,
  last_scoped_write trace r byte = Some (j, value) ->
  scoped_writes_byte trace j r byte value /\ (j < length trace)%nat /\
  forall k other, scoped_writes_byte trace k r byte other -> (k <= j)%nat.
Proof.
  induction trace as [|e rest IH]; intros r byte j value H; [discriminate|].
  cbn in H. destruct (last_scoped_write rest r byte) as [[k v]|] eqn:E.
  - inversion H; subst j value.
    destruct (IH _ _ _ _ E) as [Hw [Hk Hmax]].
    split; [apply scoped_writes_byte_cons_succ; exact Hw|].
    split; [cbn; lia|].
    intros [|l] other Hl; [lia|].
    apply scoped_writes_byte_cons_succ in Hl. specialize (Hmax _ _ Hl). lia.
  - destruct (scoped_write_byte_value e r byte) as [v|] eqn:Ev; [|discriminate].
    inversion H; subst j value.
    split; [apply scoped_write_byte_value_spec; exists e; auto|].
    split; [cbn; lia|].
    intros [|l] other Hl; [lia|].
    apply scoped_writes_byte_cons_succ in Hl.
    exfalso. eapply last_scoped_write_none; eauto.
Qed.

Lemma nth_error_firstn_lt : forall (A : Type) (l : list A) i j,
  (j < i)%nat -> nth_error (firstn i l) j = nth_error l j.
Proof.
  intros A l. induction l as [|x xs IH]; intros [|i] [|j] H; cbn; try reflexivity; try lia.
  apply IH. lia.
Qed.

Lemma scoped_writes_byte_firstn : forall i trace j r byte value,
  scoped_writes_byte (firstn i trace) j r byte value <->
  (j < i)%nat /\ scoped_writes_byte trace j r byte value.
Proof.
  intros i trace j r byte value. unfold scoped_writes_byte. split.
  - intros [w [Hw Hrest]].
    assert (Hj : (j < length (firstn i trace))%nat).
    { apply nth_error_Some. rewrite Hw. discriminate. }
    rewrite length_firstn in Hj.
    split; [lia|]. exists w. rewrite nth_error_firstn_lt in Hw by lia. auto.
  - intros [Hj [w [Hw Hrest]]].
    exists w. rewrite nth_error_firstn_lt by exact Hj. auto.
Qed.

Lemma last_scoped_write_ext : forall trace r1 r2 byte,
  se_domain r1 = se_domain r2 ->
  se_address r1 = se_address r2 ->
  last_scoped_write trace r1 byte = last_scoped_write trace r2 byte.
Proof.
  induction trace as [|e rest IH]; intros r1 r2 byte Hd Ha; [reflexivity|].
  cbn. rewrite (IH r1 r2 byte Hd Ha).
  destruct (last_scoped_write rest r2 byte) as [[j v]|]; [reflexivity|].
  unfold scoped_write_byte_value. rewrite Hd, Ha. reflexivity.
Qed.

Definition scoped_sequential_byte_value (initial : byte_memory) (trace : list scoped_event)
    (i : nat) (r : scoped_event) (byte : nat) : option Z :=
  match last_scoped_write (firstn i trace) r byte with
  | Some (_, value) => Some value
  | None => scoped_initial_byte initial r byte
  end.

Definition scoped_sequential_visibility (initial : byte_memory) (trace : list scoped_event) : Prop :=
  forall i r byte value,
    nth_error trace i = Some r ->
    op_is_read (se_op r) = true ->
    (byte < storage_bytes (se_width r))%nat ->
    nth_error (se_bytes r) byte = Some value ->
    scoped_sequential_byte_value initial trace i r byte = Some value.

Definition scoped_sequential_sources (trace : list scoped_event) : read_sources :=
  fun i byte =>
    match nth_error trace i with
    | Some r =>
        match last_scoped_write (firstn i trace) r byte with
        | Some (j, _) => Some (WriteSource j)
        | None => Some InitialSource
        end
    | None => None
    end.

(** Any trace satisfying sequential byte visibility automatically satisfies
    [ScopedAcquireRelease.scoped_causal_visibility] for EVERY reads-from relation [rf]. *)
Theorem scoped_sequential_visibility_causal : forall initial trace rf,
  scoped_sequential_visibility initial trace ->
  scoped_causal_visibility initial trace rf (scoped_sequential_sources trace).
Proof.
  intros initial trace rf Hvis i r byte value Hr Hisr Hbyte Hv.
  specialize (Hvis _ _ _ _ Hr Hisr Hbyte Hv).
  unfold scoped_sequential_byte_value in Hvis.
  unfold scoped_sequential_sources. rewrite Hr.
  destruct (last_scoped_write (firstn i trace) r byte) as [[j written]|] eqn:E.
  - inversion Hvis; subst written.
    exists (WriteSource j). split; [reflexivity|]. cbn.
    destruct (last_scoped_write_some _ _ _ _ _ E) as [Hw [_ Hmax]].
    apply scoped_writes_byte_firstn in Hw as [Hji Hw].
    split; [exact Hw|]. split.
    + intro Hhb. apply scoped_hb_strict in Hhb. lia.
    + intros k other Hk Hki Hjk.
      apply scoped_hb_strict in Hki, Hjk.
      assert (Hpref : scoped_writes_byte (firstn i trace) k r byte other)
        by (apply scoped_writes_byte_firstn; auto).
      specialize (Hmax _ _ Hpref). lia.
  - exists InitialSource. split; [reflexivity|]. cbn.
    split; [exact Hvis|].
    intros j other Hj Hji.
    apply scoped_hb_strict in Hji.
    apply (last_scoped_write_none _ _ _ E j other).
    apply scoped_writes_byte_firstn. auto.
Qed.

(** Canonical reads-from relation: a read at [ir] observes the latest preceding
    write [iw] to byte 0 of its location. *)
Definition canonical_rf (trace : list scoped_event) (iw ir : nat) : Prop :=
  exists er v,
    nth_error trace ir = Some er /\
    op_is_read (se_op er) = true /\
    last_scoped_write (firstn ir trace) er 0%nat = Some (iw, v).

Lemma canonical_rf_app_preserve : forall tr1 tr2 iw ir,
  (ir < length tr1)%nat ->
  canonical_rf tr1 iw ir ->
  canonical_rf (tr1 ++ tr2) iw ir.
Proof.
  intros tr1 tr2 iw ir Hlt (er & v & Hir & Hisr & Hlast).
  exists er, v.
  rewrite nth_error_app1 by exact Hlt.
  rewrite firstn_app.
  replace (ir - length tr1)%nat with 0%nat by lia.
  cbn [firstn]. rewrite app_nil_r.
  auto.
Qed.

Lemma rf_observes_app_preserve : forall tr1 tr2 iw ir,
  (ir < length tr1)%nat ->
  rf_observes tr1 (canonical_rf tr1) iw ir ->
  rf_observes (tr1 ++ tr2) (canonical_rf (tr1 ++ tr2)) iw ir.
Proof.
  intros tr1 tr2 iw ir Hlt (Hltw & Hrf & ew & er & Hw & Hr & Hrest).
  split; [exact Hltw|].
  split; [apply canonical_rf_app_preserve; assumption|].
  exists ew, er.
  rewrite nth_error_app1 by lia.
  rewrite nth_error_app1 by exact Hlt.
  auto.
Qed.

Lemma scoped_sw_app_preserve : forall tr1 tr2 i j,
  (j < length tr1)%nat ->
  scoped_sw tr1 (canonical_rf tr1) i j ->
  scoped_sw (tr1 ++ tr2) (canonical_rf (tr1 ++ tr2)) i j.
Proof.
  intros tr1 tr2 i j Hlt Hsw.
  destruct Hsw as
    [i j er ea sc_r sc_a Hni Hnj Hopi Hopj Hrf Hms
    |i_f i_w j_l j_f e_fr e_w e_l e_fa sc_r sc_w sc_l sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnjl Hopjl Hms_wl Hpo2 Hnjf Hopjf Hms
    |i_f i_w j_a e_fr e_w ea sc_r sc_w sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnja Hopja Hms_wa Hms
    |i_r j_l j_f er e_l e_fa sc_r sc_l sc_a
       Hnir Hopir Hrf Hnjl Hopjl Hms_rl Hpo2 Hnjf Hopjf Hms].
  - pose proof (proj1 Hrf) as Hltij.
    eapply SwRelAcq.
    + rewrite nth_error_app1 by lia. exact Hni.
    + rewrite nth_error_app1 by exact Hlt. exact Hnj.
    + exact Hopi.
    + exact Hopj.
    + apply rf_observes_app_preserve; assumption.
    + exact Hms.
  - destruct Hpo1 as [Hlt1 (ea1 & eb1 & Ha1 & Hb1 & Hth1)].
    pose proof (proj1 Hrf) as Hlt2.
    destruct Hpo2 as [Hlt3 (ea2 & eb2 & Ha2 & Hb2 & Hth2)].
    eapply SwFenceFence with (i_w := i_w) (j_l := j_l).
    + rewrite nth_error_app1 by lia. exact Hnif.
    + exact Hopif.
    + split; [exact Hlt1|]. exists ea1, eb1.
      rewrite nth_error_app1 by lia. rewrite nth_error_app1 by lia.
      repeat split; assumption.
    + rewrite nth_error_app1 by lia. exact Hniw.
    + exact Hopiw.
    + apply rf_observes_app_preserve; [lia|exact Hrf].
    + rewrite nth_error_app1 by lia. exact Hnjl.
    + exact Hopjl.
    + exact Hms_wl.
    + split; [exact Hlt3|]. exists ea2, eb2.
      rewrite nth_error_app1 by lia. rewrite nth_error_app1 by lia.
      repeat split; assumption.
    + rewrite nth_error_app1 by exact Hlt. exact Hnjf.
    + exact Hopjf.
    + exact Hms.
  - destruct Hpo1 as [Hlt1 (ea1 & eb1 & Ha1 & Hb1 & Hth1)].
    pose proof (proj1 Hrf) as Hlt2.
    eapply SwFenceAcq with (i_w := i_w).
    + rewrite nth_error_app1 by lia. exact Hnif.
    + exact Hopif.
    + split; [exact Hlt1|]. exists ea1, eb1.
      rewrite nth_error_app1 by lia. rewrite nth_error_app1 by lia.
      repeat split; assumption.
    + rewrite nth_error_app1 by lia. exact Hniw.
    + exact Hopiw.
    + apply rf_observes_app_preserve; [exact Hlt|exact Hrf].
    + rewrite nth_error_app1 by exact Hlt. exact Hnja.
    + exact Hopja.
    + exact Hms_wa.
    + exact Hms.
  - pose proof (proj1 Hrf) as Hlt2.
    destruct Hpo2 as [Hlt3 (ea2 & eb2 & Ha2 & Hb2 & Hth2)].
    eapply SwRelFence with (j_l := j_l).
    + rewrite nth_error_app1 by lia. exact Hnir.
    + exact Hopir.
    + apply rf_observes_app_preserve; [lia|exact Hrf].
    + rewrite nth_error_app1 by lia. exact Hnjl.
    + exact Hopjl.
    + exact Hms_rl.
    + split; [exact Hlt3|]. exists ea2, eb2.
      rewrite nth_error_app1 by lia. rewrite nth_error_app1 by lia.
      repeat split; assumption.
    + rewrite nth_error_app1 by exact Hlt. exact Hnjf.
    + exact Hopjf.
    + exact Hms.
Qed.

(** ** 5. Lowering Soundness Invariant for Coarse Executions *)

Record trace_state_inv (W S C : nat) (m0 : nat -> nat) (st : coarse_state)
    (acc : list scoped_event) : Prop := mk_trace_state_inv {
  tsi_events_ok : Forall (collective_event_ok W S C) acc;
  tsi_payload_mem :
    forall g off, g < W -> off < S ->
      match last_scoped_write acc (probe_event (payload_byte_addr S g off)) 0%nat with
      | Some (_, v) => v = Z.of_nat (cs_mem st (sym_addr S g off))
      | None => cs_mem st (sym_addr S g off) = m0 (sym_addr S g off)
      end;
  tsi_signal_mem :
    forall g ch, g < W -> ch < C ->
      match last_scoped_write acc (probe_event (signal_byte_addr W S C g ch)) 0%nat with
      | Some (j, v) =>
          v = Z.of_nat (cs_sig st g ch) /\
          nth_error acc j =
            Some (mk_signal_event g (OpReleaseStore (cs_sig_scope st g ch))
                    W S C g ch (cs_sig st g ch))
      | None =>
          cs_sig st g ch = 0 /\ cs_sig_scope st g ch = ScopeCta
      end;
  tsi_seq_vis : scoped_sequential_visibility (initial_byte_mem W S m0) acc;
  tsi_cross_gpu_acq_sw :
    forall ir g peer ch sc_a v,
      ch < C ->
      g <> peer ->
      nth_error acc ir = Some (mk_signal_event g (OpAcquireLoad sc_a) W S C peer ch v) ->
      sc_a = ScopeSys /\
      exists iw,
        (iw < ir)%nat /\
        nth_error acc iw = Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v) /\
        rf_observes acc (canonical_rf acc) iw ir /\
        scoped_sw acc (canonical_rf acc) iw ir /\
        scoped_hb acc (canonical_rf acc) iw ir
}.

Lemma scoped_write_byte_value_mk_collective_same : forall g op addr val r,
  op_is_write op = true ->
  se_domain r = GlobalDomain ->
  se_address r = addr ->
  scoped_write_byte_value (mk_collective_event g op addr val) r 0%nat = Some (Z.of_nat val).
Proof.
  intros g op addr val r Hisw Hdom Haddr.
  unfold scoped_write_byte_value. rewrite Hdom, Haddr.
  unfold mk_collective_event, se_end, se_address; cbn.
  rewrite Hisw; cbn.
  assert (E1 : (addr <=? addr + 0)%Z = true) by (apply Z.leb_le; lia).
  assert (E2 : (addr + 0 <? addr + 1)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2; cbn.
  replace (addr + 0 - addr)%Z with 0%Z by lia.
  reflexivity.
Qed.

Lemma scoped_write_byte_value_mk_collective_diff : forall g op addr val r,
  se_address r <> addr ->
  scoped_write_byte_value (mk_collective_event g op addr val) r 0%nat = None.
Proof.
  intros g op addr val r Hneq.
  unfold scoped_write_byte_value, se_end, se_address in *; cbn in *.
  destruct (op_is_write op); cbn; [|reflexivity].
  destruct (se_domain r); cbn; try reflexivity.
  destruct (addr <=? se_base r + se_offset r + 0)%Z eqn:E1; cbn; [|reflexivity].
  destruct (se_base r + se_offset r + 0 <? addr + 1)%Z eqn:E2; cbn; [|reflexivity].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma scoped_write_byte_value_mk_collective_read : forall g op addr val r byte,
  op_is_write op = false ->
  scoped_write_byte_value (mk_collective_event g op addr val) r byte = None.
Proof.
  intros g op addr val r byte Hnw.
  unfold scoped_write_byte_value, mk_collective_event; cbn.
  rewrite Hnw. reflexivity.
Qed.

Lemma initial_byte_mem_payload : forall W S m0 g off r,
  g < W -> off < S ->
  se_allocation r = collective_alloc_id ->
  se_offset r = payload_byte_addr S g off ->
  scoped_initial_byte (initial_byte_mem W S m0) r 0%nat =
    Some (Z.of_nat (m0 (sym_addr S g off))).
Proof.
  intros W S m0 g off r Hg Hoff Hall Hoffeq.
  unfold scoped_initial_byte, initial_byte_mem.
  rewrite Hall, Nat.eqb_refl, Hoffeq.
  cbn [allocation_cells].
  unfold payload_byte_addr.
  pose proof (sym_addr_lt_total W S g off Hg Hoff) as Hlt.
  assert (E1 : (0 <=? Z.of_nat (sym_addr S g off) + Z.of_nat 0)%Z = true)
    by (apply Z.leb_le; lia).
  assert (E2 : (Z.of_nat (sym_addr S g off) + Z.of_nat 0 <? Z.of_nat (W * S))%Z = true)
    by (apply Z.ltb_lt; lia).
  rewrite E1, E2.
  replace (Z.of_nat (sym_addr S g off) + Z.of_nat 0)%Z with (Z.of_nat (sym_addr S g off)) by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Lemma initial_byte_mem_signal : forall W S C m0 g ch r,
  se_allocation r = collective_alloc_id ->
  se_offset r = signal_byte_addr W S C g ch ->
  scoped_initial_byte (initial_byte_mem W S m0) r 0%nat = Some 0%Z.
Proof.
  intros W S C m0 g ch r Hall Hoffeq.
  unfold scoped_initial_byte, initial_byte_mem.
  rewrite Hall, Nat.eqb_refl, Hoffeq.
  cbn [allocation_cells].
  unfold signal_byte_addr.
  assert (E1 : (0 <=? Z.of_nat (W * S + g * C + ch) + Z.of_nat 0)%Z = true)
    by (apply Z.leb_le; lia).
  assert (E2 : (Z.of_nat (W * S + g * C + ch) + Z.of_nat 0 <? Z.of_nat (W * S))%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E1, E2. reflexivity.
Qed.

Lemma seq_vis_app_single : forall initial acc e,
  scoped_sequential_visibility initial acc ->
  (op_is_read (se_op e) = true ->
   forall byte value,
     (byte < storage_bytes (se_width e))%nat ->
     nth_error (se_bytes e) byte = Some value ->
     match last_scoped_write acc e byte with
     | Some (_, v) => Some v
     | None => scoped_initial_byte initial e byte
     end = Some value) ->
  scoped_sequential_visibility initial (acc ++ [e]).
Proof.
  intros initial acc e Hvis Hnew i r byte value Hir Hisr Hbyte Hv.
  destruct (Nat.lt_ge_cases i (length acc)) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hir by exact Hlt.
    unfold scoped_sequential_byte_value.
    rewrite firstn_app.
    replace (i - length acc)%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r.
    exact (Hvis i r byte value Hir Hisr Hbyte Hv).
  - rewrite nth_error_app2 in Hir by exact Hge.
    destruct (i - length acc) as [|k] eqn:Ediff.
    + cbn in Hir. inversion Hir; subst r.
      assert (Hi : i = length acc) by lia. subst i.
      unfold scoped_sequential_byte_value.
      rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn].
      rewrite app_nil_r.
      exact (Hnew Hisr byte value Hbyte Hv).
    + cbn in Hir. destruct k; discriminate.
Qed.

Lemma morally_strong_cross_gpu_both_sys : forall sc1 sc2 g1 g2,
  g1 <> g2 ->
  morally_strong sc1 sc2 (gpu_agent g1 0 0) (gpu_agent g2 0 0) ->
  sc1 = ScopeSys /\ sc2 = ScopeSys.
Proof.
  intros sc1 sc2 g1 g2 Hneq Hms.
  destruct sc1, sc2; try (split; reflexivity);
    exfalso; eapply non_sys_scope_not_morally_strong_cross_gpu;
    try exact Hneq; try exact Hms; (left; discriminate) || (right; discriminate).
Qed.

Lemma tsi_append_payload_read : forall W S C m0 st acc g owner off,
  trace_state_inv W S C m0 st acc ->
  g < W -> owner < W -> off < S ->
  trace_state_inv W S C m0 st
    (acc ++ [mk_payload_event g OpPlainLoad S owner off (cs_mem st (sym_addr S owner off))]).
Proof.
  intros W S C m0 st acc g owner off Hinv Hg How Hoff.
  set (ev := mk_payload_event g OpPlainLoad S owner off (cs_mem st (sym_addr S owner off))).
  constructor.
  - apply Forall_app; split; [exact (tsi_events_ok _ _ _ _ _ _ Hinv)|].
    constructor; [|constructor].
    left. exists g, OpPlainLoad, owner, off, (cs_mem st (sym_addr S owner off)).
    repeat split; auto.
  - intros g' off' Hg' Hoff'.
    rewrite last_scoped_write_app. cbn [last_scoped_write].
    unfold ev, mk_payload_event.
    rewrite scoped_write_byte_value_mk_collective_read by reflexivity.
    exact (tsi_payload_mem _ _ _ _ _ _ Hinv g' off' Hg' Hoff').
  - intros g' ch' Hg' Hch'.
    rewrite last_scoped_write_app. cbn [last_scoped_write].
    unfold ev, mk_payload_event.
    rewrite scoped_write_byte_value_mk_collective_read by reflexivity.
    pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv g' ch' Hg' Hch') as Hsig.
    destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C g' ch')) 0%nat)
      as [[j v]|] eqn:E; [|exact Hsig].
    destruct Hsig as [Hv Hnth].
    split; [exact Hv|].
    destruct (last_scoped_write_some _ _ _ _ _ E) as [_ [Hj _]].
    rewrite nth_error_app1 by exact Hj. exact Hnth.
  - apply seq_vis_app_single; [exact (tsi_seq_vis _ _ _ _ _ _ Hinv)|].
    intros _ byte value Hbyte Hv.
    assert (Hb0 : byte = 0%nat) by (cbn in Hbyte; lia). subst byte.
    cbn in Hv. inversion Hv; subst value.
    rewrite (last_scoped_write_ext acc ev (probe_event (payload_byte_addr S owner off)) 0%nat
               eq_refl eq_refl).
    pose proof (tsi_payload_mem _ _ _ _ _ _ Hinv owner off How Hoff) as Hpm.
    destruct (last_scoped_write acc (probe_event (payload_byte_addr S owner off)) 0%nat)
      as [[j v]|].
    + f_equal. exact Hpm.
    + rewrite initial_byte_mem_payload with (g := owner) (off := off) by (auto || reflexivity).
      f_equal. f_equal. symmetry. exact Hpm.
  - intros ir g' peer' ch' sc_a v' Hch' Hneq Hir.
    destruct (Nat.lt_ge_cases ir (length acc)) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hir by exact Hlt.
      destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv _ _ _ _ _ _ Hch' Hneq Hir)
        as (Hsc & iw & Hltw & Hniw & Hrf & Hsw & _).
      split; [exact Hsc|].
      exists iw. split; [exact Hltw|].
      split; [rewrite nth_error_app1 by lia; exact Hniw|].
      assert (Hsw' : scoped_sw (acc ++ [ev]) (canonical_rf (acc ++ [ev])) iw ir)
        by (apply scoped_sw_app_preserve; assumption).
      split; [apply rf_observes_app_preserve; assumption|].
      split; [exact Hsw'|apply HbSw; exact Hsw'].
    + rewrite nth_error_app2 in Hir by exact Hge.
      destruct (ir - length acc) as [|k]; [cbn in Hir; inversion Hir|cbn in Hir; destruct k; discriminate].
Qed.

Lemma tsi_append_local_reads : forall W S C m0 st reads acc g,
  trace_state_inv W S C m0 st acc ->
  g < W ->
  Forall (fun o => o < S) reads ->
  trace_state_inv W S C m0 st (acc ++ lower_local_reads S g (cs_mem st) reads).
Proof.
  intros W S C m0 st reads.
  induction reads as [|o rest IH]; intros acc g Hinv Hg Hreads.
  - cbn. rewrite app_nil_r. exact Hinv.
  - inversion Hreads as [|? ? Ho Hrest]; subst.
    cbn [lower_local_reads map].
    fold (lower_local_reads S g (cs_mem st) rest).
    replace (acc ++ mk_payload_event g OpPlainLoad S g o (cs_mem st (sym_addr S g o)) ::
                    lower_local_reads S g (cs_mem st) rest)
      with ((acc ++ [mk_payload_event g OpPlainLoad S g o (cs_mem st (sym_addr S g o))]) ++
            lower_local_reads S g (cs_mem st) rest)
      by (rewrite <- app_assoc; reflexivity).
    apply IH; [|exact Hg|exact Hrest].
    apply tsi_append_payload_read; assumption.
Qed.

Lemma tsi_append_payload_write : forall W S C m0 st acc g owner off val fault',
  trace_state_inv W S C m0 st acc ->
  g < W -> owner < W -> off < S ->
  trace_state_inv W S C m0
    (mk_coarse_state
       (mem_upd (cs_mem st) (sym_addr S owner off) val)
       (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) fault')
    (acc ++ [mk_payload_event g OpPlainStore S owner off val]).
Proof.
  intros W S C m0 st acc g owner off val fault' Hinv Hg How Hoff.
  set (ev := mk_payload_event g OpPlainStore S owner off val).
  constructor; cbn [cs_mem cs_sig cs_sig_scope cs_acq cs_exited cs_fault].
  - apply Forall_app; split; [exact (tsi_events_ok _ _ _ _ _ _ Hinv)|].
    constructor; [|constructor].
    left. exists g, OpPlainStore, owner, off, val.
    repeat split; auto.
  - intros g' off' Hg' Hoff'.
    rewrite last_scoped_write_app. cbn [last_scoped_write].
    unfold mem_upd.
    destruct (sym_addr S g' off' =? sym_addr S owner off) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq.
      destruct (sym_addr_injective S g' off' owner off Hoff' Hoff Eeq) as [-> ->].
      unfold ev, mk_payload_event.
      rewrite scoped_write_byte_value_mk_collective_same by reflexivity.
      reflexivity.
    + apply Nat.eqb_neq in Eeq.
      unfold ev, mk_payload_event.
      rewrite scoped_write_byte_value_mk_collective_diff.
      * exact (tsi_payload_mem _ _ _ _ _ _ Hinv g' off' Hg' Hoff').
      * unfold probe_event, mk_collective_event, se_address, payload_byte_addr; cbn. lia.
  - intros g' ch' Hg' Hch'.
    rewrite last_scoped_write_app. cbn [last_scoped_write].
    unfold ev, mk_payload_event.
    rewrite scoped_write_byte_value_mk_collective_diff.
    + pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv g' ch' Hg' Hch') as Hsig.
      destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C g' ch')) 0%nat)
        as [[j v]|] eqn:E; [|exact Hsig].
      destruct Hsig as [Hv Hnth].
      split; [exact Hv|].
      destruct (last_scoped_write_some _ _ _ _ _ E) as [_ [Hj _]].
      rewrite nth_error_app1 by exact Hj. exact Hnth.
    + unfold probe_event, mk_collective_event, se_address; cbn.
      intro Heq.
      pose proof (payload_signal_byte_addr_disjoint W S C owner off g' ch' How Hoff).
      lia.
  - apply seq_vis_app_single; [exact (tsi_seq_vis _ _ _ _ _ _ Hinv)|].
    intros Hread. cbn in Hread. discriminate.
  - intros ir g' peer' ch' sc_a v' Hch' Hneq Hir.
    destruct (Nat.lt_ge_cases ir (length acc)) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hir by exact Hlt.
      destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv _ _ _ _ _ _ Hch' Hneq Hir)
        as (Hsc & iw & Hltw & Hniw & Hrf & Hsw & _).
      split; [exact Hsc|].
      exists iw. split; [exact Hltw|].
      split; [rewrite nth_error_app1 by lia; exact Hniw|].
      assert (Hsw' : scoped_sw (acc ++ [ev]) (canonical_rf (acc ++ [ev])) iw ir)
        by (apply scoped_sw_app_preserve; assumption).
      split; [apply rf_observes_app_preserve; assumption|].
      split; [exact Hsw'|apply HbSw; exact Hsw'].
    + rewrite nth_error_app2 in Hir by exact Hge.
      destruct (ir - length acc) as [|k]; [cbn in Hir; inversion Hir|cbn in Hir; destruct k; discriminate].
Qed.

Lemma tsi_append_local_writes : forall W S C m0 out_view writes st acc g,
  trace_state_inv W S C m0 st acc ->
  g < W ->
  Forall (fun o => o < S) writes ->
  trace_state_inv W S C m0
    (mk_coarse_state
       (apply_local_writes S g out_view writes (cs_mem st))
       (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) (cs_fault st))
    (acc ++ lower_local_writes S g out_view writes).
Proof.
  intros W S C m0 out_view writes.
  induction writes as [|o rest IH]; intros st acc g Hinv Hg Hwrites.
  - cbn. rewrite app_nil_r. destruct st; exact Hinv.
  - inversion Hwrites as [|? ? Ho Hrest]; subst.
    cbn [apply_local_writes lower_local_writes map].
    fold (lower_local_writes S g out_view rest).
    replace (acc ++ mk_payload_event g OpPlainStore S g o (out_view o) ::
                    lower_local_writes S g out_view rest)
      with ((acc ++ [mk_payload_event g OpPlainStore S g o (out_view o)]) ++
            lower_local_writes S g out_view rest)
      by (rewrite <- app_assoc; reflexivity).
    set (st1 := mk_coarse_state (mem_upd (cs_mem st) (sym_addr S g o) (out_view o))
                  (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) (cs_fault st)).
    exact (IH st1 (acc ++ [mk_payload_event g OpPlainStore S g o (out_view o)]) g
             (tsi_append_payload_write W S C m0 st acc g g o (out_view o) (cs_fault st) Hinv Hg Hg Ho)
             Hg Hrest).
Qed.

Lemma tsi_step : forall W S C m0 st g op st' acc,
  trace_state_inv W S C m0 st acc ->
  coarse_step W S st g op st' ->
  op_channel_ok C op ->
  trace_state_inv W S C m0 st' (acc ++ lower_coarse_op W S C st g op).
Proof.
  intros W S C m0 st g op st' acc Hinv Hstep Hch.
  destruct Hstep.
  - (* CStepLocalPhase *)
    cbn [lower_coarse_op].
    rewrite app_assoc.
    apply tsi_append_local_writes; [|exact H|exact H2].
    apply tsi_append_local_reads; assumption.
  - (* CStepAsyncDrain *)
    cbn [lower_coarse_op]. rewrite app_nil_r. exact Hinv.
  - (* CStepGpuSettle *)
    cbn [lower_coarse_op]. rewrite app_nil_r. exact Hinv.
  - (* CStepSysRelease *)
    cbn [lower_coarse_op]. cbn [op_channel_ok] in Hch.
    set (vnew := Nat.max (cs_sig st g ch) ep).
    set (ev := mk_signal_event g (OpReleaseStore sc) W S C g ch vnew).
    constructor; cbn [cs_mem cs_sig cs_sig_scope cs_acq cs_exited cs_fault].
    + apply Forall_app; split; [exact (tsi_events_ok _ _ _ _ _ _ Hinv)|].
      constructor; [|constructor].
      right. exists g, (OpReleaseStore sc), g, ch, vnew.
      repeat split; [exact H|exact H|exact Hch|left; exists sc; reflexivity].
    + intros g' off' Hg' Hoff'.
      rewrite last_scoped_write_app. cbn [last_scoped_write].
      unfold ev, mk_signal_event.
      rewrite scoped_write_byte_value_mk_collective_diff.
      * exact (tsi_payload_mem _ _ _ _ _ _ Hinv g' off' Hg' Hoff').
      * unfold probe_event, mk_collective_event, se_address; cbn.
        pose proof (payload_signal_byte_addr_disjoint W S C g' off' g ch Hg' Hoff'). lia.
    + intros g' ch' Hg' Hch'.
      rewrite last_scoped_write_app. cbn [last_scoped_write].
      unfold nat_upd2, scope_upd2.
      destruct ((g' =? g) && (ch' =? ch)) eqn:Eeq.
      * apply Bool.andb_true_iff in Eeq as [Eg Ech].
        apply Nat.eqb_eq in Eg; apply Nat.eqb_eq in Ech; subst g' ch'.
        unfold ev, mk_signal_event.
        rewrite scoped_write_byte_value_mk_collective_same by reflexivity.
        split; [reflexivity|].
        rewrite nth_error_app2 by lia.
        replace (length acc + 0 - length acc)%nat with 0%nat by lia.
        reflexivity.
      * unfold ev, mk_signal_event.
        rewrite scoped_write_byte_value_mk_collective_diff.
        -- pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv g' ch' Hg' Hch') as Hsig.
           destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C g' ch')) 0%nat)
             as [[j v]|] eqn:E; [|exact Hsig].
           destruct Hsig as [Hv Hnth].
           split; [exact Hv|].
           destruct (last_scoped_write_some _ _ _ _ _ E) as [_ [Hj _]].
           rewrite nth_error_app1 by exact Hj. exact Hnth.
        -- unfold probe_event, mk_collective_event, se_address; cbn.
           intro Heq.
           assert (Haddr : signal_byte_addr W S C g' ch' = signal_byte_addr W S C g ch) by lia.
           destruct (signal_byte_addr_injective W S C g' ch' g ch Hch' Hch Haddr) as [-> ->].
           rewrite !Nat.eqb_refl in Eeq. discriminate.
    + apply seq_vis_app_single; [exact (tsi_seq_vis _ _ _ _ _ _ Hinv)|].
      intros Hread. cbn in Hread. discriminate.
    + intros ir g' peer' ch' sc_a v' Hch' Hneq Hir.
      destruct (Nat.lt_ge_cases ir (length acc)) as [Hlt|Hge].
      * rewrite nth_error_app1 in Hir by exact Hlt.
        destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv _ _ _ _ _ _ Hch' Hneq Hir)
          as (Hsc & iw & Hltw & Hniw & Hrf & Hsw & _).
        split; [exact Hsc|].
        exists iw. split; [exact Hltw|].
        split; [rewrite nth_error_app1 by lia; exact Hniw|].
        assert (Hsw' : scoped_sw (acc ++ [ev]) (canonical_rf (acc ++ [ev])) iw ir)
          by (apply scoped_sw_app_preserve; assumption).
        split; [apply rf_observes_app_preserve; assumption|].
        split; [exact Hsw'|apply HbSw; exact Hsw'].
      * rewrite nth_error_app2 in Hir by exact Hge.
        destruct (ir - length acc) as [|k]; [cbn in Hir; inversion Hir|cbn in Hir; destruct k; discriminate].
  - (* CStepSysAcquire *)
    cbn [lower_coarse_op]. cbn [op_channel_ok] in Hch.
    set (vsig := cs_sig st peer ch).
    set (ev := mk_signal_event g (OpAcquireLoad sc) W S C peer ch vsig).
    constructor; cbn [cs_mem cs_sig cs_sig_scope cs_acq cs_exited cs_fault].
    + apply Forall_app; split; [exact (tsi_events_ok _ _ _ _ _ _ Hinv)|].
      constructor; [|constructor].
      right. exists g, (OpAcquireLoad sc), peer, ch, vsig.
      repeat split; [exact H|exact H0|exact Hch|right; exists sc; reflexivity].
    + intros g' off' Hg' Hoff'.
      rewrite last_scoped_write_app. cbn [last_scoped_write].
      unfold ev, mk_signal_event.
      rewrite scoped_write_byte_value_mk_collective_read by reflexivity.
      exact (tsi_payload_mem _ _ _ _ _ _ Hinv g' off' Hg' Hoff').
    + intros g' ch' Hg' Hch'.
      rewrite last_scoped_write_app. cbn [last_scoped_write].
      unfold ev, mk_signal_event.
      rewrite scoped_write_byte_value_mk_collective_read by reflexivity.
      pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv g' ch' Hg' Hch') as Hsig.
      destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C g' ch')) 0%nat)
        as [[j v]|] eqn:E; [|exact Hsig].
      destruct Hsig as [Hv Hnth].
      split; [exact Hv|].
      destruct (last_scoped_write_some _ _ _ _ _ E) as [_ [Hj _]].
      rewrite nth_error_app1 by exact Hj. exact Hnth.
    + apply seq_vis_app_single; [exact (tsi_seq_vis _ _ _ _ _ _ Hinv)|].
      intros _ byte value Hbyte Hv.
      assert (Hb0 : byte = 0%nat) by (cbn in Hbyte; lia). subst byte.
      cbn in Hv. inversion Hv; subst value.
      rewrite (last_scoped_write_ext acc ev (probe_event (signal_byte_addr W S C peer ch)) 0%nat
                 eq_refl eq_refl).
      pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv peer ch H0 Hch) as Hsm.
      destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C peer ch)) 0%nat)
        as [[j v]|].
      * destruct Hsm as [Hv0 _]. f_equal. exact Hv0.
      * destruct Hsm as [Hv0 _].
        rewrite initial_byte_mem_signal with (W := W) (S := S) (C := C) (g := peer) (ch := ch)
          by reflexivity.
        unfold vsig. rewrite Hv0. reflexivity.
    + intros ir g' peer' ch' sc_a v' Hch' Hneq Hir.
      destruct (Nat.lt_ge_cases ir (length acc)) as [Hlt|Hge].
      * rewrite nth_error_app1 in Hir by exact Hlt.
        destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv _ _ _ _ _ _ Hch' Hneq Hir)
          as (Hsc & iw & Hltw & Hniw & Hrf & Hsw & _).
        split; [exact Hsc|].
        exists iw. split; [exact Hltw|].
        split; [rewrite nth_error_app1 by lia; exact Hniw|].
        assert (Hsw' : scoped_sw (acc ++ [ev]) (canonical_rf (acc ++ [ev])) iw ir)
          by (apply scoped_sw_app_preserve; assumption).
        split; [apply rf_observes_app_preserve; assumption|].
        split; [exact Hsw'|apply HbSw; exact Hsw'].
      * rewrite nth_error_app2 in Hir by exact Hge.
        destruct (ir - length acc) as [|k] eqn:Ediff;
          [|cbn in Hir; destruct k; discriminate].
        cbn in Hir. inversion Hir as [[Hg_eq Hsc_eq Hoff_eq Hv_eq]].
        assert (Hir_eq : ir = length acc) by lia. subst ir.
        assert (Hg_nat : g = g') by lia. subst g'.
        subst sc_a.
        apply Nat2Z.inj in Hv_eq. subst v'.
        destruct (signal_byte_addr_injective W S C peer' ch' peer ch Hch' Hch (eq_sym Hoff_eq)) as [-> ->].
        destruct (morally_strong_cross_gpu_both_sys _ _ peer g ltac:(lia) H3) as [Hsc_r Hsc_a].
        subst sc.
        split; [reflexivity|].
        pose proof (tsi_signal_mem _ _ _ _ _ _ Hinv peer ch H0 Hch) as Hsm.
        destruct (last_scoped_write acc (probe_event (signal_byte_addr W S C peer ch)) 0%nat)
          as [[iw vw]|] eqn:Elast.
        -- destruct Hsm as [Hvw Hniw].
           rewrite Hsc_r in Hniw.
           destruct (last_scoped_write_some _ _ _ _ _ Elast) as [_ [Hltw _]].
           assert (Hniw' : nth_error (acc ++ [ev]) iw =
                             Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch vsig)).
           { rewrite nth_error_app1 by exact Hltw. exact Hniw. }
           assert (Hnir' : nth_error (acc ++ [ev]) (length acc) =
                             Some (mk_signal_event g (OpAcquireLoad ScopeSys) W S C peer ch vsig)).
           { rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
           assert (Hrf_can : canonical_rf (acc ++ [ev]) iw (length acc)).
           { exists ev, vw.
             split; [exact Hnir'|].
             split; [reflexivity|].
             rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn].
             rewrite app_nil_r.
             rewrite (last_scoped_write_ext acc ev (probe_event (signal_byte_addr W S C peer ch))
                        0%nat eq_refl eq_refl).
             exact Elast. }
           destruct (cross_gpu_sys_release_acquire_induces_scoped_sw
                       W S C (acc ++ [ev]) (canonical_rf (acc ++ [ev]))
                       iw (length acc) peer g ch ep ep vsig
                       Hltw ltac:(lia) H2 Hniw' Hnir' Hrf_can)
             as (Hsw & Hhb & _).
           exists iw.
           repeat split; try assumption.
           eexists _, _.
           split; [exact Hniw'|split; [exact Hnir'|]].
           repeat split; reflexivity.
        -- destruct Hsm as [_ Hcta]. rewrite Hsc_r in Hcta. discriminate.
  - (* CStepRemoteCopy *)
    cbn [lower_coarse_op].
    replace (acc ++ [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off));
                     mk_payload_event g OpPlainStore S g dst_off (cs_mem st (sym_addr S peer peer_off))])
      with ((acc ++ [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off))]) ++
            [mk_payload_event g OpPlainStore S g dst_off (cs_mem st (sym_addr S peer peer_off))])
      by (rewrite <- app_assoc; reflexivity).
    apply tsi_append_payload_write; [|exact H|exact H|exact H2].
    apply tsi_append_payload_read; assumption.
  - (* CStepRemoteAdd *)
    cbn [lower_coarse_op].
    replace (acc ++ [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off));
                     mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off));
                     mk_payload_event g OpPlainStore S g dst_off
                       (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off))])
      with (((acc ++ [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off))]) ++
             [mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off))]) ++
            [mk_payload_event g OpPlainStore S g dst_off
               (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off))])
      by (rewrite <- !app_assoc; reflexivity).
    apply tsi_append_payload_write; [|exact H|exact H|exact H3].
    apply tsi_append_payload_read; [|exact H|exact H|exact H2].
    apply tsi_append_payload_read; assumption.
  - (* CStepRemoteWrite *)
    cbn [lower_coarse_op].
    replace (acc ++ [mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off));
                     mk_payload_event g OpPlainStore S peer dst_off (cs_mem st (sym_addr S g local_off))])
      with ((acc ++ [mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off))]) ++
            [mk_payload_event g OpPlainStore S peer dst_off (cs_mem st (sym_addr S g local_off))])
      by (rewrite <- app_assoc; reflexivity).
    apply tsi_append_payload_write; [|exact H|exact H0|exact H2].
    apply tsi_append_payload_read; assumption.
  - (* CStepExit *)
    cbn [lower_coarse_op]. rewrite app_nil_r.
    constructor; try exact (tsi_events_ok _ _ _ _ _ _ Hinv);
      try exact (tsi_payload_mem _ _ _ _ _ _ Hinv);
      try exact (tsi_signal_mem _ _ _ _ _ _ Hinv);
      try exact (tsi_seq_vis _ _ _ _ _ _ Hinv);
      try exact (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv).
Qed.

Lemma tsi_init : forall W S C m0,
  trace_state_inv W S C m0 (coarse_init m0) [].
Proof.
  intros W S C m0.
  constructor; cbn.
  - constructor.
  - intros g off _ _. reflexivity.
  - intros g ch _ _. split; reflexivity.
  - intros i r byte value Hir. destruct i; discriminate.
  - intros ir g peer ch sc_a v _ _ Hir. destruct ir; discriminate.
Qed.

Lemma tsi_coarse_steps_aux : forall W S C m0 st0 tr st1 acc,
  trace_state_inv W S C m0 st0 acc ->
  coarse_steps W S st0 tr st1 ->
  trace_channels_ok C tr ->
  trace_state_inv W S C m0 st1 (acc ++ lower_coarse_trace W S C st0 tr).
Proof.
  intros W S C m0 st0 tr st1 acc Hinv Hsteps.
  revert acc Hinv.
  induction Hsteps as [st | st0 g op st1 rest st2 Hstep Hrest IH]; intros acc Hinv Hch.
  - cbn. rewrite app_nil_r. exact Hinv.
  - inversion Hch as [|? ? Hch_hd Hch_tl]; subst.
    cbn [lower_coarse_trace].
    rewrite <- (coarse_step_det _ _ _ _ _ _ Hstep).
    rewrite app_assoc.
    apply IH; [|exact Hch_tl].
    apply tsi_step; assumption.
Qed.

Theorem lower_coarse_trace_inv : forall W S C m0 tr st,
  coarse_steps W S (coarse_init m0) tr st ->
  trace_channels_ok C tr ->
  trace_state_inv W S C m0 st (lower_coarse_trace W S C (coarse_init m0) tr).
Proof.
  intros W S C m0 tr st Hsteps Hch.
  change (lower_coarse_trace W S C (coarse_init m0) tr)
    with ([] ++ lower_coarse_trace W S C (coarse_init m0) tr).
  apply tsi_coarse_steps_aux; [apply tsi_init|exact Hsteps|exact Hch].
Qed.

(** ** 6. Protocol-Level [ScopeSys] & DRF-RA Bridge Theorems *)

Lemma cprog_steps_preserves_forall : forall (Q : coarse_op -> Prop) W S st0 rem0 tr st1 rem1,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  (forall g, g < W -> Forall Q (rem0 g)) ->
  Forall (fun p => fst p < W /\ Q (snd p)) tr.
Proof.
  intros Q W S st0 rem0 tr st1 rem1 Hsteps.
  remember (st0, rem0) as cfg0 eqn:E0.
  remember (st1, rem1) as cfg1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [cfg | cfg0 ev cfg1 rest cfg2 Hstep Hrest IH];
    intros st0 rem0 st1 rem1 E0 E1 Hrem.
  - constructor.
  - subst cfg0. inversion Hstep as [? ? g op rest0 st' Hg Hrem_eq Hcstep]; subst.
    specialize (Hrem g Hg) as Hremg.
    rewrite Hrem_eq in Hremg. inversion Hremg as [|? ? Hq Hrest_q]; subst.
    constructor; [split; assumption|].
    eapply IH; [reflexivity|reflexivity|].
    intros q Hqlt. unfold rem_upd.
    destruct (q =? g) eqn:Eqg; [exact Hrest_q|apply Hrem; exact Hqlt].
Qed.

Definition trace_all_signals_sys (trace : list scoped_event) : Prop :=
  Forall (fun e =>
    match se_op e with
    | OpReleaseStore sc | OpAcquireLoad sc => sc = ScopeSys
    | _ => True
    end) trace.

Lemma lower_coarse_op_signals_sys : forall W S C st g op,
  (match op with CSysRelease sc _ _ | CSysAcquire sc _ _ _ => sc = ScopeSys | _ => True end) ->
  trace_all_signals_sys (lower_coarse_op W S C st g op).
Proof.
  intros W S C st g op Hsys.
  unfold trace_all_signals_sys.
  destruct op; cbn; repeat constructor; try exact Hsys.
  - apply Forall_app; split; unfold lower_local_reads, lower_local_writes;
      rewrite Forall_map; apply Forall_forall; intros; exact I.
Qed.

Lemma lower_coarse_trace_signals_sys : forall W S C st tr,
  Forall (fun p =>
    match snd p with CSysRelease sc _ _ | CSysAcquire sc _ _ _ => sc = ScopeSys | _ => True end) tr ->
  trace_all_signals_sys (lower_coarse_trace W S C st tr).
Proof.
  intros W S C st tr. revert st.
  induction tr as [|[g op] rest IH]; intros st Hall.
  - constructor.
  - inversion Hall as [|? ? Hhd Htl]; subst.
    cbn [lower_coarse_trace].
    apply Forall_app; split; [apply lower_coarse_op_signals_sys; exact Hhd | apply IH; exact Htl].
Qed.

Lemma protocol_semantic_ok_signals_sys : forall P m0 tr st rem,
  protocol_semantic_ok P ->
  cprog_steps (mp_world_size P) (mp_buf_slots P)
    (coarse_init m0, rem_init P) tr (st, rem) ->
  trace_all_signals_sys
    (lower_coarse_trace (mp_world_size P) (mp_buf_slots P) (mp_num_channels P)
       (coarse_init m0) tr).
Proof.
  intros P m0 tr st rem Hsem Hsteps.
  apply lower_coarse_trace_signals_sys.
  pose proof (cprog_steps_preserves_forall
                (fun op => match op with CSysRelease sc _ _ | CSysAcquire sc _ _ _ => sc = ScopeSys | _ => True end)
                _ _ _ _ _ _ _ Hsteps (ps_sys_scoped _ Hsem)) as Hall.
  eapply Forall_impl; [|exact Hall].
  intros p [_ H]. exact H.
Qed.

(** Single-writer-per-epoch cross-GPU handoff discipline on a lowered trace:
    any two conflicting cross-GPU payload accesses [i < j] are ordered by
    [scoped_hb] (e.g., via an intervening [.sys] release/acquire handoff). *)
Definition cross_gpu_payload_handoff_discipline
    (W S : nat) (trace : list scoped_event) (rf : nat -> nat -> Prop) : Prop :=
  forall i j ei ej,
    (i < j)%nat ->
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    is_payload_event W S ei ->
    is_payload_event W S ej ->
    se_thread ei <> se_thread ej ->
    scoped_byte_conflict ei ej ->
    scoped_hb trace rf i j.

(** Because signal-signal pairs are non-plain, payload-signal pairs are byte-disjoint,
    and same-GPU payload pairs are [scoped_po]-ordered, global [drf_ra_race_free]
    reduces strictly to cross-GPU payload handoff discipline. *)
Theorem lowered_trace_drf_ra_from_handoff : forall W S C trace rf,
  Forall (collective_event_ok W S C) trace ->
  cross_gpu_payload_handoff_discipline W S trace rf ->
  drf_ra_race_free trace rf.
Proof.
  intros W S C trace rf Hok Hdisc i j Hrace.
  pose proof Hrace as [Hneq (a & b & Ha & Hb & Hconf & Hpl & Hno1 & Hno2)].
  assert (Hoka : collective_event_ok W S C a).
  { rewrite Forall_forall in Hok. apply Hok. eapply nth_error_In; exact Ha. }
  assert (Hokb : collective_event_ok W S C b).
  { rewrite Forall_forall in Hok. apply Hok. eapply nth_error_In; exact Hb. }
  destruct Hoka as [Hpa|Hsa]; destruct Hokb as [Hpb|Hsb].
  - destruct (scoped_thread_eqb (se_thread a) (se_thread b)) eqn:Eth.
    + apply scoped_thread_eqb_spec in Eth.
      exact (same_gpu_events_no_data_race trace rf i j a b Ha Hb Eth Hrace).
    + assert (Hthneq : se_thread a <> se_thread b).
      { intro Heq. apply scoped_thread_eqb_spec in Heq. congruence. }
      destruct (Nat.lt_trichotomy i j) as [Hlt|[Heq|Hgt]].
      * exact (Hno1 (Hdisc i j a b Hlt Ha Hb Hpa Hpb Hthneq Hconf)).
      * contradiction.
      * apply scoped_byte_conflict_sym in Hconf.
        exact (Hno2 (Hdisc j i b a Hgt Hb Ha Hpb Hpa (fun Heq => Hthneq (eq_sym Heq)) Hconf)).
  - destruct (payload_signal_events_disjoint W S C a b Hpa Hsb) as [_ [Hnc _]].
    exact (Hnc Hconf).
  - destruct (payload_signal_events_disjoint W S C b a Hpb Hsa) as [_ [_ Hnc]].
    exact (Hnc Hconf).
  - exact (signal_events_no_data_race W S C trace rf i j a b Ha Hb Hsa Hsb Hrace).
Qed.

(** ** 6b. Non-Circular Derivation of Cross-GPU Handoff Discipline from [protocol_semantic_ok] *)

Fixpoint lower_trace_offset (W S C : nat) (st : coarse_state)
    (tr : list (nat * coarse_op)) (k : nat) : nat :=
  match k, tr with
  | 0%nat, _ | _, [] => 0%nat
  | Datatypes.S k', (g, op) :: rest =>
      length (lower_coarse_op W S C st g op) +
      lower_trace_offset W S C (coarse_next_state S st g op) rest k'
  end.

Lemma lower_coarse_trace_locate : forall W S C st tr i e,
  nth_error (lower_coarse_trace W S C st tr) i = Some e ->
  exists k g op off_in_op,
    nth_error tr k = Some (g, op) /\
    let st_k := coarse_run_state S st (firstn k tr) in
    nth_error (lower_coarse_op W S C st_k g op) off_in_op = Some e /\
    i = lower_trace_offset W S C st tr k + off_in_op /\
    (off_in_op < length (lower_coarse_op W S C st_k g op))%nat.
Proof.
  intros W S C st tr. revert st.
  induction tr as [|[g op] rest IH]; intros st i e Hi.
  - cbn in Hi. destruct i; discriminate.
  - cbn [lower_coarse_trace] in Hi.
    destruct (Nat.lt_ge_cases i (length (lower_coarse_op W S C st g op))) as [Hlt | Hge].
    + rewrite nth_error_app1 in Hi by exact Hlt.
      exists 0%nat, g, op, i.
      cbn [nth_error firstn coarse_run_state lower_trace_offset].
      repeat split; try assumption; lia.
    + rewrite nth_error_app2 in Hi by exact Hge.
      destruct (IH (coarse_next_state S st g op) (i - length (lower_coarse_op W S C st g op)) e Hi)
        as (k & g' & op' & off & Hnth & Hstep & Hidx & Hoff).
      exists (Datatypes.S k), g', op', off.
      cbn [nth_error firstn coarse_run_state lower_trace_offset].
      repeat split; try assumption; lia.
Qed.

Lemma lower_trace_offset_strict_lt : forall W S C st tr k1 k2 g1 op1 off1,
  (k1 < k2)%nat ->
  nth_error tr k1 = Some (g1, op1) ->
  (off1 < length (lower_coarse_op W S C (coarse_run_state S st (firstn k1 tr)) g1 op1))%nat ->
  (lower_trace_offset W S C st tr k1 + off1 < lower_trace_offset W S C st tr k2)%nat.
Proof.
  intros W S C st tr. revert st.
  induction tr as [|[g op] rest IH]; intros st k1 k2 g1 op1 off1 Hlt Hk1 Hoff.
  - destruct k1; discriminate.
  - destruct k1 as [|k1']; destruct k2 as [|k2']; try lia.
    + cbn [nth_error] in Hk1. inversion Hk1; subst g1 op1.
      cbn [firstn coarse_run_state] in Hoff.
      cbn [lower_trace_offset]. lia.
    + cbn [nth_error] in Hk1.
      cbn [firstn coarse_run_state] in Hoff.
      cbn [lower_trace_offset].
      specialize (IH (coarse_next_state S st g op) k1' k2' g1 op1 off1 ltac:(lia) Hk1 Hoff).
      lia.
Qed.

Lemma lower_coarse_trace_at_coarse_step : forall W S C st tr k g op off_in_op,
  nth_error tr k = Some (g, op) ->
  (off_in_op < length (lower_coarse_op W S C (coarse_run_state S st (firstn k tr)) g op))%nat ->
  nth_error (lower_coarse_trace W S C st tr) (lower_trace_offset W S C st tr k + off_in_op) =
  nth_error (lower_coarse_op W S C (coarse_run_state S st (firstn k tr)) g op) off_in_op.
Proof.
  intros W S C st tr. revert st.
  induction tr as [|[g0 op0] rest IH]; intros st k g op off_in_op Hk Hoff.
  - destruct k; discriminate.
  - destruct k as [|k'].
    + cbn [nth_error] in Hk. inversion Hk; subst g0 op0.
      cbn [firstn coarse_run_state lower_trace_offset lower_coarse_trace] in *.
      rewrite nth_error_app1 by exact Hoff. reflexivity.
    + cbn [nth_error] in Hk.
      cbn [firstn coarse_run_state lower_trace_offset lower_coarse_trace] in *.
      rewrite <- Nat.add_assoc.
      rewrite nth_error_app2 by lia.
      rewrite Nat.add_comm, Nat.add_sub.
      apply IH; assumption.
Qed.

Lemma coarse_steps_nth_step : forall W S st0 tr st1 k g op,
  coarse_steps W S st0 tr st1 ->
  nth_error tr k = Some (g, op) ->
  exists st',
    coarse_step W S (coarse_run_state S st0 (firstn k tr)) g op st'.
Proof.
  intros W S st0 tr st1 k g op Hsteps. revert k.
  induction Hsteps as [st | st0 g0 op0 st_m rest st2 Hstep Hrest IH]; intros [|k] Hk; cbn in Hk.
  - discriminate.
  - discriminate.
  - inversion Hk; subst g0 op0. exists st_m. exact Hstep.
  - cbn [firstn coarse_run_state]. rewrite <- (coarse_step_det _ _ _ _ _ _ Hstep).
    apply IH. exact Hk.
Qed.

Lemma lower_coarse_op_payload_semantics : forall W S C st g op st' e g_e op_e owner off v,
  coarse_step W S st g op st' ->
  In e (lower_coarse_op W S C st g op) ->
  owner < W -> off < S ->
  e = mk_payload_event g_e op_e S owner off v ->
  g_e = g /\
  (op_e = OpPlainLoad -> op_reads_payload g owner off op = true) /\
  (op_e = OpPlainStore -> op_writes_payload g owner off op = true).
Proof.
  intros W S C st g op st' e g_e op_e owner off v Hstep Hin How Hoff Heq.
  destruct Hstep; cbn [lower_coarse_op] in Hin; try contradiction.
  - (* CLocalPhase *)
    apply in_app_or in Hin as [Hr | Hw].
    + unfold lower_local_reads in Hr. apply in_map_iff in Hr as [o [Heo Ho]].
      rewrite Heq in Heo.
      unfold mk_payload_event, mk_collective_event, gpu_agent in Heo.
      injection Heo as Hg_eq Hop_eq Haddr_eq _.
      assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      assert (Ho_lt : o < S) by (rewrite Forall_forall in H1; apply H1; exact Ho).
      destruct (payload_byte_addr_injective S g o owner off Ho_lt Hoff Haddr_eq) as [Hgo Hoo].
      subst g_e op_e owner off.
      repeat split; try discriminate.
      intros _. cbn [op_reads_payload]. rewrite Nat.eqb_refl. cbn [andb].
      apply existsb_exists. exists o. split; [exact Ho | apply Nat.eqb_refl].
    + unfold lower_local_writes in Hw. apply in_map_iff in Hw as [o [Heo Ho]].
      rewrite Heq in Heo.
      unfold mk_payload_event, mk_collective_event, gpu_agent in Heo.
      injection Heo as Hg_eq Hop_eq Haddr_eq _.
      assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      assert (Ho_lt : o < S) by (rewrite Forall_forall in H2; apply H2; exact Ho).
      destruct (payload_byte_addr_injective S g o owner off Ho_lt Hoff Haddr_eq) as [Hgo Hoo].
      subst g_e op_e owner off.
      repeat split; try discriminate.
      intros _. cbn [op_writes_payload]. rewrite Nat.eqb_refl. cbn [andb].
      apply existsb_exists. exists o. split; [exact Ho | apply Nat.eqb_refl].
  - (* CSysRelease *)
    destruct Hin as [He | []]; rewrite Heq in He;
      unfold mk_payload_event, mk_signal_event, mk_collective_event in He;
      injection He as _ Hop_eq Haddr_eq _;
      subst op_e;
      exfalso; exact (payload_signal_byte_addr_disjoint W S C owner off g ch How Hoff (eq_sym Haddr_eq)).
  - (* CSysAcquire *)
    destruct Hin as [He | []]; rewrite Heq in He;
      unfold mk_payload_event, mk_signal_event, mk_collective_event in He;
      injection He as _ Hop_eq Haddr_eq _;
      subst op_e;
      exfalso; exact (payload_signal_byte_addr_disjoint W S C owner off peer ch How Hoff (eq_sym Haddr_eq)).
  - (* CRemoteCopy *)
    destruct Hin as [He | [He | []]]; rewrite Heq in He;
      unfold mk_payload_event, mk_collective_event, gpu_agent in He;
      injection He as Hg_eq Hop_eq Haddr_eq _.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S peer peer_off owner off H1 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_reads_payload]. rewrite !Nat.eqb_refl. reflexivity.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S g dst_off owner off H2 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_writes_payload]. rewrite !Nat.eqb_refl. reflexivity.
  - (* CRemoteAdd *)
    destruct Hin as [He | [He | [He | []]]]; rewrite Heq in He;
      unfold mk_payload_event, mk_collective_event, gpu_agent in He;
      injection He as Hg_eq Hop_eq Haddr_eq _.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S peer peer_off owner off H1 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_reads_payload]. rewrite !Nat.eqb_refl. reflexivity.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S g local_off owner off H2 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_reads_payload]. rewrite !Nat.eqb_refl, Bool.orb_true_r. reflexivity.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S g dst_off owner off H3 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_writes_payload]. rewrite !Nat.eqb_refl. reflexivity.
  - (* CRemoteWrite *)
    destruct Hin as [He | [He | []]]; rewrite Heq in He;
      unfold mk_payload_event, mk_collective_event, gpu_agent in He;
      injection He as Hg_eq Hop_eq Haddr_eq _.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S g local_off owner off H1 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_reads_payload]. rewrite !Nat.eqb_refl. reflexivity.
    + assert (Hg_e : g_e = g) by (inversion Hg_eq; lia).
      destruct (payload_byte_addr_injective S peer dst_off owner off H2 Hoff Haddr_eq) as [-> ->].
      subst g_e op_e. repeat split; try discriminate.
      intros _. cbn [op_writes_payload]. rewrite !Nat.eqb_refl. reflexivity.
Qed.

(** Genuine Non-Circular Seam-3 Handoff Derivation:
    For ANY execution of a [protocol_semantic_ok P] protocol with channels [< C],
    [cross_gpu_payload_handoff_discipline] is PROVED (not assumed!) directly from
    [ps_cross_gpu_conflict_ordered] + [tsi_cross_gpu_acq_sw] + [scoped_po]. *)
Theorem protocol_semantic_ok_cross_gpu_handoff :
  forall P m0 tr st rem,
    let W := mp_world_size P in
    let S := mp_buf_slots P in
    let C := mp_num_channels P in
    let trace := lower_coarse_trace W S C (coarse_init m0) tr in
    let rf := canonical_rf trace in
    protocol_semantic_ok P ->
    cprog_steps W S (coarse_init m0, rem_init P) tr (st, rem) ->
    trace_channels_ok C tr ->
    cross_gpu_payload_handoff_discipline W S trace rf.
Proof.
  intros P m0 tr st rem W S C trace rf Hsem Hsteps Hch
         i j ei ej Hlt Hi Hj Hpi Hpj Hthneq Hconf.
  pose proof (cprog_steps_to_coarse_steps _ _ _ _ _ _ _ Hsteps) as Hcsteps.
  pose proof (lower_coarse_trace_inv W S C m0 tr st Hcsteps Hch) as Hinv.
  destruct Hpi as (gi & opi & owi & offi & vi & Hgi & Howi & Hoffi & Hopi_cases & Hei).
  destruct Hpj as (gj & opj & owj & offj & vj & Hgj & Howj & Hoffj & Hopj_cases & Hej).
  (* Extract address equality and conflict direction from scoped_byte_conflict *)
  destruct Hconf as (_ & _ & _ & [Hov1 Hov2] & Hw_either).
  rewrite Hei, Hej in Hov1, Hov2, Hw_either.
  unfold se_address, se_end, mk_payload_event, mk_collective_event in Hov1, Hov2; cbn in Hov1, Hov2.
  assert (Haddr_eq : payload_byte_addr S owi offi = payload_byte_addr S owj offj) by lia.
  destruct (payload_byte_addr_injective S owi offi owj offj Hoffi Hoffj Haddr_eq) as [<- <-].
  (* Locate i and j in tr *)
  destruct (lower_coarse_trace_locate W S C (coarse_init m0) tr i ei Hi)
    as (k1 & g1 & op1 & off1 & Hk1 & Hop1_nth & Hi_eq & Hoff1_lt).
  destruct (lower_coarse_trace_locate W S C (coarse_init m0) tr j ej Hj)
    as (k2 & g2 & op2 & off2 & Hk2 & Hop2_nth & Hj_eq & Hoff2_lt).
  destruct (coarse_steps_nth_step _ _ _ _ _ _ _ _ Hcsteps Hk1) as [st1' Hcstep1].
  destruct (coarse_steps_nth_step _ _ _ _ _ _ _ _ Hcsteps Hk2) as [st2' Hcstep2].
  destruct (lower_coarse_op_payload_semantics W S C _ g1 op1 st1' ei gi opi owi offi vi
              Hcstep1 (nth_error_In _ _ Hop1_nth) Howi Hoffi Hei)
    as (Hg1_eq & Hread1 & Hwrite1).
  destruct (lower_coarse_op_payload_semantics W S C _ g2 op2 st2' ej gj opj owi offi vj
              Hcstep2 (nth_error_In _ _ Hop2_nth) Howi Hoffi Hej)
    as (Hg2_eq & Hread2 & Hwrite2).
  subst gi gj.
  assert (Hgneq : g1 <> g2).
  { intro Heq. apply Hthneq. rewrite Hei, Hej, Heq. reflexivity. }
  assert (Hk_lt : (k1 < k2)%nat).
  { destruct (Nat.lt_trichotomy k1 k2) as [Hlt' | [Heq | Hgt]].
    - exact Hlt'.
    - subst k2. rewrite Hk1 in Hk2. inversion Hk2. congruence.
    - pose proof (lower_trace_offset_strict_lt W S C (coarse_init m0) tr k2 k1 g2 op2 off2 Hgt Hk2 Hoff2_lt).
      lia. }
  assert (Hops_conf : ops_payload_conflict g1 op1 g2 op2 owi offi).
  { destruct Hopi_cases as [-> | ->]; destruct Hopj_cases as [-> | ->].
    - cbn in Hw_either. destruct Hw_either; discriminate.
    - right. split; [apply Hread1; reflexivity | apply Hwrite2; reflexivity].
    - left. split; [apply Hwrite1; reflexivity | left; apply Hread2; reflexivity].
    - left. split; [apply Hwrite1; reflexivity | right; apply Hwrite2; reflexivity]. }
  (* Apply ps_cross_gpu_conflict_ordered to obtain k1 < k_rel < k_acq < k2 *)
  destruct (ps_cross_gpu_conflict_ordered P Hsem m0 tr st rem k1 k2 g1 op1 g2 op2 owi offi
              Hsteps Hk_lt Hk1 Hk2 Hgneq Hops_conf)
    as (k_rel & k_acq & ch & ep_rel & ep_acq & Hlt_r & Hlt_ra & Hlt_a & Hk_rel & Hk_acq).
  assert (Hch_lt : ch < C).
  { unfold trace_channels_ok in Hch. rewrite Forall_forall in Hch.
    exact (Hch (g1, CSysRelease ScopeSys ch ep_rel) (nth_error_In _ _ Hk_rel)). }
  set (i_rel := lower_trace_offset W S C (coarse_init m0) tr k_rel).
  set (i_acq := lower_trace_offset W S C (coarse_init m0) tr k_acq).
  set (st_rel := coarse_run_state S (coarse_init m0) (firstn k_rel tr)).
  set (st_acq := coarse_run_state S (coarse_init m0) (firstn k_acq tr)).
  assert (Hi_rel_lt : (i < i_rel)%nat).
  { rewrite Hi_eq. exact (lower_trace_offset_strict_lt W S C (coarse_init m0) tr k1 k_rel g1 op1 off1 Hlt_r Hk1 Hoff1_lt). }
  assert (Hi_ra_lt : (i_rel < i_acq)%nat).
  { pose proof (lower_trace_offset_strict_lt W S C (coarse_init m0) tr k_rel k_acq g1 (CSysRelease ScopeSys ch ep_rel) 0%nat Hlt_ra Hk_rel ltac:(cbn; lia)).
    unfold i_rel, i_acq; lia. }
  assert (Hi_acq_lt : (i_acq < j)%nat).
  { rewrite Hj_eq.
    pose proof (lower_trace_offset_strict_lt W S C (coarse_init m0) tr k_acq k2 g2 (CSysAcquire ScopeSys g1 ch ep_acq) 0%nat Hlt_a Hk_acq ltac:(cbn; lia)).
    unfold i_acq; lia. }
  assert (Hnth_rel : nth_error trace i_rel =
    Some (mk_signal_event g1 (OpReleaseStore ScopeSys) W S C g1 ch (Nat.max (cs_sig st_rel g1 ch) ep_rel))).
  { unfold trace, i_rel.
    replace (lower_trace_offset W S C (coarse_init m0) tr k_rel)
      with (lower_trace_offset W S C (coarse_init m0) tr k_rel + 0%nat) by lia.
    rewrite (lower_coarse_trace_at_coarse_step W S C (coarse_init m0) tr k_rel g1 (CSysRelease ScopeSys ch ep_rel) 0%nat Hk_rel ltac:(cbn; lia)).
    reflexivity. }
  assert (Hnth_acq : nth_error trace i_acq =
    Some (mk_signal_event g2 (OpAcquireLoad ScopeSys) W S C g1 ch (cs_sig st_acq g1 ch))).
  { unfold trace, i_acq.
    replace (lower_trace_offset W S C (coarse_init m0) tr k_acq)
      with (lower_trace_offset W S C (coarse_init m0) tr k_acq + 0%nat) by lia.
    rewrite (lower_coarse_trace_at_coarse_step W S C (coarse_init m0) tr k_acq g2 (CSysAcquire ScopeSys g1 ch ep_acq) 0%nat Hk_acq ltac:(cbn; lia)).
    reflexivity. }
  (* Apply tsi_cross_gpu_acq_sw at i_acq to get iw with scoped_sw iw i_acq *)
  destruct (tsi_cross_gpu_acq_sw W S C m0 st trace Hinv i_acq g2 g1 ch ScopeSys (cs_sig st_acq g1 ch)
              Hch_lt ltac:(congruence) Hnth_acq)
    as (_ & iw & Hlt_iw & Hnth_iw & Hrf_iw & Hsw_iw & _).
  (* Because iw is the LAST write to signal (g1, ch) before i_acq, and i_rel < i_acq writes signal (g1, ch), we have i_rel <= iw! *)
  assert (Hrel_le_iw : (i_rel <= iw)%nat).
  { destruct Hrf_iw as (_ & (er & vw & Her & _ & Hlast) & _).
    rewrite Hnth_acq in Her. inversion Her; subst er.
    destruct (last_scoped_write_some _ _ _ _ _ Hlast) as (_ & _ & Hmax).
    apply (Hmax i_rel (Z.of_nat (Nat.max (cs_sig st_rel g1 ch) ep_rel))).
    apply scoped_writes_byte_firstn. split; [exact Hi_ra_lt |].
    apply scoped_write_byte_value_spec.
    eexists. split; [exact Hnth_rel |].
    apply scoped_write_byte_value_mk_collective_same; reflexivity. }
  (* Now compose scoped_po i iw -> scoped_sw iw i_acq -> scoped_po i_acq j! *)
  assert (Hpo1 : scoped_po trace i iw).
  { split; [lia |].
    exists ei, (mk_signal_event g1 (OpReleaseStore ScopeSys) W S C g1 ch (cs_sig st_acq g1 ch)).
    split; [exact Hi | split; [exact Hnth_iw | rewrite Hei; reflexivity]]. }
  assert (Hpo2 : scoped_po trace i_acq j).
  { split; [exact Hi_acq_lt |].
    exists (mk_signal_event g2 (OpAcquireLoad ScopeSys) W S C g1 ch (cs_sig st_acq g1 ch)), ej.
    split; [exact Hnth_acq | split; [exact Hj | rewrite Hej; reflexivity]]. }
  eapply HbTrans; [apply HbPo; exact Hpo1 |].
  eapply HbTrans; [apply HbSw; exact Hsw_iw |].
  apply HbPo; exact Hpo2.
Qed.

(** Main Seam-3 Theorem (100% Non-Circular!):
    For ANY lowered trace of a [protocol_semantic_ok P] execution (with channels
    in range [< mp_num_channels P] — ZERO circular handoff or [scoped_hb] premise!):
    1. Payload and signal regions are disjoint (every event is well-classified
       and no payload/signal pair conflicts);
    2. All signal operations use [ScopeSys];
    3. Every cross-GPU release/acquire pair in the trace forms a morally-strong
       [ScopeSys] [scoped_sw] (and [scoped_hb]) edge;
    4. [ScopedAcquireRelease.scoped_causal_visibility] holds globally across all
       signal and payload reads;
    5. [cross_gpu_payload_handoff_discipline] and global [drf_ra_race_free] hold
       on the lowered trace (derived directly from [protocol_semantic_ok P]!); and
    6. For any remote read following an acquired [.sys] release after a peer
       write (with no intervening conflicting write), [scoped_causal_visibility]
       and [drf_ra_race_free] force the remote read to observe the exact value
       written by the peer (matching operational [coarse_step]). *)
Theorem protocol_semantic_ok_scoped_trace_drf_ra :
  forall P m0 tr st rem,
    let W := mp_world_size P in
    let S := mp_buf_slots P in
    let C := mp_num_channels P in
    let trace := lower_coarse_trace W S C (coarse_init m0) tr in
    let rf := canonical_rf trace in
    let initial := initial_byte_mem W S m0 in
    let sources := scoped_sequential_sources trace in
    protocol_semantic_ok P ->
    cprog_steps W S (coarse_init m0, rem_init P) tr (st, rem) ->
    trace_channels_ok C tr ->
    (* 1. All events are valid payload or signal events, and payload/signal are disjoint *)
    Forall (collective_event_ok W S C) trace /\
    (forall ep es, is_payload_event W S ep -> is_signal_event W S C es ->
       scoped_intervals_disjoint ep es /\ ~ scoped_byte_conflict ep es) /\
    (* 2. Every signal operation in the lowered trace is [ScopeSys] *)
    trace_all_signals_sys trace /\
    (* 3. Every cross-GPU acquire forms a morally-strong [ScopeSys] [scoped_sw] edge *)
    (forall ir g peer ch sc_a v,
       ch < C -> g <> peer ->
       nth_error trace ir = Some (mk_signal_event g (OpAcquireLoad sc_a) W S C peer ch v) ->
       sc_a = ScopeSys /\
       exists iw,
         (iw < ir)%nat /\
         nth_error trace iw = Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v) /\
         rf_observes trace rf iw ir /\
         morally_strong ScopeSys ScopeSys (gpu_agent peer 0 0) (gpu_agent g 0 0) /\
         scoped_sw trace rf iw ir /\
         scoped_hb trace rf iw ir) /\
    (* 4. Global [scoped_causal_visibility] on all signal and payload reads *)
    scoped_causal_visibility initial trace rf sources /\
    (* 5. Derived global [drf_ra_race_free] (zero circular handoff premise!) *)
    drf_ra_race_free trace rf /\
    (* 6. Exact peer-to-peer payload visibility across [.sys] release/acquire *)
    (forall peer g ch off v_w v_r v_sig i_pw i_rel i_acq i_pr,
       (i_pw < i_rel)%nat -> (i_rel < i_acq)%nat -> (i_acq < i_pr)%nat ->
       nth_error trace i_pw = Some (mk_payload_event peer OpPlainStore S peer off v_w) ->
       nth_error trace i_rel = Some (mk_signal_event peer (OpReleaseStore ScopeSys) W S C peer ch v_sig) ->
       nth_error trace i_acq = Some (mk_signal_event g (OpAcquireLoad ScopeSys) W S C peer ch v_sig) ->
       nth_error trace i_pr = Some (mk_payload_event g OpPlainLoad S peer off v_r) ->
       rf i_rel i_acq ->
       no_intervening_payload_write trace i_pw i_pr (mk_payload_event g OpPlainLoad S peer off v_r) ->
       scoped_hb trace rf i_pw i_pr /\
       ~ data_race trace rf i_pw i_pr /\
       ~ data_race trace rf i_pr i_pw /\
       v_r = v_w).
Proof.
  intros P m0 tr st rem W S C trace rf initial sources Hsem Hsteps Hch.
  pose proof (cprog_steps_to_coarse_steps _ _ _ _ _ _ _ Hsteps) as Hcsteps.
  pose proof (lower_coarse_trace_inv W S C m0 tr st Hcsteps Hch) as Hinv.
  pose proof (tsi_events_ok _ _ _ _ _ _ Hinv) as Hok.
  pose proof (protocol_semantic_ok_signals_sys P m0 tr st rem Hsem Hsteps) as Hsys.
  pose proof (scoped_sequential_visibility_causal initial trace rf
                (tsi_seq_vis _ _ _ _ _ _ Hinv)) as Hvis.
  pose proof (protocol_semantic_ok_cross_gpu_handoff P m0 tr st rem Hsem Hsteps Hch) as Hdisc.
  pose proof (lowered_trace_drf_ra_from_handoff W S C trace rf Hok Hdisc) as Hdrf.
  split; [exact Hok|].
  split.
  - intros ev_p ev_s Hpe Hse.
    destruct (payload_signal_events_disjoint W S C ev_p ev_s Hpe Hse) as [Hd [Hnc _]].
    split; assumption.
  - split; [exact Hsys|].
    split.
    + intros ir g peer ch sc_a v Hchlt Hneq Hir.
      destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv ir g peer ch sc_a v Hchlt Hneq Hir)
        as (Hsc & iw & Hltw & Hniw & Hrf & Hsw & Hhb).
      split; [exact Hsc|].
      exists iw.
      split; [exact Hltw|split; [exact Hniw|split; [exact Hrf|
        split; [apply sys_scope_morally_strong|split; [exact Hsw|exact Hhb]]]]].
    + split; [exact Hvis|].
      split; [exact Hdrf|].
      intros peer g ch off v_w v_r v_sig i_pw i_rel i_acq i_pr
             Hlt1 Hlt2 Hlt3 Hpw Hrel Hacq Hpr Hrf Hnointerv.
      destruct (cross_gpu_hb_transitivity_visibility
                  initial trace rf sources W S C peer g ch off v_w v_r v_sig
                  i_pw i_rel i_acq i_pr Hlt1 Hlt2 Hlt3 Hpw Hrel Hacq Hpr Hrf)
        as (Hhb & Hnr1 & Hnr2 & Hval).
      split; [exact Hhb|split; [exact Hnr1|split; [exact Hnr2|exact (Hval Hvis Hdrf Hnointerv)]]].
Qed.

(** ** 7. Non-Vacuity Witness: 2-GPU Message Passing over Lowered Trace *)

Section TwoGpuWitness.

  Definition witness_prog0 : list coarse_op :=
    [CWriteLocal 0 42 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1].

  Definition witness_prog1 : list coarse_op :=
    [CSysAcquire ScopeSys 0 0 1; CRemoteCopy 0 0 0].

  Definition witness_tr : list (nat * coarse_op) :=
    [(0, CWriteLocal 0 42 false);
     (0, CGpuSettle SettleGrid 0 1);
     (0, CSysRelease ScopeSys 0 1);
     (1, CSysAcquire ScopeSys 0 0 1);
     (1, CRemoteCopy 0 0 0)].

  Theorem two_gpu_witness_end_to_end : forall m0,
    let trace := lower_coarse_trace 2 1 1 (coarse_init m0) witness_tr in
    let rf := canonical_rf trace in
    let initial := initial_byte_mem 2 1 m0 in
    let sources := scoped_sequential_sources trace in
    scoped_sw trace rf 1%nat 2%nat /\
    scoped_hb trace rf 0%nat 3%nat /\
    scoped_causal_visibility initial trace rf sources /\
    drf_ra_race_free trace rf /\
    nth_error trace 3%nat = Some (mk_payload_event 1 OpPlainLoad 1 0 0 42) /\
    nth_error trace 4%nat = Some (mk_payload_event 1 OpPlainStore 1 1 0 42).
  Proof.
    intro m0.
    set (st0 := coarse_init m0).
    set (trace := lower_coarse_trace 2 1 1 st0 witness_tr).
    set (rf := canonical_rf trace).
    set (initial := initial_byte_mem 2 1 m0).
    set (sources := scoped_sequential_sources trace).
    assert (Hsteps : coarse_steps 2 1 st0 witness_tr (coarse_run_state 1 st0 witness_tr)).
    { unfold witness_tr.
      econstructor; [apply CStepLocalPhase; repeat constructor; lia|].
      econstructor; [apply CStepGpuSettle; [lia|reflexivity]|].
      econstructor; [apply CStepSysRelease; [lia|reflexivity]|].
      econstructor; [apply CStepSysAcquire; [lia|lia|reflexivity|cbn; lia|apply sys_scope_morally_strong]|].
      econstructor; [apply CStepRemoteCopy; [lia|lia|lia|lia|reflexivity]|].
      constructor. }
    assert (Hch : trace_channels_ok 1 witness_tr).
    { unfold trace_channels_ok, witness_tr. repeat constructor; cbn; lia. }
    pose proof (lower_coarse_trace_inv 2 1 1 m0 witness_tr _ Hsteps Hch) as Hinv.
    change (lower_coarse_trace 2 1 1 (coarse_init m0) witness_tr) with trace in Hinv.
    assert (Htr_eq : trace =
      [mk_payload_event 0 OpPlainStore 1 0 0 42;
       mk_signal_event 0 (OpReleaseStore ScopeSys) 2 1 1 0 0 1;
       mk_signal_event 1 (OpAcquireLoad ScopeSys) 2 1 1 0 0 1;
       mk_payload_event 1 OpPlainLoad 1 0 0 42;
       mk_payload_event 1 OpPlainStore 1 1 0 42]).
    { unfold trace, witness_tr, st0. cbn. reflexivity. }
    assert (Hsw : scoped_sw trace rf 1%nat 2%nat).
    { destruct (tsi_cross_gpu_acq_sw _ _ _ _ _ _ Hinv 2%nat 1 0 0 ScopeSys 1
                  ltac:(lia) ltac:(lia) ltac:(rewrite Htr_eq; reflexivity))
        as (_ & iw & Hltw & Hniw & _ & Hsw' & _).
      assert (Hiw : iw = 1%nat).
      { destruct iw as [|[|k]]; try lia.
        rewrite Htr_eq in Hniw. cbn in Hniw. discriminate. }
      subst iw. exact Hsw'. }
    assert (Hhb : scoped_hb trace rf 0%nat 3%nat).
    { eapply HbTrans with (k := 1%nat).
      - apply HbPo. split; [lia|].
        exists (mk_payload_event 0 OpPlainStore 1 0 0 42),
               (mk_signal_event 0 (OpReleaseStore ScopeSys) 2 1 1 0 0 1).
        rewrite Htr_eq. split; [reflexivity|split; [reflexivity|reflexivity]].
      - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
        apply HbPo. split; [lia|].
        exists (mk_signal_event 1 (OpAcquireLoad ScopeSys) 2 1 1 0 0 1),
               (mk_payload_event 1 OpPlainLoad 1 0 0 42).
        rewrite Htr_eq. split; [reflexivity|split; [reflexivity|reflexivity]]. }
    assert (Hdrf : drf_ra_race_free trace rf).
    { apply (lowered_trace_drf_ra_from_handoff 2 1 1 trace rf (tsi_events_ok _ _ _ _ _ _ Hinv)).
      intros i j ei ej Hlt Hi Hj Hpi Hpj Hthneq Hconf.
      rewrite Htr_eq in Hi, Hj.
      destruct i as [|[|[|[|[|i']]]]]; cbn in Hi; try (destruct i'; discriminate); try discriminate;
        inversion Hi; subst ei;
      destruct j as [|[|[|[|[|j']]]]]; cbn in Hj; try (destruct j'; discriminate); try discriminate;
        try lia; inversion Hj; subst ej;
        try exact Hhb;
        try (exfalso; apply Hthneq; reflexivity);
        try (exfalso; destruct Hpi as (? & ? & ? & ? & ? & _ & _ & _ & Hopi & Hpi_eq); destruct Hopi as [ -> | -> ]; discriminate);
        try (exfalso; destruct Hpj as (? & ? & ? & ? & ? & _ & _ & _ & Hopj & Hpj_eq); destruct Hopj as [ -> | -> ]; discriminate);
        try (exfalso; destruct Hconf as (_ & _ & _ & [Hov1 Hov2] & _);
             unfold se_address, se_end, mk_payload_event, mk_signal_event, mk_collective_event,
                    payload_byte_addr, signal_byte_addr, sym_addr in Hov1, Hov2; cbn in Hov1, Hov2; lia). }
    split; [exact Hsw|].
    split; [exact Hhb|].
    split; [apply scoped_sequential_visibility_causal; exact (tsi_seq_vis _ _ _ _ _ _ Hinv)|].
    split; [exact Hdrf|].
    split; [rewrite Htr_eq; reflexivity | rewrite Htr_eq; reflexivity].
  Qed.

  Lemma remote_add_lowers_three_events : forall W S C st g peer peer_off local_off dst_off,
    lower_coarse_op W S C st g (CRemoteAdd peer peer_off local_off dst_off) =
    [mk_payload_event g OpPlainLoad S peer peer_off (cs_mem st (sym_addr S peer peer_off));
     mk_payload_event g OpPlainLoad S g local_off (cs_mem st (sym_addr S g local_off));
     mk_payload_event g OpPlainStore S g dst_off
       (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off))].
  Proof. reflexivity. Qed.

End TwoGpuWitness.

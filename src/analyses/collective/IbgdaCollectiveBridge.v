(** * Multi-Node IBGDA ([ProxyRdma] / [P_M4]) Collective Bridge Proof (Layer 1 — 0 TCB)

    Isolated Layer 1 bridge module linking [CollectiveKernelIR.ckir_ibgda_p_m4_ok]
    to [Kcert.Spec.target.PtxMultimemPremise.ibgda_rdma_proxy_conformance] ([P_M4]),
    keeping [CollectiveKernelIR.v] strictly free of hardware-premise imports.

    Provides (zero custom axioms, zero [Admitted]):
    1. Exact structural lowering [lower_ckir_ops_to_ibgda] / [lower_ckir_program_to_ibgda]
       mapping [CkIbgdaPutNbi], [CkIbgdaQuiet], [CkIbgdaSignal], and
       [CkIbgdaSysAcquire] to [list PtxMultimemPremise.ibgda_op] while explicitly
       erasing [CkGpuSettle] and [CkAsyncProxyFence] (enforcing
       [ProxyRdma <> ProxyGeneric /\ ProxyRdma <> ProxyTmaAsync]).
    2. Single-rank RDMA operational stepping [ibgda_step_list] over
       [PtxMultimemPremise.ibgda_steps].
    3. Main bridge theorem [ckir_ibgda_p_m4_ok_implies_no_unquieted_signal]:
       whenever [ckir_ops_ibgda_p_m4_ok W false ops = true], the lowered
       [list ibgda_op] satisfies [ibgda_ops_quiet_disciplined false] and EVERY
       [IbgdaSignal] executed along [ibgda_step_list] observes [is_inflight = []]
       and writes [is_sig_quiet = true].
    4. End-to-end [P_M4] discharge theorem [ckir_ok_discharges_ibgda_p_m4]
       plugging directly into [PtxMultimemPremise.ibgda_rdma_proxy_conformance].

    Zero custom axioms. Zero [Admitted]. Strict Layer 1 ([Kcert.Analyses]) compliance. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultimemPremise.
From Kcert.Analyses.collective Require Import CollectiveKernelIR.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Exact Structural Lowering from [ckir_op] to [PtxMultimemPremise.ibgda_op] *)

Fixpoint lower_ckir_op_to_ibgda (W stride tile_off ch_off : nat) (g : gpu_id)
    (op : ckir_op) {struct op} : list ibgda_op :=
  let lower_list :=
    fix lower_list (t_off c_off : nat) (ops : list ckir_op) {struct ops} : list ibgda_op :=
      match ops with
      | [] => []
      | o :: rest =>
          lower_ckir_op_to_ibgda W stride t_off c_off g o ++ lower_list t_off c_off rest
      end in
  match op with
  | CkIbgdaPutNbi peer buf slot _ =>
      [IbgdaPutNbi peer (ckir_flat_slot stride tile_off buf slot) g]
  | CkIbgdaQuiet =>
      [IbgdaQuiet]
  | CkIbgdaSignal peer ch ep =>
      [IbgdaSignal peer (ch_off + ch) ep]
  | CkIbgdaSysAcquire peer ch ep =>
      [IbgdaSysAcquire ScopeSys peer (ch_off + ch) ep]
  | CkTileLoop tiles owner_ops non_owner_ops =>
      (fix go (ts : list nat) : list ibgda_op :=
         match ts with
         | [] => []
         | t :: ts' =>
             (if (t mod W) =? g
              then lower_list t t owner_ops
              else lower_list t t non_owner_ops)
             ++ go ts'
         end) (seq 0 tiles)
  | CkRoundLoop rounds round_ops =>
      (fix go (rs : list nat) : list ibgda_op :=
         match rs with
         | [] => []
         | r :: rs' =>
             lower_list tile_off ch_off (round_ops r) ++ go rs'
         end) (seq 0 rounds)
  | CkPeerDispatch peer_ops =>
      (fix go (ps : list nat) : list ibgda_op :=
         match ps with
         | [] => []
         | p :: ps' =>
             lower_list tile_off ch_off (peer_ops p) ++ go ps'
         end) (seq 0 W)
  | CkLocalCompute _ _ _
  | CkAsyncProxyFence _
  | CkGpuSettle _
  | CkSysRelease _ _ _
  | CkSysAcquire _ _ _
  | CkScopedRelease _ _ _ _
  | CkScopedAcquire _ _ _ _
  | CkRemoteCopy _ _ _ _
  | CkRemoteAdd _ _ _ _ _
  | CkRemoteWrite _ _ _ _
  | CkExit _ =>
      []
  end.

Fixpoint lower_ckir_ops_to_ibgda (W stride tile_off ch_off : nat) (g : gpu_id)
    (ops : list ckir_op) : list ibgda_op :=
  match ops with
  | [] => []
  | op :: rest =>
      lower_ckir_op_to_ibgda W stride tile_off ch_off g op ++
      lower_ckir_ops_to_ibgda W stride tile_off ch_off g rest
  end.

Definition lower_ckir_program_to_ibgda (K : ckir_program) (g : gpu_id) : list ibgda_op :=
  let sp := ck_spec K in
  lower_ckir_ops_to_ibgda (ck_world_size sp) (ck_buf_stride sp) 0 0 g (ck_rank_ops K g).

(** ** 2. Discharging [PtxMultimemPremise.ibgda_ops_quiet_disciplined] *)

(** [dirty = true] is strictly stronger than [dirty = false] for [ibgda_ops_quiet_disciplined]. *)
Lemma ibgda_ops_quiet_disciplined_mono : forall ops,
  ibgda_ops_quiet_disciplined true ops ->
  ibgda_ops_quiet_disciplined false ops.
Proof.
  induction ops as [|op rest IH]; intro H; cbn in H |- *.
  - reflexivity.
  - destruct op; try exact H.
    + destruct H as [Habs _]. discriminate.
    + destruct H as [Hsc Hrest]. split; [exact Hsc | apply IH; exact Hrest].
Qed.

Lemma ibgda_ops_quiet_disciplined_orb_l : forall d1 d2 ops,
  ibgda_ops_quiet_disciplined (orb d1 d2) ops ->
  ibgda_ops_quiet_disciplined d1 ops.
Proof.
  intros [] [] ops H; cbn in H; try exact H; apply ibgda_ops_quiet_disciplined_mono; exact H.
Qed.

Lemma ibgda_ops_quiet_disciplined_orb_r : forall d1 d2 ops,
  ibgda_ops_quiet_disciplined (orb d1 d2) ops ->
  ibgda_ops_quiet_disciplined d2 ops.
Proof.
  intros [] [] ops H; cbn in H; try exact H; apply ibgda_ops_quiet_disciplined_mono; exact H.
Qed.

Lemma ckir_op_ibgda_p_m4_step_implies_quiet_disciplined :
  forall W op stride tile_off ch_off g d d' tail,
    ckir_op_ibgda_p_m4_step W d op = Some d' ->
    ibgda_ops_quiet_disciplined d' tail ->
    ibgda_ops_quiet_disciplined d (lower_ckir_op_to_ibgda W stride tile_off ch_off g op ++ tail).
Proof.
  intros W. fix IH 1.
  intros op stride tile_off ch_off g d d' tail Hstep Htail.
  assert (Hlist : forall ops t_off c_off d0 d1 tl,
    (fix step_list (d_cur : bool) (l : list ckir_op) : option bool :=
       match l with
       | [] => Some d_cur
       | o :: r =>
           match ckir_op_ibgda_p_m4_step W d_cur o with
           | Some d_nxt => step_list d_nxt r
           | None => None
           end
       end) d0 ops = Some d1 ->
    ibgda_ops_quiet_disciplined d1 tl ->
    ibgda_ops_quiet_disciplined d0
      ((fix lower_list (t0 c0 : nat) (l : list ckir_op) : list ibgda_op :=
          match l with
          | [] => []
          | o :: r => lower_ckir_op_to_ibgda W stride t0 c0 g o ++ lower_list t0 c0 r
          end) t_off c_off ops ++ tl)).
  { induction ops as [|o r IHr]; intros t_off c_off d0 d1 tl Hs Ht; cbn in Hs |- *.
    - inversion Hs; subst. exact Ht.
    - destruct (ckir_op_ibgda_p_m4_step W d0 o) as [dm |] eqn:Ho; [| discriminate].
      rewrite <- app_assoc.
      eapply IH; [exact Ho | eapply IHr; [exact Hs | exact Ht]]. }
  destruct op;
    cbn [ckir_op_ibgda_p_m4_step lower_ckir_op_to_ibgda app ibgda_ops_quiet_disciplined] in Hstep |- *;
    try (inversion Hstep; subst; exact Htail).
  - (* CkIbgdaPutNbi *)
    destruct (peer <? W) eqn:Hp in Hstep; [| discriminate].
    inversion Hstep; subst. exact Htail.
  - (* CkIbgdaSignal *)
    destruct (negb d && (peer <? W) && (1 <=? ep_off)) eqn:Hchk in Hstep; [| discriminate].
    inversion Hstep; subst.
    apply Bool.andb_true_iff in Hchk as [Hchk1 _].
    apply Bool.andb_true_iff in Hchk1 as [Hnd _].
    destruct d; [cbn in Hnd; discriminate |].
    split; [reflexivity | exact Htail].
  - (* CkIbgdaSysAcquire *)
    destruct ((peer <? W) && (1 <=? ep_off)) eqn:Hchk in Hstep; [| discriminate].
    inversion Hstep; subst.
    split; [reflexivity | exact Htail].
  - (* CkExit *)
    destruct (negb d) eqn:Hnd in Hstep; [| discriminate].
    inversion Hstep; subst.
    destruct d; [cbn in Hnd; discriminate | exact Htail].
  - (* CkTileLoop *)
    revert d Hstep. generalize (seq 0 tiles). intro ts.
    induction ts as [|t ts' IHt]; intros d0 Hst.
    + cbn in Hst |- *. inversion Hst; subst. exact Htail.
    + cbn in Hst |- *.
      destruct ((fix step_list (d_cur : bool) (ops : list ckir_op) : option bool :=
                   match ops with
                   | [] => Some d_cur
                   | o :: rest =>
                       match ckir_op_ibgda_p_m4_step W d_cur o with
                       | Some d_nxt => step_list d_nxt rest
                       | None => None
                       end
                   end) d0 owner_ops) as [d1 |] eqn:Ho; [| discriminate].
      destruct ((fix step_list (d_cur : bool) (ops : list ckir_op) : option bool :=
                   match ops with
                   | [] => Some d_cur
                   | o :: rest =>
                       match ckir_op_ibgda_p_m4_step W d_cur o with
                       | Some d_nxt => step_list d_nxt rest
                       | None => None
                       end
                   end) d0 non_owner_ops) as [d2 |] eqn:Hno; [| discriminate].
      rewrite <- app_assoc.
      pose proof (IHt (orb d1 d2) Hst) as Hrest.
      destruct ((t mod W) =? g).
      * eapply Hlist; [exact Ho | apply ibgda_ops_quiet_disciplined_orb_l with (d2 := d2); exact Hrest].
      * eapply Hlist; [exact Hno | apply ibgda_ops_quiet_disciplined_orb_r with (d1 := d1); exact Hrest].
  - (* CkRoundLoop *)
    revert d Hstep. generalize (seq 0 rounds). intro rs.
    induction rs as [|r rs' IHr]; intros d0 Hst.
    + cbn in Hst |- *. inversion Hst; subst. exact Htail.
    + cbn in Hst |- *.
      destruct ((fix step_list (d_cur : bool) (ops : list ckir_op) : option bool :=
                   match ops with
                   | [] => Some d_cur
                   | o :: rest =>
                       match ckir_op_ibgda_p_m4_step W d_cur o with
                       | Some d_nxt => step_list d_nxt rest
                       | None => None
                       end
                   end) d0 (round_ops r)) as [dm |] eqn:Hr; [| discriminate].
      rewrite <- app_assoc.
      eapply Hlist; [exact Hr | apply IHr; exact Hst].
  - (* CkPeerDispatch *)
    revert d Hstep. generalize (seq 0 W). intro ps.
    induction ps as [|p ps' IHp]; intros d0 Hst.
    + cbn in Hst |- *. inversion Hst; subst. exact Htail.
    + cbn in Hst |- *.
      destruct ((fix step_list (d_cur : bool) (ops : list ckir_op) : option bool :=
                   match ops with
                   | [] => Some d_cur
                   | o :: rest =>
                       match ckir_op_ibgda_p_m4_step W d_cur o with
                       | Some d_nxt => step_list d_nxt rest
                       | None => None
                       end
                   end) d0 (peer_ops p)) as [dm |] eqn:Hp; [| discriminate].
      rewrite <- app_assoc.
      eapply Hlist; [exact Hp | apply IHp; exact Hst].
Qed.

Lemma ckir_ops_ibgda_p_m4_step_implies_quiet_disciplined :
  forall W stride tile_off ch_off g ops d d' tail,
    ckir_ops_ibgda_p_m4_step W d ops = Some d' ->
    ibgda_ops_quiet_disciplined d' tail ->
    ibgda_ops_quiet_disciplined d (lower_ckir_ops_to_ibgda W stride tile_off ch_off g ops ++ tail).
Proof.
  intros W stride tile_off ch_off g ops.
  induction ops as [|op rest IH]; intros d d' tail Hst Htail; cbn in Hst |- *.
  - inversion Hst; subst. exact Htail.
  - destruct (ckir_op_ibgda_p_m4_step W d op) as [dm |] eqn:Hop; [| discriminate].
    rewrite <- app_assoc.
    eapply ckir_op_ibgda_p_m4_step_implies_quiet_disciplined; [exact Hop |].
    eapply IH; [exact Hst | exact Htail].
Qed.

Theorem ckir_ops_ibgda_p_m4_ok_implies_quiet_disciplined :
  forall W stride tile_off ch_off g ops,
    ckir_ops_ibgda_p_m4_ok W false ops = true ->
    ibgda_ops_quiet_disciplined false (lower_ckir_ops_to_ibgda W stride tile_off ch_off g ops).
Proof.
  intros W stride tile_off ch_off g ops Hok.
  unfold ckir_ops_ibgda_p_m4_ok in Hok.
  destruct (ckir_ops_ibgda_p_m4_step W false ops) as [[|] |] eqn:Hst; try discriminate.
  rewrite <- app_nil_r.
  eapply ckir_ops_ibgda_p_m4_step_implies_quiet_disciplined; [exact Hst | reflexivity].
Qed.

Theorem ckir_ibgda_p_m4_ok_discharges_p_m4_precondition : forall K r,
  ckir_ibgda_p_m4_ok K = true ->
  r < ck_world_size (ck_spec K) ->
  ibgda_ops_quiet_disciplined false (lower_ckir_program_to_ibgda K r).
Proof.
  intros K r Hok Hr.
  unfold ckir_ibgda_p_m4_ok in Hok.
  apply forallb_forall with (x := r) in Hok.
  - apply ckir_ops_ibgda_p_m4_ok_implies_quiet_disciplined. exact Hok.
  - apply in_seq. lia.
Qed.

(** ** 3. Operational Stepping [ibgda_step_list] & Signal Quietness Invariant *)

(** Single-rank stepping over a list of [PtxMultimemPremise.ibgda_op] via [ibgda_steps]. *)
Definition ibgda_step_list (W src : nat) (st0 : ibgda_state) (ops : list ibgda_op)
    (st1 : ibgda_state) : Prop :=
  ibgda_steps W st0 (map (fun op => (src, op)) ops) st1.

(** Every [IbgdaSignal] encountered in a single-rank trace executes when
    [is_inflight = []] and leaves [is_sig_quiet = true] for all slots. *)
Inductive ibgda_trace_signals_quiet (W src : nat) :
    ibgda_state -> list ibgda_op -> ibgda_state -> Prop :=
| ItsNil : forall st,
    is_inflight st = [] ->
    (forall d s c, is_sig_quiet st d s c = true) ->
    ibgda_trace_signals_quiet W src st [] st
| ItsCons : forall st0 op st1 rest st2,
    ibgda_step W st0 src op st1 ->
    (forall dst ch ep, op = IbgdaSignal dst ch ep ->
       is_inflight st0 = [] /\
       is_inflight st1 = [] /\
       is_sig_quiet st1 dst src ch = true) ->
    ibgda_trace_signals_quiet W src st1 rest st2 ->
    ibgda_trace_signals_quiet W src st0 (op :: rest) st2.

Local Lemma drain_src_puts_all_from_src_empties : forall src puts m m' rem',
  Forall (fun p => rp_src p = src) puts ->
  drain_src_puts src puts m = (m', rem') ->
  rem' = [].
Proof.
  intros src puts.
  induction puts as [|p rest IH]; intros m m' rem' Hall Hdr; cbn in Hdr.
  - inversion Hdr; subst; reflexivity.
  - inversion Hall as [|? ? Hp Hrest]; subst.
    destruct (drain_src_puts (rp_src p) rest m) as [m1 r1] eqn:Heq.
    rewrite Nat.eqb_refl in Hdr.
    inversion Hdr; subst.
    eapply IH; eauto.
Qed.

Lemma ibgda_quiet_disciplined_step_list_invariant :
  forall W src ops d st0 st_fin,
    ibgda_ops_quiet_disciplined d ops ->
    ibgda_step_list W src st0 ops st_fin ->
    Forall (fun p => rp_src p = src) (is_inflight st0) ->
    (d = false -> is_rdma_dirty st0 src = false /\ is_inflight st0 = []) ->
    (forall dst s ch, is_sig_quiet st0 dst s ch = true) ->
    ibgda_trace_signals_quiet W src st0 ops st_fin /\
    is_inflight st_fin = [] /\
    is_rdma_dirty st_fin src = false /\
    (forall dst s ch, is_sig_quiet st_fin dst s ch = true).
Proof.
  intros W src ops.
  induction ops as [|op rest IH]; intros d st0 st_fin Hdisc Hsteps Hall Hclean Hsq.
  - unfold ibgda_step_list in Hsteps; cbn in Hsteps.
    inversion Hsteps; subst.
    cbn in Hdisc. subst d.
    destruct (Hclean eq_refl) as [Hdirty Hinf].
    repeat split; try assumption.
    constructor; assumption.
  - unfold ibgda_step_list in Hsteps; cbn [map] in Hsteps.
    inversion Hsteps as [| ? ? ? st1 ? ? Hstep Hrest]; subst.
    destruct op; cbn in Hdisc.
    + (* IbgdaPutNbi *)
      inversion Hstep; subst.
      destruct (IH true _ st_fin Hdisc Hrest) as [Htr [Hinf' [Hdir' Hsq']]].
      * constructor; [reflexivity | exact Hall].
      * intros Habs. discriminate.
      * exact Hsq.
      * repeat split; try assumption.
        eapply ItsCons; [exact Hstep | intros ? ? ? Habs; discriminate | exact Htr].
    + (* IbgdaQuiet *)
      inversion Hstep as [| ? ? m' rem' ? Hdr | |]; subst.
      pose proof (drain_src_puts_all_from_src_empties src (is_inflight st0) (is_mem st0) m' rem' Hall Hdr) as Hrem_nil.
      subst rem'.
      destruct (IH false _ st_fin Hdisc Hrest) as [Htr [Hinf' [Hdir' Hsq']]].
      * constructor.
      * intros _. split; [cbn; unfold bool_upd1; rewrite Nat.eqb_refl; reflexivity | reflexivity].
      * exact Hsq.
      * repeat split; try assumption.
        eapply ItsCons; [exact Hstep | intros ? ? ? Habs; discriminate | exact Htr].
    + (* IbgdaSignal *)
      destruct Hdisc as [Hd Hdisc_rest]. subst d.
      destruct (Hclean eq_refl) as [Hdirty Hinf].
      inversion Hstep; subst.
      assert (Hsq1 : forall dst0 s0 ch0,
        is_sig_quiet
          (mk_ibgda_state (is_mem st0) (is_inflight st0)
             (nat_upd3 (is_sig st0) dst src ch (Nat.max (is_sig st0 dst src ch) ep))
             (fun d0 s1 c0 =>
                if (d0 =? dst) && (s1 =? src) && (c0 =? ch)
                then negb (is_rdma_dirty st0 src)
                else is_sig_quiet st0 d0 s1 c0)
             (is_rdma_dirty st0) (is_acq st0)) dst0 s0 ch0 = true).
      { intros dst0 s0 ch0; cbn.
        destruct ((dst0 =? dst) && (s0 =? src) && (ch0 =? ch)).
        - rewrite Hdirty. reflexivity.
        - apply Hsq. }
      destruct (IH false _ st_fin Hdisc_rest Hrest) as [Htr [Hinf' [Hdir' Hsq']]].
      * exact Hall.
      * intros _. split; [exact Hdirty | exact Hinf].
      * exact Hsq1.
      * repeat split; try assumption.
        eapply ItsCons; [exact Hstep | | exact Htr].
        intros d0 c0 e0 Heq. inversion Heq; subst.
        repeat split; [exact Hinf | cbn; exact Hinf | apply Hsq1].
    + (* IbgdaSysAcquire *)
      destruct Hdisc as [_ Hdisc_rest].
      inversion Hstep; subst.
      destruct (IH d _ st_fin Hdisc_rest Hrest) as [Htr [Hinf' [Hdir' Hsq']]].
      * exact Hall.
      * exact Hclean.
      * exact Hsq.
      * repeat split; try assumption.
        eapply ItsCons; [exact Hstep | intros ? ? ? Habs; discriminate | exact Htr].
Qed.

(** ** 4. Main Bridge Theorem & End-to-End [P_M4] Discharge *)

(** Main Bridge Theorem:
    Whenever [ckir_ops_ibgda_p_m4_ok W false ops = true], the lowered
    [list PtxMultimemPremise.ibgda_op] satisfies:
    1. [ibgda_ops_quiet_disciplined false] (the exact precondition of
       [PtxMultimemPremise.ibgda_rdma_proxy_conformance]), AND
    2. For EVERY concrete [ibgda_step_list] execution from [ibgda_init m0],
       every emitted [IbgdaSignal] has [is_sig_quiet = true] and observes
       [is_inflight = []] at signal time, leaving [is_inflight st_fin = []]
       and [is_sig_quiet st_fin = true] everywhere at completion. *)
Theorem ckir_ibgda_p_m4_ok_implies_no_unquieted_signal :
  forall W stride tile_off ch_off src ops,
    ckir_ops_ibgda_p_m4_ok W false ops = true ->
    let iops := lower_ckir_ops_to_ibgda W stride tile_off ch_off src ops in
    ibgda_ops_quiet_disciplined false iops /\
    (forall m0 st_fin,
       ibgda_step_list W src (ibgda_init m0) iops st_fin ->
       ibgda_trace_signals_quiet W src (ibgda_init m0) iops st_fin /\
       is_inflight st_fin = [] /\
       forall dst s ch, is_sig_quiet st_fin dst s ch = true).
Proof.
  intros W stride tile_off ch_off src ops Hok iops.
  assert (Hdisc : ibgda_ops_quiet_disciplined false iops).
  { apply ckir_ops_ibgda_p_m4_ok_implies_quiet_disciplined. exact Hok. }
  split; [exact Hdisc |].
  intros m0 st_fin Hsteps.
  destruct (ibgda_quiet_disciplined_step_list_invariant W src iops false (ibgda_init m0) st_fin
              Hdisc Hsteps (Forall_nil _) (fun _ => conj eq_refl eq_refl) (fun _ _ _ => eq_refl))
    as [Htr [Hinf [_ Hsq]]].
  repeat split; assumption.
Qed.

(** End-to-End [P_M4] Discharge Theorem:
    Any [ckir_program] accepted by [ckir_ok K = true] directly discharges
    [PtxMultimemPremise.ibgda_rdma_proxy_conformance] ([P_M4]). *)
Theorem ckir_ok_discharges_ibgda_p_m4 :
  forall K rdma_device L m0 m_final,
    ckir_ok K = true ->
    ibgda_rdma_proxy_conformance rdma_device ->
    ibgda_launch_contract_ok L ->
    il_world_size L = ck_world_size (ck_spec K) ->
    rdma_device L m0 (lower_ckir_program_to_ibgda K) m_final ->
    exists tr st_fin,
      ibgda_steps (il_world_size L) (ibgda_init m0) tr st_fin /\
      is_inflight st_fin = [] /\
      (forall r off, r < il_world_size L -> m_final r off = is_mem st_fin r off).
Proof.
  intros K rdma_device L m0 m_final Hok Hpm4 HL Hw Hdev.
  apply (Hpm4 L m0 (lower_ckir_program_to_ibgda K) m_final HL).
  - intros r Hr. rewrite Hw in Hr.
    apply ckir_ibgda_p_m4_ok_discharges_p_m4_precondition.
    + apply ckir_ok_implies_ibgda_p_m4_ok. exact Hok.
    + exact Hr.
  - exact Hdev.
Qed.

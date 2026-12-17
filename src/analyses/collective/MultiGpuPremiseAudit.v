(** * Non-Tautological Multi-GPU Hardware Premise Audit (Layer 1 — 0 TCB)

    Audits the profile-split Layer 0 hardware conformance premises in
    [Kcert.Spec.target.PtxMultiGpuPremises] ([a100_nvlink_sync_conformance] and
    [h100_nvlink_sync_conformance]) using an independent deterministic round-robin
    interpreter covering all [coarse_op] constructors (including [CRemoteWrite]):
    - [nvlink_sys_conformance_satisfiable]: [canonical_device] satisfies both
      A100 and H100 conformance clauses without ever inspecting [protocol_semantic_ok].
    - [nvlink_sys_conformance_rejected_free]: adding arbitrary faulty behavior on
      protocols failing [protocol_semantic_ok] preserves conformance.
    - [a100_nvlink_sync_conformance_refutes]: [broken_zero_device] refutes
      [a100_nvlink_sync_conformance] via [twoshot_a100_device_refines_allreduce].
    - [h100_tma_clause_orthogonal_refutes]: [unflushed_tma_device] satisfies
      [a100_nvlink_sync_conformance] yet refutes [h100_nvlink_sync_conformance]
      via [pipelined_gemm_rs_h100_device_refines_spec].

    Zero custom axioms. Zero [Admitted]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker TwoShotAllReduceProtocol TilePipelinedProtocol.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Independent Deterministic Round-Robin Reference & Faulty TMA Interpreters *)

(** Parameterized by [drop_async : bool]:
    runs ANY protocol [P] without ever inspecting [protocol_semantic_ok P] or
    [multigpu_signal_contract L].
    - [drop_async = false]: canonical reference device ([canonical_device]).
    - [drop_async = true]: buggy Hopper TMA device that drops [is_async = true] writes
      ([unflushed_tma_device]), proving [ClauseGenericSys] and [ClauseTmaAsyncSys] are orthogonal! *)
Definition try_step_gpu (drop_async : bool) (W S : nat)
    (st : coarse_state) (rem : nat -> list coarse_op) (g : nat)
    : option (coarse_state * (nat -> list coarse_op)) :=
  if negb (g <? W) || cs_exited st g then None
  else match rem g with
  | [] => None
  | op :: rest =>
      match op with
      | CLocalPhase reads writes stage is_async =>
          if forallb (fun o => o <? S) reads && forallb (fun o => o <? S) writes then
            let new_mem :=
              if drop_async && is_async then cs_mem st
              else
                let local_view := fun o => if existsb (Nat.eqb o) reads
                                           then cs_mem st (sym_addr S g o) else 0 in
                apply_local_writes S g (stage local_view) writes (cs_mem st) in
            Some (mk_coarse_state new_mem (cs_sig st) (cs_sig_scope st) (cs_acq st)
                    (cs_exited st) (cs_fault st), rem_upd rem g rest)
          else None
      | CAsyncDrain | CGpuSettle _ _ _ => Some (st, rem_upd rem g rest)
      | CSysRelease sc ch ep =>
          Some (mk_coarse_state (cs_mem st)
                  (nat_upd2 (cs_sig st) g ch (Nat.max (cs_sig st g ch) ep))
                  (scope_upd2 (cs_sig_scope st) g ch sc)
                  (cs_acq st) (cs_exited st) (cs_fault st), rem_upd rem g rest)
      | CSysAcquire sc peer ch ep =>
          if (peer <? W) && (ep <=? cs_sig st peer ch) &&
             scope_cross_gpu_validb (cs_sig_scope st peer ch) && scope_cross_gpu_validb sc then
            Some (mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st)
                    (nat_upd3 (cs_acq st) g peer ch (Nat.max (cs_acq st g peer ch) ep))
                    (cs_exited st) (cs_fault st), rem_upd rem g rest)
          else None
      | CRemoteCopy peer peer_off dst_off =>
          if (peer <? W) && (peer_off <? S) && (dst_off <? S) then
            Some (mk_coarse_state
                    (mem_upd (cs_mem st) (sym_addr S g dst_off) (cs_mem st (sym_addr S peer peer_off)))
                    (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
                    (cs_fault st || cs_exited st peer), rem_upd rem g rest)
          else None
      | CRemoteAdd peer peer_off local_off dst_off =>
          if (peer <? W) && (peer_off <? S) && (local_off <? S) && (dst_off <? S) then
            Some (mk_coarse_state
                    (mem_upd (cs_mem st) (sym_addr S g dst_off)
                             (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off)))
                    (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
                    (cs_fault st || cs_exited st peer), rem_upd rem g rest)
          else None
      | CRemoteWrite peer local_off dst_off =>
          if (peer <? W) && (local_off <? S) && (dst_off <? S) then
            Some (mk_coarse_state
                    (mem_upd (cs_mem st) (sym_addr S peer dst_off) (cs_mem st (sym_addr S g local_off)))
                    (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
                    (cs_fault st || cs_exited st peer), rem_upd rem g rest)
          else None
      | CExit =>
          Some (mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st) (cs_acq st)
                  (bool_upd1 (cs_exited st) g true) (cs_fault st), rem_upd rem g rest)
      end
  end.

Fixpoint find_enabled_gpu (drop_async : bool) (W S : nat)
    (st : coarse_state) (rem : nat -> list coarse_op) (k : nat)
    : option (nat * coarse_state * (nat -> list coarse_op)) :=
  match k with
  | 0 => None
  | Datatypes.S k' =>
      match find_enabled_gpu drop_async W S st rem k' with
      | Some res => Some res
      | None =>
          match try_step_gpu drop_async W S st rem k' with
          | Some (st', rem') => Some (k', st', rem')
          | None => None
          end
      end
  end.

Definition rem_doneb (W : nat) (rem : nat -> list coarse_op) : bool :=
  forallb (fun g => match rem g with [] => true | _ => false end) (seq 0 W).

Fixpoint run_interpreter (drop_async : bool) (fuel W S : nat)
    (st : coarse_state) (rem : nat -> list coarse_op) : option coarse_state :=
  if rem_doneb W rem then Some st
  else match fuel with
  | 0 => None
  | Datatypes.S fuel' =>
      match find_enabled_gpu drop_async W S st rem W with
      | Some (_, st', rem') => run_interpreter drop_async fuel' W S st' rem'
      | None => None
      end
  end.

Definition canonical_device (_ : multigpu_launch_info) (m0 : nat -> nat) (P : mgpu_protocol) (m_final : nat -> nat) : Prop :=
  exists fuel st_fin,
    run_interpreter false fuel (mp_world_size P) (mp_buf_slots P) (coarse_init m0) (rem_init P) = Some st_fin /\
    forall a, m_final a = cs_mem st_fin a.

Definition unflushed_tma_device (_ : multigpu_launch_info) (m0 : nat -> nat) (P : mgpu_protocol) (m_final : nat -> nat) : Prop :=
  exists fuel st_fin,
    run_interpreter true fuel (mp_world_size P) (mp_buf_slots P) (coarse_init m0) (rem_init P) = Some st_fin /\
    forall a, m_final a = cs_mem st_fin a.

Lemma rem_doneb_sound : forall W rem,
  rem_doneb W rem = true -> protocol_done W rem.
Proof.
  intros W rem H g Hg.
  unfold rem_doneb in H.
  assert (Hin : In g (seq 0 W)) by (apply in_seq; lia).
  pose proof (proj1 (forallb_forall _ _) H g Hin) as Hg'. cbn beta in Hg'.
  destruct (rem g); [reflexivity | discriminate].
Qed.

Lemma try_step_gpu_sound : forall drop_async W S st rem g st' rem',
  (drop_async = true -> ops_no_async (rem g)) ->
  try_step_gpu drop_async W S st rem g = Some (st', rem') ->
  exists op, cprog_step W S (st, rem) (g, op) (st', rem') /\
    (ops_no_async (rem g) -> ops_no_async (rem' g)).
Proof.
  intros drop_async W S st rem g st' rem' Hna Htry.
  unfold try_step_gpu in Htry.
  destruct (g <? W) eqn:Hg; cbn [negb orb] in Htry; [| discriminate].
  apply Nat.ltb_lt in Hg.
  destruct (cs_exited st g) eqn:Hex; cbn [negb orb] in Htry; [discriminate |].
  destruct (rem g) as [|op rest] eqn:Erem; [discriminate |].
  destruct op.
  - destruct (forallb (fun o => o <? S) reads && forallb (fun o => o <? S) writes) eqn:Ho; [| discriminate].
    apply Bool.andb_true_iff in Ho as [Hr Hw].
    assert (Hrf : Forall (fun o => o < S) reads)
      by (apply Forall_forall; intros o Ho'; apply Nat.ltb_lt; exact (proj1 (forallb_forall _ _) Hr o Ho')).
    assert (Hwf : Forall (fun o => o < S) writes)
      by (apply Forall_forall; intros o Ho'; apply Nat.ltb_lt; exact (proj1 (forallb_forall _ _) Hw o Ho')).
    assert (Hdrop_false : drop_async && is_async = false).
    { destruct drop_async; [| reflexivity].
      specialize (Hna eq_refl). inversion Hna as [| ? ? Hhd _]; subst.
      destruct is_async; [contradiction | reflexivity]. }
    rewrite Hdrop_false in Htry. inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepLocalPhase; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepAsyncDrain; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepGpuSettle; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepSysRelease; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - destruct ((peer <? W) && (ep <=? cs_sig st peer ch) &&
              scope_cross_gpu_validb (cs_sig_scope st peer ch) && scope_cross_gpu_validb sc) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[Hp Hle] Hsc1] Hsc2].
    apply Nat.ltb_lt in Hp. apply Nat.leb_le in Hle.
    apply scope_valid_is_sys in Hsc1, Hsc2. inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem |
      apply CStepSysAcquire; try assumption; rewrite Hsc1; apply sys_scope_morally_strong] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - destruct ((peer <? W) && (peer_off <? S) && (dst_off <? S)) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[Hp Hpo] Hdo].
    apply Nat.ltb_lt in Hp, Hpo, Hdo. inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteCopy; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - destruct ((peer <? W) && (peer_off <? S) && (local_off <? S) && (dst_off <? S)) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[Hp Hpo] Hlo] Hdo].
    apply Nat.ltb_lt in Hp, Hpo, Hlo, Hdo. inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteAdd; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - destruct ((peer <? W) && (local_off <? S) && (dst_off <? S)) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[Hp Hlo] Hdo].
    apply Nat.ltb_lt in Hp, Hlo, Hdo. inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteWrite; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
  - inversion Htry; subst.
    eexists. split; [eapply CProgStep; [exact Hg | exact Erem | apply CStepExit; assumption] |].
    intro Hna'. unfold rem_upd. rewrite Nat.eqb_refl. inversion Hna'; assumption.
Qed.

Lemma find_enabled_gpu_sound : forall drop_async W S st rem k g st' rem',
  k <= W ->
  (drop_async = true -> forall g0, g0 < W -> ops_no_async (rem g0)) ->
  find_enabled_gpu drop_async W S st rem k = Some (g, st', rem') ->
  exists op, cprog_step W S (st, rem) (g, op) (st', rem') /\
    (drop_async = true -> forall g0, g0 < W -> ops_no_async (rem' g0)).
Proof.
  intros drop_async W S st rem k. induction k as [|k IH]; intros g st' rem' Hk Hna Hfind; cbn in Hfind; [discriminate |].
  destruct (find_enabled_gpu drop_async W S st rem k) as [[[g0 s0] r0]|] eqn:Ef.
  - inversion Hfind; subst. eapply IH; [lia | exact Hna | reflexivity].
  - destruct (try_step_gpu drop_async W S st rem k) as [[s0 r0]|] eqn:Et; [| discriminate].
    inversion Hfind; subst.
    destruct (try_step_gpu_sound drop_async W S st rem g st' rem' (fun Hd => Hna Hd g ltac:(lia)) Et)
      as [op [Hstep Hna_g]].
    exists op. split; [exact Hstep |].
    intros Hd g0 Hg0.
    destruct (Nat.eqb_spec g0 g) as [-> | Hneq].
    + apply Hna_g, Hna; [exact Hd | lia].
    + inversion Hstep; subst. unfold rem_upd. destruct (Nat.eqb_spec g0 g); [congruence | apply Hna; [reflexivity | exact Hg0]].
Qed.

Lemma run_interpreter_sound : forall drop_async fuel W S st rem st_fin,
  (drop_async = true -> forall g, g < W -> ops_no_async (rem g)) ->
  run_interpreter drop_async fuel W S st rem = Some st_fin ->
  exists tr rem_fin,
    cprog_steps W S (st, rem) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin.
Proof.
  intros drop_async fuel. induction fuel as [|fuel IH]; intros W S st rem st_fin Hna Hrun; cbn in Hrun.
  - destruct (rem_doneb W rem) eqn:Ed; [| discriminate].
    inversion Hrun; subst. exists [], rem. split; [apply CPStepsNil | apply rem_doneb_sound; exact Ed].
  - destruct (rem_doneb W rem) eqn:Ed.
    + inversion Hrun; subst. exists [], rem. split; [apply CPStepsNil | apply rem_doneb_sound; exact Ed].
    + destruct (find_enabled_gpu drop_async W S st rem W) as [[[g st1] rem1]|] eqn:Ef; [| discriminate].
      destruct (find_enabled_gpu_sound drop_async W S st rem W g st1 rem1 (Nat.le_refl W) Hna Ef)
        as [op [Hstep Hna1]].
      destruct (IH W S st1 rem1 st_fin Hna1 Hrun) as [tr [rem_fin [Hrest Hdone]]].
      exists ((g, op) :: tr), rem_fin. split; [eapply CPStepsCons; eassumption | exact Hdone].
Qed.

(** ** 2. Four Non-Tautological Premise Audit Theorems *)

(** Premise Audit 1 (Non-Tautological Satisfiability):
    The independent deterministic interpreter [canonical_device] satisfies BOTH
    [a100_nvlink_sync_conformance] and [h100_nvlink_sync_conformance]. *)
Theorem nvlink_sys_conformance_satisfiable :
  exists device, a100_nvlink_sync_conformance device /\ h100_nvlink_sync_conformance device.
Proof.
  exists canonical_device.
  assert (Hcl : forall c, nvlink_sys_conformance_clause c canonical_device).
  { intros c L m0 P m_final _ _ _ _ _ _ [fuel [st_fin [Hrun Hmem]]].
    destruct (run_interpreter_sound false fuel (mp_world_size P) (mp_buf_slots P)
                (coarse_init m0) (rem_init P) st_fin ltac:(discriminate) Hrun)
      as [tr [rem_fin [Hsteps Hdone]]].
    exists tr, st_fin, rem_fin. repeat split; [exact Hsteps | exact Hdone | intros g off _ _; apply Hmem]. }
  repeat split; apply Hcl.
Qed.

(** Premise Audit 2 (Rejected-Free):
    Adding arbitrary faulty behavior on protocols that FAIL [protocol_semantic_ok]
    preserves [nvlink_sys_conformance_clause c] — proving [P_M1] claims nothing
    on unsettled, unfenced, non-[.sys], or racy protocols! *)
Theorem nvlink_sys_conformance_rejected_free : forall c device bad_dev,
  nvlink_sys_conformance_clause c device ->
  nvlink_sys_conformance_clause c
    (fun L m0 P m_final => device L m0 P m_final \/ (~ protocol_semantic_ok P /\ bad_dev L m0 P m_final)).
Proof.
  intros c device bad_dev Hconf L m0 P m_final HW HS HC Hsig Hsem Hcl [Hd | [Hnot _]].
  - eapply Hconf; eassumption.
  - contradiction.
Qed.

(** Concrete valid launch witness for 2-GPU refutation tests. *)
Definition test_launch (W S C : nat) : multigpu_launch_info :=
  mk_multigpu_launch_info W S C (fun _ => Z0) (fun _ => Z0) Z0
    True True True 0 8 (fun _ _ => 0).

Lemma test_launch_contract : forall W S C,
  1 <= W -> 1 <= S -> 1 <= C -> multigpu_signal_contract (test_launch W S C).
Proof.
  intros W S C HW HS HC. unfold multigpu_signal_contract, test_launch; cbn.
  repeat split; try assumption; try exact I. intros; lia.
Qed.

(** Premise Audit 3 (A100 Refutability):
    A broken all-zero device refutes [a100_nvlink_sync_conformance] on Two-Shot AllReduce. *)
Definition broken_zero_device (_ : multigpu_launch_info) (_ : nat -> nat) (_ : mgpu_protocol) (m_final : nat -> nat) : Prop :=
  forall a, m_final a = 0.

Theorem a100_nvlink_sync_conformance_refutes :
  ~ a100_nvlink_sync_conformance broken_zero_device.
Proof.
  intro Hconf.
  set (val := fun p (_ : nat) => if p =? 0 then 10 else 20).
  pose proof (twoshot_a100_device_refines_allreduce broken_zero_device (test_launch 2 4 1) 2 val
                (fun _ => 0) (fun _ => 0) ltac:(lia) eq_refl eq_refl eq_refl
                (test_launch_contract 2 4 1 ltac:(lia) ltac:(lia) ltac:(lia))
                Hconf (fun _ => eq_refl) 0 0 ltac:(lia) ltac:(lia)) as Hsum.
  cbn in Hsum. discriminate.
Qed.

(** Premise Audit 4 (Profile-Clause Orthogonality!):
    [unflushed_tma_device] (which drops [is_async = true] writes, modeling a missing
    Hopper TMA [wait_group 0] + [fence.proxy.async]) SATISFIES [a100_nvlink_sync_conformance]
    on ALL generic sync-only protocols, YET REFUTES [h100_nvlink_sync_conformance]
    on [pipelined_gemm_rs_protocol]! *)
Theorem h100_tma_clause_orthogonal_refutes :
  a100_nvlink_sync_conformance unflushed_tma_device /\
  ~ h100_nvlink_sync_conformance unflushed_tma_device.
Proof.
  split.
  - intros L m0 P m_final _ _ _ _ _ Hno_async [fuel [st_fin [Hrun Hmem]]].
    destruct (run_interpreter_sound true fuel (mp_world_size P) (mp_buf_slots P)
                (coarse_init m0) (rem_init P) st_fin (fun _ => Hno_async) Hrun)
      as [tr [rem_fin [Hsteps Hdone]]].
    exists tr, st_fin, rem_fin. repeat split; [exact Hsteps | exact Hdone | intros g off _ _; apply Hmem].
  - intro Hh100.
    set (gemm_fn := fun (_ _ _ : nat) => 7).
    set (P := pipelined_gemm_rs_protocol 2 1 gemm_fn).
    assert (Hrun : exists st_fin,
      run_interpreter true 64 (mp_world_size P) (mp_buf_slots P) (coarse_init (fun _ => 0)) (rem_init P) = Some st_fin /\
      cs_mem st_fin (sym_addr 3 0 2) = 0).
    { eexists. split; [vm_compute; reflexivity | reflexivity]. }
    destruct Hrun as [st_fin [Hrun Hzero]].
    pose proof (pipelined_gemm_rs_h100_device_refines_spec unflushed_tma_device (test_launch 2 3 2) 2 1 gemm_fn
                  (fun _ => 0) (cs_mem st_fin) ltac:(lia) ltac:(lia) eq_refl eq_refl eq_refl
                  (test_launch_contract 2 3 2 ltac:(lia) ltac:(lia) ltac:(lia))
                  Hh100 (ex_intro _ 64 (ex_intro _ st_fin (conj Hrun (fun _ => eq_refl))))
                  0 ltac:(lia)) as Hsum.
    cbn in Hsum, Hzero. rewrite Hzero in Hsum. discriminate.
Qed.

(** * The phase A and phase B thread runs of [loop.map_group_pipeline] (#1639 step 3b, P3/P4 of the run lemma
    interface, STATUS "Run lemma interface (proof agent)").
    After a barrier a thread runs [lo := loF + tid; hi := active ? hiF : loF; for i in [lo, hi) step T { body }]:
    two exact scalar steps and a strided loop. [gp_phase_segment] turns per-iteration body runs (supplied by the
    caller through [Iter], with an invariant [Inv] and an iteration property [Q]) into the segment run of the
    whole phase, with its events ([gp_loop_events]) and its length. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedThread StagedScan.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total RunSpec.
Import ListNotations.
Open Scope Z_scope.

Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
Local Notation sb v := (ScalarBinding (Bits Index v)).

(** ** The iteration count. *)
Lemma gp_z2n_nonpos : forall x, x <= 0 -> Z.to_nat x = 0%nat.
Proof. intros [|p|p] H; [reflexivity|lia|reflexivity]. Qed.

Lemma gp_count_below : forall lo hi T j, 0 < T -> (j < gp_count lo hi T)%nat -> lo + Z.of_nat j * T < hi.
Proof.
  intros lo hi T j HT Hj; unfold gp_count in Hj.
  set (x := hi - lo + T - 1) in *.
  assert (Pos : 0 < x / T) by (destruct (Z.lt_ge_cases 0 (x / T)); [assumption|rewrite gp_z2n_nonpos in Hj by lia; lia]).
  apply Nat2Z.inj_lt in Hj; rewrite Z2Nat.id in Hj by lia.
  pose proof (Z.mul_div_le x T HT) as M.
  assert (Z.of_nat j * T <= (x / T - 1) * T) by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold x in *; nia.
Qed.

Lemma gp_count_above : forall lo hi T, 0 < T -> hi <= lo + Z.of_nat (gp_count lo hi T) * T.
Proof.
  intros lo hi T HT; unfold gp_count.
  set (x := hi - lo + T - 1).
  pose proof (Z.div_mod x T ltac:(lia)) as Dm; pose proof (Z.mod_pos_bound x T HT) as Mb.
  destruct (Z.lt_ge_cases 0 (x / T)) as [Pos|Neg].
  - rewrite Z2Nat.id by lia; unfold x in *; nia.
  - rewrite gp_z2n_nonpos by lia; cbn [Z.of_nat].
    assert (x < T) by nia. unfold x in *; lia.
Qed.

Lemma gp_ext_other' : forall env id v x, x <> id -> gp_extend env id v x = env x.
Proof. intros env id v x N; unfold gp_extend; apply Nat.eqb_neq in N; rewrite N; reflexivity. Qed.
Lemma gp_ext_same' : forall env id v, gp_extend env id v id = Some v.
Proof. intros; unfold gp_extend; rewrite Nat.eqb_refl; reflexivity. Qed.

(** ** Strided iteration steps. *)
Fixpoint gp_iter_steps (stp:nat -> list (option byte_access_event)) (j k:nat) : list (option byte_access_event) :=
  match k with O => [] | S k => stp j ++ None :: gp_iter_steps stp (S j) k end.

Lemma gp_iter_events : forall stp k j, run_events (gp_iter_steps stp j k) = flat_map (fun j => run_events (stp j)) (seq j k).
Proof.
  intros stp; induction k as [|k IH]; intros j; [reflexivity|].
  cbn [gp_iter_steps seq flat_map]; rewrite run_events_app, <- IH; reflexivity.
Qed.

Definition gp_steps_sum (stp:nat -> list (option byte_access_event)) (n:nat) : nat :=
  fold_right plus 0%nat (map (fun j => length (stp j)) (seq 0 n)).

Lemma gp_iter_length : forall stp k j,
  length (gp_iter_steps stp j k) = (fold_right plus 0%nat (map (fun j => length (stp j)) (seq j k)) + k)%nat.
Proof.
  intros stp; induction k as [|k IH]; intros j; [reflexivity|].
  cbn [gp_iter_steps seq map fold_right]; rewrite length_app; cbn [length]; rewrite IH; lia.
Qed.

Section Phase.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Variables (Etop:runtime_environment) (idlo idhi idT idFlo idFhi idtid idact ind:nat) (loF hiF lane T:Z) (active:bool).
Variable body : structured_region.
Hypothesis Elo : Etop idFlo = idx loF.
Hypothesis Ehi : Etop idFhi = idx hiF.
Hypothesis Etid : Etop idtid = idx lane.
Hypothesis ET : Etop idT = idx T.
Hypothesis Eact : Etop idact = Some (ScalarBinding (Bits (Integer W1) (flag_value active))).
Hypothesis Flo : Etop idlo = None.
Hypothesis Fhi : Etop idhi = None.
Hypothesis Dlh : idlo <> idhi.
Hypothesis Rlo : 0 <= loF.
Hypothesis Rhi : 0 <= hiF.
Hypothesis Slo : loF + lane + T < 2^62.
Hypothesis Shi : hiF + T < 2^62.
Hypothesis Rlane : 0 <= lane < T.
Hypothesis RT : T < 2^62.

Local Notation lo := (loF + lane).
Local Notation hi' := (if active then hiF else loF).
Local Notation E1 := (gp_extend Etop idlo (sb (loF + lane))).
Local Notation EA := (gp_extend (gp_extend Etop idlo (sb (loF + lane))) idhi (sb (if active then hiF else loF))).
Local Notation n := (gp_count (loF + lane) (if active then hiF else loF) T).
Hypothesis Find : EA ind = None.

Variables (Inv:nat -> byte_memory -> Prop) (Q:nat -> list (option byte_access_event) -> Prop).
Hypothesis Iter : forall j m, (j < n)%nat -> Inv j m -> exists m' stp local,
  segment_run Index64 cfg context YieldExit [] body (gp_iter_env EA ind lo T j) m stp (RegionEnd YieldExit []) local m' /\
  Q j stp /\ Inv (S j) m'.

Lemma gp_phase_build : forall k m, (k <= n)%nat -> Inv 0%nat m -> exists s stp, s 0%nat = m /\
  (forall j, (j < k)%nat -> exists local, segment_run Index64 cfg context YieldExit [] body (gp_iter_env EA ind lo T j)
     (s j) (stp j) (RegionEnd YieldExit []) local (s (S j))) /\
  (forall j, (j < k)%nat -> Q j (stp j)) /\ (forall j, (j <= k)%nat -> Inv j (s j)).
Proof.
  induction k as [|k IH]; intros m Hk I0.
  - exists (fun _ => m), (fun _ => []); split; [reflexivity|split; [intros; lia|split; [intros; lia|]]].
    intros j Hj; replace j with 0%nat by lia; exact I0.
  - destruct (IH m ltac:(lia) I0) as [s [stp [S0 [Runs [Qs Invs]]]]].
    destruct (Iter k (s k) ltac:(lia) (Invs k ltac:(lia))) as [m' [st [local [Run [Qk Ik]]]]].
    exists (fun j => if (j <=? k)%nat then s j else m'), (fun j => if (j =? k)%nat then st else stp j).
    split; [cbn; exact S0|split; [|split]].
    + intros j Hj; destruct (Nat.eq_dec j k) as [->|Ne].
      * rewrite Nat.leb_refl, Nat.eqb_refl; replace (S k <=? k)%nat with false by (symmetry; apply Nat.leb_gt; lia).
        exists local; exact Run.
      * replace (j <=? k)%nat with true by (symmetry; apply Nat.leb_le; lia).
        replace (S j <=? k)%nat with true by (symmetry; apply Nat.leb_le; lia).
        replace (j =? k)%nat with false by (symmetry; apply Nat.eqb_neq; exact Ne).
        apply Runs; lia.
    + intros j Hj; destruct (Nat.eq_dec j k) as [->|Ne]; [rewrite Nat.eqb_refl; exact Qk|].
      replace (j =? k)%nat with false by (symmetry; apply Nat.eqb_neq; exact Ne); apply Qs; lia.
    + intros j Hj; destruct (Nat.le_gt_cases j k) as [Le|Gt].
      * replace (j <=? k)%nat with true by (symmetry; apply Nat.leb_le; exact Le); apply Invs; exact Le.
      * replace (j <=? k)%nat with false by (symmetry; apply Nat.leb_gt; exact Gt); replace j with (S k) by lia; exact Ik.
Qed.

Definition gp_phase_parent rest : region_resume :=
  {| resume_exit := ReturnExit; resume_types := []; resume_results := []; resume_region := rest; resume_environment := EA |}.

Lemma gp_phase_iterations : forall rest s stp,
  (forall j, (j < n)%nat -> exists local, segment_run Index64 cfg context YieldExit [] body (gp_iter_env EA ind lo T j)
     (s j) (stp j) (RegionEnd YieldExit []) local (s (S j))) ->
  forall k j, (j + k = n)%nat ->
  loop_iterations Index64 cfg context (gp_phase_parent rest) ind [] [] body hi' T (lo + Z.of_nat j * T) [] (s j)
    (gp_iter_steps stp j k) [] (s n).
Proof.
  intros rest s stp Runs; induction k as [|k IH]; intros j Hjk.
  - replace j with n by lia; apply LoopExit; [|reflexivity].
    pose proof (gp_count_above lo hi' T ltac:(lia)); lia.
  - assert (Below : lo + Z.of_nat j * T < hi') by (apply gp_count_below; lia).
    assert (Pos : 0 <= lo + Z.of_nat j * T) by nia.
    assert (Up : lo + Z.of_nat j * T + T < 2^62) by (destruct active; lia).
    destruct (Runs j ltac:(lia)) as [local Run].
    cbn [gp_iter_steps]; eapply LoopIteration with (yielded := []).
    + exact Below.
    + reflexivity.
    + apply signed_range_small; lia.
    + cbn [bind_runtime_values resume_environment gp_phase_parent].
      rewrite make_index_small by lia; rewrite bind_fresh_extend by exact Find; reflexivity.
    + exact Run.
    + reflexivity.
    + reflexivity.
    + replace (lo + Z.of_nat j * T + T) with (lo + Z.of_nat (S j) * T) by lia.
      apply IH; lia.
Qed.

Theorem gp_phase_segment : forall rest m, Inv 0%nat m -> exists steps s stp,
  segment_run Index64 cfg context ReturnExit []
    (RegionDo (sk_bin idlo Add idFlo idtid) (RegionDo (sk_select idhi idact idFhi idFlo)
      (RegionDo (sk_for idlo idhi idT ind body) rest))) Etop m steps rest EA (s n) /\
  s 0%nat = m /\ gp_loop_runs cfg context EA ind body lo T n s stp /\
  run_events steps = gp_loop_events n stp /\ (forall j, (j < n)%nat -> Q j (stp j)) /\
  (forall j, (j <= n)%nat -> Inv j (s j)) /\ length steps = (gp_steps_sum stp n + n + 3)%nat.
Proof.
  intros rest m I0.
  destruct (gp_phase_build n m (le_n _) I0) as [s [stp [S0 [Runs [Qs Invs]]]]].
  assert (NFlo : idFlo <> idlo) by (intro E; rewrite E, Flo in Elo; discriminate).
  assert (NFhi : idFhi <> idlo) by (intro E; rewrite E, Flo in Ehi; discriminate).
  assert (Ntid : idtid <> idlo) by (intro E; rewrite E, Flo in Etid; discriminate).
  assert (Nact : idact <> idlo) by (intro E; rewrite E, Flo in Eact; discriminate).
  assert (NTlo : idT <> idlo) by (intro E; rewrite E, Flo in ET; discriminate).
  assert (NThi : idT <> idhi) by (intro E; rewrite E, Fhi in ET; discriminate).
  exists ([None] ++ [None] ++ None :: gp_iter_steps stp 0 n), s, stp.
  split; [|split; [exact S0|split; [exact Runs|split; [|split; [exact Qs|split; [exact Invs|]]]]]].
  - eapply segment_trans.
    { eapply (segment_scalar cfg context checked).
      - apply lookup_scalars_two; [exact Elo|exact Etid].
      - apply eval_index_add; [lia|lia|rewrite modulus_value; lia].
      - exact (gp_bind_fresh Etop idlo _ Flo). }
    eapply segment_trans.
    { eapply (segment_scalar cfg context checked).
      - cbn [lookup_scalars]; rewrite !gp_ext_other' by assumption; rewrite Eact, Ehi, Elo; reflexivity.
      - apply (eval_index_select active hiF loF); rewrite modulus_value; lia.
      - apply gp_bind_fresh; rewrite gp_ext_other' by (intro E; apply Dlh; symmetry; exact E); exact Fhi. }
    unfold sk_for; eapply segment_for with (lo := lo) (hi := hi') (delta := T) (values := []).
    + exact checked.
    + unfold lookup_scalar; rewrite gp_ext_other' by exact Dlh; rewrite gp_ext_same'; reflexivity.
    + unfold lookup_scalar; rewrite gp_ext_same'; reflexivity.
    + unfold lookup_scalar; rewrite !gp_ext_other' by assumption; rewrite ET; reflexivity.
    + reflexivity.
    + reflexivity.
    + cbn [scalar_arguments_check]; rewrite !value_wfb_index by (rewrite modulus_value; destruct active; lia).
      reflexivity.
    + reflexivity.
    + rewrite signed_index_small by lia; lia.
    + rewrite !signed_index_small by (destruct active; lia).
      replace lo with (lo + Z.of_nat 0 * T) at 2 by lia.
      rewrite <- S0; exact (gp_phase_iterations rest s stp Runs n 0 (Nat.add_0_l n)).
    + reflexivity.
  - cbn [app]; change (run_events (None :: None :: None :: gp_iter_steps stp 0 n)) with (run_events (gp_iter_steps stp 0 n)).
    rewrite gp_iter_events; reflexivity.
  - cbn [app length]; rewrite gp_iter_length; unfold gp_steps_sum; lia.
Qed.
End Phase.

Lemma gp_finish_step : forall cfg context memory local, check_execution_context Index64 context = Returned tt ->
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) local FinishThread) memory [None]
    ThreadFinished memory.
Proof. intros cfg context memory local checked; econstructor; [unfold step_thread; rewrite checked; reflexivity|reflexivity|constructor]. Qed.

(** ** P3 and P4. *)
Section Phases.
Variables (plan:group_pipeline_plan) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Variables (lane T:Z) (active:bool).
Hypothesis Rlane : 0 <= lane < T.
Hypothesis RT : T < 2^62.

Section A.
Variables (envP:runtime_environment) (lo1 hi1:Z).
Hypothesis Elo : envP (gkf_lo1 F) = idx lo1.
Hypothesis Ehi : envP (gkf_hi1 F) = idx hi1.
Hypothesis Etid : envP (gk_tid N) = idx lane.
Hypothesis ET : envP (gk_cT N) = idx T.
Hypothesis Eact : envP (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value active))).
Hypothesis Flo : envP (gk_lo1 N) = None.
Hypothesis Fhi : envP (gk_hi1 N) = None.
Hypothesis Dlh : gk_lo1 N <> gk_hi1 N.
Hypothesis Find : gp_envA plan envP lane lo1 hi1 active (gkf_i1 F) = None.
Hypothesis Rlo : 0 <= lo1.
Hypothesis Rhi : 0 <= hi1.
Hypothesis Slo : lo1 + lane + T < 2^62.
Hypothesis Shi : hi1 + T < 2^62.
Local Notation EA := (gp_envA plan envP lane lo1 hi1 active).
Local Notation lo := (lo1 + lane).
Local Notation n := (gp_count (lo1 + lane) (if active then hi1 else lo1) T).
Variables (Inv:nat -> byte_memory -> Prop) (Q:nat -> list (option byte_access_event) -> Prop).
Hypothesis Iter : forall j m, (j < n)%nat -> Inv j m -> exists m' stp local,
  segment_run Index64 cfg context YieldExit [] (gpp_bodyA plan) (gp_iter_env EA (gkf_i1 F) lo T j) m stp
    (RegionEnd YieldExit []) local m' /\ Q j stp /\ Inv (S j) m'.

Theorem gp_phaseA_run : forall m, Inv 0%nat m -> exists steps s stp,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread) m steps
    (ThreadRunning ReturnExit [] (gp_barrier2_region plan) EA FinishThread) (s n) /\
  s 0%nat = m /\ gp_loop_runs cfg context EA (gkf_i1 F) (gpp_bodyA plan) lo T n s stp /\
  run_events steps = gp_loop_events n stp /\ (forall j, (j < n)%nat -> Q j (stp j)) /\
  (forall j, (j <= n)%nat -> Inv j (s j)) /\ length steps = (gp_steps_sum stp n + n + 3)%nat.
Proof.
  intros m I0.
  destruct (gp_phase_segment cfg context checked envP (gk_lo1 N) (gk_hi1 N) (gk_cT N) (gkf_lo1 F) (gkf_hi1 F) (gk_tid N)
    (gk_active N) (gkf_i1 F) lo1 hi1 lane T active (gpp_bodyA plan) Elo Ehi Etid ET Eact Flo Fhi Dlh Rlo Rhi Slo Shi
    Rlane RT Find Inv Q Iter (gp_barrier2_region plan) m I0) as [steps [s [stp [Seg Rest]]]].
  exists steps, s, stp; split; [exact (Seg FinishThread)|exact Rest].
Qed.
End A.

Section B.
Variables (envA:runtime_environment) (lo2 hi2:Z).
Hypothesis Elo : envA (gkf_lo2 F) = idx lo2.
Hypothesis Ehi : envA (gkf_hi2 F) = idx hi2.
Hypothesis Etid : envA (gk_tid N) = idx lane.
Hypothesis ET : envA (gk_cT N) = idx T.
Hypothesis Eact : envA (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value active))).
Hypothesis Flo : envA (gk_lo2 N) = None.
Hypothesis Fhi : envA (gk_hi2 N) = None.
Hypothesis Dlh : gk_lo2 N <> gk_hi2 N.
Hypothesis Find : gp_envB plan envA lane lo2 hi2 active (gkf_i2 F) = None.
Hypothesis Rlo : 0 <= lo2.
Hypothesis Rhi : 0 <= hi2.
Hypothesis Slo : lo2 + lane + T < 2^62.
Hypothesis Shi : hi2 + T < 2^62.
Local Notation EB := (gp_envB plan envA lane lo2 hi2 active).
Local Notation lo := (lo2 + lane).
Local Notation n := (gp_count (lo2 + lane) (if active then hi2 else lo2) T).
Variables (Inv:nat -> byte_memory -> Prop) (Q:nat -> list (option byte_access_event) -> Prop).
Hypothesis Iter : forall j m, (j < n)%nat -> Inv j m -> exists m' stp local,
  segment_run Index64 cfg context YieldExit [] (gpp_bodyB plan) (gp_iter_env EB (gkf_i2 F) lo T j) m stp
    (RegionEnd YieldExit []) local m' /\ Q j stp /\ Inv (S j) m'.

Theorem gp_phaseB_run : forall m, Inv 0%nat m -> exists steps s stp,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (gp_phaseB_region plan) envA FinishThread) m steps
    ThreadFinished (s n) /\
  s 0%nat = m /\ gp_loop_runs cfg context EB (gkf_i2 F) (gpp_bodyB plan) lo T n s stp /\
  run_events steps = gp_loop_events n stp /\ (forall j, (j < n)%nat -> Q j (stp j)) /\
  (forall j, (j <= n)%nat -> Inv j (s j)) /\ length steps = (gp_steps_sum stp n + n + 4)%nat.
Proof.
  intros m I0.
  destruct (gp_phase_segment cfg context checked envA (gk_lo2 N) (gk_hi2 N) (gk_cT N) (gkf_lo2 F) (gkf_hi2 F) (gk_tid N)
    (gk_active N) (gkf_i2 F) lo2 hi2 lane T active (gpp_bodyB plan) Elo Ehi Etid ET Eact Flo Fhi Dlh Rlo Rhi Slo Shi
    Rlane RT Find Inv Q Iter (RegionEnd ReturnExit []) m I0) as [steps [s [stp [Seg [S0 [Runs [Ev [Qs [Invs Len]]]]]]]]].
  exists (steps ++ [None]), s, stp; split; [|split; [exact S0|split; [exact Runs|split; [|split; [exact Qs|split; [exact Invs|]]]]]].
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists _, _; split; [exact (Seg FinishThread)|].
    apply gp_finish_step; exact checked.
  - rewrite run_events_app, Ev, app_nil_r; reflexivity.
  - rewrite length_app, Len; cbn [length]; lia.
Qed.
End B.
End Phases.

(** * Unbound kernel identifiers in a thread's phase environments (#1639 step 3b, item (3); phase A/B agents).
    A thread's prefix environment [envP] ([RunSpec.gp_prefix_env]) agrees with its entry environment [env0] off
    the prefix ids; [env0] is the arguments plus the workgroup copies ([Thread.gp_thread_entry]). So the phase
    loops' bound ids [gk_lo1 N .. gk_hi2 N] (Fresh.gp_late_fresh) and the inductions [gkf_i1 F], [gkf_i2 F]
    (PassCheck.gpf_inds) are unbound in [envP], and the inductions stay unbound in [gp_envA]/[gp_envB].
    These are the lo/hi/induction conjuncts of PlanThread12's [th_phase_env] (phase A and phase B). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import KernelArguments.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck RunSpec Fresh.
Import ListNotations.
Open Scope Z_scope.

Section FreshEnv.
Variables (params:list (nat * runtime_type)) (plan:group_pipeline_plan) (values:list runtime_binding).
Variables (arguments:list kernel_argument) (env0:runtime_environment).
Hypothesis attach : attach_arguments params values = Returned arguments.
Hypothesis frame : forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 id = argument_environment arguments id.
Hypothesis ids : NoDup (gp_all_ids params plan).
Hypothesis inds : gp_inds_facts params plan.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).

Lemma gp_prefix_env_frame : forall T block lane rows envP, gp_prefix_env plan T params block lane rows env0 envP ->
  forall id, ~ In id (gp_prefix_ids plan Index64) -> envP id = env0 id.
Proof.
  intros T block lane rows envP Env; repeat (let H := fresh in destruct Env as [H Env]; clear H); exact Env.
Qed.

Lemma gp_ind_unbound : forall i, ~ In i (gp_all_ids params plan) -> env0 i = None /\ ~ In i (gp_prefix_ids plan Index64).
Proof.
  intros i Ni; split.
  - rewrite frame by (intro J; apply Ni; unfold gp_all_ids; apply in_or_app; right; apply in_or_app; left; exact J).
    apply (gp_args_none params values arguments i attach).
    intro J; apply Ni; unfold gp_all_ids; apply in_or_app; left; exact J.
  - intro J; apply Ni; unfold gp_all_ids; apply in_or_app; right; apply in_or_app; right.
    rewrite gp_kernel_ids_split; apply in_or_app; left; exact J.
Qed.

Lemma gp_lohi_in_ids : forall x, In x [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N] -> In x (gp_all_ids params plan).
Proof.
  intros x I; unfold gp_all_ids; apply in_or_app; right; apply in_or_app; right.
  rewrite gp_kernel_ids_split; apply in_or_app; right; apply in_or_app; right; exact I.
Qed.

Theorem gp_env_unbound : forall T block lane rows envP, gp_prefix_env plan T params block lane rows env0 envP ->
  envP (gk_lo1 N) = None /\ envP (gk_hi1 N) = None /\ envP (gk_lo2 N) = None /\ envP (gk_hi2 N) = None /\
  envP (gkf_i1 F) = None /\ envP (gkf_i2 F) = None.
Proof.
  intros T block lane rows envP Env; pose proof (gp_prefix_env_frame T block lane rows envP Env) as Fr.
  assert (Late : forall x, In x [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N] -> envP x = None).
  { intros x I; destruct (gp_late_fresh params plan values arguments env0 attach frame ids x
      ltac:(apply in_or_app; right; exact I)) as [E0 Np].
    rewrite Fr by exact Np; exact E0. }
  assert (Ind : forall i, ~ In i (gp_all_ids params plan) -> envP i = None).
  { intros i Ni; destruct (gp_ind_unbound i Ni) as [E0 Np]; rewrite Fr by exact Np; exact E0. }
  destruct inds as [I1 I2].
  repeat split; first [apply Late; cbn; tauto|apply Ind; assumption].
Qed.

(** The inductions differ from the phase loops' bound ids. *)
Lemma gp_ind_ne_lohi : forall x, In x [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N] -> gkf_i1 F <> x /\ gkf_i2 F <> x.
Proof.
  intros x I; destruct inds as [I1 I2]; pose proof (gp_lohi_in_ids x I) as J.
  split; intros E; rewrite <- E in J; [exact (I1 J)|exact (I2 J)].
Qed.

(** Phase environments: [gkf_i1] unbound in [gp_envA], [gkf_i2] unbound in [gp_envB], lo2/hi2 unbound in [gp_envA]. *)
Theorem gp_envA_unbound : forall T block lane rows envP lo1 hi1 act,
  gp_prefix_env plan T params block lane rows env0 envP ->
  gp_envA plan envP lane lo1 hi1 act (gkf_i1 F) = None /\ gp_envA plan envP lane lo1 hi1 act (gk_lo2 N) = None /\
  gp_envA plan envP lane lo1 hi1 act (gk_hi2 N) = None.
Proof.
  intros T block lane rows envP lo1 hi1 act Env.
  destruct (gp_env_unbound T block lane rows envP Env) as [_ [_ [L2 [H2 [E1 _]]]]].
  pose proof (gp_kernel_nodup params plan ids) as K; rewrite gp_kernel_ids_split in K.
  apply NoDup_app_remove_l in K; apply NoDup_app_remove_l in K.
  cbn in K; inversion K as [|? ? Nl1 K1]; subst; inversion K1 as [|? ? Nh1 K2]; subst.
  inversion K2 as [|? ? Nl2 K3]; subst.
  destruct (gp_ind_ne_lohi (gk_lo1 N) ltac:(cbn; tauto)) as [A1 _].
  destruct (gp_ind_ne_lohi (gk_hi1 N) ltac:(cbn; tauto)) as [B1 _].
  unfold gp_envA, gp_extend.
  repeat split.
  - rewrite (proj2 (Nat.eqb_neq _ _) B1), (proj2 (Nat.eqb_neq _ _) A1); exact E1.
  - rewrite (proj2 (Nat.eqb_neq (gk_lo2 N) (gk_hi1 N)) ltac:(intro E; apply Nh1; rewrite E; cbn; tauto)).
    rewrite (proj2 (Nat.eqb_neq (gk_lo2 N) (gk_lo1 N)) ltac:(intro E; apply Nl1; rewrite <- E; cbn; tauto)); exact L2.
  - rewrite (proj2 (Nat.eqb_neq (gk_hi2 N) (gk_hi1 N)) ltac:(intro E; apply Nh1; rewrite E; cbn; tauto)).
    rewrite (proj2 (Nat.eqb_neq (gk_hi2 N) (gk_lo1 N)) ltac:(intro E; apply Nl1; rewrite <- E; cbn; tauto)); exact H2.
Qed.

Theorem gp_envB_unbound : forall T block lane rows envP envA lo2 hi2 act,
  gp_prefix_env plan T params block lane rows env0 envP ->
  (forall id, id <> gk_lo1 N -> id <> gk_hi1 N -> envA id = envP id) ->
  gp_envB plan envA lane lo2 hi2 act (gkf_i2 F) = None.
Proof.
  intros T block lane rows envP envA lo2 hi2 act Env Fa.
  destruct (gp_env_unbound T block lane rows envP Env) as [_ [_ [_ [_ [_ E2]]]]].
  destruct (gp_ind_ne_lohi (gk_lo2 N) ltac:(cbn; tauto)) as [_ A2].
  destruct (gp_ind_ne_lohi (gk_hi2 N) ltac:(cbn; tauto)) as [_ B2].
  destruct (gp_ind_ne_lohi (gk_lo1 N) ltac:(cbn; tauto)) as [_ A1].
  destruct (gp_ind_ne_lohi (gk_hi1 N) ltac:(cbn; tauto)) as [_ B1].
  unfold gp_envB, gp_extend.
  rewrite (proj2 (Nat.eqb_neq _ _) B2), (proj2 (Nat.eqb_neq _ _) A2), Fa by assumption; exact E2.
Qed.
End FreshEnv.

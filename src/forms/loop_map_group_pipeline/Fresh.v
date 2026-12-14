(** * Identifier freshness for the kernel thread runs of [loop.map_group_pipeline] (#1639 step 3b).
    From [PassCheck.gpf_ids] ([NoDup (gp_all_ids params plan)]) and a thread's initial environment (the
    arguments plus the workgroup copies, [Thread.gp_thread_entry]): the hypotheses [distinct]/[fresh0] of
    [PrefixRun.gp_prefix_run], [copy_fresh]/[copy_distinct] of [gp_phase0_run], and the lo/hi freshness of
    [PhaseRun]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import KernelArguments.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck RunSpec.
Import ListNotations.

Lemma gp_kernel_ids_split : forall plan,
  gp_kernel_ids plan = gp_prefix_ids plan Index64 ++ [gk_e (gpp_next plan); gk_g (gpp_next plan); gk_v (gpp_next plan)] ++
    [gk_lo1 (gpp_next plan); gk_hi1 (gpp_next plan); gk_lo2 (gpp_next plan); gk_hi2 (gpp_next plan)].
Proof. intros plan; unfold gp_kernel_ids, gp_prefix_ids, gp_k1_ids, gp_bases; rewrite <- !app_assoc; reflexivity. Qed.

Lemma gp_args_none : forall params values arguments id, attach_arguments params values = Returned arguments ->
  ~ In id (map fst params) -> argument_environment arguments id = None.
Proof.
  induction params as [|[x ty] rest IH]; intros values arguments id Attach N.
  - destruct values; cbn [attach_arguments] in Attach; [injection Attach as <-; reflexivity|discriminate].
  - destruct values as [|b later]; [discriminate|].
    cbn [attach_arguments] in Attach.
    destruct (attach_arguments rest later) as [args'| | | |] eqn:A'; cbn [bind_execution] in Attach; try discriminate.
    injection Attach as <-; unfold argument_environment; cbn [lookup_argument argument_identity argument_binding].
    cbn [map fst In] in N.
    destruct (Nat.eqb id x) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply N; left; symmetry; exact E|].
    exact (IH later args' id A' (fun I => N (or_intror I))).
Qed.

Lemma gp_nodup_disj : forall (A B:list nat) x, NoDup (A ++ B) -> In x A -> In x B -> False.
Proof.
  induction A as [|a A IH]; intros B x H IA IB; [destruct IA|].
  inversion H as [|? ? Na Rest]; subst; destruct IA as [<-|IA]; [apply Na; apply in_or_app; right; exact IB|exact (IH B x Rest IA IB)].
Qed.

Section Fresh.
Variables (params:list (nat * runtime_type)) (plan:group_pipeline_plan) (values:list runtime_binding).
Variables (arguments:list kernel_argument) (env0:runtime_environment).
Hypothesis attach : attach_arguments params values = Returned arguments.
Hypothesis frame : forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 id = argument_environment arguments id.
Hypothesis ids : NoDup (gp_all_ids params plan).
Local Notation N := (gpp_next plan).

Lemma gp_kernel_fresh : forall id, In id (gp_kernel_ids plan) -> env0 id = None.
Proof.
  intros id I; unfold gp_all_ids in ids.
  rewrite frame.
  - apply (gp_args_none params values arguments id attach).
    intro J; exact (gp_nodup_disj _ _ id ids J (in_or_app _ _ _ (or_intror I))).
  - intro J; pose proof (NoDup_app_remove_l _ _ ids) as I2; exact (gp_nodup_disj _ _ id I2 J I).
Qed.

Lemma gp_kernel_nodup : NoDup (gp_kernel_ids plan).
Proof. unfold gp_all_ids in ids; exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ ids)). Qed.

(** P1's [distinct] and [fresh0]. *)
Theorem gp_prefix_distinct : NoDup (gp_prefix_ids plan Index64).
Proof. pose proof gp_kernel_nodup as K; rewrite gp_kernel_ids_split in K; exact (NoDup_app_remove_r _ _ K). Qed.

Theorem gp_prefix_fresh : forall id, In id (gp_prefix_ids plan Index64) -> env0 id = None.
Proof. intros id I; apply gp_kernel_fresh; rewrite gp_kernel_ids_split; apply in_or_app; left; exact I. Qed.

(** P2's [copy_fresh], and the lo/hi freshness of P3/P4 (an id outside [gp_prefix_ids] keeps its [env0] value). *)
Theorem gp_late_fresh : forall x, In x ([gk_e N; gk_g N; gk_v N] ++ [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N]) ->
  env0 x = None /\ ~ In x (gp_prefix_ids plan Index64).
Proof.
  intros x I; pose proof gp_kernel_nodup as K; rewrite gp_kernel_ids_split in K; split.
  - apply gp_kernel_fresh; rewrite gp_kernel_ids_split; apply in_or_app; right; exact I.
  - intro J; exact (gp_nodup_disj _ _ x K J I).
Qed.

Theorem gp_copy_fresh : forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 x = None /\ ~ In x (gp_prefix_ids plan Index64).
Proof. intros x I; apply gp_late_fresh; apply in_or_app; left; exact I. Qed.

(** P2's [copy_distinct]. *)
Theorem gp_copy_distinct : forall ez erest bz bw, gpp_entriesB plan = ez :: erest ->
  env0 (gpp_z plan) = Some bz -> env0 (ge_wview ez) = Some bw ->
  gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Proof.
  intros ez erest bz bw Head Z W.
  assert (Fr : forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 x = None) by (intros x I; exact (proj1 (gp_copy_fresh x I))).
  assert (Ne : forall y x, env0 y <> None -> In x [gk_e N; gk_g N; gk_v N] -> y <> x)
    by (intros y x S I E; subst y; exact (S (Fr x I))).
  assert (SZ : env0 (gpp_z plan) <> None) by (rewrite Z; discriminate).
  assert (SW : env0 (ge_wview ez) <> None) by (rewrite W; discriminate).
  assert (Base : In (ge_base ez) (gp_prefix_ids plan Index64)).
  { unfold gp_prefix_ids, gp_bases; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right;
      apply in_or_app; left.
    rewrite Head; cbn [gk_number flat_map]; unfold gp_results; rewrite flat_map_app; apply in_or_app; left.
    cbn; right; right; right; right; left; reflexivity. }
  assert (Nb : forall x, In x [gk_e N; gk_g N; gk_v N] -> ge_base ez <> x)
    by (intros x I E; subst x; exact (proj2 (gp_copy_fresh _ I) Base)).
  unfold gk_e, gk_g, gk_v in *.
  repeat split; first [lia | apply Ne; [assumption|cbn; tauto] | apply Nb; cbn; tauto].
Qed.
End Fresh.

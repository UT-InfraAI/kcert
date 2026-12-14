(** * loop.map_group_pipeline: density of the phase top environments (#1639 part B).
    Every view a phase-1/2 iteration can name is a dense rank-one FP32 view: the phase top environments
    [gp_envA]/[gp_envB] and the per-iteration environments [gp_iter_env] extend the prefix environment by
    scalar bindings only, and the prefix environment inherits the views of [env0] through [phase_run_views]
    (the gp_bases temporaries are not described by [gp_prefix_env], so density is carried as a view predicate,
    like [descriptor_injective]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents FixedViews PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total RunSpec Events StoreEvents Dense.
Import ListNotations.
Local Open Scope Z_scope.

Definition gp_dense_view (d:memref_descriptor) : Prop := exists E, gp_dense32 d E.

Lemma gp_dense_view_injective : forall d, gp_dense_view d -> descriptor_injective d.
Proof. intros d [E H]; exact (gp_dense_injective d E H). Qed.

Lemma gp_binding_views_mono : forall (P Q:memref_descriptor -> Prop) b, (forall d, P d -> Q d) ->
  binding_views P b -> binding_views Q b.
Proof. intros P Q b PQ; destruct b; cbn; auto. Qed.

Lemma gp_views_mono : forall (P Q:memref_descriptor -> Prop) env, (forall d, P d -> Q d) ->
  environment_views P env -> environment_views Q env.
Proof. intros P Q env PQ V id b B; exact (gp_binding_views_mono P Q b PQ (V id b B)). Qed.

Lemma gp_continuation_views_mono : forall (P Q:memref_descriptor -> Prop) continuation, (forall d, P d -> Q d) ->
  phase_continuation_views P continuation -> phase_continuation_views Q continuation.
Proof.
  intros P Q continuation PQ; induction continuation as [|parent rest IH|loop rest IH]; cbn; [auto| |].
  - intros [[R E] Rest]; split; [split; [exact R|exact (gp_views_mono P Q _ PQ E)]|exact (IH Rest)].
  - intros [[R E] [L Rest]]; split; [split; [exact R|exact (gp_views_mono P Q _ PQ E)]|split; [exact L|exact (IH Rest)]].
Qed.

Lemma gp_control_views_mono : forall (P Q:memref_descriptor -> Prop) control, (forall d, P d -> Q d) ->
  phase_control_views P control -> phase_control_views Q control.
Proof.
  intros P Q control PQ; destruct control; cbn; [|auto].
  intros [R [E C]]; split; [exact R|split; [exact (gp_views_mono P Q _ PQ E)|exact (gp_continuation_views_mono P Q _ PQ C)]].
Qed.

Lemma gp_dense_env_views : forall env,
  (forall id b d, env id = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E) ->
  environment_views gp_dense_view env.
Proof. intros env H id b B; destruct b; cbn; auto; exact (H id _ _ B eq_refl). Qed.

Lemma gp_views_dense : forall env, environment_views gp_dense_view env ->
  forall id b d, env id = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E.
Proof.
  intros env V id b d B L; pose proof (V id b B) as Vb.
  destruct b; cbn in L, Vb; try discriminate; injection L as <-; exact Vb.
Qed.

Lemma gp_views_extend : forall P env x v, environment_views P env -> environment_views P (gp_extend env x (ScalarBinding v)).
Proof.
  intros P env x v V id b B; unfold gp_extend in B.
  destruct (Nat.eqb id x); [injection B as <-; exact I|exact (V id b B)].
Qed.

Theorem gp_views_envA : forall P plan envP lane lo1 hi1 active, environment_views P envP ->
  environment_views P (gp_envA plan envP lane lo1 hi1 active).
Proof. intros; unfold gp_envA; do 2 apply gp_views_extend; assumption. Qed.

Theorem gp_views_envB : forall P plan envA lane lo2 hi2 active, environment_views P envA ->
  environment_views P (gp_envB plan envA lane lo2 hi2 active).
Proof. intros; unfold gp_envB; do 2 apply gp_views_extend; assumption. Qed.

Theorem gp_views_iter : forall P E ind lo T j, environment_views P E -> environment_views P (gp_iter_env E ind lo T j).
Proof. intros; unfold gp_iter_env; apply gp_views_extend; assumption. Qed.

Lemma gp_control_env_views : forall P expected types region env continuation,
  phase_control_views P (ThreadRunning expected types region env continuation) -> environment_views P env.
Proof. intros P expected types region env continuation [_ [E _]]; exact E. Qed.

Lemma gp_barrier_next_views_any : forall P expected types op following env continuation,
  phase_control_views P (ThreadRunning expected types (RegionDo (BarrierInstruction op []) following) env continuation) ->
  phase_control_views P (ThreadRunning expected types following env continuation).
Proof.
  intros P expected types op following env continuation [Region [Env Cont]].
  cbn [phase_fixed_views_region phase_fixed_views_instruction] in Region.
  split; [exact Region|split; [exact Env|exact Cont]].
Qed.

Corollary gp_event_word_top : forall iw Top LV SV e, event_ok iw Top LV SV e -> environment_views gp_dense_view Top ->
  exists v b d E i, Top v = Some b /\ runtime_view_layout b = Some d /\ gp_dense32 d E /\
    event_allocation e = view_allocation d /\
    ((event_mode e = ReadAccess /\ LV v) \/ (event_mode e = WriteAccess /\ SV v)) /\
    event_width e = Store32 /\ 0 <= i < E /\ event_offset e = 4 * (view_offset d + i).
Proof.
  intros iw Top LV SV e Ok V; apply (gp_event_word iw Top LV SV e Ok).
  intros v b d B L _; exact (gp_views_dense Top V v b d B L).
Qed.

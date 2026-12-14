(** * Run lemma interface of [loop.map_group_pipeline] (#1639 step 3b; STATUS "Run lemma interface (proof agent)").
    The code pieces of one kernel thread and the shapes the run lemmas (PrefixRun.v, PhaseRun.v) conclude,
    named here so the plan (Plan.v) and the stage assembly (Stage.v) can state them as Section hypotheses.
    Original description of the prefix run:
    Every thread of the kernel runs [gp_prefix_code] before the staging copy: the source's prefix, the launch
    queries and the group decomposition ([bid], [tid], [cD], [cT], [r = bid / cD], [d = bid mod cD],
    [active = r < rows], [zero]), the source's row and column setup ([setup ++ X]), the staged views' slice
    bases ([base_e = CR_e * r + CD_e * d]), and the copy bound ([cSZ], [zhi = active ? cSZ : 0]).
    [gp_prefix_run]: from the thread's initial environment (the arguments and the workgroup copies), the
    prefix is an event-free code run that binds the decomposition values exactly, holds the static facts of
    [Total.gp_totalb] for the source code, and changes no other binding. The source parts run by
    [Total.gp_total_run]; the rest are exact scalar steps ([ScalarSteps]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR StaticTypes NormalizedPrimitive.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace KernelArguments.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedSteps.
From Kcert.Spec.machine Require Import ThreadStep.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun.
Import ListNotations.
Open Scope Z_scope.

(** ** The parameters' static facts hold in the argument environment of every well-typed call. *)
Theorem gp_params_hold : forall params values arguments,
  runtime_arguments_valid Index64 (map snd params) values -> attach_arguments params values = Returned arguments ->
  gp_holds Index64 (argument_environment arguments) (map gp_param_static params).
Proof.
  induction params as [|[id ty] rest IH]; intros values arguments Valid Attach x k L; [discriminate|].
  destruct values as [|b later]; [discriminate|].
  inversion Valid as [|? ? ? ? Vb Vr]; subst.
  cbn [attach_arguments] in Attach.
  destruct (attach_arguments rest later) as [args'| | | |] eqn:A'; cbn [bind_execution] in Attach; try discriminate.
  injection Attach as <-.
  cbn [map gp_slookup gp_param_static fst snd] in L; unfold argument_environment; cbn [lookup_argument argument_identity argument_binding].
  destruct (Nat.eqb id x) eqn:E.
  - apply Nat.eqb_eq in E; subst x; rewrite Nat.eqb_refl; injection L as <-.
    destruct (runtime_type_eqb ty (ScalarType Index)) eqn:T.
    + apply runtime_type_eqb_spec in T; subst ty.
      destruct b as [v| | |]; cbn [runtime_binding_check] in Vb; try discriminate.
      apply andb_true_iff in Vb as [Tv Wv]; apply scalar_type_eqb_spec in Tv.
      exists v; split; [reflexivity|split; [exact Tv|exact Wv]].
    + discriminate.
  - assert (Ex : Nat.eqb x id = false) by (apply Nat.eqb_neq; apply Nat.eqb_neq in E; congruence).
    rewrite Ex; exact (IH later args' Vr A' x k L).
Qed.

(** ** The prefix code. *)
Definition gp_ez (plan:group_pipeline_plan) : gr_entry :=
  match gpp_entriesB plan with e :: _ => e | [] => {| ge_view := 0; ge_wview := 0; ge_base := 0;
    ge_cr := 0; ge_cd := 0; ge_sz := 0 |} end.

Section Code.
Variables (plan:group_pipeline_plan) (threads:Z) (iw:index_width).
Let F := gpp_F plan.
Let N := gpp_next plan.

Definition gp_k1 : list structured_instruction :=
  [sk_query (gk_bid N) GpuBlockId; sk_query (gk_tid N) GpuThreadId;
   sk_const iw (gk_cD N) (gpp_D plan); sk_const iw (gk_cT N) threads;
   sk_bin (gkf_row F) DivU (gk_bid N) (gk_cD N); sk_bin (gkf_d F) RemU (gk_bid N) (gk_cD N);
   sk_below (gk_active N) (gkf_row F) (gkf_upper F); sk_const iw (gk_zero N) 0].
Definition gp_k1_ids : list nat :=
  [gk_bid N; gk_tid N; gk_cD N; gk_cT N; gkf_row F; gkf_d F; gk_active N; gk_zero N].
Definition gp_bases : list structured_instruction := flat_map (sk_base plan iw) (gk_number 0 (gpp_entriesB plan)).
Definition gp_k2 : list structured_instruction :=
  [sk_const iw (gk_cSZ N) (ge_sz (gp_ez plan)); sk_select (gk_zhi N) (gk_active N) (gk_cSZ N) (gk_zero N)].
Definition gp_prefix_code : list structured_instruction :=
  gkf_prefix F ++ gp_k1 ++ gp_setup_code plan ++ gp_bases ++ gp_k2.
(** Every identifier the prefix code binds. *)
Definition gp_prefix_ids : list nat :=
  gp_results (gkf_prefix F) ++ gp_k1_ids ++ gp_results (gp_setup_code plan) ++ gp_results gp_bases ++
  [gk_cSZ N; gk_zhi N].
Definition gp_after_copy : list structured_instruction :=
  [sk_barrier (gk_site_copy N);
   sk_bin (gk_lo1 N) Add (gkf_lo1 F) (gk_tid N); sk_select (gk_hi1 N) (gk_active N) (gkf_hi1 F) (gkf_lo1 F);
   sk_for (gk_lo1 N) (gk_hi1 N) (gk_cT N) (gkf_i1 F) (gpp_bodyA plan);
   sk_barrier (gk_site_phase N);
   sk_bin (gk_lo2 N) Add (gkf_lo2 F) (gk_tid N); sk_select (gk_hi2 N) (gk_active N) (gkf_hi2 F) (gkf_lo2 F);
   sk_for (gk_lo2 N) (gk_hi2 N) (gk_cT N) (gkf_i2 F) (gpp_bodyB plan)].

Lemma gp_kernel_split : gp_kernel_instructions plan threads iw = gp_prefix_code ++ sk_copy plan :: gp_after_copy.
Proof.
  unfold gp_kernel_instructions, gp_prefix_code, gp_k1, gp_bases, gp_k2, gp_after_copy, gp_setup_code, gp_ez.
  rewrite <- !app_assoc; reflexivity.
Qed.
End Code.


(** ** The regions a thread runs after each barrier-free stretch.
    [gp_after_copy] = [barrier1; lo1; hi1; forA; barrier2; lo2; hi2; forB]. *)
Definition gp_rest_region (code:list structured_instruction) : structured_region :=
  fold_right RegionDo (RegionEnd ReturnExit []) code.
Definition gp_after_region plan := gp_rest_region (gp_after_copy plan).            (* stop of phase 0 *)
Definition gp_phaseA_region plan := gp_rest_region (skipn 1 (gp_after_copy plan)).  (* start of phase 1 *)
Definition gp_barrier2_region plan := gp_rest_region (skipn 4 (gp_after_copy plan)). (* stop of phase 1 *)
Definition gp_phaseB_region plan := gp_rest_region (skipn 5 (gp_after_copy plan)).  (* start of phase 2 *)

Lemma gp_expected_split : forall plan threads,
  gp_expected plan threads Index64 = gp_rest_region (gp_prefix_code plan threads Index64 ++ sk_copy plan :: gp_after_copy plan).
Proof. intros; unfold gp_expected, gp_rest_region; rewrite gp_kernel_split; reflexivity. Qed.

(** ** What the prefix binds (conclusion of PrefixRun.gp_prefix_run). *)
Section PrefixEnv.
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat * runtime_type)) (block lane rows:Z).
Variables (env0 envP:runtime_environment).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).
Definition gp_row_of := block / D.
Definition gp_col_of := block mod D.
Definition gp_active_of := gp_row_of <? rows.
Definition gp_zhi_of := if gp_active_of then ge_sz (gp_ez plan) else 0.
Definition gp_base_of (e:gr_entry) := ge_cr e * gp_row_of + ge_cd e * gp_col_of.

Definition gp_prefix_env : Prop :=
  (exists s1 s2, gp_prefix_senv Index64 params plan = Some s1 /\
     gp_totalb Index64 (gp_inner_senv plan s1) (gp_setup_code plan) = Some s2 /\ gp_holds Index64 envP s2) /\
  envP (gk_bid N) = idx block /\ envP (gk_tid N) = idx lane /\ envP (gk_cD N) = idx D /\ envP (gk_cT N) = idx T /\
  envP (gkf_row F) = idx gp_row_of /\ envP (gkf_d F) = idx gp_col_of /\
  envP (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value gp_active_of))) /\ envP (gk_zero N) = idx 0 /\
  envP (gk_cSZ N) = idx (ge_sz (gp_ez plan)) /\ envP (gk_zhi N) = idx gp_zhi_of /\
  (forall e, In e (gpp_entriesB plan) -> envP (ge_base e) = idx (gp_base_of e)) /\
  (forall id, ~ In id (gp_prefix_ids plan Index64) -> envP id = env0 id).
End PrefixEnv.

(** ** A thread's strided phase loop: [n] iterations [lo, lo+T, ...] below [hi], iteration [j] runs [body] from
    [s j] to [s (S j)] in the top environment extended with the induction. *)
Definition gp_count (lo hi T:Z) : nat := Z.to_nat ((hi - lo + T - 1) / T).
Definition gp_iter_env (Etop:runtime_environment) (ind:nat) (lo T:Z) (j:nat) : runtime_environment :=
  gp_extend Etop ind (ScalarBinding (Bits Index (lo + Z.of_nat j * T))).
Definition gp_loop_runs (cfg:byte_memory_config) (context:thread_execution_context) (Etop:runtime_environment) (ind:nat)
    (body:structured_region) (lo T:Z) (n:nat) (s:nat -> byte_memory) (stp:nat -> list (option byte_access_event)) : Prop :=
  forall j, (j < n)%nat -> exists local,
    segment_run Index64 cfg context YieldExit [] body (gp_iter_env Etop ind lo T j) (s j) (stp j)
      (RegionEnd YieldExit []) local (s (S j)).
Definition gp_loop_events (n:nat) (stp:nat -> list (option byte_access_event)) : list byte_access_event :=
  flat_map (fun j => run_events (stp j)) (seq 0 n).

(** The phase-loop environments: phase A's top environment binds [lo1' = lo1 + tid], [hi1' = active ? hi1 : lo1]. *)
Definition gp_envA (plan:group_pipeline_plan) (envP:runtime_environment) (lane lo1 hi1:Z) (active:bool) :=
  gp_extend (gp_extend envP (gk_lo1 (gpp_next plan)) (ScalarBinding (Bits Index (lo1 + lane))))
    (gk_hi1 (gpp_next plan)) (ScalarBinding (Bits Index (if active then hi1 else lo1))).
Definition gp_envB (plan:group_pipeline_plan) (envA:runtime_environment) (lane lo2 hi2:Z) (active:bool) :=
  gp_extend (gp_extend envA (gk_lo2 (gpp_next plan)) (ScalarBinding (Bits Index (lo2 + lane))))
    (gk_hi2 (gpp_next plan)) (ScalarBinding (Bits Index (if active then hi2 else lo2))).

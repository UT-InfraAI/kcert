(** * The kernel prefix binds the phase-loop bounds (#1639 step 3b; STATUS "route (A)").
    [gp_x_values plan b envP]: the prefix environment of block [b] binds phase A's bounds [lo1, hi1] to
    [KA*d, KA*d + KA] and phase B's [lo2, hi2] to [KB*d, KB*d + KB] ([d = b mod D]), for every block, active or not.
    Proof on the kernel side: the prefix code is primitive, so its barrier-free run is a big-step run
    ([gp_code_run_eval]); in it the column setup [X] runs with [gkf_d] bound to [d] (bound by the kernel's [remu]),
    and [affine_any_facts_sound] with the checked facts ([gp_phase_static]) gives the exact bounds.
    [gp_prefix_run_x] / [gp_phase0_run_x] are PrefixRun's P1 and PrefixAgree's P2 with this extra conclusion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameGroupRegion SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck RunSpec Create SourceFrame
  SourceFrames PrefixRun PrefixAgree.
Import ListNotations.
Open Scope Z_scope.

Definition gp_x_values (plan:group_pipeline_plan) (b:Z) (envP:runtime_environment) : Prop :=
  let F := gpp_F plan in let d := gp_col_of plan b in
  envP (gkf_lo1 F) = Some (ScalarBinding (Bits Index (gpp_KA plan * d))) /\
  envP (gkf_hi1 F) = Some (ScalarBinding (Bits Index (gpp_KA plan * d + gpp_KA plan))) /\
  envP (gkf_lo2 F) = Some (ScalarBinding (Bits Index (gpp_KB plan * d))) /\
  envP (gkf_hi2 F) = Some (ScalarBinding (Bits Index (gpp_KB plan * d + gpp_KB plan))).

(** ** Primitive barrier-free code runs are big-step prefix runs. *)
Definition gp_other_exit (e:region_exit) : region_exit := match e with ReturnExit => YieldExit | YieldExit => ReturnExit end.
Lemma gp_other_exit_ne : forall e, exit_eqb (gp_other_exit e) e = false.
Proof. intros []; reflexivity. Qed.

Lemma gp_prefix_app : forall a b fuel iw cfg ctx env m,
  eval_instruction_prefix fuel iw cfg ctx (a ++ b) env m =
  bind_execution (eval_instruction_prefix fuel iw cfg ctx a env m)
    (fun '(f, (env1, m1)) => eval_instruction_prefix f iw cfg ctx b env1 m1).
Proof.
  induction a as [|i a IH]; intros b fuel iw cfg ctx env m; [reflexivity|].
  cbn [app eval_instruction_prefix].
  destruct (check_execution_context iw ctx) as [[]|r| |r|r]; cbn [bind_execution]; try reflexivity.
  destruct fuel as [|f]; [reflexivity|].
  destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) i env m) as [[l s]|r| |r|r];
    cbn [bind_execution]; try reflexivity.
  apply IH.
Qed.

Section Conv.
Variables (iw:index_width) (cfg:byte_memory_config) (ctx:thread_execution_context).
Hypothesis Ctx : check_execution_context iw ctx = Returned tt.

Lemma gp_run_eval : forall code fuel e ty env m steps env' m' k,
  forallb primitive_instruction code = true -> (length code <= fuel)%nat ->
  phase_run iw cfg ctx (ThreadRunning e ty (fold_right RegionDo (RegionEnd (gp_other_exit e) []) code) env k) m steps
    (ThreadRunning e ty (RegionEnd (gp_other_exit e) []) env' k) m' ->
  eval_instruction_prefix fuel iw cfg ctx code env m = Returned ((fuel - length code)%nat, (env', m')).
Proof.
  induction code as [|i code IH]; intros fuel e ty env m steps env' m' k Prim Len R; cbn [fold_right] in R.
  - inversion R as [c0 m0|c0 m0 n nm ob rest fin finm St Ac R']; subst.
    + rewrite Nat.sub_0_r; reflexivity.
    + exfalso; unfold step_thread in St; rewrite Ctx in St; cbn [bind_execution] in St.
      rewrite gp_other_exit_ne in St; discriminate.
  - cbn [forallb] in Prim; apply andb_true_iff in Prim as [Pi Prim].
    cbn [length] in Len; destruct fuel as [|f]; [lia|].
    inversion R as [|c0 m0 n nm ob rest fin finm St Ac R']; subst.
    rewrite (step_thread_primitive_correspondence iw cfg ctx e ty i _ env k m f (eval_region_in_context f iw cfg ctx) Pi Ctx)
      in St.
    destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) i env m) as [[l1 m1]|r| |r|r]
      eqn:Ei; cbn [bind_execution] in St; try discriminate.
    injection St as <- <-.
    cbn [eval_instruction_prefix length]; rewrite Ctx; cbn [bind_execution]; rewrite Ei; cbn [bind_execution].
    exact (IH f e ty l1 m1 rest env' m' k Prim ltac:(lia) R').
Qed.

Theorem gp_code_run_eval : forall code e ty env m steps env' m',
  forallb primitive_instruction code = true ->
  code_run iw cfg ctx e ty code env m steps env' m' ->
  eval_instruction_prefix (length code) iw cfg ctx code env m = Returned (0%nat, (env', m')).
Proof.
  intros code e ty env m steps env' m' Prim Run.
  rewrite <- (Nat.sub_diag (length code)).
  exact (gp_run_eval code (length code) e ty env m steps env' m' FinishThread Prim (le_n _)
    (Run (RegionEnd (gp_other_exit e) []) FinishThread)).
Qed.
End Conv.

Lemma gp_scalar_binds : forall iw cfg ctx f run res op ops env m env' m',
  eval_instruction_in_context iw cfg ctx f run (ScalarInstruction res op ops) env m = Returned (env', m') -> env' res <> None.
Proof.
  intros iw cfg ctx f run res op ops env m env' m' E; unfold eval_instruction_in_context in E.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalars env ops) as [values|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (eval_scalar iw op values) as [value|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
  injection E as <- _; rewrite (bind_fresh_lookup _ _ _ _ Ebind); discriminate.
Qed.

Lemma gp_preserve : forall code fuel iw cfg ctx env m r env' m',
  eval_instruction_prefix fuel iw cfg ctx code env m = Returned (r, (env', m')) -> existing_bindings_preserved env env'.
Proof.
  intros code fuel iw cfg ctx env m r env' m' E.
  exact (proj2 (affine_any_facts_sound code fuel iw cfg ctx 0 0 [] env m r env' m' (gp_models_nil iw 0 0 env) E)).
Qed.

Lemma gp_srcb_primitive : forall code, forallb gp_srcb code = true -> forallb primitive_instruction code = true.
Proof.
  induction code as [|i code IH]; intros S; [reflexivity|cbn [forallb] in S |- *].
  apply andb_true_iff in S as [Si S]; rewrite (IH S), andb_true_r; destruct i; cbn in Si |- *; try discriminate; reflexivity.
Qed.

Lemma gp_bases_primitive : forall plan iw items, forallb primitive_instruction (flat_map (sk_base plan iw) items) = true.
Proof. intros plan iw; induction items as [|[i e] items IH]; [reflexivity|cbn [flat_map]; rewrite forallb_app, IH]; reflexivity. Qed.

Lemma gp_prefix_primitive : forall plan T params, gp_totalsb Index64 params plan = true ->
  forallb primitive_instruction (gp_prefix_code plan T Index64) = true.
Proof.
  intros plan T params Tot; unfold gp_totalsb in Tot; apply andb_true_iff in Tot as [_ Tot].
  destruct (gp_prefix_senv Index64 params plan) as [s1|] eqn:S1; [|discriminate].
  apply andb_true_iff in Tot as [_ Tot].
  destruct (gp_slookup s1 (gkf_row (gpp_F plan))), (gp_slookup s1 (gkf_d (gpp_F plan))); try discriminate.
  destruct (gp_totalb Index64 (gp_inner_senv plan s1) (gp_setup_code plan)) as [s2|] eqn:S2; [|discriminate].
  unfold gp_prefix_senv in S1.
  unfold gp_prefix_code; rewrite !forallb_app.
  rewrite (gp_srcb_primitive _ (gp_totalb_srcb _ _ _ _ S1)), (gp_srcb_primitive _ (gp_totalb_srcb _ _ _ _ S2)).
  unfold gp_bases; rewrite gp_bases_primitive; reflexivity.
Qed.

(** ** The column setup's bounds in the prefix environment. *)
Section X.
Variables (plan:group_pipeline_plan) (T:Z) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 context = Returned tt.
Variables (params:list (nat * runtime_type)) (block lane rows:Z) (env0:runtime_environment).
Variables (sparams:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z).
Hypothesis check : group_pipeline_check Index64 sparams sbody zpos Rm padw = Some plan.
Hypothesis total : gp_totalsb Index64 params plan = true.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).

Theorem gp_prefix_code_x : forall e ty m steps envP m',
  code_run Index64 cfg context e ty (gp_prefix_code plan T Index64) env0 m steps envP m' ->
  gp_prefix_env plan T params block lane rows env0 envP -> gp_x_values plan block envP.
Proof.
  intros e ty m steps envP m' Run Env.
  pose proof (gp_code_run_eval Index64 cfg context Ctx _ _ _ _ _ _ _ _ (gp_prefix_primitive plan T params total) Run) as Ev.
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [_ [Hlo2 [Hhi2 [_ [KAD [KBD _]]]]]]]].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [_ [D0 [KA0 [KB0 _]]]]]]]].
  pose proof Env as [_ [_ [_ [_ [_ [_ [Ed _]]]]]]].
  assert (Rc : 0 <= gp_col_of plan block < D) by (unfold gp_col_of; apply Z.mod_pos_bound; exact D0).
  set (code := gp_prefix_code plan T Index64) in Ev.
  set (dI := sk_bin (gkf_d F) RemU (gk_bid N) (gk_cD N)).
  set (A := gkf_prefix F ++ [sk_query (gk_bid N) GpuBlockId; sk_query (gk_tid N) GpuThreadId;
     sk_const Index64 (gk_cD N) D; sk_const Index64 (gk_cT N) T; sk_bin (gkf_row F) DivU (gk_bid N) (gk_cD N)]).
  set (B := [sk_below (gk_active N) (gkf_row F) (gkf_upper F); sk_const Index64 (gk_zero N) 0] ++ gkf_setup F).
  set (C := gp_bases plan Index64 ++ gp_k2 plan Index64).
  assert (Ecode : code = A ++ dI :: B ++ gkf_X F ++ C).
  { unfold code, gp_prefix_code, A, B, C, dI, gp_k1, gp_setup_code; rewrite <- !app_assoc; reflexivity. }
  rewrite Ecode, gp_prefix_app in Ev.
  destruct (eval_instruction_prefix _ Index64 cfg context A env0 m) as [[f1 [E1 m1]]|r| |r|r];
    cbn [bind_execution] in Ev; try discriminate.
  cbn [eval_instruction_prefix] in Ev; rewrite Ctx in Ev; cbn [bind_execution] in Ev.
  destruct f1 as [|f1]; cbv iota in Ev; [discriminate|].
  destruct (eval_instruction_in_context Index64 cfg context f1 (eval_region_in_context f1 Index64 cfg context) dI E1 m1)
    as [[E2 m2]|r| |r|r] eqn:EdI; cbn [bind_execution] in Ev; try discriminate.
  pose proof (gp_scalar_binds _ _ _ _ _ _ _ _ _ _ _ _ EdI) as D2.
  rewrite gp_prefix_app in Ev.
  destruct (eval_instruction_prefix f1 Index64 cfg context B E2 m2) as [[f3 [E3 m3]]|r| |r|r] eqn:EB;
    cbn [bind_execution] in Ev; try discriminate.
  rewrite gp_prefix_app in Ev.
  destruct (eval_instruction_prefix f3 Index64 cfg context (gkf_X F) E3 m3) as [[f4 [EX m4]]|r| |r|r] eqn:EX';
    cbn [bind_execution] in Ev; try discriminate.
  pose proof (gp_preserve _ _ _ _ _ _ _ _ _ _ EB) as P3.
  pose proof (gp_preserve _ _ _ _ _ _ _ _ _ _ EX') as PX.
  pose proof (gp_preserve _ _ _ _ _ _ _ _ _ _ Ev) as PC.
  set (col := gp_col_of plan block) in *.
  assert (E3d : E3 (gkf_d F) = Some (ScalarBinding (Bits Index col))).
  { destruct (E2 (gkf_d F)) as [v|] eqn:V; [|contradiction].
    pose proof (PC _ _ (PX _ _ (P3 _ _ V))) as W; rewrite Ed in W; injection W as ->.
    exact (P3 _ _ V). }
  assert (Half : scalar_half Index64 Index = 2^63) by reflexivity.
  assert (Mod : scalar_modulus Index64 Index = 2^64) by reflexivity.
  rewrite Half in KAD, KBD.
  assert (Seed : affine_environment_models Index64 col 0 [(gkf_d F, affine_row_index)] E3).
  { intros id ex [Eq|[]]; injection Eq as <- <-; rewrite affine_value_row, E3d.
    rewrite gp_make_index; [reflexivity|]; clear - Rc KAD KA0; nia. }
  destruct (affine_any_facts_sound _ _ _ _ _ col 0 _ _ _ _ _ _ Seed EX') as [MX _].
  assert (Ka : 0 <= KA * col /\ KA * col + KA <= KA * D) by (split; clear - Rc KA0; nia).
  assert (Kb : 0 <= KB * col /\ KB * col + KB <= KB * D) by (split; clear - Rc KB0; nia).
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ Hlo1)) as L1.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ Hhi1)) as H1.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ Hlo2)) as L2.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ Hhi2)) as H2.
  unfold affine_value in L1, H1, L2, H2; cbn [affine_row affine_column affine_constant] in L1, H1, L2, H2.
  rewrite Mod, ?Z.mul_0_l, ?Z.mul_0_r, ?Z.add_0_r in L1, H1, L2, H2.
  specialize (L1 ltac:(lia)); specialize (H1 ltac:(lia)); specialize (L2 ltac:(lia)); specialize (H2 ltac:(lia)).
  unfold gp_x_values; fold col.
  rewrite Z.add_0_r in L1, L2.
  split; [exact (PC _ _ L1)|split; [exact (PC _ _ H1)|split; [exact (PC _ _ L2)|exact (PC _ _ H2)]]].
Qed.
End X.

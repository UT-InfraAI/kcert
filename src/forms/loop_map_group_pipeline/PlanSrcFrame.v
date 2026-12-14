(** * The FrA/FrB cell frames of the source phase bodies, and constant load-only parameter cells along the
    fuel-bounded chain (#1639 step 4; STATUS "PlanHyps agent: PlanSrcFrame").
    - [gp_body_run_frame]: PlanSrcG3.gp_run_cells_frame with Split/Dense/Distinct/NotA discharged from a stored-view
      list [Sv] (store views of the body in [Sv], [gp_injb] per stored view, bound views, dense distinct allocations).
    - [gp_frA_run] / [gp_frB_run]: a body1 (body2) run in an environment extending [E0] leaves every allocation
      other than [galloc w], [w] in [ts] ([outs]), unchanged (PassCheck's source facts, StageFrames' inputs).
    - [gp_chain_cells_W]: PlanSrcG3.gp_chain_cells for an allocation outside [galloc] of the written views.
    - [gp_param_cells] (RCells): at the stage level ([E0 = argument_environment arguments], contract and pass facts),
      the cells of a load-only parameter's allocation stay [M0]'s in every [s o] and [mid o] of a gp_chain_le chain. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexLoop SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Events StoreEvents Inject SourceBody RunSpec PassCheck Contract
  StageChain StageChainLe SourceFrames SourceFrame StageEnv PlanSrcIter PlanSrcG3.
Import ListNotations.
Open Scope Z_scope.

Section BodyFrame.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Lemma gp_body_run_frame : forall (E0:runtime_environment) (galloc:nat -> nat) (goff:nat -> Z) body Sv facts K,
  (forall w, In w (gp_store_views body) -> In w Sv) ->
  (forall w, In w Sv -> gp_injb facts K body w = true) ->
  (forall w, In w (gp_load_views body) \/ In w (gp_store_views body) -> exists b d, E0 w = Some b /\ runtime_view_layout b = Some d) ->
  (forall w, In w Sv -> exists b d E, E0 w = Some b /\ runtime_view_layout b = Some d /\ gp_dense32 d E /\
     galloc w = view_allocation d /\ goff w = view_offset d) ->
  (forall w w', In w Sv -> In w' Sv -> galloc w = galloc w' -> w = w') ->
  forall A, (forall w, In w Sv -> galloc w <> A) ->
  forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel iw cfg context YieldExit [] body env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Proof.
  intros E0 galloc goff body Sv facts K H_stores H_inj H_views H_alloc H_distinct A NotA fuel env m vals m' Pres Run off.
  assert (Views : views_ok E0 (fun _ => True) (fun w => In w Sv) body).
  { split; intros w I.
    - split; [exact Logic.I|]; destruct (H_views w (or_introl I)) as [b [d [B L]]]; exists b, d; auto.
    - split; [exact (H_stores w I)|]; destruct (H_views w (or_intror I)) as [b [d [B L]]]; exists b, d; auto. }
  apply (gp_run_cells_frame iw cfg context Ctx E0 (fun _ => True) (fun w => In w Sv) body fuel env m vals m' A Views Pres);
    [| | | |exact Run].
  - intros w Iw; destruct (gp_injb_split _ _ _ _ (H_inj w Iw)) as [pre [x [idx [rst [a [Sp [N1 [N2 _]]]]]]]].
    exists pre, x, idx, rst; auto.
  - intros w b d Iw B L; destruct (H_alloc w Iw) as [b' [d' [Ex [B' [L' [De _]]]]]].
    rewrite B in B'; injection B' as <-; rewrite L in L'; injection L' as <-; exists Ex; exact De.
  - intros w w' b b' d d' Iw Iw' B B' L L' Al; apply H_distinct; [exact Iw|exact Iw'|].
    destruct (H_alloc w Iw) as [b1 [d1 [E1 [B1 [L1 [_ [G1 _]]]]]]].
    destruct (H_alloc w' Iw') as [b2 [d2 [E2 [B2 [L2 [_ [G2 _]]]]]]].
    rewrite B in B1; injection B1 as <-; rewrite L in L1; injection L1 as <-.
    rewrite B' in B2; injection B2 as <-; rewrite L' in L2; injection L2 as <-; congruence.
  - intros w b d Iw B L E; destruct (H_alloc w Iw) as [b1 [d1 [E1 [B1 [L1 [_ [G1 _]]]]]]].
    rewrite B in B1; injection B1 as <-; rewrite L in L1; injection L1 as <-.
    exact (NotA w Iw ltac:(congruence)).
Qed.
End BodyFrame.

Section PhaseFrames.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis Check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Hypothesis Src : gp_source_facts plan.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Variables (E0:runtime_environment) (galloc:nat -> nat) (goff:nat -> Z).
Hypothesis views1 : forall w, In w (gp_load_views (gkf_body1 F)) \/ In w (gp_store_views (gkf_body1 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis views2 : forall w, In w (gp_load_views (gkf_body2 F)) \/ In w (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis alloc : forall w, In w (gpp_ts plan ++ gpp_outs plan) -> exists b d E, E0 w = Some b /\
  runtime_view_layout b = Some d /\ gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis distinct : forall w w', In w (gpp_ts plan ++ gpp_outs plan) -> In w' (gpp_ts plan ++ gpp_outs plan) ->
  galloc w = galloc w' -> w = w'.

Theorem gp_frA_run : forall A, (forall w, In w (gpp_ts plan) -> galloc w <> A) ->
  forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (gkf_body1 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Proof.
  intros A NotA.
  destruct (gp_phase_static _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [_ [_ [_ [Ts _]]]]]]]]].
  exact (gp_body_run_frame Index64 cfg context Ctx E0 galloc goff (gkf_body1 F) (gpp_ts plan) _ _
    (fun w I => ltac:(rewrite Ts; exact (gp_dedup_in _ _ I)))
    (fun w I => proj2 (proj1 Src w I))
    views1
    (fun w I => alloc w (in_or_app _ _ _ (or_introl I)))
    (fun w w' I I' => distinct w w' (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_introl I')))
    A NotA).
Qed.

Theorem gp_frB_run : forall A, (forall w, In w (gpp_outs plan) -> galloc w <> A) ->
  forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (gkf_body2 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Proof.
  intros A NotA.
  destruct (gp_phase_static _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [_ [_ [_ [_ Outs]]]]]]]]].
  exact (gp_body_run_frame Index64 cfg context Ctx E0 galloc goff (gkf_body2 F) (gpp_outs plan) _ _
    (fun w I => ltac:(rewrite Outs; exact (gp_dedup_in _ _ I)))
    (fun w I => proj2 (proj2 Src w I))
    views2
    (fun w I => alloc w (in_or_app _ _ _ (or_intror I)))
    (fun w w' I I' => distinct w w' (in_or_app _ _ _ (or_intror I)) (in_or_app _ _ _ (or_intror I')))
    A NotA).
Qed.

Theorem gp_chain_cells_W : forall sfuel M0 final zR s mid,
  gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid ->
  forall A, (forall w, In w (gpp_ts plan ++ gpp_outs plan) -> galloc w <> A) ->
  forall o, (o <= Z.to_nat zR * Z.to_nat D)%nat -> forall off,
    phase_cell (s o) A off = phase_cell M0 A off /\
    ((o < Z.to_nat zR * Z.to_nat D)%nat -> phase_cell (mid o) A off = phase_cell M0 A off).
Proof.
  intros sfuel M0 final zR s mid Chain A NotA.
  exact (gp_chain_cells cfg context params sbody zpos Rm padw plan Check sfuel E0 M0 final zR s mid Chain A
    (gp_frA_run A (fun w I => NotA w (in_or_app _ _ _ (or_introl I))))
    (gp_frB_run A (fun w I => NotA w (in_or_app _ _ _ (or_intror I))))).
Qed.
End PhaseFrames.

Section ParamCells.
Variables (params:list (nat * runtime_type)) (values:list runtime_binding) (arguments:list kernel_argument).
Hypothesis valid : runtime_arguments_valid Index64 (map snd params) values.
Hypothesis attach : attach_arguments params values = Returned arguments.
Local Notation E0 := (argument_environment arguments).
Variables (schema:input_contract_schema) (plan:group_pipeline_plan) (Rm threads grid:Z).
Hypothesis facts : gp_pass_facts schema params plan Rm threads grid.
Variables (sbody:structured_region) (zpos:nat) (padw:Z).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Variables (ciw:index_width) (ccfg:byte_memory_config) (entries:list allocation_entry).
Hypothesis contract : input_contract_valid ciw ccfg (map snd params) schema values entries.
Local Notation D := (gpp_D plan).

(** A load-only view's allocation is none of the written views' allocations. *)
Lemma gp_param_not_written : forall v b dv, In v (gp_accessed plan) -> ~ In v (gp_written plan) ->
  E0 v = Some b -> runtime_view_layout b = Some dv ->
  forall w, In w (gpp_ts plan ++ gpp_outs plan) -> gp_galloc E0 w <> view_allocation dv.
Proof.
  intros v b dv Ia Nw Bv Lv w Iw E.
  assert (Ne : v <> w) by (intro Q; subst; exact (Nw Iw)).
  destruct (gp_contract_check_sound _ _ _ _ _ _ _ _ contract (gpf_contract _ _ _ _ _ _ facts)) as [_ Sep].
  destruct (Sep w v Iw Ia Ne) as [p [q [lv [rv [Pw [Pv [Lw [Lr Diff]]]]]]]].
  destruct (gp_separated_environment params values arguments w v p q lv rv attach Pw Pv Lw Lr Diff)
    as [bw [bv [dw [dv' [Ew [Ev [Lw' [Lv' Dd]]]]]]]].
  rewrite Bv in Ev; injection Ev as <-; rewrite Lv in Lv'; injection Lv' as <-.
  apply Dd; unfold gp_galloc, gp_arg_layout in E; rewrite Ew, Lw' in E; exact E.
Qed.

(** RCells: load-only parameter cells stay constant along the fuel-bounded source chain. *)
Theorem gp_param_cells : forall cfg context, check_execution_context Index64 context = Returned tt ->
  forall sfuel M0 final zR s mid, gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid ->
  forall v b dv, In v (gp_accessed plan) -> ~ In v (gp_written plan) ->
  E0 v = Some b -> runtime_view_layout b = Some dv ->
  forall o, (o <= Z.to_nat zR * Z.to_nat D)%nat -> forall off,
    phase_cell (s o) (view_allocation dv) off = phase_cell M0 (view_allocation dv) off /\
    ((o < Z.to_nat zR * Z.to_nat D)%nat -> phase_cell (mid o) (view_allocation dv) off = phase_cell M0 (view_allocation dv) off).
Proof.
  intros cfg context Ctx sfuel M0 final zR s mid Chain v b dv Ia Nw Bv Lv.
  assert (Agree : gp_env_agrees arguments plan (gp_galloc E0) (gp_goff E0)) by (intros w _; split; reflexivity).
  exact (gp_chain_cells_W cfg context Ctx params sbody zpos Rm padw plan check (gpf_source _ _ _ _ _ _ facts)
    E0 (gp_galloc E0) (gp_goff E0)
    (gp_views1_holds params values arguments valid attach schema plan Rm threads grid facts)
    (gp_views2_holds params values arguments valid attach schema plan Rm threads grid facts)
    (gp_alloc_holds params values arguments valid attach schema plan Rm threads grid facts sbody zpos padw check _ _ Agree)
    (gp_distinct_holds params values arguments attach schema plan Rm threads grid facts ciw ccfg entries contract _ _ Agree)
    sfuel M0 final zR s mid Chain (view_allocation dv) (gp_param_not_written v b dv Ia Nw Bv Lv)).
Qed.
End ParamCells.

(** * Stage.v's [frameA]/[frameB] in [gp_kowns] form (#1639 part B, step 3b, frames).
    [gp_kframeA]/[gp_kframeB] wrap [SourceFrames.gp_source_frameA/B]: a phase-K source word of group [o]
    (view [w], offset [q]) is the [gp_kowns] phase-1 / phase-2 word of block [o], lane [q mod T]
    ([PlanKernel.gp_store_affine] is [PassCheck.gp_affine_of]), given [0 <= o < grid] ([zR*D <= grid]) and [0 < T].
    [gp_frameA_stage]/[gp_frameB_stage] state them at Stage level: for a caller, its attached arguments, the row value
    [zR] and the group chain, with any [galloc]/[goff] that agree with the argument descriptors on [ts ++ outs]
    ([StageEnv.gp_env_agrees]); every [SourceFrames] hypothesis is discharged by [StageEnv].
    Uses the grid arity of [PlanKernel.gp_kowns] (plan commit 4800aa5b6): compiles once that PlanKernel is merged
    (checked against origin/claude/issue-1639-mgp-plan's PlanKernel.v; Print Assumptions closed). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured
  NormalizedDeclarations RuntimeMemory.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence AddressBinding Interleaving Barrier Trace Progress PhaseAdmission AttributedInvocation StaticScratch
  NormalizedInvocation SerialInvocation Memref.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject PassCheck StoreEvents StageChain StageRow
  SourceFrames StageEnv PlanKernel.
Import ListNotations.
Open Scope Z_scope.

Section Wrap.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis Check : group_pipeline_check iw params sbody zpos Rm padw = Some plan.
Hypothesis Src : gp_source_facts plan.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Variables (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Variables (galloc:nat -> nat) (goff:nat -> Z).
Hypothesis Chain : gp_chain iw cfg context plan E0 M0 final zR s mid.
Hypothesis views1 : forall w, In w (gp_load_views (gkf_body1 F)) \/ In w (gp_store_views (gkf_body1 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis views2 : forall w, In w (gp_load_views (gkf_body2 F)) \/ In w (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis alloc : forall w, In w (gpp_ts plan ++ gpp_outs plan) -> exists b d E, E0 w = Some b /\
  runtime_view_layout b = Some d /\ gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis distinct : forall w w', In w (gpp_ts plan ++ gpp_outs plan) -> In w' (gpp_ts plan ++ gpp_outs plan) ->
  galloc w = galloc w' -> w = w'.
Hypothesis rangeA : forall w a r j, In w (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KA * D -> 0 <= affine_value a r j < scalar_modulus iw Index.
Hypothesis rangeB : forall w a r j, In w (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KB * D -> 0 <= affine_value a r j < scalar_modulus iw Index.
Variables (T:Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z).
Hypothesis T0 : 0 < T.
Hypothesis Grid : zR * D <= grid.

Lemma gp_block_grid : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat -> 0 <= Z.of_nat o < grid.
Proof.
  intros o Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  assert (Hz : 0 <= zR) by (destruct zR as [|p|p]; [lia|lia|cbn in Ho; lia]).
  assert (Z.of_nat o < Z.of_nat (Z.to_nat zR * Z.to_nat D)) by lia.
  rewrite Nat2Z.inj_mul, !Z2Nat.id in H by lia.
  clear - H Grid; lia.
Qed.

Theorem gp_kframeA : forall o A off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  phase_cell (mid o) A off = phase_cell (s o) A off \/
  exists l c, gp_kowns plan T galloc goff wgalloc wgoff grid (Z.of_nat o) l 1 A c /\ 4 * c <= off < 4 * c + 4.
Proof.
  intros o A off Ho.
  destruct (gp_source_frameA iw cfg context Ctx params sbody zpos Rm padw plan Check Src E0 M0 final zR s mid galloc goff
    Chain views1 alloc distinct rangeA o A off Ho) as [Same|[w [a [q [Iw [Aff [Rq [Al Off]]]]]]]];
    [left; exact Same|right].
  pose proof (gp_block_grid o Ho) as Bg.
  exists (q mod T), (goff w + affine_value a (Z.of_nat o / D) (KA * (Z.of_nat o mod D) + q)); split; [|exact Off].
  split; [exact Bg|split; [apply Z.mod_pos_bound; exact T0|]].
  right; right; left; split; [reflexivity|].
  exists w, a, q; split; [exact Iw|split; [exact Al|split; [exact Aff|split; [exact Rq|split; reflexivity]]]].
Qed.

Theorem gp_kframeB : forall o A off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  phase_cell (s (S o)) A off = phase_cell (mid o) A off \/
  exists l c, gp_kowns plan T galloc goff wgalloc wgoff grid (Z.of_nat o) l 2 A c /\ 4 * c <= off < 4 * c + 4.
Proof.
  intros o A off Ho.
  destruct (gp_source_frameB iw cfg context Ctx params sbody zpos Rm padw plan Check Src E0 M0 final zR s mid galloc goff
    Chain views2 alloc distinct rangeB o A off Ho) as [Same|[w [a [q [Iw [Aff [Rq [Al Off]]]]]]]];
    [left; exact Same|right].
  pose proof (gp_block_grid o Ho) as Bg.
  exists (q mod T), (goff w + affine_value a (Z.of_nat o / D) (KB * (Z.of_nat o mod D) + q)); split; [|exact Off].
  split; [exact Bg|split; [apply Z.mod_pos_bound; exact T0|]].
  right; right; right; split; [reflexivity|].
  exists w, a, q; split; [exact Iw|split; [exact Al|split; [exact Aff|split; [exact Rq|split; reflexivity]]]].
Qed.
End Wrap.

(** ** Stage level: Stage.v's section variables; the case data of [Stage.gp_chain_case] (minus the preparation). *)
Section StageLevel.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan).
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation params:=(decoded_function_parameters kernel).
Local Notation iw:=(source_contract_index target).
Local Notation cfg:=(source_contract_memory target).
Local Notation context:=(PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).
Local Notation F:=(gpp_F plan).
Local Notation D:=(gpp_D plan).
Hypothesis source_check:group_pipeline_check Index64 params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis pass_check:gp_pass_checkb schema params plan Rm threads grid=true.
Hypothesis index:source_contract_index target=Index64.

Lemma gp_stage_frame_inputs : forall values entries arguments zR final s mid,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) ->
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid ->
  check_execution_context Index64 context=Returned tt /\
  gp_chain Index64 cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid /\
  runtime_arguments_valid Index64 (map snd params) values /\
  input_contract_valid iw cfg (map snd params) schema values entries /\
  zR <= Rm /\ zR * D <= grid /\ 0 < threads.
Proof.
  intros values entries arguments zR final s mid Caller Attached Row Chain.
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  destruct Caller as [values' [entries' [Same [Contract _]]]]; injection Same as <- <-.
  unfold decoded_input_contract in Contract; cbn [input_values input_caller serial_input] in Contract.
  pose proof Contract as Contract'.
  destruct Contract' as [Args [_ [_ [_ [Scalars _]]]]].
  destruct (gp_row_value iw schema params values arguments plan Rm threads grid Facts Args Scalars Attached) as [zR' [R1 [_ Row']]].
  rewrite Row in Row'; injection Row' as <-.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  pose proof (serial_execution_context_checked _ Launch) as Context.
  destruct (gpf_grid _ _ _ _ _ _ Facts) as [Gr _]; destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  assert (Cx : check_execution_context Index64 context=Returned tt) by (rewrite <- index; exact Context).
  try rewrite index in Chain; try rewrite index in Args.
  split; [exact Cx|split; [exact Chain|split; [exact Args|split; [exact Contract|]]]].
  split; [lia|split; [rewrite Gr; clear - R1 D0; nia|lia]].
Qed.

Theorem gp_frameA_stage : forall values entries arguments zR final s mid galloc goff wgalloc wgoff,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) ->
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid ->
  gp_env_agrees arguments plan galloc goff ->
  forall o id off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
    phase_cell (mid o) id off=phase_cell (s o) id off \/
    exists l c, gp_kowns plan threads galloc goff wgalloc wgoff grid (Z.of_nat o) l 1 id c /\ 4 * c <= off < 4 * c + 4.
Proof.
  intros values entries arguments zR final s mid galloc goff wgalloc wgoff Caller Attached Row Chain Agree o id off Ho.
  destruct (gp_stage_frame_inputs values entries arguments zR final s mid Caller Attached Row Chain)
    as [Ctx [Chain' [Args [Contract [RR [Grid Th]]]]]].
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  exact (gp_kframeA Index64 cfg context Ctx params _ zpos Rm padw plan source_check (gpf_source _ _ _ _ _ _ Facts)
    (argument_environment arguments) (listed_memory entries) final zR s mid galloc goff Chain'
    (gp_views1_holds params values arguments Args Attached schema plan Rm threads grid Facts)
    (gp_alloc_holds params values arguments Args Attached schema plan Rm threads grid Facts _ zpos padw source_check galloc goff Agree)
    (gp_distinct_holds params values arguments Attached schema plan Rm threads grid Facts
       iw cfg entries Contract galloc goff Agree)
    (gp_rangeA_holds params schema plan Rm threads grid Facts zR RR)
    (gp_rangeB_holds params schema plan Rm threads grid Facts zR RR)
    threads wgalloc wgoff grid Th Grid o id off Ho).
Qed.

Theorem gp_frameB_stage : forall values entries arguments zR final s mid galloc goff wgalloc wgoff,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) ->
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid ->
  gp_env_agrees arguments plan galloc goff ->
  forall o id off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
    phase_cell (s (S o)) id off=phase_cell (mid o) id off \/
    exists l c, gp_kowns plan threads galloc goff wgalloc wgoff grid (Z.of_nat o) l 2 id c /\ 4 * c <= off < 4 * c + 4.
Proof.
  intros values entries arguments zR final s mid galloc goff wgalloc wgoff Caller Attached Row Chain Agree o id off Ho.
  destruct (gp_stage_frame_inputs values entries arguments zR final s mid Caller Attached Row Chain)
    as [Ctx [Chain' [Args [Contract [RR [Grid Th]]]]]].
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  exact (gp_kframeB Index64 cfg context Ctx params _ zpos Rm padw plan source_check (gpf_source _ _ _ _ _ _ Facts)
    (argument_environment arguments) (listed_memory entries) final zR s mid galloc goff Chain'
    (gp_views2_holds params values arguments Args Attached schema plan Rm threads grid Facts)
    (gp_alloc_holds params values arguments Args Attached schema plan Rm threads grid Facts _ zpos padw source_check galloc goff Agree)
    (gp_distinct_holds params values arguments Attached schema plan Rm threads grid Facts
       iw cfg entries Contract galloc goff Agree)
    (gp_rangeA_holds params schema plan Rm threads grid Facts zR RR)
    (gp_rangeB_holds params schema plan Rm threads grid Facts zR RR)
    threads wgalloc wgoff grid Th Grid o id off Ho).
Qed.
End StageLevel.

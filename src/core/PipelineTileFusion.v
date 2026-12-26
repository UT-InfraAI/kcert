(** * Verified Multi-Stage Tile Pipeline Fusion & Scratchpad Demotion Checker (Layer 6).

    Identities:
    - [kcert.tile-stage-fusion/v1] (2-stage producer-consumer & sibling tile fusion)
    - [kcert.tile-stage-sibling-fusion/v1] (3-stage sibling + consumer tile fusion,
      e.g. SwiGLU [gate; up; silu_mul] and LoRA [base; low_rank; add]).

    Provides:
    1. 2-stage HBM-keeping tile fusion ([pipeline_tile_stage_check] /
       [pipeline_tile_stage_check_sound] / [pipeline_tile_stage_check_candidate_sound]):
       Honestly certifies [byte_memory_equiv] ([bitwise/v1]).
    2. 2-stage checked dead-intermediate scratchpad demotion
       ([pipeline_tile_stage_scratchpad_check] /
        [pipeline_tile_stage_scratchpad_check_dead] /
        [pipeline_tile_stage_scratchpad_check_sound]):
       Combines dead-after verification with constructive shifted-body and
       write-before-read checking ([tile_stage_scratchpad_fusable]), honestly
       certifying [byte_memory_equiv_outside] ([bitwise-outside/v1]) for
       [WorkgroupAttribution]/[PrivateAttribution] scratchpads with zero raw
       [Hsim] simulation hypothesis.
    3. 3-stage sibling + consumer tile fusion & checked pair scratchpad demotion
       ([pipeline_tile_sibling_check] / [pipeline_tile_sibling_check_sound] for
        HBM-keeping [bitwise/v1], and [pipeline_tile_sibling_scratchpad_check] /
        [pipeline_tile_sibling_scratchpad_check_dead] /
        [pipeline_tile_sibling_scratchpad_check_sound] for genuine pair
        scratchpad demotion [bitwise-outside/v1] on BOTH [T1] and [T2] with
        zero raw [Hsim] hypothesis).

    Strict Layer 6 compliance (no [Kcert.Numerics]), zero [Reals], zero [Flocq],
    zero axioms ([Closed under the global context]). *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding
  RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence
  FiniteMemory KernelArguments LaunchContext SerialInvocation StaticScratch
  StaticAttributions NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop.
From Kcert.Analyses.fusion Require Import TileStageFusion.
From Kcert.Framework Require Import SourceInputContract SourceAdmission
  SourceFamily SourceLaunch SourcePass SourcePipeline SourcePipelineFusion
  SourcePipelineTileFusion.
Import ListNotations.

(** ** 1. 2-Stage Tile Fusion & Checked Scratchpad Demotion ([kcert.tile-stage-fusion/v1]) *)

Definition pipeline_tile_stage_identity : string := "kcert.tile-stage-fusion/v1".

Definition pipeline_tile_stage_relation : string := "bitwise/v1".

Definition pipeline_tile_stage_scratchpad_relation : string := "bitwise-outside/v1".

Definition pipeline_tile_stage_check target
    (cA cB cF : source_pipeline_component target)
    : option tile_stage_plan :=
  tile_stage_fusable target cA cB cF.

Definition pipeline_tile_stage_intermediate target
    (cA : source_pipeline_component target) (plan : tile_stage_plan)
    : option nat :=
  match tsp_positionT plan with
  | Some pT =>
      match nth_error (pipeline_arguments _ cA) pT with
      | Some (PipelineArgument k) => Some k
      | _ => None
      end
  | None => None
  end.

Theorem pipeline_tile_stage_check_sound :
  forall target (cA cB cF : source_pipeline_component target) plan
         values entries argsA argsB argsF memoryF,
    pipeline_tile_stage_check target cA cB cF = Some plan ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    exists memory,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      byte_memory_equiv memory memoryF.
Proof.
  intros target cA cB cF plan values entries argsA argsB argsF memoryF
    Check Arguments ArgumentsF Callers CallerF OutcomeF.
  eapply tile_stage_pipeline_fusion_refines; eassumption.
Qed.

Theorem pipeline_tile_stage_check_candidate_sound :
  forall target (cA cB cF : source_pipeline_component target) plan
         values entries argsA argsB argsF memoryF,
    pipeline_tile_stage_check target cA cB cF = Some plan ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target true cF argsF entries memoryF ->
    exists memory,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      byte_memory_equiv memory memoryF.
Proof.
  intros target cA cB cF plan values entries argsA argsB argsF memoryF
    Check Arguments ArgumentsF Callers CallerF OutcomeF.
  eapply tile_stage_pipeline_fusion_candidate_refines; eassumption.
Qed.

Definition pipeline_tile_stage_scratchpad_check target
    (cA cB cF : source_pipeline_component target)
    (later : list (source_pipeline_component target))
    (paramsS : list (nat * runtime_type))
    (bindingsS : list source_pipeline_argument)
    (attr : static_attribution) (bodyS_full : structured_region)
    : option tile_stage_plan :=
  match tile_stage_scratchpad_fusable target cA cB cF paramsS bindingsS attr bodyS_full with
  | Some plan =>
      if tile_stage_dead_afterb target cA plan later then Some plan else None
  | None => None
  end.

(** A scratchpad-demoted intermediate is bound by no later component of the pipeline. *)
Theorem pipeline_tile_stage_scratchpad_check_dead :
  forall target (cA cB cF : source_pipeline_component target) later
         paramsS bindingsS attr bodyS_full plan,
    pipeline_tile_stage_scratchpad_check target cA cB cF later paramsS bindingsS attr bodyS_full = Some plan ->
    exists pT k,
      tsp_positionT plan = Some pT /\
      nth_error (pipeline_arguments _ cA) pT = Some (PipelineArgument k) /\
      forall component, In component later ->
        ~ In (PipelineArgument k) (pipeline_arguments _ component).
Proof.
  intros target cA cB cF later paramsS bindingsS attr bodyS_full plan Check.
  unfold pipeline_tile_stage_scratchpad_check in Check.
  destruct (tile_stage_scratchpad_fusable target cA cB cF paramsS bindingsS attr bodyS_full)
    as [found|]; [|discriminate].
  destruct (tile_stage_dead_afterb target cA found later) eqn:Dead; [|discriminate].
  injection Check as <-; unfold tile_stage_dead_afterb in Dead.
  destruct (tsp_positionT found) as [pT|] eqn:EpT; [|discriminate].
  destruct (nth_error (pipeline_arguments _ cA) pT) as [[k|value]|] eqn:Ek; try discriminate.
  exists pT, k; split; [reflexivity | split; [exact Ek|]].
  intros component Member Bound.
  rewrite forallb_forall in Dead; specialize (Dead component Member).
  rewrite forallb_forall in Dead; specialize (Dead _ Bound).
  cbn in Dead; rewrite Nat.eqb_refl in Dead; discriminate.
Qed.

(** Constructively checked dead-intermediate HBM elimination -> tile-sized
    [WorkgroupAttribution]/[PrivateAttribution] scratchpad replacement
    ([bitwise-outside/v1], zero raw [Hsim] hypothesis). *)
Theorem pipeline_tile_stage_scratchpad_check_sound :
  forall target (cA cB cF : source_pipeline_component target) later plan
         paramsS bindingsS (attr : static_attribution) (res : scratch_reservation)
         bodyS_full values entries argsA argsB argsF argsS argumentsS memoryF
         (inputS : normalized_invocation_input) envS0 fuelS finalS,
    let iw := source_contract_index target in
    let cfg := source_contract_memory target in
    let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
    pipeline_tile_stage_scratchpad_check target cA cB cF later paramsS bindingsS attr bodyS_full = Some plan ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    bind_pipeline_arguments bindingsS values = Some argsS ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    check_attribution iw cfg attr res = true ->
    check_scratch_extension cfg entries [res] = true ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    bind_fresh (argument_environment argumentsS) (attribution_identity attr) (attribution_binding attr res) = Returned envS0 ->
    input_caller inputS = entries ->
    eval_region_in_context fuelS iw cfg ctx ReturnExit [] bodyS_full
      envS0 (listed_memory (extended_entries entries [res])) = Returned ([], finalS) ->
    exists memory pT k view,
      tsp_positionT plan = Some pT /\
      nth_error (pipeline_arguments _ cA) pT = Some (PipelineArgument k) /\
      (forall component, In component later ->
         ~ In (PipelineArgument k) (pipeline_arguments _ component)) /\
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      argument_view argsA pT = Some view /\
      byte_memory_equiv_outside (view_allocation view) memory (caller_result inputS finalS).
Proof.
  intros target cA cB cF later plan paramsS bindingsS attr res bodyS_full
    values entries argsA argsB argsF argsS argumentsS memoryF inputS envS0 fuelS finalS iw cfg ctx
    Check Arguments BindF BindS Callers CallerF OutcomeF Hattr Hext HidsS HattS HbindS HinS HrunS.
  destruct (pipeline_tile_stage_scratchpad_check_dead target cA cB cF later paramsS bindingsS attr bodyS_full plan Check)
    as [pT [k [HpT [Hk Hdead]]]].
  unfold pipeline_tile_stage_scratchpad_check in Check.
  destruct (tile_stage_scratchpad_fusable target cA cB cF paramsS bindingsS attr bodyS_full)
    as [found|] eqn:Fusable; [|discriminate].
  destruct (tile_stage_dead_afterb target cA found later); [|discriminate].
  injection Check as ->.
  destruct (tile_stage_scratchpad_pipeline_fusion_refines target cA cB cF plan pT
              paramsS bindingsS attr res bodyS_full values entries argsA argsB argsF argsS
              argumentsS memoryF inputS envS0 fuelS finalS
              Fusable HpT Arguments BindF BindS Callers CallerF OutcomeF
              Hattr Hext HidsS HattS HbindS HinS HrunS) as [memory [view [Pipe [Hview Hout]]]].
  exists memory, pT, k, view; repeat split; assumption.
Qed.

(** ** 2. 3-Stage Sibling + Consumer Tile Fusion & Checked Pair Scratchpad Demotion *)

Definition pipeline_tile_sibling_identity : string := "kcert.tile-stage-sibling-fusion/v1".

Definition pipeline_tile_sibling_relation : string := "bitwise/v1".

Definition pipeline_tile_sibling_scratchpad_relation : string := "bitwise-outside/v1".

Definition pipeline_tile_sibling_check target
    (cA1 cA2 cB cF : source_pipeline_component target)
    : option tile_stage_sibling_plan :=
  tile_stage_sibling_fusable target cA1 cA2 cB cF.

Theorem pipeline_tile_sibling_check_sound :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) plan
         values entries args1 args2 argsB argsF memoryF,
    pipeline_tile_sibling_check target cA1 cA2 cB cF = Some plan ->
    source_pipeline_arguments target [cA1; cA2; cB] values = Some [args1; args2; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA1; cA2; cB] [args1; args2; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    exists memory view1 view2,
      source_pipeline_outcome target false [cA1; cA2; cB] [args1; args2; argsB] entries memory /\
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      byte_memory_equiv memory memoryF.
Proof.
  intros target cA1 cA2 cB cF plan values entries args1 args2 argsB argsF memoryF
    Check Arguments ArgumentsF Callers CallerF OutcomeF.
  eapply tile_stage_sibling_pipeline_fusion_refines; eassumption.
Qed.

Definition pipeline_tile_sibling_scratchpad_check target
    (cA1 cA2 cB cF : source_pipeline_component target)
    (later : list (source_pipeline_component target))
    (paramsS : list (nat * runtime_type))
    (bindingsS : list source_pipeline_argument)
    (attr1 attr2 : static_attribution) (bodyS_full : structured_region)
    : option tile_stage_sibling_plan :=
  match tile_stage_sibling_scratchpad_fusable target cA1 cA2 cB cF paramsS bindingsS attr1 attr2 bodyS_full with
  | Some plan =>
      if tile_stage_sibling_dead_afterb target cA1 cA2 plan later then Some plan else None
  | None => None
  end.

Theorem pipeline_tile_sibling_scratchpad_check_dead :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) later
         paramsS bindingsS attr1 attr2 bodyS_full plan,
    pipeline_tile_sibling_scratchpad_check target cA1 cA2 cB cF later paramsS bindingsS attr1 attr2 bodyS_full = Some plan ->
    exists k1 k2,
      nth_error (pipeline_arguments _ cA1) (tssp_posT1 plan) = Some (PipelineArgument k1) /\
      nth_error (pipeline_arguments _ cA2) (tssp_posT2 plan) = Some (PipelineArgument k2) /\
      forall component, In component later ->
        ~ In (PipelineArgument k1) (pipeline_arguments _ component) /\
        ~ In (PipelineArgument k2) (pipeline_arguments _ component).
Proof.
  intros target cA1 cA2 cB cF later paramsS bindingsS attr1 attr2 bodyS_full plan Check.
  unfold pipeline_tile_sibling_scratchpad_check in Check.
  destruct (tile_stage_sibling_scratchpad_fusable target cA1 cA2 cB cF paramsS bindingsS attr1 attr2 bodyS_full)
    as [found|]; [|discriminate].
  destruct (tile_stage_sibling_dead_afterb target cA1 cA2 found later) eqn:Dead; [|discriminate].
  injection Check as <-; unfold tile_stage_sibling_dead_afterb in Dead.
  destruct (nth_error (pipeline_arguments _ cA1) (tssp_posT1 found)) as [[k1|v1]|]; try discriminate.
  destruct (nth_error (pipeline_arguments _ cA2) (tssp_posT2 found)) as [[k2|v2]|]; try discriminate.
  exists k1, k2; split; [reflexivity | split; [reflexivity|]].
  intros component Member; split; intros Bound;
    rewrite forallb_forall in Dead; specialize (Dead component Member);
    rewrite forallb_forall in Dead; specialize (Dead _ Bound);
    cbn in Dead; rewrite Nat.eqb_refl in Dead; cbn in Dead;
    [discriminate | rewrite Bool.andb_false_r in Dead; discriminate].
Qed.

(** Constructively checked 3-stage sibling pair scratchpad demotion
    ([bitwise-outside/v1] outside BOTH [T1] and [T2], zero raw [Hsim] hypothesis). *)
Theorem pipeline_tile_sibling_scratchpad_check_sound :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) later plan
         paramsS bindingsS (attr1 attr2 : static_attribution) (res1 res2 : scratch_reservation)
         bodyS_full values entries args1 args2 argsB argsF argsS argumentsS memoryF
         (inputS : normalized_invocation_input) envS0 fuelS finalS,
    let iw := source_contract_index target in
    let cfg := source_contract_memory target in
    let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
    pipeline_tile_sibling_scratchpad_check target cA1 cA2 cB cF later paramsS bindingsS attr1 attr2 bodyS_full = Some plan ->
    source_pipeline_arguments target [cA1; cA2; cB] values = Some [args1; args2; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    bind_pipeline_arguments bindingsS values = Some argsS ->
    source_pipeline_callers target [cA1; cA2; cB] [args1; args2; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    check_attribution iw cfg attr1 res1 = true ->
    check_attribution iw cfg attr2 res2 = true ->
    check_scratch_extension cfg entries [res1; res2] = true ->
    NoDup (map fst paramsS) ->
    attach_arguments paramsS argsS = Returned argumentsS ->
    bind_static_attributions (argument_environment argumentsS) [(attr1, res1); (attr2, res2)] = Returned envS0 ->
    input_caller inputS = entries ->
    eval_region_in_context fuelS iw cfg ctx ReturnExit [] bodyS_full
      envS0 (listed_memory (extended_entries entries [res1; res2])) = Returned ([], finalS) ->
    exists memory k1 k2 view1 view2,
      nth_error (pipeline_arguments _ cA1) (tssp_posT1 plan) = Some (PipelineArgument k1) /\
      nth_error (pipeline_arguments _ cA2) (tssp_posT2 plan) = Some (PipelineArgument k2) /\
      (forall component, In component later ->
         ~ In (PipelineArgument k1) (pipeline_arguments _ component) /\
         ~ In (PipelineArgument k2) (pipeline_arguments _ component)) /\
      source_pipeline_outcome target false [cA1; cA2; cB] [args1; args2; argsB] entries memory /\
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      (forall id, id <> view_allocation view1 -> id <> view_allocation view2 ->
         allocation_agree memory (caller_result inputS finalS) id).
Proof.
  intros target cA1 cA2 cB cF later plan paramsS bindingsS attr1 attr2 res1 res2 bodyS_full
    values entries args1 args2 argsB argsF argsS argumentsS memoryF inputS envS0 fuelS finalS iw cfg ctx
    Check Arguments BindF BindS Callers CallerF OutcomeF Ha1 Ha2 Hext HidsS HattS HbindS HinS HrunS.
  destruct (pipeline_tile_sibling_scratchpad_check_dead target cA1 cA2 cB cF later paramsS bindingsS attr1 attr2 bodyS_full plan Check)
    as [k1 [k2 [Hk1 [Hk2 Hdead]]]].
  unfold pipeline_tile_sibling_scratchpad_check in Check.
  destruct (tile_stage_sibling_scratchpad_fusable target cA1 cA2 cB cF paramsS bindingsS attr1 attr2 bodyS_full)
    as [found|] eqn:Fusable; [|discriminate].
  destruct (tile_stage_sibling_dead_afterb target cA1 cA2 found later); [|discriminate].
  injection Check as ->.
  destruct (tile_stage_sibling_scratchpad_pipeline_fusion_refines target cA1 cA2 cB cF plan
              paramsS bindingsS attr1 attr2 res1 res2 bodyS_full
              values entries args1 args2 argsB argsF argsS argumentsS memoryF inputS envS0 fuelS finalS
              Fusable Arguments BindF BindS Callers CallerF OutcomeF
              Ha1 Ha2 Hext HidsS HattS HbindS HinS HrunS)
    as [memory [view1 [view2 [Pipe [Hv1 [Hv2 Hout]]]]]].
  exists memory, k1, k2, view1, view2.
  split; [exact Hk1 | split; [exact Hk2 | split; [exact Hdead | split; [exact Pipe | split; [exact Hv1 | split; [exact Hv2 | exact Hout]]]]]].
Qed.

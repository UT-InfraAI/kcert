(** * Multi-stage tile fusion of source pipeline stages (Layer 3).

    Mirrors [SourcePipelineFusion.v], generalized from single-store flat
    same-index loops to arbitrary nested [For]/[If]/[Load]/[Store]/[Floating]/
    [Scalar] tile stages via [Kcert.Analyses.fusion.TileStageFusion]:

    1. 2-stage HBM-keeping tile fusion ([tile_stage_fusable] /
       [tile_stage_pipeline_fusion_refines] / [tile_stage_pipeline_fusion_candidate_refines]):
       Covers BOTH producer-consumer tile fusion (e.g., Add+RMSNorm,
       RMSNorm+Matmul, BMM+Softmax) and sibling horizontal tile fusion
       (e.g., SwiGLU gate+up, LoRA base+low-rank), honestly certifying
       [byte_memory_equiv] ([bitwise/v1]).

    2. Constructively checked dead-intermediate tile scratchpad demotion
       ([tile_stage_scratchpad_fusable] / [tile_stage_scratchpad_pipeline_fusion_refines]):
       Refines 2-stage [cA; cB] into a tile-sized [WorkgroupAttribution]/
       [PrivateAttribution] scratchpad kernel backed by
       [StaticAttributions.attribution_descriptor], discharging the shifted
       body and write-before-read simulation constructively via
       [tile_stage_scratchpad_checkb] (zero raw [Hsim] hypothesis) and proving
       [byte_memory_equiv_outside (view_allocation viewT)] on [caller_result].

    3. 3-stage sibling + consumer tile fusion & checked pair scratchpad demotion
       ([tile_stage_sibling_fusable] / [tile_stage_sibling_pipeline_fusion_refines] /
        [tile_stage_sibling_scratchpad_fusable] /
        [tile_stage_sibling_scratchpad_pipeline_fusion_refines]):
       Refines [cA1; cA2; cB] -> [cF] (SwiGLU [gate; up; silu_mul], LoRA
       [base; low_rank; add]) with [byte_memory_equiv] when HBM intermediates
       are kept, and constructively checked scratchpad demotion on BOTH [T1]
       and [T2] (zero raw [Hsim] hypothesis) when eliminated. *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding
  RuntimeTypes RuntimeStructured NormalizedStructured NormalizedDeclarations
  StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence
  MemoryTotality FiniteMemory KernelArguments Invocation NormalizedInvocation
  LaunchContext SerialInvocation StaticScratch StaticAttributions.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import base.ContractArguments admission.SourceAdmission
  memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop
  SameIndexTransport.
From Kcert.Analyses.fusion Require Import TileStageFusion.
From Kcert.Framework Require Import SourceInputContract SourceAdmission
  SourceFamily SourceLaunch SourcePass SourceApi LaunchRefinement
  SourcePipeline SourcePipelineFusion.
Import ListNotations.

(** ** 1. 2-Stage HBM-Keeping Tile Pipeline Fusion *)

Definition tile_stage_fusable target
    (cA cB cF : source_pipeline_component target)
    : option tile_stage_plan :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  if pipeline_arguments_eqb (pipeline_arguments _ cF)
       (pipeline_arguments _ cA ++ pipeline_arguments _ cB) then
    tile_stage_kernel_check (source_contract_index target)
      (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
      (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
      (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
      (contract_separations (session_schema _ (pipeline_session _ cF)))
      (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB))
  else None.

Definition tile_stage_dead_afterb target
    (cA : source_pipeline_component target) (plan : tile_stage_plan)
    (later : list (source_pipeline_component target)) : bool :=
  match tsp_positionT plan with
  | Some pT =>
      match nth_error (pipeline_arguments _ cA) pT with
      | Some (PipelineArgument k) =>
          forallb (fun component =>
            forallb (fun binding =>
              negb (pipeline_argument_eqb binding (PipelineArgument k)))
              (pipeline_arguments _ component)) later
      | _ => false
      end
  | None => false
  end.

Lemma pipeline_linked_sound : forall bindingsA bindingsB values argsA argsB,
  bind_pipeline_arguments bindingsA values = Some argsA ->
  bind_pipeline_arguments bindingsB values = Some argsB ->
  forall p q, pipeline_linked bindingsA bindingsB p q = true ->
    nth_error argsA p = nth_error argsB q.
Proof.
  intros bindingsA bindingsB values argsA argsB BindA BindB p q Link.
  unfold pipeline_linked in Link.
  destruct (nth_error bindingsA p) as [a|] eqn:Ea; [|discriminate].
  destruct (nth_error bindingsB q) as [b|] eqn:Eb; [|discriminate].
  apply pipeline_argument_eqb_sound in Link; subst b.
  rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA Ea),
          (bind_pipeline_arguments_nth _ _ _ _ _ BindB Eb); reflexivity.
Qed.

Theorem tile_stage_pipeline_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) plan
         values entries argsA argsB argsF memoryF,
    tile_stage_fusable target cA cB cF = Some plan ->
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
    Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
  unfold tile_stage_fusable in Fusable.
  destruct (pipeline_arguments_eqb (pipeline_arguments _ cF)
              (pipeline_arguments _ cA ++ pipeline_arguments _ cB)) eqn:Bindings; [|discriminate].
  apply pipeline_arguments_eqb_sound in Bindings.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [argsA'|] eqn:BindA; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [argsB'|] eqn:BindB; [|discriminate].
  injection Arguments as -> ->.
  rewrite Bindings, bind_pipeline_arguments_app, BindA, BindB in ArgumentsF; injection ArgumentsF as <-.
  destruct (source_pipeline_complete target false [cA; cB] [argsA; argsB] entries Callers) as [memory Pipeline].
  inversion Pipeline as [|componentA restA argumentsA followingA entriesA middle memoryA OutcomeA PipelineB]; subst.
  inversion PipelineB as [|componentB restB argumentsB followingB entriesB memoryB memoryB' OutcomeB End]; subst.
  inversion End as [entriesEnd memoryEnd EquivEnd|]; subst.
  destruct Callers as [CallerA [CallerB _]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerA OutcomeA) as ExtMid.
  pose proof (pipeline_callers_refresh target [cB] [argsB] entries middle (conj CallerB I) ExtMid) as [CallerB' _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerB' OutcomeB) as ExtB_out.
  destruct (pipeline_component_run _ _ _ _ CallerA)
    as [argumentsA [fuelA [finalA [IdsA [AttachA [ContractA [Context [RunA [ExtA OutA]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerB')
    as [argumentsB [fuelB [finalB [IdsB [AttachB [ContractB [_ [RunB [ExtB OutB]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [_ [RunF [ExtF OutF]]]]]]]]].
  pose proof (OutA _ OutcomeA) as EquivA.
  pose proof (OutB _ OutcomeB) as EquivB.
  pose proof (OutF _ OutcomeF) as EquivF.
  assert (MB0 : byte_memory_equiv finalA (listed_memory (refreshed_entries middle entries))).
  { apply byte_memory_equiv_sym.
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtMid|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivA | apply caller_result_extension; exact ExtA]. }
  destruct ContractF as [_ [_ [_ [_ [_ [_ Separations]]]]]].
  destruct (tile_stage_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ plan
              argsA argsB argumentsA argumentsB argumentsF
              entries (refreshed_entries middle entries)
              fuelA fuelB fuelF (listed_memory entries) (listed_memory (refreshed_entries middle entries))
              [] [] [] finalA finalB finalF
              Context Fusable (pipeline_linked_sound _ _ _ _ _ BindA BindB)
              IdsA IdsB IdsF AttachA AttachB AttachF ContractA ContractB Separations
              MB0 RunA RunB RunF) as [HeqBF _].
  assert (Left : byte_memory_equiv memory finalB).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivEnd|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtB_out|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivB | apply caller_result_extension; exact ExtB]. }
  assert (Right : byte_memory_equiv finalF memoryF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; apply caller_result_extension; exact ExtF | exact EquivF]. }
  exists memory; split; [exact Pipeline|].
  eapply byte_memory_equiv_trans; [exact Left|]; eapply byte_memory_equiv_trans; [exact HeqBF | exact Right].
Qed.

Theorem tile_stage_pipeline_fusion_candidate_refines :
  forall target (cA cB cF : source_pipeline_component target) plan
         values entries argsA argsB argsF memoryF,
    tile_stage_fusable target cA cB cF = Some plan ->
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
    Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
  eapply tile_stage_pipeline_fusion_refines; try eassumption.
  apply pipeline_component_exact; assumption.
Qed.

(** ** 2. Checked Dead-Intermediate Tile Scratchpad Demotion ([WorkgroupAttribution]/[PrivateAttribution]) *)

Definition tile_stage_scratchpad_fusable target
    (cA cB cF : source_pipeline_component target)
    (paramsS : list (nat * runtime_type))
    (bindingsS : list source_pipeline_argument)
    (attr : static_attribution) (bodyS_full : structured_region)
    : option tile_stage_plan :=
  let kA := pipeline_component_kernel target cA in
  let kF := pipeline_component_kernel target cF in
  match tile_stage_fusable target cA cB cF with
  | Some plan =>
      if tile_stage_scratchpad_checkb (source_contract_index target)
           (decoded_function_parameters kA)
           (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
           (contract_separations (session_schema _ (pipeline_session _ cF)))
           (pipeline_linked (pipeline_arguments _ cF) (pipeline_arguments _ cF))
           plan paramsS
           (pipeline_linked (pipeline_arguments _ cF) bindingsS)
           attr bodyS_full
      then Some plan else None
  | None => None
  end.

(** End-to-end refinement from a 2-stage pipeline [cA; cB] to a constructively
    checked scratchpad-demoted kernel [bodyS_full] replacing the dead HBM
    intermediate [T] with a tile-sized [WorkgroupAttribution]/[PrivateAttribution]
    scratchpad reservation [res] — ZERO raw [Hsim] hypothesis! *)
Theorem tile_stage_scratchpad_pipeline_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) plan pT
         paramsS bindingsS (attr : static_attribution) (res : scratch_reservation)
         bodyS_full values entries argsA argsB argsF argsS argumentsS memoryF
         (inputS : normalized_invocation_input) envS0 fuelS finalS,
    let iw := source_contract_index target in
    let cfg := source_contract_memory target in
    let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
    tile_stage_scratchpad_fusable target cA cB cF paramsS bindingsS attr bodyS_full = Some plan ->
    tsp_positionT plan = Some pT ->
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
    exists memory view,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      argument_view argsA pT = Some view /\
      byte_memory_equiv_outside (view_allocation view) memory (caller_result inputS finalS).
Proof.
  intros target cA cB cF plan pT paramsS bindingsS attr res bodyS_full
    values entries argsA argsB argsF argsS argumentsS memoryF inputS envS0 fuelS finalS iw cfg ctx
    Fusable HpT Arguments BindF BindS Callers CallerF OutcomeF Hattr Hext HidsS HattS HbindS HinS HrunS.
  unfold tile_stage_scratchpad_fusable in Fusable.
  destruct (tile_stage_fusable target cA cB cF) as [found|] eqn:Hbase; [|discriminate].
  match type of Fusable with (if ?b then _ else _) = _ => destruct b eqn:Hsp; [|discriminate] end.
  injection Fusable as ->.
  destruct (tile_stage_pipeline_fusion_refines target cA cB cF plan values entries argsA argsB argsF memoryF
              Hbase Arguments BindF Callers CallerF OutcomeF) as [memory [Pipe HeqMF]].
  assert (EargsF : argsF = argsA ++ argsB).
  { unfold tile_stage_fusable in Hbase.
    destruct (pipeline_arguments_eqb (pipeline_arguments _ cF)
                (pipeline_arguments _ cA ++ pipeline_arguments _ cB)) eqn:Eb; [|discriminate].
    apply pipeline_arguments_eqb_sound in Eb.
    cbn [source_pipeline_arguments] in Arguments.
    destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA|] eqn:BA; [|discriminate].
    destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB|] eqn:BB; [|discriminate].
    injection Arguments as -> ->.
    rewrite Eb, bind_pipeline_arguments_app, BA, BB in BindF; injection BindF; auto. }
  subst argsF.
  destruct Callers as [CallerA _].
  destruct (pipeline_component_run _ _ _ _ CallerA) as [argumentsA [_ [_ [_ [AttachA _]]]]].
  assert (HlenA : length argsA = length (decoded_function_parameters (pipeline_component_kernel target cA)))
    by (destruct (attach_arguments_exact _ _ _ AttachA) as [Hs Hv]; rewrite <- Hv, <- Hs; unfold argument_signature; rewrite !length_map; reflexivity).
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [Context [RunF [_ OutF]]]]]]]]].
  fold iw cfg ctx in Context, RunF.
  assert (HsepF : Forall (argument_separation (argsA ++ argsB))
                    (contract_separations (session_schema _ (pipeline_session _ cF))))
    by (destruct ContractF as [_ [_ [_ [_ [_ [_ Hsep]]]]]]; exact Hsep).
  destruct (tile_scratchpad_checked_demotion_sound iw cfg ctx
              (decoded_function_parameters (pipeline_component_kernel target cA))
              (decoded_function_parameters (pipeline_component_kernel target cF))
              (decoded_body (decoded_function_region (pipeline_component_kernel target cF)))
              (session_schema _ (pipeline_session _ cF))
              (contract_separations (session_schema _ (pipeline_session _ cF)))
              (pipeline_linked (pipeline_arguments _ cF) (pipeline_arguments _ cF))
              plan pT paramsS bodyS_full
              (pipeline_linked (pipeline_arguments _ cF) bindingsS)
              attr res argsA argsB argsS argumentsF argumentsS entries
              (serial_input (argsA ++ argsB) entries) inputS envS0 fuelF fuelS finalF finalS
              Context HpT HlenA Hsp Hattr Hext eq_refl HinS IdsF HidsS AttachF HattS ContractF HsepF
              (pipeline_linked_sound _ _ _ _ _ BindF BindF)
              (pipeline_linked_sound _ _ _ _ _ BindF BindS)
              HbindS RunF HrunS) as [dT [HargT Hdemote]].
  pose proof (OutF _ OutcomeF) as EquivF.
  exists memory, dT; split; [exact Pipe | split; [exact HargT|]].
  intros id Hne.
  eapply allocation_agree_trans; [exact (HeqMF id)|].
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivF id)|].
  exact (Hdemote id Hne).
Qed.

(** ** 3. 3-Stage Sibling + Consumer Pipeline Fusion & Checked Pair Scratchpad Demotion *)

Definition tile_stage_sibling_fusable target
    (cA1 cA2 cB cF : source_pipeline_component target)
    : option tile_stage_sibling_plan :=
  let k1 := pipeline_component_kernel target cA1 in
  let k2 := pipeline_component_kernel target cA2 in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  if pipeline_arguments_eqb (pipeline_arguments _ cF)
       (pipeline_arguments _ cA1 ++ pipeline_arguments _ cA2 ++ pipeline_arguments _ cB) then
    tile_stage_sibling_kernel_check (source_contract_index target)
      (decoded_function_parameters k1) (decoded_body (decoded_function_region k1))
      (decoded_function_parameters k2) (decoded_body (decoded_function_region k2))
      (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
      (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
      (contract_separations (session_schema _ (pipeline_session _ cF)))
      (pipeline_linked (pipeline_arguments _ cA1) (pipeline_arguments _ cA2))
      (pipeline_linked (pipeline_arguments _ cA1) (pipeline_arguments _ cB))
      (pipeline_linked (pipeline_arguments _ cA2) (pipeline_arguments _ cB))
  else None.

Definition tile_stage_sibling_dead_afterb target
    (cA1 cA2 : source_pipeline_component target) (plan : tile_stage_sibling_plan)
    (later : list (source_pipeline_component target)) : bool :=
  match nth_error (pipeline_arguments _ cA1) (tssp_posT1 plan),
        nth_error (pipeline_arguments _ cA2) (tssp_posT2 plan) with
  | Some (PipelineArgument k1), Some (PipelineArgument k2) =>
      forallb (fun component =>
        forallb (fun binding =>
          negb (pipeline_argument_eqb binding (PipelineArgument k1)) &&
          negb (pipeline_argument_eqb binding (PipelineArgument k2)))
          (pipeline_arguments _ component)) later
  | _, _ => false
  end.

Theorem tile_stage_sibling_pipeline_fusion_refines :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) plan
         values entries args1 args2 argsB argsF memoryF,
    tile_stage_sibling_fusable target cA1 cA2 cB cF = Some plan ->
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
    Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
  unfold tile_stage_sibling_fusable in Fusable.
  destruct (pipeline_arguments_eqb (pipeline_arguments _ cF)
              (pipeline_arguments _ cA1 ++ pipeline_arguments _ cA2 ++ pipeline_arguments _ cB)) eqn:Bindings; [|discriminate].
  apply pipeline_arguments_eqb_sound in Bindings.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA1) values) as [a1|] eqn:Bind1; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA2) values) as [a2|] eqn:Bind2; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB|] eqn:BindB; [|discriminate].
  injection Arguments as -> -> ->.
  rewrite Bindings, !bind_pipeline_arguments_app, Bind1, Bind2, BindB in ArgumentsF; injection ArgumentsF as <-.
  destruct (source_pipeline_complete target false [cA1; cA2; cB] [args1; args2; argsB] entries Callers) as [memory Pipeline].
  inversion Pipeline as [|? ? ? ? ? mid1 ? Out1 Pipe2]; subst.
  inversion Pipe2 as [|? ? ? ? ? mid2 ? Out2 PipeB]; subst.
  inversion PipeB as [|? ? ? ? ? memB ? OutB End]; subst.
  inversion End as [? ? EquivEnd|]; subst.
  destruct Callers as [Caller1 [Caller2 [CallerB _]]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ Caller1 Out1) as ExtM1.
  pose proof (pipeline_callers_refresh target [cA2; cB] [args2; argsB] entries mid1 (conj Caller2 (conj CallerB I)) ExtM1)
    as [Caller2' [CallerB1 _]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ Caller2' Out2) as ExtM2.
  pose proof (pipeline_callers_refresh target [cB] [argsB] (refreshed_entries mid1 entries) mid2 (conj CallerB1 I) ExtM2)
    as [CallerB' _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerB' OutB) as ExtB_out.
  destruct (pipeline_component_run _ _ _ _ Caller1)
    as [arguments1 [fuel1 [final1 [Ids1 [Attach1 [Contract1 [Context [Run1 [Ext1 Eout1]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ Caller2')
    as [arguments2 [fuel2 [final2 [Ids2 [Attach2 [Contract2 [_ [Run2 [Ext2 Eout2]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerB')
    as [argumentsB [fuelB [finalB [IdsB [AttachB [ContractB [_ [RunB [ExtB EoutB]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [_ [RunF [ExtF EoutF]]]]]]]]].
  pose proof (Eout1 _ Out1) as Eq1; pose proof (Eout2 _ Out2) as Eq2;
    pose proof (EoutB _ OutB) as EqB; pose proof (EoutF _ OutcomeF) as EqF.
  assert (M20 : byte_memory_equiv final1 (listed_memory (refreshed_entries mid1 entries))).
  { apply byte_memory_equiv_sym.
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtM1|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Eq1 | apply caller_result_extension; exact Ext1]. }
  assert (MB0 : byte_memory_equiv final2 (listed_memory (refreshed_entries mid2 (refreshed_entries mid1 entries)))).
  { apply byte_memory_equiv_sym.
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtM2|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Eq2 | apply caller_result_extension; exact Ext2]. }
  destruct ContractF as [_ [_ [_ [_ [_ [_ Separations]]]]]].
  destruct (tile_stage_sibling_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
              args1 args2 argsB arguments1 arguments2 argumentsB argumentsF
              entries (refreshed_entries mid1 entries) (refreshed_entries mid2 (refreshed_entries mid1 entries))
              fuel1 fuel2 fuelB fuelF
              (listed_memory entries) (listed_memory (refreshed_entries mid1 entries))
              (listed_memory (refreshed_entries mid2 (refreshed_entries mid1 entries)))
              [] [] [] [] final1 final2 finalB finalF
              Context Fusable
              (pipeline_linked_sound _ _ _ _ _ Bind1 Bind2)
              (pipeline_linked_sound _ _ _ _ _ Bind1 BindB)
              (pipeline_linked_sound _ _ _ _ _ Bind2 BindB)
              Ids1 Ids2 IdsB IdsF Attach1 Attach2 AttachB AttachF
              Contract1 Contract2 ContractB Separations
              M20 MB0 Run1 Run2 RunB RunF)
    as [HeqBF [view1 [view2 [Hv1 [Hv2 _]]]]].
  assert (Left : byte_memory_equiv memory finalB).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivEnd|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtB_out|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EqB | apply caller_result_extension; exact ExtB]. }
  assert (Right : byte_memory_equiv finalF memoryF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; apply caller_result_extension; exact ExtF | exact EqF]. }
  assert (Heq_all : byte_memory_equiv memory memoryF).
  { eapply byte_memory_equiv_trans; [exact Left|]; eapply byte_memory_equiv_trans; [exact HeqBF | exact Right]. }
  exists memory, view1, view2; repeat split; assumption.
Qed.

Theorem tile_stage_sibling_pipeline_fusion_candidate_refines :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) plan
         values entries args1 args2 argsB argsF memoryF,
    tile_stage_sibling_fusable target cA1 cA2 cB cF = Some plan ->
    source_pipeline_arguments target [cA1; cA2; cB] values = Some [args1; args2; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA1; cA2; cB] [args1; args2; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target true cF argsF entries memoryF ->
    exists memory view1 view2,
      source_pipeline_outcome target false [cA1; cA2; cB] [args1; args2; argsB] entries memory /\
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      byte_memory_equiv memory memoryF.
Proof.
  intros target cA1 cA2 cB cF plan values entries args1 args2 argsB argsF memoryF
    Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
  eapply tile_stage_sibling_pipeline_fusion_refines; try eassumption.
  apply pipeline_component_exact; assumption.
Qed.

Definition tile_stage_sibling_scratchpad_fusable target
    (cA1 cA2 cB cF : source_pipeline_component target)
    (paramsS : list (nat * runtime_type))
    (bindingsS : list source_pipeline_argument)
    (attr1 attr2 : static_attribution) (bodyS_full : structured_region)
    : option tile_stage_sibling_plan :=
  let k1 := pipeline_component_kernel target cA1 in
  let k2 := pipeline_component_kernel target cA2 in
  let kF := pipeline_component_kernel target cF in
  match tile_stage_sibling_fusable target cA1 cA2 cB cF with
  | Some plan =>
      if tile_stage_sibling_scratchpad_checkb (source_contract_index target)
           (decoded_function_parameters k1)
           (decoded_function_parameters k2)
           (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
           (contract_separations (session_schema _ (pipeline_session _ cF)))
           (pipeline_linked (pipeline_arguments _ cF) (pipeline_arguments _ cF))
           plan paramsS
           (pipeline_linked (pipeline_arguments _ cF) bindingsS)
           attr1 attr2 bodyS_full
      then Some plan else None
  | None => None
  end.

(** End-to-end 3-stage sibling pipeline refinement with constructively checked
    scratchpad demotion of BOTH [T1] and [T2] into [WorkgroupAttribution]/
    [PrivateAttribution] scratchpads [res1; res2] — ZERO raw [Hsim] hypothesis! *)
Theorem tile_stage_sibling_scratchpad_pipeline_fusion_refines :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) plan
         paramsS bindingsS (attr1 attr2 : static_attribution) (res1 res2 : scratch_reservation)
         bodyS_full values entries args1 args2 argsB argsF argsS argumentsS memoryF
         (inputS : normalized_invocation_input) envS0 fuelS finalS,
    let iw := source_contract_index target in
    let cfg := source_contract_memory target in
    let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
    tile_stage_sibling_scratchpad_fusable target cA1 cA2 cB cF paramsS bindingsS attr1 attr2 bodyS_full = Some plan ->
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
    exists memory view1 view2,
      source_pipeline_outcome target false [cA1; cA2; cB] [args1; args2; argsB] entries memory /\
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      (forall id, id <> view_allocation view1 -> id <> view_allocation view2 ->
         allocation_agree memory (caller_result inputS finalS) id).
Proof.
  intros target cA1 cA2 cB cF plan paramsS bindingsS attr1 attr2 res1 res2 bodyS_full
    values entries args1 args2 argsB argsF argsS argumentsS memoryF inputS envS0 fuelS finalS iw cfg ctx
    Fusable Arguments BindF BindS Callers CallerF OutcomeF Ha1 Ha2 Hext HidsS HattS HbindS HinS HrunS.
  unfold tile_stage_sibling_scratchpad_fusable in Fusable.
  destruct (tile_stage_sibling_fusable target cA1 cA2 cB cF) as [found|] eqn:Hbase; [|discriminate].
  match type of Fusable with (if ?b then _ else _) = _ => destruct b eqn:Hsp; [|discriminate] end.
  injection Fusable as ->.
  destruct (tile_stage_sibling_pipeline_fusion_refines target cA1 cA2 cB cF plan values entries args1 args2 argsB argsF memoryF
              Hbase Arguments BindF Callers CallerF OutcomeF) as [memory [v1 [v2 [Pipe [_ [_ HeqMF]]]]]].
  assert (EargsF : argsF = args1 ++ args2 ++ argsB).
  { unfold tile_stage_sibling_fusable in Hbase.
    destruct (pipeline_arguments_eqb (pipeline_arguments _ cF)
                (pipeline_arguments _ cA1 ++ pipeline_arguments _ cA2 ++ pipeline_arguments _ cB)) eqn:Eb; [|discriminate].
    apply pipeline_arguments_eqb_sound in Eb.
    cbn [source_pipeline_arguments] in Arguments.
    destruct (bind_pipeline_arguments (pipeline_arguments _ cA1) values) as [a1|] eqn:B1; [|discriminate].
    destruct (bind_pipeline_arguments (pipeline_arguments _ cA2) values) as [a2|] eqn:B2; [|discriminate].
    destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB|] eqn:BB; [|discriminate].
    injection Arguments as -> -> ->.
    rewrite Eb, !bind_pipeline_arguments_app, B1, B2, BB in BindF; injection BindF; auto. }
  subst argsF.
  destruct Callers as [Caller1 [Caller2 _]].
  destruct (pipeline_component_run _ _ _ _ Caller1) as [arguments1 [_ [_ [_ [Attach1 _]]]]].
  destruct (pipeline_component_run _ _ _ _ Caller2) as [arguments2 [_ [_ [_ [Attach2 _]]]]].
  assert (Hlen1 : length args1 = length (decoded_function_parameters (pipeline_component_kernel target cA1)))
    by (destruct (attach_arguments_exact _ _ _ Attach1) as [Hs Hv]; rewrite <- Hv, <- Hs; unfold argument_signature; rewrite !length_map; reflexivity).
  assert (Hlen2 : length args2 = length (decoded_function_parameters (pipeline_component_kernel target cA2)))
    by (destruct (attach_arguments_exact _ _ _ Attach2) as [Hs Hv]; rewrite <- Hv, <- Hs; unfold argument_signature; rewrite !length_map; reflexivity).
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [Context [RunF [_ OutF]]]]]]]]].
  fold iw cfg ctx in Context, RunF.
  assert (HsepF : Forall (argument_separation (args1 ++ args2 ++ argsB))
                    (contract_separations (session_schema _ (pipeline_session _ cF))))
    by (destruct ContractF as [_ [_ [_ [_ [_ [_ Hsep]]]]]]; exact Hsep).
  destruct (tile_scratchpad_checked_demotion_pair_sound iw cfg ctx
              (decoded_function_parameters (pipeline_component_kernel target cA1))
              (decoded_function_parameters (pipeline_component_kernel target cA2))
              (decoded_function_parameters (pipeline_component_kernel target cF))
              (decoded_body (decoded_function_region (pipeline_component_kernel target cF)))
              (session_schema _ (pipeline_session _ cF))
              (contract_separations (session_schema _ (pipeline_session _ cF)))
              (pipeline_linked (pipeline_arguments _ cF) (pipeline_arguments _ cF))
              plan paramsS bodyS_full
              (pipeline_linked (pipeline_arguments _ cF) bindingsS)
              attr1 attr2 res1 res2 args1 args2 argsB argsS argumentsF argumentsS entries
              (serial_input (args1 ++ args2 ++ argsB) entries) inputS envS0 fuelF fuelS finalF finalS
              Context Hlen1 Hlen2 Hsp Ha1 Ha2 Hext eq_refl HinS IdsF HidsS AttachF HattS ContractF HsepF
              (pipeline_linked_sound _ _ _ _ _ BindF BindF)
              (pipeline_linked_sound _ _ _ _ _ BindF BindS)
              HbindS RunF HrunS) as [dT1 [dT2 [Hv1 [Hv2 Hdemote]]]].
  pose proof (OutF _ OutcomeF) as EquivF.
  exists memory, dT1, dT2; split; [exact Pipe | split; [exact Hv1 | split; [exact Hv2|]]].
  intros id Hne1 Hne2.
  eapply allocation_agree_trans; [exact (HeqMF id)|].
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivF id)|].
  exact (Hdemote id Hne1 Hne2).
Qed.

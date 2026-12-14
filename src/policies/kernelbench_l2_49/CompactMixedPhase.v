(** A checked compact producer in the mixed source-pipeline model. Its
    storage relation describes complete writes of the live phase words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref MemoryEquivalence MemoryTotality KernelArguments
  SerialInvocation Tf32ConvContraction WgmmaConvContraction.
From Kcert.Spec.target Require Import Baseline Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.memory Require Import InitializedCallerTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin I32SubgroupMemory.
From Kcert.Analyses.tf32conv Require Import CompactVolumeSource Tf32ConvRecipe Tf32ConvEpilogueEvent
  Tf32ConvInterleaveKernel Tf32ConvEpilogueKernel.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceValues.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord WgmmaConvRange.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvFinishedCover.
From Kcert.Emit Require Import WgmmaConvPrinter WgmmaPhaseStorePrinter CompactVolumePlan ContractBoundsPrinter.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourcePipeline SourceMixedPipeline
  SourceLaunch SourceSubgroupAdmission.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactShape CompactOperand CompactNativeRun CompactSerialPhaseEvent CompactSerialSource.
Import ListNotations.
Local Open Scope nat_scope.

Definition l49_phase_padded shape :=
  l49_source_position (tg_pad_d shape) (tg_pad_h shape) (tg_pad_w shape/32).

Lemma l49_phase_padded_in_plane : forall shape,
  wcvc_layoutb shape=true -> forall p,p<l49_phase_size -> l49_phase_padded shape p<tg_out_plane shape.
Proof.
  intros shape Layout p P.
  destruct (l49_checked_shape_canonical _ Layout) as [d [h [w [D [H [W ->]]]]]].
  unfold l49_phase_padded,l49_phase_shape.
  change (l49_source_position (S d-1) (S h-1) (((S w-1)*32)/32) p <
    tg_out_plane (wp3_shape 32 64 16 32 32 (S d) (S h) (S w))).
  rewrite Nat.div_mul by lia. replace (S d-1) with d by lia.
  replace (S h-1) with h by lia. replace (S w-1) with w by lia.
  apply l49_source_position_in_plane;assumption.
Qed.

Definition l49_phase_ready target (component:source_pipeline_component target) plan compact :=
  let session:=pipeline_session _ component in let origin:=source_api_native_origin target session in
  let params:=subgroup_origin_parameters origin in
  let schema:=session_schema _ session in let source:=session_original _ session in
  exists function sites aligned,
    wcv_native_plan_of (Some origin) 64 (native_noalias_mask (map snd params) schema) aligned sites function=Some (plan,compact) /\
    contract_native_bound_plan Index64 params schema source=Some sites /\
    contract_native_alignment_plan params schema source=Some aligned.

Lemma l49_phase_ready_of_module_plan : forall target (component:source_pipeline_component target)
    dimensions source virtual sites aligned plan compact,
  let session:=pipeline_session _ component in let origin:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters origin in
  let schema:=session_schema _ session in
  contract_native_bound_plan Index64 parameters schema (session_original _ session)=Some sites ->
  contract_native_alignment_plan parameters schema (session_original _ session)=Some aligned ->
  wcv_module_plan (Some origin) 64 Index64 parameters schema dimensions source=Some (virtual,sites,aligned,plan,compact) ->
  l49_phase_ready target component plan compact.
Proof.
  intros target component dimensions source virtual sites aligned plan compact session origin parameters schema
    OriginalBounds OriginalAlignment Planned.
  unfold wcv_module_plan in Planned.
  destruct (wci_scheduled_module _ _) as [candidate|];[|discriminate].
  destruct (contract_native_bound_plan Index64 parameters schema source) as [bounds|] eqn:Bounds;[|discriminate].
  destruct (contract_native_alignment_plan parameters schema source) as [alignment|] eqn:Alignment;[|discriminate].
  destruct (module_items candidate) as [|item other];[discriminate|].
  destruct item as [reference|gpu|unsupported];[discriminate| |discriminate].
  destruct other as [|extra other];[|discriminate].
  destruct (gpu_module_functions gpu) as [|function other];[discriminate|].
  destruct other as [|extra other];[|discriminate].
  destruct (wcv_native_plan_of _ _ _ _ _ _) as [[selected recipe]|] eqn:Selection;[|discriminate].
  injection Planned as <- <- <- <- <-.
  exists function,bounds,alignment. split;[exact Selection|]. split;assumption.
Qed.

Definition l49_phase_covered rows (log:list (nat*Z)) :=
  forall batch position channel,batch*64+channel<rows -> position<l49_phase_size -> channel<64 ->
    exists word,In (l49_phase_index batch position channel,word) log.

Definition l49_mixed_phase_result native target plan compact values entries result :=
  let recipe:=wcv_dense compact in let shape:=wcp_shape plan in let grid:=wcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation actions state,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  l49_compact_run native shape (l49_phase_padded shape) rows (wc_plan shape grid 0%Z) grid w x actions wc_initial state /\
  wc_schedule_exhausted (l49_compact_tiles rows) grid state /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation (wc_log state)).

Definition l49_mixed_phase_condition target plan compact values entries :=
  let recipe:=wcv_dense compact in let shape:=wcp_shape plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  forall rows output_view xview wview,tg_stage_views recipe values rows output_view xview wview ->
  wcf_words_below (wcf_weight_words shape) (tc_view_words cfg context memory wview) /\
  wcf_words_below (wcf_input_words shape rows) (tc_view_words cfg context memory xview).

Definition l49_mixed_phase_relation params target plan compact values entries source result :=
  let recipe:=wcv_dense compact in let shape:=wcp_shape plan in
  let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview arguments allocation log,
  tg_stage_views recipe values rows output_view xview wview /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv source (subgroup_output_memory memory (view_allocation output_view) allocation
    (tgi_reference_cells
      (tge_source_payload syntax ids shape cfg context [] (tge_event_load cfg context arguments memory) memory xview wview)
      (tg_scatter_index shape (wcvs_crop_address shape))
      (rev (seq 0 (Z.to_nat (Z.of_nat rows*Z.of_nat (tg_out_plane shape)))))
      (allocation_cells allocation))) /\
  byte_memory_equiv result (wp_log_memory cfg memory output_view allocation log) /\
  l49_phase_covered rows log /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall index word,In (index,word) log -> l49_log_word_related params shape (l49_phase_padded shape) rows w x index word.

Definition l49_mixed_phase params native target (component:source_pipeline_component target) plan compact :
    mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;mixed_stage_result:=l49_mixed_phase_result native target plan compact;
    mixed_stage_relation:=l49_mixed_phase_relation params target plan compact;
    mixed_stage_condition:=l49_mixed_phase_condition target plan compact|}.

Lemma l49_compact_shape_parameters : forall shape,
  wcvc_layoutb shape=true -> tg_out_channels shape=64 /\ tg_shape_validb shape=true.
Proof.
  intros shape Layout.
  destruct (l49_checked_shape_canonical _ Layout) as [d [h [w [D [H [W ->]]]]]].
  destruct d as [|[|d]],h as [|[|h]],w as [|[|w]]; try lia; vm_compute; auto.
Qed.

Theorem l49_mixed_phase_sound : forall params native target component plan compact,
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  l49_phase_ready target component plan compact ->
  mixed_stage_sound target (l49_mixed_phase params native target component plan compact).
Proof.
  intros params native target component plan compact Profile Native Ready values entries result Caller Condition Result.
  destruct Ready as [function [sites [aligned [Plan [Bounds Alignment]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (l49_compact_serial_source target (pipeline_session _ component) sites aligned function plan compact
    values entries Plan Bounds Alignment Input)
    as (zrows & out & x & w & env & allocation & final & RowAt & Range & O & X & W & Run & Present & Bytes).
  destruct (wcv_selected_shape_grid _ _ _ _ _ _ _ _ Plan) as [Equal Grid].
  destruct (wcv_native_plan_sound _ _ _ _ _ _ _ _ Plan) as [Match _].
  destruct (wcv_check_recipe_sound _ _ Match) as [_ [Layout _]].
  fold (wcv_dense compact) in RowAt,O,X,W.
  remember (Z.to_nat zrows) as rows.
  assert (ZRows:Z.of_nat rows=zrows) by (rewrite Heqrows,Z2Nat.id;lia).
  assert (Views:tg_stage_views (wcv_dense compact) values rows out x w).
  { unfold tg_stage_views;rewrite ZRows;auto. }
  specialize (Condition _ _ _ _ Views) as [Weights Inputs].
  destruct Result as (rows' & out' & x' & w' & allocation' & actions & state & Views' & Present' & Machine & Done & Memory).
  destruct (tg_stage_views_unique _ _ _ _ _ _ _ _ _ _ Views Views') as [-> [-> [-> ->]]].
  rewrite Present in Present';injection Present' as <-.
  destruct (pipeline_component_source_execution _ _ _ _ _ Caller Run) as [source [Outcome Source]].
  exists source;split; [exact Outcome|split].
  - cbn [l49_mixed_phase mixed_stage_relation]. unfold l49_mixed_phase_relation.
    exists rows,out,x,w,env,allocation,(wc_log state). split; [exact Views|].
    split; [exact Present|]. split.
    + rewrite Equal,ZRows.
      eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source|].
      eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Bytes|].
      apply tgi_stage_memory_caller_result;exact Present.
    + split; [exact Memory|].
      split; [|].
      * intros batch position channel Active Position Channel.
        eapply l49_compact_run_covers; eassumption.
      * intros index word Logged.
        destruct (l49_compact_shape_parameters _ Layout) as [OC Shape].
        eapply l49_compact_run_budget; [exact Profile|exact Native|now rewrite Equal|now rewrite Equal|
          |exact (fun i=>tc_load_word_valid _ _ _ _ (Z.of_nat i))|exact (fun i=>tc_load_word_valid _ _ _ _ (Z.of_nat i))|exact Weights|exact Inputs|exact Machine| |exact Logged].
        -- intros p P. apply l49_phase_padded_in_plane;[now rewrite Equal|exact P].
        -- intros address raw Missing. inversion Missing.
  - eapply memory_initialized_extension_trans;[apply wp_log_memory_extension;exact Present|].
    apply initialized_extension_equiv,byte_memory_equiv_sym;exact Memory.
Qed.

Theorem l49_mixed_phase_progress : forall params native target component plan compact,
  wgmma_tf32_native_responds native -> l49_phase_ready target component plan compact ->
  mixed_stage_progress target (l49_mixed_phase params native target component plan compact).
Proof.
  intros params native target component plan compact Responds Ready values entries Caller _.
  destruct Ready as [function [sites [aligned [Plan [Bounds Alignment]]]]].
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (l49_compact_serial_source target (pipeline_session _ component) sites aligned function plan compact
    values entries Plan Bounds Alignment Input)
    as (zrows & out & x & w & env & allocation & final & RowAt & Range & O & X & W & Run & Present & Bytes).
  destruct (wcv_selected_shape_grid _ _ _ _ _ _ _ _ Plan) as [Equal Grid].
  destruct (wcv_native_plan_sound _ _ _ _ _ _ _ _ Plan) as [Match _].
  destruct (wcv_check_recipe_sound _ _ Match) as [_ [Layout _]].
  destruct (l49_compact_shape_parameters _ Layout) as [OC _].
  set (rows:=Z.to_nat zrows).
  assert (Views:tg_stage_views (wcv_dense compact) values rows out x w).
  { unfold tg_stage_views,rows;rewrite Z2Nat.id by lia;auto. }
  set (cfg:=source_contract_memory target). set (context:=source_subgroup_context target).
  set (memory:=listed_memory entries).
  destruct (l49_compact_progress native (wcp_shape plan) (l49_phase_padded (wcp_shape plan)) rows
    (wcp_grid plan) (tc_view_words cfg context memory w) (tc_view_words cfg context memory x) Responds
    (fun i=>tc_load_word_valid _ _ _ _ (Z.of_nat i)) (fun i=>tc_load_word_valid _ _ _ _ (Z.of_nat i)) ltac:(now rewrite Equal) Grid)
    as [actions [state [Machine [Done _]]]].
  exists (wp_log_memory cfg memory out allocation (wc_log state)).
  cbn [l49_mixed_phase mixed_stage_result]. unfold l49_mixed_phase_result.
  exists rows,out,x,w,allocation,actions,state. split;[exact Views|]. split;[exact Present|].
  split;[exact Machine|]. split;[exact Done|apply byte_memory_equiv_refl].
Qed.

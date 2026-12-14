(** Composing the checked compact crop over the admitted serial call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes FloatingBits RuntimeBinding RuntimeStructured StructuredIR NormalizedDeclarations NormalizedStructured ExecutionOutcome RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation Tf32ConvContraction.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission execution.IterationControl execution.StructuredEquality base.NativeArgumentSeparation integer.SubgroupNativeOrigin
  integer.SubgroupCallerViews integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvRecipe Tf32ConvShape Tf32ConvValues Tf32ConvEpilogueEvent Tf32ConvEpilogueKernel Tf32ConvInterleaveKernel CompactVolumeSource.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Emit Require Import ContractBoundsPrinter Tf32ConvPlan CompactVolumePlan.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactCaller CompactShape CompactSerialPhaseEvent.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_compact_serial_size shape rows :
  wcvc_layoutb shape=true -> 0<=rows<=1024 -> tge_source_sizes shape rows.
Proof.
  intros Checked Rows.
  assert (Size : tg_sizes_boundb shape 1025=true).
  { destruct (l49_checked_shape_canonical shape Checked) as [a [b [c [A [B [C ->]]]]]].
    destruct a as [|[|a]], b as [|[|b]], c as [|[|c]]; try lia; vm_compute; reflexivity. }
  unfold tg_sizes_boundb in Size. apply Z.ltb_lt in Size. repeat rewrite tc_fast_z_spec in Size.
  unfold tge_source_sizes.
  pose proof (Z.mul_le_mono_nonneg_r rows 1024 (Z.of_nat (tg_in_channels shape*tg_plane shape)) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_le_mono_nonneg_r rows 1024 (Z.of_nat (tg_out_plane shape)) ltac:(lia) ltac:(lia)).
  nia.
Qed.

Theorem l49_compact_serial_source target (session:source_session target) sites aligned function plan compact values entries :
  let origin:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters origin in
  let schema:=session_schema _ session in
  wcv_native_plan_of (Some origin) 64 (native_noalias_mask (map snd parameters) schema) aligned sites function=Some (plan,compact) ->
  contract_native_bound_plan Index64 parameters schema (session_original _ session)=Some sites ->
  contract_native_alignment_plan parameters schema (session_original _ session)=Some aligned ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let recipe:=wcv_dense compact in let syntax:=tgr_syntax recipe in
  let shape:=tgr_shape recipe in let ids:=tgr_ids recipe in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview arguments allocation final,
    nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index rows)) /\ 0<=rows<=1024 /\
    argument_view values (tgr_output_position recipe)=Some output_view /\
    argument_view values (tgr_input_position recipe)=Some xview /\
    argument_view values (tgr_weight_position recipe)=Some wview /\
    source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
    memory (view_allocation output_view)=Some allocation /\
    byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
      (tgi_reference_cells
        (tge_source_payload syntax ids shape cfg ctx [] (tge_event_load cfg ctx arguments memory) memory xview wview)
        (tg_scatter_index shape (wcvs_crop_address shape)) (rev (seq 0 (Z.to_nat (rows*Z.of_nat (tg_out_plane shape)))))
        (allocation_cells allocation))).
Proof.
  intros origin params schema Selected BoundPlan AlignPlan Input recipe syntax shape ids cfg ctx memory.
  destruct (wcv_native_plan_sound _ _ _ _ _ _ _ _ Selected) as [Check [Matches [_ [_ [_ [Flag _]]]]]].
  destruct (wcv_check_recipe_sound _ _ Check) as
    (Decoded & Layout & Src & Proj & Crop & Body & InputPosition & WeightPosition & OutputPosition & RowsPosition & Views).
  pose proof (tg_source_checkb_sound _ _ _ Src) as Facts.
  pose proof (tg_source_checkb_sound _ _ _ Proj) as Projection.
  pose proof (l49_checked_shape_canonical shape Layout) as [a [b [c [A [B [C Pinned]]]]]].
  assert (NoBias:tg_bias shape=false) by (rewrite Pinned; reflexivity).
  unfold tg_views_checkb in Views. repeat rewrite andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index origin) eqn:Index; [discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Kernel].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Kernel.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) cfg (map snd params) schema values entries) in Contract.
  rewrite Index in Contract.
  destruct (l49_native_compact_caller _ _ _ _ _ _ _ _ _ _ _ Contract AlignPlan BoundPlan Selected)
    as [_ [_ [rows [RowsValue Range]]]].
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run. unfold source_api_execute in Run. rewrite Input in Run.
  unfold source_api_run in Run. cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [invocation| | | |] eqn:Attached;try discriminate.
  change (attach_arguments params values=Returned invocation) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (Env:parameter_environment params values (argument_environment invocation)).
  { eapply attached_parameter_environment; [exact Unique|exact Attached]. }
  assert (Context:check_execution_context Index64 ctx=Returned tt).
  { rewrite <-Index. apply serial_execution_context_checked. exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) cfg ctx ReturnExit [] (subgroup_origin_body origin) (argument_environment invocation) memory
    =Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as fuel in Run.
  rewrite Index,Kernel,Body in Run.
  fold params in SameParameters. rewrite SameParameters in Contract,Env.
  fold params in Flag. rewrite SameParameters in Flag. apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Env InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Env WeightView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Env OutputView) as [out [Hout _]].
  assert (ViewAt:forall identity position view,
    wf_parameter_position (decoded_function_parameters (tgr_decoded recipe)) identity=Some position ->
    argument_environment invocation identity=Some (FloatingMemrefBinding Binary32 view) ->
    argument_view values position=Some view).
  { intros identity position view Pos Bound.
    destruct (wf_position_from_sound _ _ _ _ Pos) as [_ [ty At]]. rewrite Nat.sub_0_r in At.
    destruct (Env _ _ _ At) as [binding [Bnd Known]]. rewrite Bound in Known;injection Known as <-.
    unfold argument_view. now rewrite Bnd. }
  pose proof (ViewAt _ _ _ OutputPosition Hout) as Out.
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type OutAt]]. rewrite Nat.sub_0_r in OutAt.
  destruct (wf_position_from_sound _ _ _ _ RowsPosition) as [_ [rows_type RowsAt]]. rewrite Nat.sub_0_r in RowsAt.
  destruct (Env _ _ _ RowsAt) as [rows_binding [RowsBnd RowsKnown]]. rewrite RowsValue in RowsBnd; injection RowsBnd as <-.
  pose proof (l49_compact_serial_size shape rows Layout Range) as Sizes.
  destruct (tg_scatter_source_bytes syntax ids shape (decoded_function_parameters (tgr_decoded recipe)) (tgr_output_position recipe)
    cfg ctx [] (wcvs_crop_address shape) (fun s=>wcv_column s (wcv_crop compact)) (fun rows=>0<=rows<=1024)
    Projection NoBias OutputView ReadViews (ex_intro _ out_type OutAt) eq_refl eq_refl
    (l49_checked_phase_event function compact cfg ctx Check)
    (argument_environment invocation) schema values entries out xview wview rows fuel [] final
    Contract Flag Env Out Context Hx Hw RowsKnown (proj1 Range) Range Sizes Run) as [_ [allocation [Present Bytes]]].
  exists rows,out,xview,wview,(argument_environment invocation),allocation,final.
  repeat split; try assumption; try lia. all: eapply ViewAt; eassumption.
Qed.

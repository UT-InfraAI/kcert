(** * Guard-free phase-decomposed TF32 convolution under contract value premises (tf32-input-precondition).
    [source_api_tf32_phase_conv_premised_refinement] has the hypotheses of
    [source_api_tf32_phase_conv_refinement] and two more: the contract's value premises hold on the
    caller, and they discharge the guard ([tq_premises_dischargeb]: the recipe's input and weight
    arguments each carry "every word finite with |x| < 2^B", [B <= 56]). Then the guard holds on
    every tile, and the guard-free machine ([Tf32PhaseConvUnguarded]) has the guarded machine's
    guarantees: a finished run exists, and every maximal run is finished and publishes exactly one
    word per output, within [tq_output_budget] FP32 units of the source chain (or equal to it).

    The result is "correct for callers in R", where R is the stated premises. A caller outside R has
    no guarantee from this theorem. This follows numerics/output/Tf32ConvPremisedRefinement.v (#462).

    [tq_phase_conv_refinement_views_at] is [source_api_tf32_phase_conv_refinement_at] that also
    names the recipe and the caller views at its input and weight argument positions (the value
    premises of those arguments reach the machine words through them); its proof is that of
    numerics/output/Tf32PhaseConvNativeRefinement.v with the two view facts added. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseBody Tf32PhaseKernel Tf32PhaseValues Tf32PhaseRecipe Tf32PhaseOutput Tf32PhaseRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32PhaseConvNumerics.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Spec.machine Require Import Tf32PhaseConvUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseDischarge.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Numerics.output Require Import Tf32PhaseConvNativeRefinement.
Import ListNotations.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

Lemma tq_phase_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tq_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists recipe rows output_view xview wview allocation final,
  source_contract_index target=Index64 /\ tq_check_recipe function=Some recipe /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tc_words_normal w -> tc_words_normal x ->
  (exists actions state,tq_run native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    s g grid cfg context memory.
  destruct (tq_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent Site]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tq_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tq_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      RowsAt]]]]]]]]].
  set (syntax:=tqr_syntax recipe) in *;set (ids:=tqr_ids recipe) in *;set (s:=tqr_shape recipe) in *;assert (SIs:tqr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tq_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ Facts)) as Shape.
  pose proof (tq_select_geometry_valid _ _ _ GeometryIs) as GeometryValid.
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  cbn [tgi_base tq_load_ids tgi_has_bias] in InputView,WeightView,ReadViews.
  unfold tq_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Body,Kernel_shape in Run.
  rewrite SameParameters in Contract,ParameterEnvironment.
  set (parameters:=decoded_function_parameters (tqr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tq_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tq_sizes_boundb in SizeBound.
  apply Z.ltb_lt in SitePositive,SizeBound;apply Z.leb_le in Covered,InputCovered,WeightCovered,BatchCovered.
  repeat rewrite tc_fast_z_spec in SizeBound;rewrite !tc_fast_z_spec in Covered,InputCovered,WeightCovered,BatchCovered.
  rewrite SIs in SizeBound,Covered,InputCovered,WeightCovered,BatchCovered.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member) as Bound.
  rewrite SameParameters in Bound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound) as [rows [RowsValue [RowsWellFormed [RowsRange UpperRange]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [binding [Binding RowsKnown]].
  rewrite RowsValue in Binding;injection Binding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tqr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source and of the window axes. *)
  assert (Sizes:tq_source_sizes s rows).
  { unfold tq_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tq_in_channels s*tq_plane s)<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tq_out_plane s)<=(upper-1)*Z.of_nat (tq_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tq_in_channels s*tq_plane s)) in *;set (B:=Z.of_nat (tq_out_plane s)) in *.
    set (C:=(Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z) in *.
    set (D:=(Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  assert (Small:tq_axes_small s).
  { assert (0<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=(upper-1)*Z.of_nat (tq_out_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    unfold tq_axes_small;lia. }
  destruct (tq_source_kernel_bytes syntax ids s parameters (tqr_output_position recipe) cfg context Facts Small
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tq_out_plane s))=(n*tq_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tqr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tqr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  exists recipe,n,output_view,xview,wview,allocation,final.
  split;[exact Index|split;[exact Recipe|split;[exact InputArgument|split;[exact WeightArgument|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tq_source_payload syntax ids s cfg context memory xview wview)
      (tq_value_payload s cfg context memory xview wview)).
    - exact Bytes.
    - intros o _;unfold tq_source_payload,tq_value_payload,tq_value_word;f_equal.
      exact (tq_source_word_value syntax ids s cfg context memory xview wview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tq_shape_validb s=true) by exact (tqf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta;intros WNormal XNormal.
  split.
  - exact (tq_finished_run_exists native s g n grid _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) tg_initial (tq_initial_inv native s g n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tq_run_inv_preserved native s g n grid _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tq_initial_inv native s g n grid _ _ GridPos) Runs) as Inv.
    pose proof (tq_maximal_finished native s g n grid _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tq_finished_outputs_related_at params Admissible native s g n grid _ _ state Conforming ShapeValid GeometryValid GridPos (Valid wview)
      (Valid xview) Inv Done idx Idx).
Qed.

Theorem source_api_tf32_phase_conv_premised_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tq_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tq_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Discharge Premises Normals s g grid cfg context memory.
  destruct (tq_phase_conv_refinement_views_at params Admissible target session bits sites source function plan values entries native Conforming
    Responds Selected BoundPlan Input) as [recipe [rows [output_view [xview [wview [allocation [final
      [Index [Recipe [InputArgument [WeightArgument [Execute [Present [Bytes Machine]]]]]]]]]]]]]].
  rewrite Index in Premises,Normals.
  destruct (tq_premises_discharge_covers _ _ _ Discharge Recipe) as [InputCovered WeightCovered].
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WeightArgument) as W.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered InputArgument) as X.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovered WeightArgument) as WN.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovered InputArgument) as XN.
  destruct (Machine WN XN) as [Exists Maximal].
  exists rows,output_view,xview,wview,allocation,final.
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  cbv zeta;split;[|split].
  - intros t;apply tq_guard_discharged;assumption.
  - destruct Exists as [actions [state [Run Done]]].
    exists actions,state;split;[apply (tq_run_discharged native s g rows grid _ _ W X WN XN);exact Run|exact Done].
  - intros actions state Run Stuck.
    apply (Maximal actions state);[apply (tq_run_discharged native s g rows grid _ _ W X WN XN);exact Run|].
    intros action next Step;apply (Stuck action next);apply (tq_step_discharged native s g rows grid _ _ W X WN XN);exact Step.
Qed.
Theorem source_api_tf32_phase_conv_premised_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tq_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tq_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_conv_premised_refinement_at _ a100_tc_profile_admissible). Qed.

(** The guard-free kernel the premised selection prints ([tqf_print_function],
    emit/Tf32PhaseConvFreePrinter.v) has the guarantees above: its plan is the phase plan of the same
    stage, selected only when the premises discharge the guard. *)
Theorem source_api_tf32_phase_conv_guard_free_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function
  plan values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tqf_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals.
  destruct (tqf_native_plan_base _ _ _ _ _ _ _ Selected) as [Discharge Base].
  exact (source_api_tf32_phase_conv_premised_refinement_at params Admissible target session bits sites source function plan values entries native
    premises Conforming Responds Base BoundPlan Input Discharge Premises Normals).
Qed.
Theorem source_api_tf32_phase_conv_guard_free_refinement : forall target (session:source_session target) bits sites source function
  plan values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tqf_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tqp_shape plan in let g:=tqp_geometry plan in let grid:=tqp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tq_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_conv_guard_free_refinement_at _ a100_tc_profile_admissible). Qed.

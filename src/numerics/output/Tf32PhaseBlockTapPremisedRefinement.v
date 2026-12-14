(** * Block-tap TF32 phase convolution under contract value premises
    (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md).

    [source_api_tf32_phase_blocktap_premised_refinement(_at)]: for a mapped [packed_conv] stage the
    block-tap selection accepts ([tb_native_plan_of]: the printer's selection, whose conditions, which include
    [tb_premises_dischargeb], the value premises covering the input and the packed weights), every
    caller accepted by the original contract and satisfying the premises gets:
    - the source run writes, at every output [idx < rows*OP], the declared word
      [tq_source_chain s (tb_weight_view s w) x b oc j] over the caller's initial input words [x] and
      packed weight words [w], and nothing else changes;
    - the block-tap machine ([tb_run], spec/machine/Tf32PhaseBlockTapContraction.v) with that [w] has
      a finished run, and every maximal run is finished and publishes, for every output, a word within
      [tq_output_budget_at params s (tb_weight_view s w) x b oc j] FP32 units of that source chain.

    The device premises are hypotheses, never axioms. The result is "correct for callers in R", R the
    stated premises.

    The selection is the printer's own ([tb_native_plan_of], emit/Tf32PhaseBlockTapPrinter.v).
    *)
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
From Kcert.Spec.machine Require Import Tf32PhaseBlockTapContraction.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseBlockTapTemplate Tf32PhaseBlockTapFacts Tf32PhaseBlockTapBody Tf32PhaseBlockTapKernel Tf32PhaseBlockTapValues Tf32PhaseBlockTapRecipe Tf32PhaseBlockTapTerms Tf32PhaseBlockTapRuns.
From Kcert.Analyses.numerics Require Import Tf32PhaseBlockTapNumerics.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Stdlib Require Import Strings.String.
Import ListNotations.


(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

(** The declared source word of output element [idx = r*OP + j]: the source chain over the caller-layout
    view of the packed weights. *)
Definition tb_value_word s cfg context memory xview wview (idx:nat) : Z :=
  let r:=(idx/tq_out_plane s)%nat in
  tq_source_chain s (tb_weight_view s (tc_view_words cfg context memory wview)) (tc_view_words cfg context memory xview)
    (r/tq_out_channels s) (r mod tq_out_channels s) (idx mod tq_out_plane s).
Definition tb_value_payload s cfg context memory xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tb_value_word s cfg context memory xview wview idx).
(** The published outputs of a machine state: a word related to the source chain. *)
Definition tb_outputs_related_at params s cfg context memory xview wview rows (state:tg_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget_at params s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v.
Definition tb_outputs_related s cfg context memory xview wview rows (state:tg_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v.

Theorem source_api_tf32_phase_blocktap_premised_refinement_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tb_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tbp_shape plan in let g:=tbp_geometry plan in let grid:=tbp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tb_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tb_run native s g rows grid w x actions tg_initial state /\ tb_finished s g rows grid state) /\
  (forall actions state,tb_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tb_step native s g rows grid w x action state next) ->
    tb_finished s g rows grid state /\ tb_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals s g grid cfg context memory.
  destruct (tb_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [band [recipe [Origin [Bits [Discharge [Band [Recipe [Matches [Flag [ShapeIs [GeometryIs [Printable [block [gridz
      [input_extent [weight_extent [output_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent
      Site]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs;rewrite <-GeometryIs in Printable.
  destruct (tb_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tb_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      RowsAt]]]]]]]]].
  set (syntax:=tbr_syntax recipe) in *;set (ids:=tbr_ids recipe) in *;set (s:=tbr_shape recipe) in *;assert (SIs:tbr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tb_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  assert (GeometryValid:tb_geometry_validb s g=true) by (unfold tb_printableb in Printable;repeat rewrite Bool.andb_true_iff in Printable;tauto).
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  cbn [tgi_base tq_load_ids tgi_has_bias] in InputView,WeightView,ReadViews.
  unfold tb_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tbr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tb_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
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
  assert (Output:argument_view values (tbr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source and of the window axes. *)
  assert (Sizes:tb_source_sizes s rows).
  { unfold tb_source_sizes.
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
  destruct (tb_source_kernel_bytes syntax ids s parameters (tbr_output_position recipe) cfg context Facts Small
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tq_out_plane s))=(n*tq_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tbr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tbr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  exists n,output_view,xview,wview,allocation,final.
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tb_source_payload syntax ids s cfg context memory xview wview)
      (tb_value_payload s cfg context memory xview wview)).
    - exact Bytes.
    - intros o _;unfold tb_source_payload,tb_value_payload,tb_value_word;f_equal.
      exact (tb_source_word_value syntax ids s cfg context memory xview wview o Facts). }
  (* The machine. *)
  rewrite Index in Premises,Normals.
  destruct (tb_premises_discharge_covers _ _ _ Discharge Recipe) as [InputCovers WeightCovers].
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovers WeightArgument) as Ws.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovers InputArgument) as Xs.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovers WeightArgument) as Wn.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovers InputArgument) as Xn.
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tb_shape_validb s=true) by exact (tbf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  destruct (tb_blocktap_machine_related_at params Admissible native s g n grid _ _ Conforming Responds ShapeValid GeometryValid GridPos
    (Valid wview) (Valid xview) Ws Xs Wn Xn) as [Exists Maximal].
  cbv zeta;split;[exact Exists|].
  intros actions state Runs Stuck;destruct (Maximal actions state Runs Stuck) as [Done Related].
  split;[exact Done|exact Related].
Qed.
Theorem source_api_tf32_phase_blocktap_premised_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tb_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tbp_shape plan in let g:=tbp_geometry plan in let grid:=tbp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tb_value_payload s cfg context memory xview wview) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tb_run native s g rows grid w x actions tg_initial state /\ tb_finished s g rows grid state) /\
  (forall actions state,tb_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tb_step native s g rows grid w x action state next) ->
    tb_finished s g rows grid state /\ tb_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_blocktap_premised_refinement_at _ a100_tc_profile_admissible). Qed.

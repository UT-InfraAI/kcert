(** Native pipelined single-pass TF32 tensor-core GEMM kernels
    (emit/Tf32MmaGemmPrinter.v, [contraction.tf32_mma_gemm]) refine the
    immutable admitted source numerically. For every caller accepted by the
    original contract: the source run writes the declared single-TF32 chain of
    every active output (k ascending, one FP32 FMA of the rounded words per K
    position), or [+0] where a triangular mask discards it (#1334, [gt_output]),
    and nothing else; the machine of spec/machine/Tf32MmaGemm.v has a
    finished run; and every maximal machine run is finished and publishes
    exactly one word per active output, equal to the source word or within
    [tm_output_budget] FP32 units of it.

    The proof follows SplitTf32NativeRefinement.v. The two device premises are
    hypotheses, never axioms: [a100_mma_tf32_numerical_conformance] (the
    measured envelope of mma.sync.m16n8k8 f32.tf32) and
    [mma_tf32_native_responds] (the instruction produces a word). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics.
From Kcert.Analyses.plans Require Import Tf32MmaPlan OrderedTileGemmPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** Every active output's latest published word is the source word or within the budget of it. *)
Definition tm_outputs_related s (A B:nat->Z) rows kact (state:sg_state) :=
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    tc_output_related (tm_output_budget s A B kact r c) (gt_output s A B kact r c) v.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The relation under a TF32 m16n8k8 profile (#561). *)
Definition tm_outputs_related_at params s (A B:nat->Z) rows kact (state:sg_state) :=
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    tc_output_related (tm_output_budget_at params s A B kact r c) (gt_output s A B kact r c) v.
Lemma tm_outputs_related_profile : forall s A B rows kact state,
  tm_outputs_related s A B rows kact state<->tm_outputs_related_at a100_mma_tf32_envelope_parameters s A B rows kact state.
Proof. reflexivity. Qed.

Theorem source_api_tf32_mma_gemm_refinement_views_at_schedule : forall schedule params,tm_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tm_native_plan_of_schedule schedule (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,tm_check_recipe function=Some given ->
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (
  (exists actions state,tm_run native s (tm_schedule_tile schedule s) A B rows kact grid actions sg_initial state /\
    sg_finished s (tm_schedule_tile schedule s) rows grid state) /\
  (forall actions state,tm_run native s (tm_schedule_tile schedule s) A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step native s (tm_schedule_tile schedule s) A B rows kact grid action state next) ->
    sg_finished s (tm_schedule_tile schedule s) rows grid state /\ tm_outputs_related_at params s A B rows kact state)).
Proof.
  intros schedule params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    given Given s grid cfg context memory.
  destruct (proj2 (tm_native_plan_requires_recipe_schedule schedule _ _ _ _ _ _ Selected))
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [TileValid [Block [GridPositive [GridIs [CountLimit Extents]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  assert (SameRecipe:given=recipe) by congruence;subst given.
  fold s in ShapeIs,TileValid,Extents.
  destruct (tm_check_recipe_sound _ _ Recipe) as [GmRecipe Split].
  destruct (gm_check_recipe_sound _ _ GmRecipe) as [Decoded SourceRecipe].
  destruct (gm_source_recipe_sound _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold gm_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (gmr_decoded recipe)) in *.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  destruct (gt_site_upper_member _ _ _ _ CountSite) as [CountMember CountUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan CountMember) as CountBoundPlan.
  rewrite SameParameters in RowsBound,CountBoundPlan.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountBoundPlan) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Source sizes. *)
  rewrite ShapeIs in Extents.
  change (tm_recipe_shape recipe (Z.to_nat (rows_upper-1))) with
    (tm_relayout (gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))) in Extents.
  rewrite tm_relayout_extents in Extents;unfold gm_machine_shape in Extents.
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ Facts)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  (* The machine shape is the source's. *)
  assert (MachineShape:s=tm_relayout (gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1))))
    by (rewrite ShapeIs;reflexivity).
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite MachineShape,tm_relayout_output;cbn [tm_relayout gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  assert (AArgument:argument_view values (gpos_a positions)=Some aview).
  { destruct (wf_position_from_sound _ _ _ _ APosition) as [_ [a_type AAt]];rewrite Nat.sub_0_r in AAt.
    destruct (ParameterEnvironment _ _ _ AAt) as [a_binding [AValue AKnown]].
    rewrite Ha in AKnown;injection AKnown as <-;unfold argument_view;rewrite AValue;reflexivity. }
  assert (BArgument:argument_view values (gpos_b positions)=Some bview).
  { destruct (wf_position_from_sound _ _ _ _ BPosition) as [_ [b_type BAt]];rewrite Nat.sub_0_r in BAt.
    destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
    rewrite Hb in BKnown;injection BKnown as <-;unfold argument_view;rewrite BValue;reflexivity. }
  pose proof RowsValue as RowsArgument;replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  pose proof CountValue as CountArgument;replace kact with (Z.of_nat k) in CountArgument by (unfold k;lia).
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact RowsArgument|split;[exact CountArgument|split;[exact AArgument|split;[exact BArgument|split;[exact Output|]]]]].
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    idtac.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (ShapeValid:tm_shape_validb s=true) by (rewrite ShapeIs;apply tm_recipe_shape_valid,Split).
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap tm_recipe_shape];unfold n;lia).
    assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
    assert (Limit:(k<=tm_kact_limit)%nat) by (unfold k;lia).
    split.
    + exact (tm_finished_run_exists native s (tm_schedule_tile schedule s) _ _ n k grid ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        (Valid aview) (Valid bview) Limit sg_initial (tm_initial_inv native s (tm_schedule_tile schedule s) _ _ n k grid TileValid RowsCap GridPos)).
    + intros actions state Runs Maximal.
      pose proof (tm_run_inv_preserved native s (tm_schedule_tile schedule s) _ _ n k grid TileValid RowsCap GridPos actions sg_initial state
        (tm_initial_inv native s (tm_schedule_tile schedule s) _ _ n k grid TileValid RowsCap GridPos) Runs) as Inv.
      pose proof (tm_maximal_finished native s (tm_schedule_tile schedule s) _ _ n k grid ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        (Valid aview) (Valid bview) Limit state Inv Maximal) as Done.
      split;[exact Done|].
      intros idx Idx r c.
      exact (tm_finished_outputs_related_at params Admissible native s (tm_schedule_tile schedule s) _ _ n k grid state Conforming ShapeValid TileValid RowsCap GridPos
        (Valid aview) (Valid bview) Limit Inv Done idx Idx).
Qed.

Theorem source_api_tf32_mma_gemm_refinement_views_at : forall params,tm_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tm_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,tm_check_recipe function=Some given ->
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (
  (exists actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state /\
    sg_finished s (tm_tile_of s) rows grid state) /\
  (forall actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step native s (tm_tile_of s) A B rows kact grid action state next) ->
    sg_finished s (tm_tile_of s) rows grid state /\ tm_outputs_related_at params s A B rows kact state)).
Proof. exact (source_api_tf32_mma_gemm_refinement_views_at_schedule TmDefault). Qed.
Theorem source_api_tf32_mma_gemm_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tm_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,tm_check_recipe function=Some given ->
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (
  (exists actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state /\
    sg_finished s (tm_tile_of s) rows grid state) /\
  (forall actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step native s (tm_tile_of s) A B rows kact grid action state next) ->
    sg_finished s (tm_tile_of s) rows grid state /\ tm_outputs_related s A B rows kact state)).
Proof. exact (source_api_tf32_mma_gemm_refinement_views_at _ a100_tm_profile_admissible). Qed.

(** The same refinement without naming the recipe. *)
Theorem source_api_tf32_mma_gemm_refinement_at : forall params,tm_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tm_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (
  (exists actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state /\
    sg_finished s (tm_tile_of s) rows grid state) /\
  (forall actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step native s (tm_tile_of s) A B rows kact grid action state next) ->
    sg_finished s (tm_tile_of s) rows grid state /\ tm_outputs_related_at params s A B rows kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input.
  destruct (tm_native_plan_requires_recipe _ _ _ _ _ _ Selected) as [_ [recipe [_ [_ [Recipe _]]]]].
  destruct (source_api_tf32_mma_gemm_refinement_views_at params Admissible target session bits sites source function plan values entries native
    Conforming Responds Selected BoundPlan Input recipe Recipe)
    as [rows [kact [output_view [aview [bview [allocation [final [_ [_ [_ [_ [_ Rest]]]]]]]]]]]].
  exists rows,kact,output_view,aview,bview,allocation,final;exact Rest.
Qed.
Theorem source_api_tf32_mma_gemm_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tm_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tmp_shape plan in let grid:=tmp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (
  (exists actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state /\
    sg_finished s (tm_tile_of s) rows grid state) /\
  (forall actions state,tm_run native s (tm_tile_of s) A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step native s (tm_tile_of s) A B rows kact grid action state next) ->
    sg_finished s (tm_tile_of s) rows grid state /\ tm_outputs_related s A B rows kact state)).
Proof. exact (source_api_tf32_mma_gemm_refinement_at _ a100_tm_profile_admissible). Qed.

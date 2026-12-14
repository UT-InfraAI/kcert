(** * The guard-free single-pass TF32 GEMM with a scalar epilogue under the input-range precondition
    (tf32-input-precondition). The premised analogue of numerics/output/Tf32MmaGemmEpilogueNativeRefinement.v, derived as
    numerics/output/Tf32MmaGemmPremisedRefinement.v derives the plain GEMM: the guard-free plan [tmef_native_plan_of premises]
    replaces [tme_native_plan_of], the caller's value premises are a hypothesis, the K limit is [tm_free_kact_limit], and the
    machine is the guard-free [tm_run_native]/[tm_step_native] (spec/machine/Tf32MmaGemmUnguarded.v). A caller outside the
    premises has no guarantee from these theorems. The device premises are hypotheses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix GemmSourceEvent
 GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueSource GemmEpilogueEvent GemmEpilogueKernel GemmEpilogueRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmRuns Tf32MmaGemmPremiseRange.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics Tf32MmaGemmPremised.
From Kcert.Analyses.plans Require Import Tf32MmaPlan OrderedTileGemmPlan OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import Tf32MmaGemmEpilogueNativeRefinement.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
Import ListNotations.

Theorem source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at_schedule : forall schedule params,tmf_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tmef_native_plan_of_schedule schedule premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,te_check_recipe function=Some erecipe ->
  let given:=ger_gemm erecipe in
  let s:=tmp_shape (tmep_gemm plan) in let grid:=tmp_grid (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview env allocation final,
  parameter_environment (subgroup_origin_parameters original) values env /\
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (tmep_root plan) (tmep_epilogue plan) (tmep_dot plan) (tmep_row plan) (tmep_column plan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
    sg_finished s tm_print_tile rows grid state) /\
  (forall actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) ->
    sg_finished s tm_print_tile rows grid state /\ te_outputs_published_at params s A B rows kact word state).
Proof.
  intros schedule params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals given_recipe Given given s grid cfg context memory.
  unfold tmef_native_plan_of_schedule in Selected.
  destruct (tme_premises_dischargeb premises function) eqn:Discharge;[|discriminate].
  destruct (proj2 (tme_native_plan_limit_requires_recipe_schedule schedule _ _ _ _ _ _ _ Selected))
    as [actual [erecipe [Origin [Bits [Recipe [Matches [Flag [EpilogueIs [RootIs [DotIs [RowIs [ColumnIs
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ViewsIs [ShapeIs [TileValid [Block [GridPositive [GridIs [CountLimit Extents]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  assert (SameRecipe:given_recipe=erecipe) by congruence;subst given_recipe.
  fold s in ShapeIs,TileValid,Extents.
  destruct (te_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (te_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [Epilogue [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [ViewPositions [Views [TailChecked [RowsAt CountAt]]]]]]]]]]]]]]].
  subst given.
  set (recipe:=ger_gemm erecipe) in *.
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *;set (epilogue:=ger_epilogue erecipe) in *.
  set (form:=gm_form_of syntax) in *.
  destruct (te_source_checkb_sound _ _ _ _ _ _ Epilogue SourceChecked) as [Single FactsE].
  pose proof (gef_gemm _ _ _ _ _ _ FactsE) as FactsP.
  pose proof (gsf_columns_positive _ _ _ _ _ FactsP) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ FactsP)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ FactsP Unbatched))]. }
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold ge_views_checkb in TailChecked;apply Bool.andb_true_iff in TailChecked as [TailViews TailRead].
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
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ FactsP)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (ge_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context epilogue FactsE OutputView
    ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead (argument_environment arguments) (session_schema _ session) values
    entries output_view aview bview rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb
    RowsKnown ltac:(lia) CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  assert (MachineShape:s=gm_machine_shape form arith d GtMaskNone (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
  assert (OutputChain:forall A B r c,gt_output s A B k r c=gt_chain s A B k r c).
  { intros A B r c;unfold gt_output;rewrite MachineShape;reflexivity. }
  (* the chain of every output is the machine's declared word *)
  assert (EventValue:forall index,
    gm_source_word form arith (ge_projection syntax ids) d cfg context memory aview bview kact index=
    gt_chain s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite <-OutputChain,MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia).
    exact (gm_source_word_value form arith (ge_projection syntax ids) d _ cfg context memory aview bview k index
      ColumnsPositive Consistent). }
  set (load:=ge_event_load cfg context (argument_environment arguments) memory).
  assert (SourceWord:forall index,
    ge_source_word form arith syntax d cfg context epilogue load memory aview bview kact index=
    ge_word (wf_root syntax) epilogue (ge_dot syntax) (wf_row syntax) (wf_column syntax) (gt_columns s) load
      (index/gt_columns s) (index mod gt_columns s)
      (gt_chain s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
        (index/gt_columns s) (index mod gt_columns s))).
  { intros index;rewrite <-EventValue,Columns.
    unfold ge_source_word,gm_source_word,gm_masked_word;cbv zeta.
    change (gm_mask_of (ge_projection syntax ids)) with GtMaskNone;cbn [gm_keep_z].
    rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,!Nat2Z.id;reflexivity. }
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
  exists n,k,output_view,aview,bview,(argument_environment arguments),allocation,final.
  split;[rewrite SameParameters;exact ParameterEnvironment|].
  split;[exact RowsArgument|split;[exact CountArgument|split;[exact AArgument|split;[exact BArgument|split;[exact Output|]]]]].
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  rewrite RootIs,EpilogueIs,DotIs,RowIs,ColumnIs.
  fold syntax recipe epilogue.
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold ge_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (ShapeValid:tm_shape_validb s=true).
    { rewrite ShapeIs;unfold tm_shape_validb;cbn [gt_arith gt_mask].
      unfold te_single_formb in Single;fold arith;destruct arith;try discriminate;reflexivity. }
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap];unfold n;lia).
    assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
    assert (Limit:(k<=tm_free_kact_limit)%nat) by (unfold k;lia).
    unfold tme_premises_dischargeb in Discharge;rewrite Recipe in Discharge;apply Bool.andb_true_iff in Discharge as [ACovers BCovers].
    rewrite Index in Premises,Normals.
    pose proof (tm_premise_words_in_range cfg context memory values premises _ aview Premises (ACovers:tm_premise_coversb premises _=true) AArgument) as Ar.
    pose proof (tm_premise_words_in_range cfg context memory values premises _ bview Premises (BCovers:tm_premise_coversb premises _=true) BArgument) as Br.
    pose proof (tm_premise_words_normal cfg context memory values premises _ aview Normals (ACovers:tm_premise_coversb premises _=true) AArgument) as AN.
    pose proof (tm_premise_words_normal cfg context memory values premises _ bview Normals (BCovers:tm_premise_coversb premises _=true) BArgument) as BN.
    split.
    + destruct (tmf_finished_run_exists native s tm_print_tile _ _ n k grid ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        Ar Br AN BN Limit sg_initial (tm_initial_inv native s tm_print_tile _ _ n k grid TileValid RowsCap GridPos)) as [actions [state [Runs Finished]]].
      exists actions,state;split;[apply (tm_run_discharged native s tm_print_tile _ _ n k grid Ar Br AN BN);exact Runs|exact Finished].
    + intros actions state Runs Maximal.
      apply (tm_run_discharged native s tm_print_tile _ _ n k grid Ar Br AN BN) in Runs.
      pose proof (tm_run_inv_preserved native s tm_print_tile _ _ n k grid TileValid RowsCap GridPos actions sg_initial state
        (tm_initial_inv native s tm_print_tile _ _ n k grid TileValid RowsCap GridPos) Runs) as Inv.
      assert (Stuck:forall action next,~tm_step native s tm_print_tile (tc_view_words cfg context memory aview)
        (tc_view_words cfg context memory bview) n k grid action state next).
      { intros action next Step;apply (Maximal action next);apply (tm_step_discharged native s tm_print_tile _ _ n k grid Ar Br AN BN);exact Step. }
      pose proof (tmf_maximal_finished native s tm_print_tile _ _ n k grid ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        Ar Br AN BN Limit state Inv Stuck) as Done.
      split;[exact Done|].
      intros idx Idx r c.
      destruct (tmf_finished_outputs_related_at params Admissible native s tm_print_tile _ _ n k grid state Conforming ShapeValid TileValid RowsCap GridPos
        Ar Br AN BN Limit Inv Done idx Idx) as [v [Logged Related]].
      rewrite OutputChain in Related.
      exists v;split;[exact Logged|split;[exact Related|]].
      rewrite te_sg_log_word,ge_publish_lookup,<-te_sg_log_word,Logged;reflexivity.
Qed.

Theorem source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at : forall params,tmf_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tmef_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,te_check_recipe function=Some erecipe ->
  let given:=ger_gemm erecipe in
  let s:=tmp_shape (tmep_gemm plan) in let grid:=tmp_grid (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview env allocation final,
  parameter_environment (subgroup_origin_parameters original) values env /\
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (tmep_root plan) (tmep_epilogue plan) (tmep_dot plan) (tmep_row plan) (tmep_column plan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
    sg_finished s tm_print_tile rows grid state) /\
  (forall actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) ->
    sg_finished s tm_print_tile rows grid state /\ te_outputs_published_at params s A B rows kact word state).
Proof. exact (source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at_schedule TmDefault). Qed.

Theorem source_api_tf32_mma_gemm_epilogue_premised_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tmef_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,te_check_recipe function=Some erecipe ->
  let given:=ger_gemm erecipe in
  let s:=tmp_shape (tmep_gemm plan) in let grid:=tmp_grid (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview env allocation final,
  parameter_environment (subgroup_origin_parameters original) values env /\
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (tmep_root plan) (tmep_epilogue plan) (tmep_dot plan) (tmep_row plan) (tmep_column plan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
    sg_finished s tm_print_tile rows grid state) /\
  (forall actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) ->
    sg_finished s tm_print_tile rows grid state /\ te_outputs_published s A B rows kact word state).
Proof. exact (source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at _ a100_tmf_profile_admissible). Qed.

(** The same refinement without naming the recipe. *)
Theorem source_api_tf32_mma_gemm_epilogue_premised_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tmef_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tmp_shape (tmep_gemm plan) in let grid:=tmp_grid (tmep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview env allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (tmep_root plan) (tmep_epilogue plan) (tmep_dot plan) (tmep_row plan) (tmep_column plan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state /\
    sg_finished s tm_print_tile rows grid state) /\
  (forall actions state,tm_run_native native s tm_print_tile A B rows kact grid actions sg_initial state ->
    (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid action state next) ->
    sg_finished s tm_print_tile rows grid state /\ te_outputs_published s A B rows kact word state).
Proof.
  intros target session bits sites source function plan values entries native premises Conforming Responds original Selected BoundPlan Input Premises Normals.
  pose proof Selected as Selected';unfold tmef_native_plan_of,tmef_native_plan_of_schedule in Selected'.
  destruct (tme_premises_dischargeb premises function);[|discriminate].
  destruct (tme_native_plan_limit_requires_recipe _ _ _ _ _ _ _ Selected') as [_ [erecipe [_ [_ [Recipe _]]]]].
  destruct (source_api_tf32_mma_gemm_epilogue_premised_refinement_views target session bits sites source function plan values entries native premises
    Conforming Responds Selected BoundPlan Input Premises Normals erecipe Recipe)
    as [rows [kact [output_view [aview [bview [env [allocation [final [_ [_ [_ [_ [_ [_ Rest]]]]]]]]]]]]]].
  exists rows,kact,output_view,aview,bview,env,allocation,final;exact Rest.
Qed.

(** * The guard-free single-pass TF32 GEMM epilogue with GroupNorm moment partials refines its two-nest source (#1343).

    For every caller accepted by the original contract and its value premises, the serial run of the two-nest source
    (analyses/split_tf32/Tf32MmaGemmPartialsRecipe.v) of a stage whose plan [tmp_native_plan_of] exists ends in the
    memory that holds:
    - at every active output of C, the epilogue's word of the declared single-TF32 chain, as for
      [contraction.tf32_mma_gemm_epilogue] (numerics/output/Tf32MmaGemmEpiloguePremisedRefinement.v);
    - at every word [j < tgp_partials_extent W N rows] of P, the partials word [tgp_partials_word W N cw j]
      (spec/machine/Tf32MmaGemmPartials.v) over the words [cw] of C in that memory (the published C);
    and every other allocation as the caller left it. The machine of the C words is the guard-free machine of the
    epilogue plan; its facts are those of the epilogue refinement. The device premises are hypotheses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR RuntimeStructured NormalizedDeclarations
 NormalizedStructured ExecutionOutcome StaticTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded
 Tf32MmaGemmPartials.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 execution.IterationFootprints memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin
 integer.SubgroupCallerViews integer.I32SubgroupMemory integer.SubgroupContractInputs integer.SubgroupInputPositions.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues Tf32SourcePrefix Tf32SourceIteration
 Tf32SourceKernel.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix GemmSourceEvent
 GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueSource GemmEpilogueEvent GemmEpilogueKernel GemmEpilogueRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmRuns Tf32MmaGemmPremiseRange.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPartialsRecipe Tf32MmaGemmPartialsSource.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics Tf32MmaGemmPremised.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan Tf32MmaPlan Tf32MmaGemmPartialsPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import Tf32MmaGemmEpilogueNativeRefinement.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
Import ListNotations.

(** ** The plan *)
Theorem tmp_native_plan_facts : forall premises origin bits flags sites grid W function plan,
  tmp_native_plan_of premises origin bits flags sites grid W function=Some plan ->
  exists original r,origin=Some original /\ bits=64%Z /\ tmp_check_recipe W function=Some r /\
  tmp_origin_matchesb original (tmpr_decoded r)=true /\
  tmf_premise_coversb premises (gpos_a (tmpr_positions r))=true /\
  tmf_premise_coversb premises (gpos_b (tmpr_positions r))=true /\
  nth (gpos_c (tmpr_positions r)) flags false=true /\ nth (tmpr_partials_position r) flags false=true /\
  tmpp_width plan=W /\ tmpp_partials plan=tmpr_partials r /\ tmp_plan_validb plan=true /\
  tmep_epilogue (tmpp_epilogue plan)=tmpr_epilogue r /\ tmep_root (tmpp_epilogue plan)=wf_root (tmpr_syntax r) /\
  tmep_dot (tmpp_epilogue plan)=nth 0 (wf_results (tmpr_syntax r)) 0%nat /\
  tmep_row (tmpp_epilogue plan)=wf_row (tmpr_syntax r) /\ tmep_column (tmpp_epilogue plan)=wf_column (tmpr_syntax r) /\
  tmp_schedule (tmep_gemm (tmpp_epilogue plan))=TmDefault /\ tmp_tile (tmep_gemm (tmpp_epilogue plan))=tm_print_tile /\
  exists a_extent b_extent c_extent rows_upper count_upper,
  gt_parameter_extent function (gpos_a (tmpr_positions r))=Some a_extent /\
  gt_parameter_extent function (gpos_b (tmpr_positions r))=Some b_extent /\
  gt_parameter_extent function (gpos_c (tmpr_positions r))=Some c_extent /\
  gt_site_upper (gpos_rows (tmpr_positions r)) (wf_rows (tmpr_syntax r)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (tmpr_positions r)) (wf_count (tmpr_syntax r)) sites=Some count_upper /\
  tmp_shape (tmep_gemm (tmpp_epilogue plan))={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (tmpr_dims r);
    gt_pitch:=gmd_pitch (tmpr_dims r);gt_arith:=tmpr_arith r;
    gt_operands:=gm_layout (gm_form_of (tmpr_syntax r)) (tmpr_dims r);gt_mask:=GtMaskNone|} /\
  sg_tile_validb (tmp_shape (tmep_gemm (tmpp_epilogue plan))) tm_print_tile=true /\ (0<grid)%Z /\
  tmp_grid (tmep_gemm (tmpp_epilogue plan))=Z.to_nat grid /\ (count_upper-1<=Z.of_nat tm_free_kact_limit)%Z /\
  gt_extents_validb (tmp_shape (tmep_gemm (tmpp_epilogue plan))) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros premises origin bits flags sites grid W function plan Selected;unfold tmp_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64 && tmp_grid_validb grid) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Bits Grid];apply Z.eqb_eq in Bits.
  unfold tmp_grid_validb in Grid;apply Bool.andb_true_iff in Grid as [GridPos _];apply Z.ltb_lt in GridPos.
  destruct (tmp_check_recipe W function) as [r|] eqn:Recipe;[|discriminate].
  destruct (tmp_origin_matchesb _ _ && _ && _ && _ && _) eqn:Checks;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as [[[[Origin A] B] C] P].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_parameter_extent function (tmpr_partials_position r)) as [pe|] eqn:Pe;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  destruct (ge_view_extents _ _ _ _ _ _) as [views|];[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Last;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Last;destruct Last as [[[[[_ Tile] Count] _] Extents] Valid].
  apply Z.leb_le in Count.
  injection Selected as <-.
  exists original,r;repeat split;try assumption;try reflexivity.
  exists ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** ** Helpers *)
Lemma tmp_find_position : forall parameters id start position width extent ppos,
  find_iteration_view parameters id=Some (position,width,extent) -> wf_position_from parameters id start=Some ppos ->
  ppos=(start+position)%nat.
Proof.
  induction parameters as [|[current ty] rest IH];intros id start position width extent ppos Found At;cbn in Found,At;
    [discriminate|].
  rewrite Nat.eqb_sym in At;destruct (Nat.eqb id current).
  - destruct (iteration_view_shape ty) as [[w e]|];[|discriminate].
    injection Found as <- _ _;injection At as <-;lia.
  - destruct (find_iteration_view rest id) as [[[p w] e]|] eqn:Rest;[|discriminate].
    injection Found as <- _ _;rewrite (IH _ _ _ _ _ _ Rest At);lia.
Qed.

Lemma tmp_partials_read_view : forall parameters p ppos cpos,
  subgroup_caller_fp32_viewb parameters p=true -> wf_parameter_position parameters p=Some ppos -> ppos<>cpos ->
  subgroup_parameter_read_views_checkb parameters cpos [p]=true.
Proof.
  intros parameters p ppos cpos View At Apart;unfold subgroup_parameter_read_views_checkb;cbn [forallb].
  unfold subgroup_caller_fp32_viewb in View.
  destruct (find_iteration_view parameters p) as [[[position w] e]|] eqn:Found;[|discriminate].
  rewrite (tmp_find_position _ _ _ _ _ _ _ Found At) in Apart;cbn in Apart.
  destruct (Nat.eqb_spec position cpos);[contradiction|reflexivity].
Qed.

(** A load reads the same word from equivalent memories. *)
Lemma tmp_load_word_equiv : forall cfg context first second view index,
  byte_memory_equiv first second -> tc_load_word cfg context first view index=tc_load_word cfg context second view index.
Proof.
  intros cfg context first second view index Same;unfold tc_load_word.
  rewrite (runtime_load_one_allocation _ _ _ first second);[reflexivity|].
  intros actual Layout;cbn in Layout;injection Layout as <-.
  unfold one_allocation_agreement;specialize (Same (view_allocation view)).
  destruct (first (view_allocation view)),(second (view_allocation view));try contradiction;exact Same||exact I.
Qed.

Lemma tmp_cells_ext : forall payload outputs (first second:Z->option Z),(forall a,first a=second a) ->
  forall a,warp_fold_reference_cells payload outputs first a=warp_fold_reference_cells payload outputs second a.
Proof.
  intros payload outputs;induction outputs as [|o rest IH];intros first second Same a;cbn [warp_fold_reference_cells];
    [apply Same|unfold write_bytes;destruct (_ && _);[reflexivity|apply IH,Same]].
Qed.

Lemma tmp_partials_word_ext : forall W N (f g:nat->Z),(forall i,f i=g i) -> forall j,tgp_partials_word W N f j=tgp_partials_word W N g j.
Proof.
  intros W N f g Same j.
  assert (Lane:forall (v v':nat->Z) t,(forall c,v c=v' c) -> tgp_lane W v t=tgp_lane W v' t).
  { intros v v' t Hv;unfold tgp_lane;rewrite (Hv 0%nat);apply tmp_fold_ext;intros acc c' _;rewrite (Hv c');reflexivity. }
  unfold tgp_partials_word,tgp_row_group_moments,tgp_moments.
  rewrite !(Lane (fun c=>f _) (fun c=>g _)) by (intros;apply Same);reflexivity.
Qed.

Lemma tmp_sizes_bound : forall f d (rows kact:Z),(0<=rows)%Z -> (0<=kact)%Z -> gm_source_sizes f d rows kact ->
  (rows*Z.of_nat (gmd_columns d)+Z.of_nat (gmd_columns d)<2^62 /\ rows<2^62)%Z.
Proof.
  intros f d rows kact R K S;unfold gm_source_sizes,gm_a_bound,gm_a_word,gm_b_word,gm_b_inner,gm_at_row in S.
  assert (0<=rows/Z.of_nat (gmd_brows d)*Z.of_nat (gmd_bstride d))%Z by (apply Z.mul_nonneg_nonneg;[apply Z_div_nonneg_nonneg|];lia).
  assert (0<=rows/Z.of_nat (gmd_brows d)*Z.of_nat (gmd_astride d))%Z by (apply Z.mul_nonneg_nonneg;[apply Z_div_nonneg_nonneg|];lia).
  assert (0<=rows/Z.of_nat (gmd_brows d))%Z by (apply Z_div_nonneg_nonneg;lia).
  destruct (gf_at f),(gf_ab f),(gf_bt f),(gf_batched f);cbn [andb negb] in S;split;nia.
Qed.

(** ** The refinement *)
Theorem source_api_tf32_mma_gemm_partials_refinement_views_at : forall params,tmf_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native premises grid W,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tmp_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites grid W function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall r,tmp_check_recipe W function=Some r ->
  let positions:=tmpr_positions r in let eplan:=tmpp_epilogue plan in
  let s:=tmp_shape (tmep_gemm eplan) in let grid':=tmp_grid (tmep_gemm eplan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview pview env allocation pallocation final,
  parameter_environment (subgroup_origin_parameters original) values env /\
  nth_error values (gpos_rows positions)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count positions)=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a positions)=Some aview /\
  argument_view values (gpos_b positions)=Some bview /\
  argument_view values (gpos_c positions)=Some output_view /\
  argument_view values (tmpr_partials_position r)=Some pview /\
  view_allocation pview<>view_allocation output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  memory (view_allocation output_view)=Some allocation /\ memory (view_allocation pview)=Some pallocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (tmep_root eplan) (tmep_epilogue eplan) (tmep_dot eplan) (tmep_row eplan) (tmep_column eplan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  let published:=subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation)) in
  byte_memory_equiv final (subgroup_output_memory published (view_allocation pview) pallocation
    (warp_fold_reference_cells (fun j=>encode_integer (config_byte_order cfg) Store32
      (tgp_partials_word W (gt_columns s) (tc_view_words cfg context published output_view) j))
      (seq 0 (tgp_partials_extent W (gt_columns s) rows)) (allocation_cells pallocation))) /\
  (exists actions state,tm_run_native native s tm_print_tile A B rows kact grid' actions sg_initial state /\
    sg_finished s tm_print_tile rows grid' state) /\
  (forall actions state,tm_run_native native s tm_print_tile A B rows kact grid' actions sg_initial state ->
    (forall action next,~tm_step_native native s tm_print_tile A B rows kact grid' action state next) ->
    sg_finished s tm_print_tile rows grid' state /\ te_outputs_published_at params s A B rows kact word state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises grid W Conforming Responds
    original Selected BoundPlan Input Premises Normals given Given positions eplan s grid' cfg context memory.
  destruct (tmp_native_plan_facts _ _ _ _ _ _ _ _ _ Selected)
    as [actual [r [Origin [BitsIs [Recipe [Matches [ACovers [BCovers [Flag [PFlag [WidthIs [PartialsIs [Valid [EpilogueIs [RootIs [DotIs [RowIs [ColumnIs [_ [_ [a_extent [b_extent [c_extent [rows_upper [count_upper [AExtent [BExtent [CExtent [RowsSite [CountSite [ShapeIs [TileValid [GridPositive [GridIs [CountLimit Extents]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  assert (SameRecipe:given=r) by congruence;subst given.
  fold eplan s in ShapeIs,TileValid,Extents.
  destruct (tmp_check_recipe_sound _ _ _ Recipe) as [Decoded [_ SourceP]].
  destruct (tmp_source_recipe_sound _ _ _ _ _ _ _ SourceP) as [gemm [Split [GemmRecipe [StoreP [PPosition [NestChecked ViewChecked]]]]]].
  destruct (te_source_recipe_sound _ _ _ _ _ _ _ _ _ GemmRecipe)
    as [Described [Ids [Arith [Dims [Epilogue [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [ViewPositions [Views [TailChecked [RowsAt CountAt]]]]]]]]]]]]]]].
  set (syntax:=tmpr_syntax r) in *;set (ids:=tmpr_ids r) in *;set (arith:=tmpr_arith r) in *;
    set (d:=tmpr_dims r) in *;set (epilogue:=tmpr_epilogue r) in *;set (nest:=tmpr_nest r) in *;
    set (p:=tmpr_partials r) in *;set (ppos:=tmpr_partials_position r) in *;
    set (parameters:=decoded_function_parameters (tmpr_decoded r)) in *.
  set (form:=gm_form_of syntax) in *.
  repeat match goal with H:context [tmpr_positions r] |- _=>fold positions in H end;fold positions.
  destruct (te_source_checkb_sound _ _ _ _ _ _ Epilogue SourceChecked) as [Single FactsE].
  pose proof (gef_gemm _ _ _ _ _ _ FactsE) as FactsP.
  pose proof (gsf_columns_positive _ _ _ _ _ FactsP) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ FactsP)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ FactsP Unbatched))]. }
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold ge_views_checkb in TailChecked;apply Bool.andb_true_iff in TailChecked as [TailViews TailRead].
  unfold tmp_view_checkb in ViewChecked;repeat rewrite Bool.andb_true_iff in ViewChecked.
  destruct ViewChecked as [[PView PAt] PApart].
  unfold tmp_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:IndexIs;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  destruct (tmp_split_sound _ _ _ Split) as [root [first [BodyIs GemmIs]]].
  rewrite GemmIs in Kernel_shape;unfold wf_kernel in Kernel_shape.
  destruct (tmp_fold_last _ _ _ _ _ _ Kernel_shape) as [RootSame FirstSame].
  change (source_contract_index target=Index64) in IndexIs.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite IndexIs in Contract.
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
  { rewrite <-IndexIs;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite IndexIs,Body,BodyIs,RootSame,FirstSame in Run.
  rewrite SameParameters in Contract,ParameterEnvironment.
  (* The root split. *)
  pose proof (gsf_root _ _ _ _ _ FactsP) as Froot.
  destruct (tmp_two_nest_run _ _ _ _ _ _ _ _ _ _ _ ContextChecked (ge_root_constants_pure _ Froot)
    ltac:(do 5 eexists;reflexivity) Run) as [renv [mid [nest_fuel [Prefix [GemmRun NestRun]]]]];clear Run.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  destruct (gt_site_upper_member _ _ _ _ CountSite) as [CountMember CountUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBoundPlan.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan CountMember) as CountBoundPlan.
  rewrite SameParameters in RowsBoundPlan,CountBoundPlan.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBoundPlan) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountBoundPlan) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag,PFlag;apply wf_noalias_mask_selected in Flag,PFlag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment PView)
    as [pview [PBound [PElement [POffset PStrides]]]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  destruct (wf_position_from_sound _ _ _ _ PPosition) as [_ [p_type PViewAt]];rewrite Nat.sub_0_r in PViewAt.
  destruct (ParameterEnvironment _ _ _ PViewAt) as [p_binding [PValue PKnown]].
  rewrite PBound in PKnown;injection PKnown as <-.
  assert (PArgument:argument_view values ppos=Some pview) by (unfold argument_view;rewrite PValue;reflexivity).
  assert (PSeparated:view_allocation pview<>view_allocation output_view).
  { apply Bool.negb_true_iff in PApart;cbn [existsb app map] in PApart.
    assert (Ne:ppos<>gpos_c positions) by (intros E;rewrite E,Nat.eqb_refl in PApart;
      repeat rewrite Bool.orb_true_r in PApart;discriminate).
    exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Flag ParameterEnvironment Output
      (tmp_partials_read_view _ _ _ _ PView PPosition Ne) p _ pview (or_introl eq_refl) PBound eq_refl). }
  (* Source sizes. *)
  rewrite ShapeIs in Extents.
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ FactsP)
      RowsUpper CountUpper RowsRange CountRange).
  destruct (tmp_sizes_bound form d rows kact ltac:(lia) ltac:(lia) Sizes) as [SizeBound RowsBound].
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (ge_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context epilogue FactsE OutputView
    ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead (argument_environment arguments) (session_schema _ session) values
    entries output_view aview bview rows kact budget [] mid Contract Flag ParameterEnvironment Output ContextChecked Ha Hb
    RowsKnown ltac:(lia) CountKnown ltac:(lia) Sizes GemmRun)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  assert (MachineShape:s=gm_machine_shape form arith d GtMaskNone (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
  assert (OutputChain:forall A B r c,gt_output s A B k r c=gt_chain s A B k r c).
  { intros A B r' c;unfold gt_output;rewrite MachineShape;reflexivity. }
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
  (* The published C memory. *)
  set (A:=tc_view_words cfg context memory aview);set (B:=tc_view_words cfg context memory bview).
  set (word:=fun index acc=>ge_word (tmep_root eplan) (tmep_epilogue eplan) (tmep_dot eplan) (tmep_row eplan) (tmep_column eplan)
    (gt_columns s) (ge_event_load cfg context (argument_environment arguments) memory) (index/gt_columns s) (index mod gt_columns s) acc).
  set (published:=subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_chain s A B k (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (n*gt_columns s))
      (allocation_cells allocation))).
  assert (MidPublished:byte_memory_equiv mid published).
  { unfold published,word,eplan;rewrite RootIs,EpilogueIs,DotIs,RowIs,ColumnIs;fold syntax epilogue.
    rewrite Columns;erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold ge_source_payload;rewrite SourceWord,Columns;reflexivity. }
  (* P before nest 2. *)
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract PArgument) as [_ [_ [pallocation [PPresent _]]]].
  assert (PublishedP:published (view_allocation pview)=Some pallocation).
  { unfold published,subgroup_output_memory;rewrite replace_allocation_other by exact PSeparated;exact PPresent. }
  pose proof (MidPublished (view_allocation pview)) as MidP;rewrite PublishedP in MidP.
  destruct (mid (view_allocation pview)) as [A0|] eqn:MidPresent;[|contradiction].
  (* Nest 2. *)
  destruct (tmp_nest_checkb_sound _ _ _ _ _ _ _ NestChecked) as [Width [_ [_ [_ [Erased _]]]]].
  assert (Constant:forall id value,tc_constant_is (wf_root syntax) id Index value=true ->
    renv id=Some (ScalarBinding (make_bits Index64 Index value))).
  { intros id value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id Index) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ Froot Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ ContextChecked Froot Prefix _ _ _ Member Binding). }
  pose proof (tc_pure_keeps _ _ _ _ Prefix) as Kept.
  assert (NBound:(Z.of_nat (n*gmd_columns d+gmd_columns d)<2^62)%Z).
  { unfold n;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia;fold N;lia. }
  assert (NRows:(Z.of_nat n<2^62)%Z) by (unfold n;lia).
  assert (Hz:renv (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)))
    by exact (Constant _ _ (gsf_zero _ _ _ _ _ FactsP)).
  assert (Ho:renv (wf_one syntax)=Some (ScalarBinding (Bits Index 1)))
    by exact (Constant _ _ (gsf_one _ _ _ _ _ FactsP)).
  assert (Hr:renv (wf_rows syntax)=Some (ScalarBinding (Bits Index (Z.of_nat n)))).
  { rewrite (Kept _ _ RowsKnown);unfold n;rewrite Z2Nat.id by lia;reflexivity. }
  destruct (tmp_nest_run cfg context ContextChecked W (gmd_columns d) (gmd_columns d/W) (W/8) n eq_refl eq_refl Width
    NBound NRows (wf_zero syntax) (wf_one syntax) (wf_view syntax) p output_view pview
    (fun E=>PSeparated (eq_sym E)) mid PElement POffset PStrides A0 MidPresent nest (tmp_instruction_ids nest) nest_fuel renv
    [] final (wf_rows syntax) Erased Hz Ho Hr (Kept _ _ ViewBound) (Kept _ _ PBound) NestRun) as [NestFrame NestBytes].
  exists n,k,output_view,aview,bview,pview,(argument_environment arguments),allocation,pallocation,final.
  split;[rewrite SameParameters;exact ParameterEnvironment|].
  split;[exact RowsArgument|split;[exact CountArgument|split;[exact AArgument|split;[exact BArgument|split;[exact Output|]]]]].
  split;[exact PArgument|split;[exact PSeparated|split;[exact Execute|split;[exact Present|split;[exact PPresent|]]]]].
  cbv zeta;fold A B word published.
  split.
  - (* the source bytes *)
    intros id.
    specialize (NestBytes id).
    unfold subgroup_output_memory in NestBytes|-*.
    destruct (Nat.eq_dec id (view_allocation pview)) as [->|Ne].
    + rewrite replace_allocation_same in NestBytes|-*.
      destruct (final (view_allocation pview)) as [last|];[|contradiction].
      destruct NestBytes as [Header Cells];destruct MidP as [Header0 Cells0].
      split;[rewrite Header;exact Header0|].
      intros address;rewrite Cells;cbn [allocation_cells with_cells].
      rewrite (tmp_cells_ext _ _ _ _ Cells0).
      rewrite Columns;apply wf_reference_cells_ext.
      intros j _;unfold tmp_payload.
      rewrite (tmp_partials_word_ext W (gmd_columns d) (tc_view_words cfg context mid output_view)
        (tc_view_words cfg context published output_view)
        (fun i=>tmp_load_word_equiv cfg context mid published output_view (Z.of_nat i) MidPublished) j).
      reflexivity.
    + rewrite replace_allocation_other in NestBytes|-* by exact Ne.
      rewrite (NestFrame id Ne) in NestBytes|-*.
      pose proof (MidPublished id) as M.
      destruct (mid id),(published id);try contradiction;[|exact I].
      exact M.
  - (* the machine *)
    assert (Valid':forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (ShapeValid:tm_shape_validb s=true).
    { rewrite ShapeIs;unfold tm_shape_validb;cbn [gt_arith gt_mask].
      unfold te_single_formb in Single;fold arith;destruct arith;try discriminate;reflexivity. }
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap];unfold n;lia).
    assert (GridPos:(0<grid')%nat) by (unfold grid',eplan;rewrite GridIs;lia).
    assert (Limit:(k<=tm_free_kact_limit)%nat) by (unfold k;lia).
    rewrite IndexIs in Premises,Normals.
    pose proof (tm_premise_words_in_range cfg context memory values premises _ aview Premises (ACovers:tm_premise_coversb premises _=true) AArgument) as Ar.
    pose proof (tm_premise_words_in_range cfg context memory values premises _ bview Premises (BCovers:tm_premise_coversb premises _=true) BArgument) as Br.
    pose proof (tm_premise_words_normal cfg context memory values premises _ aview Normals (ACovers:tm_premise_coversb premises _=true) AArgument) as AN.
    pose proof (tm_premise_words_normal cfg context memory values premises _ bview Normals (BCovers:tm_premise_coversb premises _=true) BArgument) as BN.
    split.
    + destruct (tmf_finished_run_exists native s tm_print_tile _ _ n k grid' ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        Ar Br AN BN Limit sg_initial (tm_initial_inv native s tm_print_tile _ _ n k grid' TileValid RowsCap GridPos)) as [actions [state [Runs Finished]]].
      exists actions,state;split;[apply (tm_run_discharged native s tm_print_tile _ _ n k grid' Ar Br AN BN);exact Runs|exact Finished].
    + intros actions state Runs Maximal.
      apply (tm_run_discharged native s tm_print_tile _ _ n k grid' Ar Br AN BN) in Runs.
      pose proof (tm_run_inv_preserved native s tm_print_tile _ _ n k grid' TileValid RowsCap GridPos actions sg_initial state
        (tm_initial_inv native s tm_print_tile _ _ n k grid' TileValid RowsCap GridPos) Runs) as Inv.
      assert (Stuck:forall action next,~tm_step native s tm_print_tile (tc_view_words cfg context memory aview)
        (tc_view_words cfg context memory bview) n k grid' action state next).
      { intros action next Step;apply (Maximal action next);apply (tm_step_discharged native s tm_print_tile _ _ n k grid' Ar Br AN BN);exact Step. }
      pose proof (tmf_maximal_finished native s tm_print_tile _ _ n k grid' ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
        Ar Br AN BN Limit state Inv Stuck) as Done.
      split;[exact Done|].
      intros idx Idx r' c.
      destruct (tmf_finished_outputs_related_at params Admissible native s tm_print_tile _ _ n k grid' state Conforming ShapeValid TileValid RowsCap GridPos
        Ar Br AN BN Limit Inv Done idx Idx) as [v [Logged Related]].
      rewrite OutputChain in Related.
      exists v;split;[exact Logged|split;[exact Related|]].
      rewrite te_sg_log_word,ge_publish_lookup,<-te_sg_log_word,Logged;reflexivity.
Qed.

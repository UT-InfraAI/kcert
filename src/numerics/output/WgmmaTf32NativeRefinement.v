(** Native TF32 [wgmma] GEMM kernels (emit/WgmmaTf32GemmPrinter.v, #581, part
    of #560) refine the immutable admitted source numerically. For every
    caller accepted by the original contract:
    - the source run writes the declared single-TF32 chain of every active
      output (k ascending from [+0], one FP32 FMA of the two [tf32-rna/v1]
      words per K position) and nothing else;
    - with at least one active row, the machine instance of the caller
      ([wgg_shape], [wgg_a], [wgg_b]) has a valid shape and, for every
      1024-byte aligned shared base whose stage fits the 18-bit window, the
      printed plan ([wgg_plan]) has valid descriptors for every tile;
    - every run of the [wgmma] machine from the initial state, with that plan,
      publishes only active outputs, and each published word is the source
      word, or both are finite and within [wgg_output_budget] FP32 units of
      each other (the source chain's sequential budget plus the chained
      [wgmma] envelope).

    The device premise [wgmma_tf32_numerical_conformance params] is an
    explicit hypothesis, never an axiom; the theorem holds for every
    admissible profile, and [source_api_tf32_wgmma_refinement_documented]
    instantiates it at the documented-derived H100 parameters (not validated
    on a device). No progress premise exists for [wgmma], so unlike
    [source_api_split_tf32_refinement] the theorem states no finished run:
    it constrains every run, and shows that staged images exist for every
    step. The correspondence between the printed MLIR/PTX and the machine
    (staging, fences, [wgmma.commit_group]/[wait_group], barriers, the vote)
    remains the external printer and backend boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaTmaStaging.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** Every word a run publishes is an active output, related to its source word. *)
Definition wgg_outputs_related params gs (A B:nat->Z) rows kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,(row<rows)%nat /\ (col<gt_columns gs)%nat /\ index=(row*gt_columns gs+col)%nat /\
    tc_output_related (wgg_output_budget params (wgg_shape gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col)
      (gt_chain gs A B kact row col) word.

(** The machine part for one caller: [gs] is a single-TF32 GEMM shape without batches. *)
Theorem wgg_caller_machine_at : forall params,wg_profile_admissible params ->
  forall native gs grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0%nat -> (0<gt_columns gs)%nat -> (kact<=wg_depth_limit)%nat ->
  tc_words_valid A -> tc_words_valid B -> (0<rows)%nat ->
  wg_shape_validb (wgg_shape gs rows kact)=true /\
  (forall base tile,wgg_base_validb base=true -> wg_plan_validb (wgg_shape gs rows kact) (wgg_plan base) tile=true) /\
  (forall base actions state,
    wg_run native (wgg_shape gs rows kact) (wgg_plan base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
    wgg_outputs_related params gs A B rows kact state).
Proof.
  intros params Admissible native gs grid A B rows kact Conforming Arith Unbatched Columns Limit Av Bv Rows.
  pose proof (wgg_shape_valid gs rows kact Rows Columns Limit) as ShapeValid.
  split;[exact ShapeValid|split;[intros base tile Base;apply wgg_plan_valid,Base|]].
  intros base actions state Run index word In.
  destruct (wgg_initial_run_outputs_related_at params Admissible native _ _ grid _ _ actions state ShapeValid
    (wgg_a_valid gs A kact Av) (wgg_b_valid gs B kact Bv) Conforming Run index word In)
    as [row [col [Row [Col [Index Related]]]]].
  exists row,col;cbn [wgg_shape wg_rows wg_cols wg_output_index] in Row,Col,Index.
  split;[exact Row|split;[exact Col|split;[unfold wg_output_index in Index;cbn [wgg_shape wg_cols] in Index;exact Index|]]].
  rewrite wgg_source_value_chain in Related by assumption;exact Related.
Qed.

Theorem source_api_tf32_wgmma_refinement_at : forall params,wg_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wg_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wgp_shape plan in let grid:=wgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wg_shape_validb (wgg_shape gs rows kact)=true /\
    (forall base tile,wgg_base_validb base=true -> wg_plan_validb (wgg_shape gs rows kact) (wgg_plan base) tile=true) /\
    (forall base actions state,
      wg_run native (wgg_shape gs rows kact) (wgg_plan base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      wgg_outputs_related params gs A B rows kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected BoundPlan Input
    gs grid cfg context memory.
  destruct (wg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Block [GridPositive [GridIs [CountLimit Extents]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold gs in ShapeIs,Extents.
  destruct (wg_check_recipe_sound _ _ Recipe) as [GmRecipe Tf32].
  destruct (wg_recipe_tf32b_facts _ Tf32) as [ArithIs [MaskIs [FormAt [FormAb FormBatched]]]].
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
  pose proof (proj1 (gsf_batch_absent _ _ _ _ _ Facts FormBatched)) as BrowsZero.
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
  rewrite ShapeIs in Extents;unfold wg_recipe_shape in Extents.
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
  assert (MachineShape:gs=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (OutputChain:forall A B r c,gt_output gs A B k r c=gt_chain gs A B k r c).
  { intros A B r c;unfold gt_output;rewrite MachineShape;cbn [gt_mask gm_machine_shape];fold syntax in MaskIs;rewrite MaskIs;reflexivity. }
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_chain gs (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns gs) (index mod gt_columns gs)).
  { intros index;rewrite <-OutputChain,MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns gs=gmd_columns d) by (rewrite MachineShape;reflexivity).
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (GsArith:gt_arith gs=GtTf32) by (rewrite MachineShape;exact ArithIs).
    assert (GsUnbatched:gt_batch_rows (gt_operands gs)=0%nat) by (rewrite MachineShape;exact BrowsZero).
    assert (Limit:(k<=wg_depth_limit)%nat) by (unfold wg_kact_limit,wg_depth_limit in CountLimit;unfold k,wg_depth_limit;lia).
    exact (wgg_caller_machine_at params Admissible native gs grid _ _ n k Conforming GsArith GsUnbatched
      ltac:(rewrite Columns;exact ColumnsPositive) Limit (Valid aview) (Valid bview) Rows).
Qed.

(** The documented-derived H100 instance (#578): not validated on a device. *)
Theorem source_api_tf32_wgmma_refinement_documented : forall target (session:source_session target) bits sites source function plan
  values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  wg_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let gs:=wgp_shape plan in let grid:=wgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gs A B kact (index/gt_columns gs) (index mod gt_columns gs))) (seq 0 (rows*gt_columns gs))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    wg_shape_validb (wgg_shape gs rows kact)=true /\
    (forall base tile,wgg_base_validb base=true -> wg_plan_validb (wgg_shape gs rows kact) (wgg_plan base) tile=true) /\
    (forall base actions state,
      wg_run native (wgg_shape gs rows kact) (wgg_plan base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
      wgg_outputs_related wgmma_tf32_documented_parameters gs A B rows kact state)).
Proof. exact (source_api_tf32_wgmma_refinement_at _ wgmma_documented_machine_admissible). Qed.

(** ** TMA staging (#585)
    A selected plan with TMA staging prints the same [wgmma] group over the
    same descriptors ([wgg_plan]) and the same shape and grid, so the
    refinement theorems above cover it with their statements unchanged. What
    the staging adds is stated here: the tensor maps' global strides are
    16-byte multiples, the boxes whose inner dimension is K start at a
    16-byte aligned coordinate ([wgt_shift_aligned], #597), and for every
    step [st] of every tile the rounding
    pass writes the rounded box word at the descriptor address the machine
    reads, and that word is the machine's staged operand ([wg_a_word],
    [wg_b_word] of [wgg_shape], [wgg_a], [wgg_b]): the images [wg_staged]
    requires. The copy into the staging area, the mbarrier and the async
    proxy are printer details (analyses/wgmma/WgmmaTmaStaging.v). *)
Theorem source_api_tf32_wgmma_tma_staging : forall origin bits flags sites function plan,
  wg_native_plan_of origin bits flags sites function=Some plan -> wgp_tma plan=true ->
  let gs:=wgp_shape plan in
  ((4*Z.of_nat (gt_pitch gs)) mod 16=0)%Z /\ ((4*Z.of_nat (wg_tma_b_pitch gs)) mod 16=0)%Z /\
  (forall kact k0,(k0 mod 4=0)%nat -> ((Z.of_nat k0-Z.of_nat (wgg_pad kact)-Z.of_nat (wgt_shift kact)) mod 4=0)%Z) /\
  forall (A B:nat->Z) rows kact base tile st m n k,
    (0<=base)%Z -> (base mod 1024=0)%Z -> (m<64)%nat -> (n<wgg_tile_n)%nat -> (k<8)%nat -> (8*st+k<wgg_depth kact)%nat ->
    let h:=((st mod 4)/2)%nat in let kl:=(8*(st mod 2)+k)%nat in
    wg_k_address (wgg_a_descriptor base st) m k=(base+4*wgg_a_word_index m (16*h+kl))%Z /\
    wg_k_address (wgg_b_descriptor base st) n k=(base+4*wgg_b_word_index n (16*h+kl))%Z /\
    tf32_rna_word (wgt_tile_value A kact rows (gt_pitch gs) (Z.of_nat (8*st+k)-Z.of_nat (wgg_pad kact))
      (Z.of_nat (wg_tile_row (wgg_shape gs rows kact) tile+m)))=
      wg_a_word (wgg_shape gs rows kact) (wgg_a gs A kact) tile m (8*st+k) /\
    tf32_rna_word (wgt_b_tile_value gs B rows kact tile n (8*st+k))=
      wg_b_word (wgg_shape gs rows kact) (wgg_b gs B kact) tile n (8*st+k).
Proof.
  intros origin bits flags sites function plan Selected Tma gs.
  destruct (wg_tma_shape_facts _ (wg_native_plan_tma _ _ _ _ _ _ Selected Tma)) as [At [Ab [Unbatched [P Q]]]].
  split;[apply wgt_stride_aligned,P|split;[apply wgt_stride_aligned,Q|split;[intros kact k0 K0;apply (wgt_shift_aligned kact k0 K0)|]]].
  intros A B rows kact base tile st m n k B0 Bm M Nn K D h kl.
  destruct (wgt_a_staged_address base st m k B0 Bm M K) as [_ [_ [_ Ea]]].
  destruct (wgt_b_staged_address base st n k B0 Bm Nn K) as [_ [_ [_ Eb]]].
  split;[exact Ea|split;[exact Eb|split]].
  - apply wgt_a_value;assumption.
  - apply wgt_b_value;assumption.
Qed.

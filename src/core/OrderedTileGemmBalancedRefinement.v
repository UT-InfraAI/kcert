(** Native balanced-last-wave ordered FP32 tiled GEMM kernels
    (contraction.ordered_fp32_tiles_balanced) refine the immutable admitted
    source exactly. For every caller accepted by the original contract: the
    source run writes the declared k-ascending chain of every active output
    and nothing else; the balanced machine (spec/machine/OrderedTileGemmBalanced.v)
    has a finished run; and every maximal machine run is finished, publishes
    each active output exactly once with the source's own word, and publishes
    nothing else.

    The statement is that of [source_api_ordered_tile_gemm_refinement]; only
    the machine differs. No device premise is involved: every machine step is
    the source's own FP32 operation (one FMA, or a multiply then an add). *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileGemmBalanced.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns OrderedTileBalancedRuns GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileGemmBalancedPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.
Theorem source_api_ordered_tile_gemm_balanced_refinement : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  gb_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=gtp_shape (gbp_gemm plan) in let tile:=gtp_tile (gbp_gemm plan) in
  let tile2:=gbp_tile2 plan in let r1:=gbp_rows1 plan in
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
  (exists actions state,gb_run s tile tile2 r1 A B rows kact actions gt_initial state /\ gb_finished s tile tile2 r1 state) /\
  (forall actions state,gb_run s tile tile2 r1 A B rows kact actions gt_initial state ->
    (forall action next,~gb_machine_step s tile tile2 r1 A B rows kact action state next) ->
    gb_finished s tile tile2 r1 state /\
    gt_outputs_source s (fun index=>gt_output s A B kact (index/gt_columns s) (index mod gt_columns s)) A B rows kact state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s tile tile2 r1 cfg context memory.
  destruct (gb_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [tile_r [blocks [r1_r [tile2_r [Origin [Bits [Recipe [Requested [Matches [Flag [TileIs [BlocksIs [Tile2Is [R1Is [block [grid [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent [RowsSite [CountSite [ShapeIs [Valid [Print1 [Print2 [Layout1 [Layout2 [Block [Grid [Extents [_ _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;fold tile in TileIs;fold tile2 in Tile2Is;fold r1 in R1Is.
  rewrite <-TileIs,<-Tile2Is,<-R1Is in Valid;fold s in Valid.
  destruct (gm_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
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
  fold s in Extents;rewrite ShapeIs in Extents.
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
  assert (MachineShape:s=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  - (* the source bytes *)
    assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    destruct (gb_validb_facts _ _ _ _ Valid) as [G1 [G2 [Th [ANotT [ANotB [NotB [Unm Split]]]]]]].
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap];unfold n;lia).
    split.
    + exact (gb_finished_run_exists s tile tile2 r1 _ _ n k Th NotB RowsCap (Nat.lt_le_incl _ _ Split)).
    + intros actions state Runs Maximal.
      pose proof (gb_maximal_finished s tile tile2 r1 _ _ n k state Maximal) as Done.
      split;[exact Done|].
      pose proof (gb_finished_outputs_exact s tile tile2 r1 _ _ n k G1 G2 Th ANotT ANotB NotB Unm RowsCap (Nat.lt_le_incl _ _ Split)
        actions state Runs Done) as Exact.
      split;[exact Exact|].
      intros index Below.
      destruct Exact as [_ [_ Words]].
      assert (Positive:(0<gt_columns s)%nat) by (rewrite MachineShape;exact ColumnsPositive).
      pose proof (Nat.div_mod_eq index (gt_columns s)) as DivMod.
      assert (R:(index/gt_columns s<n)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
      pose proof (Words ((index/gt_columns s)%nat) ((index mod gt_columns s)%nat) R (Nat.mod_upper_bound index (gt_columns s) ltac:(lia))) as W.
      replace (index/gt_columns s*gt_columns s+index mod gt_columns s)%nat with index in W by lia.
      exact W.
Qed.

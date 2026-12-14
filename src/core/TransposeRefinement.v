(** Native tiled NCHW -> NHWC transpose kernels (#470) refine the immutable admitted source exactly. For every
    caller accepted by the original contract: the source run writes, to every output word below [rows*C], the
    input word at the transposed index and nothing else; the transpose machine has a finished run; and every
    maximal machine run is finished, publishes each output exactly once with the source's own word, and
    publishes nothing else.

    The source states the gather (bench/problems/kernelbench_conv_standard/nhwc.py, [transpose_source]): output
    row [r = b*P + p], column [c] is input word [(b*C + c)*P + p], or for the rounded form its [tf32-rna/v1]
    rounding ([tt_staged]; the identity on an unrounded shape). The machine publishes the same words; no device
    or numerical premise is involved. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32ConvContraction TransposeTiles.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.transpose Require Import TransposeSource TransposeRecipe TransposeRuns.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import TransposeTilesPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** The selected bound bounds every index the source computes. *)
Lemma tt_plan_sizes : forall s upper rows,tt_sizes_boundb s upper=true -> (0<=rows<upper)%Z -> tt_source_sizes s rows.
Proof.
  intros s upper rows Bound R.
  unfold tt_sizes_boundb in Bound;rewrite !tc_fast_z_spec in Bound;apply Z.ltb_lt in Bound.
  unfold tt_source_sizes.
  set (B:=Z.of_nat (tt_channels s*tt_pixels s)) in *;set (L:=Z.of_nat (tt_channels s)) in *.
  assert (B0:(0<=B)%Z) by (unfold B;lia);assert (L0:(0<=L)%Z) by (unfold L;lia).
  assert ((rows*B<=(upper-1)*B)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((rows*L<=(upper-1)*L)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.

Theorem source_api_transpose_refinement : forall target (session:source_session target) bits integers sites source function
  plan values entries,
  let original:=source_api_native_origin target session in
  tt_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=ttp_shape plan in let tp:=tl_tile (ttp_launch plan) in let grid:=tl_grid (ttp_launch plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let X:=tc_view_words cfg context memory xview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32 (tt_staged s X (tt_input_index s index)))
      (seq 0 (rows*tt_channels s)) (allocation_cells allocation))) /\
  (exists actions state,tt_run s tp rows grid (tt_staged s X) actions tg_initial state /\ tt_finished tp rows grid state) /\
  (forall actions state,tt_run s tp rows grid (tt_staged s X) actions tg_initial state ->
    (forall action next,~tt_machine_step s tp rows grid (tt_staged s X) action state next) ->
    tt_finished tp rows grid state /\ tt_outputs_source s rows (fun index=>tt_staged s X (tt_input_index s index)) state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s tp grid cfg context memory.
  destruct (tt_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Requested [Matches [Flag [ShapeIs [RangesChecked
      [block [gridz [input_extent [output_extent [Dimensions [Block [GridIs [InputExtent [OutputExtent Site]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  destruct (tt_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tt_source_recipe_sound _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [OutputPosition [RowsPosition [Views RowsAt]]]]]]]].
  set (syntax:=ttr_syntax recipe) in *;set (ids:=ttr_ids recipe) in *.
  fold s in ShapeIs;rewrite <-ShapeIs in *.
  pose proof (tt_source_checkb_sound _ _ _ SourceChecked) as Facts.
  assert (ShapeValid:tt_shape_validb s=true) by exact (ttf_shape _ _ _ Facts).
  unfold tt_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[InputView OutputView] ReadViews].
  unfold tt_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (ttr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tt_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered]
    InputI32] OutputI32] ItemsI32].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  apply Z.ltb_lt in SitePositive.
  rewrite <-ShapeIs in SizeBound.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member) as Bound.
  rewrite SameParameters in Bound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound) as [rows [RowsValue [RowsWellFormed [RowsRange UpperRange]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [binding [Binding RowsKnown]].
  rewrite RowsValue in Binding;injection Binding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (ttr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  pose proof (tt_plan_sizes s upper rows SizeBound ltac:(lia)) as Sizes.
  destruct (tt_source_kernel_bytes syntax ids s parameters (ttr_output_position recipe) cfg context Facts
    InputView OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session)
    values entries output_view xview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tt_channels s))=(n*tt_channels s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists n,output_view,xview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  { erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold tt_source_payload;rewrite (tt_source_word_index s cfg context _ _ index);reflexivity. }
  (* The machine. *)
  destruct (tt_requested_positive _ _ Requested) as [TileRows GridPos].
  fold tp in TileRows;fold grid in GridPos.
  split.
  - apply (tt_finished_run_exists s tp n grid);try assumption.
    apply tt_initial_inv;assumption.
  - intros actions state Runs Maximal.
    assert (Inv:tt_run_inv s tp n grid (tt_staged s (tc_view_words cfg context memory xview)) state).
    { eapply (tt_run_inv_preserved s tp n grid);try eassumption.
      apply tt_initial_inv;assumption. }
    assert (Done:tt_finished tp n grid state) by exact (tt_maximal_finished s tp n grid _ TileRows GridPos state Inv Maximal).
    split;[exact Done|].
    exact (tt_finished_outputs_source s tp n grid _ ShapeValid TileRows GridPos state Inv Done).
Qed.

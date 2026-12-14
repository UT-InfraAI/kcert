(** Native fused FP32 Winograd F(2x2, 3x3) kernels (#466) refine the immutable admitted source
    exactly. For every caller accepted by the original contract: the source run writes the declared
    word [wg_value] of every active output and nothing else; the Winograd machine has a finished
    run; and every maximal machine run is finished, publishes each active output exactly once with
    the source's own word, and publishes nothing else.

    The source states the algorithm (bench/problems/kernelbench_conv_transpose_common/winograd.py):
    every output computes the 16 transformed-domain FMA chains of its tile from +0 over the input
    channels in order, with the input, weight and output transforms in the written operation order.
    The machine publishes, per tile, the same word for every active output of the tile; no device
    premise is involved. The declared word is within the proved bound of the exact transposed
    convolution ([wg_value_error] in analyses/numerics/WinogradValueError.v, from
    spec/numerics/PolicyWinograd.v). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32ConvContraction WinogradConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.winograd Require Import WinogradTemplate WinogradFacts WinogradValues WinogradEvent WinogradKernel WinogradRecipe WinogradRuns.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import WinogradConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** A requested launch has a positive grid. *)
Lemma wq_requested_grid : forall integers launch,wq_requested integers=Some launch -> (0<wl_grid launch)%nat.
Proof.
  intros integers launch R;unfold wq_requested in R.
  destruct integers as [|tr [|gr [|grid rest]]];try discriminate;destruct rest;try discriminate.
  destruct (_ && _) eqn:Gate;[|discriminate];injection R as <-.
  repeat rewrite Bool.andb_true_iff in Gate;cbn [wl_grid].
  destruct Gate as [[[[[_ _] _] _] G0] _];apply Z.ltb_lt in G0;lia.
Qed.

(** The checked shape gives the source's shape ranges. *)
Lemma wq_ranges_sound : forall s,wg_shape_validb s=true -> wq_ranges_checkb s=true -> wg_ranges s.
Proof.
  intros s Valid Small.
  unfold wg_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[O I] Hh] Ww] Ph] Pw] PhH] PwW] Oh] Owp].
  apply Nat.ltb_lt in O,I,Hh,Ww,Oh,Owp;apply Nat.leb_le in Ph,Pw,PhH,PwW.
  unfold wq_ranges_checkb in Small;rewrite tc_fast_z_spec in Small;apply Z.ltb_lt in Small.
  assert (OWp:(0<wg_out_w s)%nat) by (unfold wg_out_w;lia).
  assert (OHp:(0<wg_out_h s)%nat) by (unfold wg_out_h;lia).
  constructor.
  - unfold wg_out_plane;repeat split;try lia;nia.
  - unfold wg_bound;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in Small;lia.
Qed.

(** The selected bound bounds every index the source computes. *)
Lemma wq_plan_sizes : forall s upper rows,wq_sizes_boundb s upper=true -> (0<=rows<upper)%Z -> wg_source_sizes s rows.
Proof.
  intros s upper rows Bound R.
  unfold wq_sizes_boundb in Bound;rewrite !tc_fast_z_spec in Bound;apply Z.ltb_lt in Bound.
  unfold wg_source_sizes,wg_bound;rewrite ?Nat2Z.inj_mul in *.
  set (B:=(Z.of_nat (wg_ic s)*Z.of_nat (wg_plane s))%Z) in *.
  set (L:=Z.of_nat (wg_out_plane s)) in *.
  assert (B0:(0<=B)%Z) by (unfold B;lia);assert (L0:(0<=L)%Z) by (unfold L;lia).
  assert ((rows*B<=(upper-1)*B)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((rows*L<=(upper-1)*L)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.

Theorem source_api_winograd_conv_refinement : forall target (session:source_session target) bits integers sites source function
  plan values entries,
  let original:=source_api_native_origin target session in
  wq_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=wqp_shape plan in let g:=wq_geometry (wqp_launch plan) in let grid:=wl_grid (wqp_launch plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let W:=tc_view_words cfg context memory wview in let X:=tc_view_words cfg context memory xview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32 (wg_value s W X index))
      (seq 0 (rows*wg_out_plane s)) (allocation_cells allocation))) /\
  (exists actions state,wg_run s g rows grid W X actions tg_initial state /\ wg_finished s g rows grid state) /\
  (forall actions state,wg_run s g rows grid W X actions tg_initial state ->
    (forall action next,~wg_machine_step s g rows grid W X action state next) ->
    wg_finished s g rows grid state /\ wg_outputs_source s rows (wg_value s W X) state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s g grid cfg context memory.
  destruct (wq_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Requested [Matches [Flag [ShapeIs [GeometryValid [RangesChecked
      [block [gridz [input_extent [weight_extent [output_extent [Dimensions [Block [GridIs [InputExtent [WeightExtent
      [OutputExtent Site]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold g in GeometryValid.
  destruct (wg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (wg_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      RowsAt]]]]]]]]].
  set (syntax:=wgr_syntax recipe) in *;set (ids:=wgr_ids recipe) in *.
  fold s in ShapeIs;rewrite <-ShapeIs in *.
  pose proof (wg_source_checkb_sound _ _ _ SourceChecked) as Facts.
  assert (ShapeValid:wg_shape_validb s=true) by exact (wsf_shape _ _ _ Facts).
  pose proof (wg_links_sound _ _ (wsf_links _ _ _ Facts)) as Links.
  pose proof (wq_ranges_sound s ShapeValid RangesChecked) as Ranges.
  unfold wg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[InputView WeightView] OutputView] ReadViews].
  unfold wg_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (wgr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold wq_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    InputI32] WeightI32] OutputI32] ItemsI32].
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
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WeightView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (wgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  pose proof (wq_plan_sizes s upper rows SizeBound ltac:(lia)) as Sizes.
  destruct (wg_source_kernel_bytes syntax ids s parameters (wgr_output_position recipe) cfg context Facts Links Ranges
    InputView WeightView OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session)
    values entries output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (wg_out_plane s))=(n*wg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists n,output_view,xview,wview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  { erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold wg_source_payload;rewrite (wg_source_word_value s cfg context _ _ _ index ShapeValid);reflexivity. }
  (* The machine. *)
  assert (GridPos:(0<grid)%nat).
  { unfold grid;exact (wq_requested_grid _ _ Requested). }
  split.
  - apply (wg_finished_run_exists s g n grid);try assumption.
    apply wg_initial_inv;assumption.
  - intros actions state Runs Maximal.
    assert (Inv:wg_run_inv s g n grid (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) state).
    { eapply (wg_run_inv_preserved s g n grid);try eassumption.
      apply wg_initial_inv;assumption. }
    assert (Done:wg_finished s g n grid state) by (eapply wg_maximal_finished;eassumption).
    split;[exact Done|].
    eapply wg_finished_outputs_source;eassumption.
Qed.

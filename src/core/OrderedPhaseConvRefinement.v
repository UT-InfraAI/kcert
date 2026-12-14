(** Native exact FP32 phase-convolution kernels (#453) refine the immutable admitted source
    exactly. For every caller accepted by the original contract: the source run writes the declared
    chain [xq_chain] of every active output and nothing else; the phase machine has a finished run;
    and every maximal machine run is finished, publishes each active output exactly once with the
    source's own word, and publishes nothing else.

    The source is the strict FP32 gather form of a grouped, strided, padded transposed
    convolution: every output applies the select-guarded FMA of each of its terms from +0 in source
    order, skipping the absent (zero-inserted or padded) terms. The machine contracts an output
    over the terms of its phase class only (the phase term map of #442); a term outside the class
    is absent, so the two chains are the same word for every value ([xq_phase_chain_source]). No
    device premise is involved: every machine step is the source's own FP32 FMA. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseBody.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape OrderedPhaseRuns OrderedPhaseTemplate OrderedPhaseFacts OrderedPhaseKernel OrderedPhaseRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedPhaseConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** A requested launch has a positive grid. *)
Lemma xq_requested_grid : forall integers launch,xq_requested integers=Some launch -> (0<xl_grid launch)%nat.
Proof.
  intros integers launch R;unfold xq_requested in R.
  destruct integers as [|mb [|c [|tr [|nt [|gr rest]]]]];try discriminate;destruct rest;try discriminate.
  destruct (_ && _) eqn:Gate;[|discriminate];injection R as <-.
  repeat rewrite Bool.andb_true_iff in Gate;cbn [xl_grid].
  destruct Gate as [[[[[[[[[_ _] _] _] _] _] _] _] G0] _];apply Z.ltb_lt in G0;lia.
Qed.

(** The selected bound bounds every index the source computes, and the window axes. *)
Lemma xq_plan_sizes : forall s upper rows,
  xq_sizes_boundb s upper=true -> (0<=rows<upper)%Z ->
  xq_source_sizes s rows /\ tq_axes_small (xq_group s) /\
  (Z.of_nat (tq_out_channels (xq_group s)*tq_terms (xq_group s))*Z.of_nat (tq_terms (xq_group s))<9223372036854775808)%Z.
Proof.
  intros s upper rows Bound R.
  unfold xq_sizes_boundb in Bound;rewrite !tc_fast_z_spec in Bound;apply Z.ltb_lt in Bound.
  unfold xq_source_sizes,tq_axes_small;rewrite ?Nat2Z.inj_mul in *.
  set (B:=(Z.of_nat (xq_ic s)*Z.of_nat (tq_plane (xq_group s)))%Z) in *.
  set (L:=Z.of_nat (tq_out_plane (xq_group s))) in *.
  assert (B0:(0<=B)%Z) by (unfold B;lia);assert (L0:(0<=L)%Z) by (unfold L;lia).
  assert ((rows*B<=(upper-1)*B)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((rows*L<=(upper-1)*L)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (0<=Z.of_nat (xq_oc s)*Z.of_nat (tq_terms (xq_group s)))%Z by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=Z.of_nat (xq_ocg s)*Z.of_nat (tq_taps (xq_group s)))%Z by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=Z.of_nat (tq_terms (xq_group s))*Z.of_nat (tq_plane (xq_group s)))%Z by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=Z.of_nat (xq_ocg s)*Z.of_nat (tq_terms (xq_group s))*Z.of_nat (tq_terms (xq_group s)))%Z
    by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
  assert (0<=rows*B)%Z by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=rows*L)%Z by (apply Z.mul_nonneg_nonneg;lia).
  unfold xq_ocg in *.
  split;[lia|split;[lia|lia]].
Qed.

Theorem source_api_ordered_phase_conv_refinement : forall target (session:source_session target) bits integers sites source function
  plan values entries,
  let original:=source_api_native_origin target session in
  xq_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=xqp_shape plan in let g:=xl_geometry (xqp_launch plan) in let grid:=xl_grid (xqp_launch plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let W:=tc_view_words cfg context memory wview in let X:=tc_view_words cfg context memory xview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (xq_chain s W X (index/xq_out_plane s) (index mod xq_out_plane s))) (seq 0 (rows*xq_out_plane s))
      (allocation_cells allocation))) /\
  (exists actions state,xq_run s g rows grid W X actions tg_initial state /\ xq_finished s g rows grid state) /\
  (forall actions state,xq_run s g rows grid W X actions tg_initial state ->
    (forall action next,~xq_machine_step s g rows grid W X action state next) ->
    xq_finished s g rows grid state /\
    xq_outputs_source s rows (fun index=>xq_chain s W X (index/xq_out_plane s) (index mod xq_out_plane s)) state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s g grid cfg context memory.
  destruct (xq_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Requested [Matches [Flag [ShapeIs [GeometryValid
      [block [gridz [input_extent [weight_extent [output_extent [Dimensions [Block [GridIs [InputExtent [WeightExtent
      [OutputExtent Site]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;fold g in GeometryValid.
  destruct (xq_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (xq_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      RowsAt]]]]]]]]].
  set (syntax:=xqr_syntax recipe) in *;set (ids:=xqr_ids recipe) in *.
  rewrite <-ShapeIs in *.
  pose proof (xq_source_checkb_sound _ _ _ SourceChecked) as Facts.
  assert (ShapeValid:xq_shape_validb s=true) by exact (xqf_shape _ _ _ Facts).
  unfold xq_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[InputView WeightView] OutputView] ReadViews].
  unfold xq_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (xqr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold xq_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered] _].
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
  assert (Output:argument_view values (xqr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  destruct (xq_plan_sizes s upper rows SizeBound ltac:(lia)) as [Sizes [Small Square]].
  destruct (xq_source_kernel_bytes syntax ids s parameters (xqr_output_position recipe) cfg context Facts Small
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tq_out_plane (xq_group s)))=(n*xq_out_plane s)%nat) by (unfold n,xq_out_plane;lia).
  rewrite Seq in Bytes.
  exists n,output_view,xview,wview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  { erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold xq_source_payload;rewrite (xq_source_word_value syntax ids s cfg context _ _ _ index Facts);reflexivity. }
  (* The machine. *)
  assert (GridPos:(0<grid)%nat).
  { unfold grid;exact (xq_requested_grid _ _ Requested). }
  split.
  - exact (xq_finished_run_exists s g n grid _ _ ShapeValid GeometryValid GridPos tg_initial (xq_initial_inv s g n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (xq_run_inv_preserved s g n grid _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (xq_initial_inv s g n grid _ _ GridPos) Runs) as Inv.
    assert (Done:xq_finished s g n grid state) by (eapply xq_maximal_finished;eassumption).
    split;[exact Done|].
    exact (xq_finished_outputs_source s g n grid _ _ ShapeValid GeometryValid GridPos state Inv Done).
Qed.

(** Native exact FP32 implicit-GEMM convolution kernels (#434) refine the
    immutable admitted source exactly. For every caller accepted by the
    original contract: the source run writes the declared convolution chain
    [oc_chain] of every active output and nothing else; the conv machine (the
    ordered GEMM machine over the weight and the implicit im2col operand) has
    a finished run; and every maximal machine run is finished, publishes each
    active output exactly once with the source's own word, and publishes
    nothing else.

    No device premise is involved: every machine step is the source's own
    FP32 FMA. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvMachine ConvSourceTemplate ConvSourceFacts ConvSourceKernel ConvRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

(** The conv kernel is printed only for a selected recipe. *)
Theorem oc_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  oc_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe tile blocks,origin=Some original /\ bits=64%Z /\ cs_check_recipe function=Some recipe /\
  gt_requested_tile integers=Some (tile,blocks) /\
  cs_origin_matchesb original recipe=true /\ nth (csr_output_position recipe) flags false=true /\
  gtp_tile (ocp_gemm plan)=tile /\ ocp_conv plan=csr_shape recipe /\
  exists block grid x_extent w_extent y_extent rows_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (csr_input_position recipe)=Some x_extent /\
  gt_parameter_extent function (csr_weight_position recipe)=Some w_extent /\
  gt_parameter_extent function (csr_output_position recipe)=Some y_extent /\
  gt_site_upper (csr_rows_position recipe) (wf_rows (csr_syntax recipe)) sites=Some rows_upper /\
  gtp_shape (ocp_gemm plan)=oc_gemm_shape (csr_shape recipe) (Z.to_nat (rows_upper-1)) /\
  gt_validb (gtp_shape (ocp_gemm plan)) tile=true /\
  block=tc_fast_z (gt_threads tile) /\ grid=tc_fast_z (gt_grid (gtp_shape (ocp_gemm plan)) tile) /\
  oc_extents_validb (csr_shape recipe) (rows_upper-1) x_extent w_extent y_extent=true.
Proof.
  intros origin bits integers flags sites function plan Selected;unfold oc_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (cs_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile integers) as [[tile blocks]|] eqn:Requested;[|discriminate].
  destruct (cs_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  unfold oc_plan_for_geometry in Selected.
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (csr_input_position _)) as [xe|] eqn:Xe;[|discriminate].
  destruct (gt_parameter_extent function (csr_weight_position _)) as [we|] eqn:We;[|discriminate].
  destruct (gt_parameter_extent function (csr_output_position _)) as [ye|] eqn:Ye;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Valid Print] Layout] Shared] Block] Grid] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe,tile,blocks;repeat split;try assumption;try reflexivity.
  exists block,grid,xe,we,ye,ru;repeat split;assumption.
Qed.

(** The selected extents bound every index the source computes. *)
Lemma oc_plan_sizes : forall cs rows_upper x_extent w_extent y_extent rows,
  oc_extents_validb cs (rows_upper-1) x_extent w_extent y_extent=true ->
  (0<=rows<rows_upper)%Z -> cs_source_sizes cs rows.
Proof.
  intros cs ru xe we ye rows Extents R.
  unfold oc_extents_validb in Extents;rewrite !tc_fast_z_spec in Extents;repeat rewrite Bool.andb_true_iff in Extents.
  destruct Extents as [[[[[[[[[_ _] _] _] _] _] _] _] R0] Sizes].
  apply Z.ltb_lt in Sizes.
  unfold cs_source_sizes;rewrite ?Nat2Z.inj_mul in *.
  set (B:=(Z.of_nat (oc_in_channels cs)*Z.of_nat (oc_plane cs))%Z) in *.
  set (L:=Z.of_nat (oc_out_plane cs)) in *.
  assert (B0:(0<=B)%Z) by (unfold B;lia);assert (L0:(0<=L)%Z) by (unfold L;lia).
  assert ((rows*B<=(ru-1)*B)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((rows*L<=(ru-1)*L)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.

(** The operands of a selected plan, by their source parameter positions. *)
Lemma oc_native_plan_fields : forall origin bits integers flags sites function plan,
  oc_native_plan_of origin bits integers flags sites function=Some plan ->
  exists recipe,cs_check_recipe function=Some recipe /\
  let parameters:=decoded_function_parameters (csr_decoded recipe) in
  gtp_a (ocp_gemm plan)=fst (nth (csr_weight_position recipe) parameters (0%nat,ScalarType Index)) /\
  gtp_b (ocp_gemm plan)=fst (nth (csr_input_position recipe) parameters (0%nat,ScalarType Index)) /\
  gtp_c (ocp_gemm plan)=fst (nth (csr_output_position recipe) parameters (0%nat,ScalarType Index)) /\
  gtp_rows (ocp_gemm plan)=fst (nth (csr_rows_position recipe) parameters (0%nat,ScalarType Index)).
Proof.
  intros origin bits integers flags sites function plan Selected;unfold oc_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (cs_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile integers) as [[tile blocks]|];[|discriminate].
  destruct (cs_origin_matchesb original recipe && _);[|discriminate].
  unfold oc_plan_for_geometry in Selected.
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (gt_parameter_extent function (csr_input_position _));[|discriminate].
  destruct (gt_parameter_extent function (csr_weight_position _));[|discriminate].
  destruct (gt_parameter_extent function (csr_output_position _));[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites);[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g;[|discriminate] end.
  injection Selected as <-.
  exists recipe;split;[reflexivity|];cbn;repeat split.
Qed.

(** [source_api_ordered_tile_conv_refinement] with the parameter positions of
    the four operands, and the caller's values at them, exposed. *)
Theorem oc_source_positioned : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  oc_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cs:=ocp_conv plan in let s:=gtp_shape (ocp_gemm plan) in let tile:=gtp_tile (ocp_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists px pw po pr tx tw ty rows output_view xview wview allocation final,
  let parameters:=subgroup_origin_parameters original in let gemm:=ocp_gemm plan in
  (nth_error parameters pw=Some (gtp_a gemm,tw) /\ nth_error values pw=Some (FloatingMemrefBinding Binary32 wview) /\
   nth_error parameters px=Some (gtp_b gemm,tx) /\ nth_error values px=Some (FloatingMemrefBinding Binary32 xview) /\
   nth_error parameters po=Some (gtp_c gemm,ty) /\ nth_error values po=Some (FloatingMemrefBinding Binary32 output_view) /\
   nth_error parameters pr=Some (gtp_rows gemm,ScalarType Index) /\ nth_error values pr=Some (ScalarBinding (Bits Index (Z.of_nat rows)))) /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let W:=tc_view_words cfg context memory wview in let X:=tc_view_words cfg context memory xview in
  s=oc_gemm_shape cs (gt_rows_cap s) /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (oc_chain cs W X (index/oc_out_plane cs) (index mod oc_out_plane cs))) (seq 0 (rows*oc_out_plane cs))
      (allocation_cells allocation))) /\
  (exists actions state,oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state /\ gt_finished s tile state) /\
  (forall actions state,oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state ->
    (forall action next,~oc_machine_step cs tile (gt_rows_cap s) W X rows action state next) ->
    gt_finished s tile state /\
    gt_outputs_source s (fun index=>oc_chain cs W X (index/oc_out_plane cs) (index mod oc_out_plane cs))
      W (oc_im2col cs X) rows (oc_terms cs) state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    cs s tile cfg context memory.
  destruct (oc_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [requested [blocks [Origin [Bits [Recipe [Requested [Matches [Flag [TileIs [ConvIs
      [block [grid [x_extent [w_extent [y_extent [rows_upper [Dimensions [XExtent [WExtent [YExtent
      [RowsSite [ShapeIs [Valid [Block [Grid Extents]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  destruct (oc_native_plan_fields _ _ _ _ _ _ _ Selected) as [recipe' [Recipe' Fields]].
  rewrite Recipe in Recipe';injection Recipe' as <-.
  cbv zeta in Fields;destruct Fields as [FA [FB [FC FR]]].
  fold s in ShapeIs,Valid;fold tile in TileIs;fold cs in ConvIs.
  destruct (cs_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (cs_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [ShapeOf [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition
      [Views RowsAt]]]]]]]]].
  set (syntax:=csr_syntax recipe) in *;set (ids:=csr_ids recipe) in *.
  rewrite <-ConvIs in *.
  pose proof (cs_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as ShapeFacts.
  pose proof (oc_out_plane_positive cs ShapeFacts) as OpPositive.
  pose proof (ocs_oc _ ShapeFacts) as OcPositive.
  unfold cs_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[XView WView] OutputView] ReadViews].
  unfold cs_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (csr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  rewrite SameParameters in RowsBound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment XView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (csr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  assert (Sizes:cs_source_sizes cs rows) by exact (oc_plan_sizes cs rows_upper x_extent w_extent y_extent rows Extents ltac:(lia)).
  destruct (cs_source_kernel_bytes syntax ids cs parameters (csr_output_position recipe) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view xview wview
    rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (oc_out_plane cs))=(n*oc_out_plane cs)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (Cap:gt_rows_cap s=Z.to_nat (rows_upper-1)) by (rewrite ShapeIs;reflexivity).
  (* The operand positions. *)
  destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [tx XAt]];rewrite Nat.sub_0_r in XAt.
  destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [tw WAt]];rewrite Nat.sub_0_r in WAt.
  destruct (ParameterEnvironment _ _ _ XAt) as [x_binding [XValue XKnown]].
  rewrite Hx in XKnown;injection XKnown as <-.
  destruct (ParameterEnvironment _ _ _ WAt) as [w_binding [WValue WKnown]].
  rewrite Hw in WKnown;injection WKnown as <-.
  rewrite (nth_error_nth _ _ _ WAt) in FA;rewrite (nth_error_nth _ _ _ XAt) in FB.
  rewrite (nth_error_nth _ _ _ ViewAt) in FC;rewrite (nth_error_nth _ _ _ RowsAt) in FR.
  cbn [fst] in FA,FB,FC,FR.
  exists (csr_input_position recipe),(csr_weight_position recipe),(csr_output_position recipe),(csr_rows_position recipe),tx,tw,out_type,
    n,output_view,xview,wview,allocation,final.
  cbv zeta.
  split.
  { rewrite SameParameters,FA,FB,FC,FR.
    split;[exact WAt|split;[exact WValue|split;[exact XAt|split;[exact XValue|split;[exact ViewAt|split;[exact ViewValue|split;[exact RowsAt|]]]]]]].
    replace (Z.of_nat n) with rows by (unfold n;lia);exact RowsValue. }
  split;[exact Execute|split;[exact Present|]].
  split;[rewrite Cap;exact ShapeIs|].
  split.
  - (* the source bytes *)
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold cs_source_payload;rewrite (cs_source_word_value syntax ids cs cfg context _ _ _ index Facts);reflexivity.
  - (* the machine *)
    pose proof (gt_validb_geometry _ _ Valid) as Geometry;rewrite <-TileIs in Geometry;fold tile in Geometry.
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite Cap;unfold n;lia).
    unfold oc_run,oc_machine_step;rewrite Cap,<-ShapeIs.
    split.
    + exact (gt_finished_run_exists s tile _ _ n (oc_terms cs) RowsCap).
    + intros actions state Runs Maximal.
      pose proof (gt_maximal_finished s tile _ _ n (oc_terms cs) state Maximal) as Done.
      split;[exact Done|].
      pose proof (gt_finished_outputs_exact s tile _ _ n (oc_terms cs) Geometry RowsCap actions state Runs Done) as Exact.
      split;[exact Exact|].
      intros index Below.
      destruct Exact as [_ [_ Words]].
      assert (Columns:gt_columns s=oc_out_plane cs) by (rewrite ShapeIs;reflexivity).
      rewrite Columns in Below,Words.
      pose proof (Nat.div_mod_eq index (oc_out_plane cs)) as Split.
      assert (R:(index/oc_out_plane cs<n)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
      pose proof (Words ((index/oc_out_plane cs)%nat) ((index mod oc_out_plane cs)%nat) R
        (Nat.mod_upper_bound index (oc_out_plane cs) ltac:(lia))) as Word.
      replace (index/oc_out_plane cs*oc_out_plane cs+index mod oc_out_plane cs)%nat with index in Word by lia.
      rewrite Word,ShapeIs,oc_gemm_output by (try apply Nat.mod_upper_bound;lia);reflexivity.
Qed.

Theorem source_api_ordered_tile_conv_refinement : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  oc_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cs:=ocp_conv plan in let s:=gtp_shape (ocp_gemm plan) in let tile:=gtp_tile (ocp_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let W:=tc_view_words cfg context memory wview in let X:=tc_view_words cfg context memory xview in
  s=oc_gemm_shape cs (gt_rows_cap s) /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (oc_chain cs W X (index/oc_out_plane cs) (index mod oc_out_plane cs))) (seq 0 (rows*oc_out_plane cs))
      (allocation_cells allocation))) /\
  (exists actions state,oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state /\ gt_finished s tile state) /\
  (forall actions state,oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state ->
    (forall action next,~oc_machine_step cs tile (gt_rows_cap s) W X rows action state next) ->
    gt_finished s tile state /\
    gt_outputs_source s (fun index=>oc_chain cs W X (index/oc_out_plane cs) (index mod oc_out_plane cs))
      W (oc_im2col cs X) rows (oc_terms cs) state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    cs s tile cfg context memory.
  destruct (oc_source_positioned target session bits integers sites source function plan values entries Selected BoundPlan Input)
    as [_ [_ [_ [_ [_ [_ [_ [rows [output_view [xview [wview [allocation [final [_ Facts]]]]]]]]]]]]]].
  exists rows,output_view,xview,wview,allocation,final;exact Facts.
Qed.

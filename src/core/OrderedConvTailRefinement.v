(** Native ordered FP32 implicit-GEMM convolution kernels with arbitrary
    checked affine [ScalarEpilogue] tails ([contraction.ordered_fp32_conv_tail])
    refine the immutable admitted source exactly (#1551 Phase 2 / M3).

    Also instantiates the shared [logged_anchor_spec] for BOTH:
    1. [ordered_tile_gemm_logged_anchor] (cross-check against ordered GEMM),
    2. [ordered_tile_conv_logged_anchor] (ordered implicit-GEMM conv),
    proving [source_api_ordered_conv_tail_refinement] via
    [logged_anchor_exact_publish] with ZERO device premises and ZERO axioms. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured
  NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments
  Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation
  OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation
  execution.IterationControl memory.NativeIndexBounds execution.StructuredEquality
  integer.SubgroupNativeOrigin integer.SubgroupCallerViews integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch
  WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord
  ScalarEpilogueSource LoggedAnchorTail.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns
  GemmEpilogueWord GemmLoggedTail.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvMachine ConvSourceTemplate
  ConvSourceFacts ConvSourceKernel ConvRecipe ConvTailTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan OrderedConvTailPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission OrderedConvTailText.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily
  SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement OrderedTileConvRefinement.
Import ListNotations.

(** ** 1. Cross-check: [logged_anchor_spec] instance for ordered tiled GEMM *)

Definition ordered_tile_gemm_logged_anchor
    (s : gt_shape) (tile : gt_tile) (A B : nat -> Z) (rows kact : nat)
    (Valid : gt_validb s tile = true)
    (RowsCap : (rows <= gt_rows_cap s)%nat)
    (ColsPos : (0 < gt_columns s)%nat)
    : logged_anchor_spec gt_state (nat * nat).
Proof.
  refine {|
    las_outputs := (rows * gt_columns s)%nat;
    las_source := fun idx => gt_output s A B kact (idx / gt_columns s) (idx mod gt_columns s);
    las_related := fun _ a b => a = b;
    las_run := fun actions st => gt_run s tile A B rows kact actions gt_initial st;
    las_step := gt_machine_step s tile A B rows kact;
    las_finished := gt_finished s tile;
    las_log := gt_log;
    las_exists := gt_finished_run_exists s tile A B rows kact RowsCap;
    las_maximal := _
  |}.
  intros actions st Hrun Hmax.
  pose proof (gt_validb_geometry _ _ Valid) as Geom.
  pose proof (gt_maximal_finished s tile A B rows kact st Hmax) as Done.
  destruct (gt_finished_outputs_exact s tile A B rows kact Geom RowsCap actions st Hrun Done)
    as [Hnd [Hbnd Hwords]].
  repeat split; try assumption.
  intros idx Hidx.
  pose proof (Nat.div_mod_eq idx (gt_columns s)) as Hdm.
  assert (Hr : (idx / gt_columns s < rows)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hc : (idx mod gt_columns s < gt_columns s)%nat) by (apply Nat.mod_upper_bound; lia).
  pose proof (Hwords (idx / gt_columns s)%nat (idx mod gt_columns s)%nat Hr Hc) as Hw.
  replace (idx / gt_columns s * gt_columns s + idx mod gt_columns s)%nat with idx in Hw by lia.
  exists (gt_output s A B kact (idx / gt_columns s) (idx mod gt_columns s)).
  split; [exact Hw | reflexivity].
Defined.

Theorem ge_epilogue_logged_cross_check :
  forall (s : gt_shape) (tile : gt_tile) (A B : nat -> Z) (rows kact : nat)
         (tail_word : nat -> Z -> Z)
         (Valid : gt_validb s tile = true)
         (RowsCap : (rows <= gt_rows_cap s)%nat)
         (ColsPos : (0 < gt_columns s)%nat),
    (exists actions state,
      gt_run s tile A B rows kact actions gt_initial state /\ gt_finished s tile state) /\
    (forall actions state,
      gt_run s tile A B rows kact actions gt_initial state ->
      (forall action next, ~ gt_machine_step s tile A B rows kact action state next) ->
      gt_finished s tile state /\
      let published := ge_publish_log tail_word (gt_log state) in
      NoDup (map fst published) /\
      (forall i w, In (i, w) published -> (i < rows * gt_columns s)%nat) /\
      forall i, (i < rows * gt_columns s)%nat ->
        gt_log_word published i =
          Some (tail_word i (gt_output s A B kact (i / gt_columns s) (i mod gt_columns s)))).
Proof.
  intros s tile A B rows kact tail_word Valid RowsCap ColsPos.
  exact (logged_anchor_exact_publish _ _
    (ordered_tile_gemm_logged_anchor s tile A B rows kact Valid RowsCap ColsPos)
    tail_word (fun _ _ _ H => H)).
Qed.

(** ** 2. [logged_anchor_spec] instance for ordered implicit-GEMM convolution *)

Definition ordered_tile_conv_logged_anchor
    (cs : oc_shape) (tile : gt_tile) (cap : nat) (W X : nat -> Z) (rows : nat)
    (ShapeFacts : oc_shape_facts cs)
    (Valid : gt_validb (oc_gemm_shape cs cap) tile = true)
    (RowsCap : (rows <= cap)%nat)
    : logged_anchor_spec gt_state (nat * nat).
Proof.
  refine {|
    las_outputs := (rows * oc_out_plane cs)%nat;
    las_source := fun idx => oc_chain cs W X (idx / oc_out_plane cs) (idx mod oc_out_plane cs);
    las_related := fun _ a b => a = b;
    las_run := fun actions st => oc_run cs tile cap W X rows actions gt_initial st;
    las_step := oc_machine_step cs tile cap W X rows;
    las_finished := gt_finished (oc_gemm_shape cs cap) tile;
    las_log := gt_log;
    las_exists := gt_finished_run_exists (oc_gemm_shape cs cap) tile W (oc_im2col cs X) rows (oc_terms cs) RowsCap;
    las_maximal := _
  |}.
  intros actions st Hrun Hmax.
  pose proof (gt_validb_geometry _ _ Valid) as Geom.
  pose proof (oc_out_plane_positive cs ShapeFacts) as OpPos.
  pose proof (ocs_oc cs ShapeFacts) as OcPos.
  pose proof (gt_maximal_finished (oc_gemm_shape cs cap) tile W (oc_im2col cs X) rows (oc_terms cs) st Hmax) as Done.
  destruct (gt_finished_outputs_exact (oc_gemm_shape cs cap) tile W (oc_im2col cs X) rows (oc_terms cs)
              Geom RowsCap actions st Hrun Done) as [Hnd [Hbnd Hwords]].
  cbn [gt_columns oc_gemm_shape] in Hbnd, Hwords.
  repeat split; try assumption.
  intros idx Hidx.
  pose proof (Nat.div_mod_eq idx (oc_out_plane cs)) as Hdm.
  assert (Hr : (idx / oc_out_plane cs < rows)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hc : (idx mod oc_out_plane cs < oc_out_plane cs)%nat) by (apply Nat.mod_upper_bound; lia).
  pose proof (Hwords (idx / oc_out_plane cs)%nat (idx mod oc_out_plane cs)%nat Hr Hc) as Hw.
  replace (idx / oc_out_plane cs * oc_out_plane cs + idx mod oc_out_plane cs)%nat with idx in Hw by lia.
  rewrite oc_gemm_output in Hw by lia.
  exists (oc_chain cs W X (idx / oc_out_plane cs) (idx mod oc_out_plane cs)).
  split; [exact Hw | reflexivity].
Defined.

(** ** 3. End-to-end refinement theorem for [contraction.ordered_fp32_conv_tail] *)

Theorem source_api_ordered_conv_tail_refinement :
  forall target (session : source_session target) bits integers sites source function plan
         values entries,
    let original := source_api_native_origin target session in
    oct_native_plan_of (Some original) bits integers
      (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
      sites function = Some plan ->
    contract_native_bound_plan Index64 (subgroup_origin_parameters original)
      (session_schema _ session) source = Some sites ->
    source_api_input_check target session
      (initial_source_stage _ _ _ _ (session_admission _ session)) values entries = true ->
    let cs := ocp_conv (octp_conv plan) in
    let s := gtp_shape (ocp_gemm (octp_conv plan)) in
    let tile := gtp_tile (ocp_gemm (octp_conv plan)) in
    let cfg := source_contract_memory target in
    let context := source_subgroup_context target in
    let memory := listed_memory entries in
    exists rows output_view xview wview env allocation final,
      parameter_environment (subgroup_origin_parameters original) values env /\
      source_api_execute target session
        (initial_source_stage _ _ _ _ (session_admission _ session)) values entries =
        Returned ([], final) /\
      listed_memory entries (view_allocation output_view) = Some allocation /\
      let W := tc_view_words cfg context memory wview in
      let X := tc_view_words cfg context memory xview in
      let tail_word := fun index acc =>
        ep_word_affine (octp_base plan) (octp_column plan) (config_hardware cfg)
          (octp_root plan) (octp_epilogue plan) (octp_dot plan)
          [(octp_column plan, (index mod oc_out_plane cs)%nat);
           (octp_row plan, (index / oc_out_plane cs)%nat);
           (octp_channel plan, ((index / oc_out_plane cs) mod oc_out_channels cs)%nat)]
          index (ct_env_load cfg context memory env) acc in
      s = oc_gemm_shape cs (gt_rows_cap s) /\
      byte_memory_equiv final
        (subgroup_output_memory memory (view_allocation output_view) allocation
          (warp_fold_reference_cells
            (fun index => encode_integer (config_byte_order cfg) Store32
              (tail_word index (oc_chain cs W X (index / oc_out_plane cs) (index mod oc_out_plane cs))))
            (seq 0 (rows * oc_out_plane cs))
            (allocation_cells allocation))) /\
      (exists actions state,
        oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state /\
        gt_finished s tile state) /\
      (forall actions state,
        oc_run cs tile (gt_rows_cap s) W X rows actions gt_initial state ->
        (forall action next, ~ oc_machine_step cs tile (gt_rows_cap s) W X rows action state next) ->
        gt_finished s tile state /\
        let published := ge_publish_log tail_word (gt_log state) in
        NoDup (map fst published) /\
        (forall i w, In (i, w) published -> (i < rows * oc_out_plane cs)%nat) /\
        forall index, (index < rows * oc_out_plane cs)%nat ->
          gt_log_word published index =
            Some (tail_word index
              (oc_chain cs W X (index / oc_out_plane cs) (index mod oc_out_plane cs)))).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    cs s tile cfg context memory.
  destruct (oct_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [requested [blocks [Origin [Bits [Recipe [Requested [Matches [Flag
       [Geom [EpIs [RootIs [BaseIs [DotIs [RowIs [ColIs [ChanIs [ResIs [ViewExts [ExtChk CanP]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  set (c := ctr_conv recipe) in *.
  unfold oc_plan_for_geometry in Geom.
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims; [|discriminate].
  destruct (gt_parameter_extent function (csr_input_position c)) as [x_extent|] eqn:Xe; [|discriminate].
  destruct (gt_parameter_extent function (csr_weight_position c)) as [w_extent|] eqn:We; [|discriminate].
  destruct (gt_parameter_extent function (csr_output_position c)) as [y_extent|] eqn:Ye; [|discriminate].
  destruct (gt_site_upper (csr_rows_position c) (wf_rows (csr_syntax c)) sites) as [rows_upper|] eqn:RowsSite; [|discriminate].
  match type of Geom with (if ?g then _ else _) = _ => destruct g eqn:Gate; [|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Valid Print] Layout] Shared] Block] Grid] Extents].
  injection Geom as Econv.
  assert (ConvIs : cs = csr_shape c) by (unfold cs; rewrite <- Econv; reflexivity).
  assert (ShapeIs : s = oc_gemm_shape (csr_shape c) (Z.to_nat (rows_upper - 1))) by (unfold s; rewrite <- Econv; reflexivity).
  assert (TileIs : tile = requested) by (unfold tile; rewrite <- Econv; reflexivity).
  destruct (ct_check_recipe_sound _ _ Recipe) as [Hpm [Hmh [Href [Hdec SourceRecipe]]]].
  fold c in Hpm, Hmh, Href, Hdec, SourceRecipe.
  destruct (ct_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [ShapeOf [EpSplit [TailCheck [InputPosition [WeightPosition [OutputPosition [RowsPosition
       [ViewPos [Views [EpViews RowsAt]]]]]]]]]]]].
  set (syntax := csr_syntax c) in *.
  set (ids := csr_ids c) in *.
  set (epilogue := ctr_epilogue recipe) in *.
  set (trailing := ctr_trailing recipe) in *.
  rewrite <- ConvIs in *.
  assert (Facts : cs_source_facts (ct_projection syntax ids) ids cs).
  { unfold ct_source_checkb in TailCheck; repeat rewrite Bool.andb_true_iff in TailCheck.
    destruct TailCheck as [[[[[[[BaseChk _] _] _] _] _] _] _].
    exact (cs_source_checkb_sound _ _ _ BaseChk). }
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as ShapeFacts.
  pose proof (oc_out_plane_positive cs ShapeFacts) as OpPositive.
  pose proof (ocs_oc cs ShapeFacts) as OcPositive.
  unfold cs_views_checkb in Views; repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[XView WView] OutputView] ReadViews].
  unfold ct_origin_matchesb, cs_origin_matchesb in Matches.
  fold c in Matches.
  destruct (subgroup_origin_index original) eqn:Index; [discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|]; [|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape; [|discriminate];
    injection Described as Same; subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target = Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run; unfold source_api_execute in Run; rewrite Input in Run.
  unfold source_api_run in Run; cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached; try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values = Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment : parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment; [exact Unique | exact Attached]. }
  assert (ContextChecked : check_execution_context Index64 (source_subgroup_context target) = Returned tt).
  { rewrite <- Index; apply serial_execution_context_checked; exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries) = Returned ([], final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index, Body, Kernel_shape in Run.
  pose proof ParameterEnvironment as OrigParamEnv.
  rewrite SameParameters in Contract, ParameterEnvironment.
  set (parameters := decoded_function_parameters (csr_decoded c)) in *.
  (* The caller bound on [rows]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  rewrite SameParameters in RowsBound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding; injection RowsBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag; apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment XView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]]; rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown; injection ViewKnown as <-.
  assert (Output : argument_view values (csr_output_position c) = Some output_view)
    by (unfold argument_view; rewrite ViewValue; reflexivity).
  assert (Sizes : cs_source_sizes cs rows)
    by exact (oc_plan_sizes cs rows_upper x_extent w_extent y_extent rows Extents ltac:(lia)).
  destruct (ct_source_kernel_bytes syntax ids cs epilogue trailing parameters (csr_output_position c) cfg context
    TailCheck EpSplit OutputView ReadViews EpViews (ex_intro _ out_type ViewAt)
    (argument_environment arguments) (session_schema _ session) values entries output_view xview wview
    rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n := Z.to_nat rows).
  assert (Seq : Z.to_nat (rows * Z.of_nat (oc_out_plane cs)) = (n * oc_out_plane cs)%nat) by (unfold n; lia).
  rewrite Seq in Bytes.
  assert (Cap : gt_rows_cap s = Z.to_nat (rows_upper - 1)) by (rewrite ShapeIs; reflexivity).
  exists n, output_view, xview, wview, (argument_environment arguments), allocation, final.
  split; [exact OrigParamEnv|].
  split; [exact Execute|].
  split; [exact Present|].
  cbv zeta.
  split; [rewrite Cap; exact ShapeIs|].
  split.
  - (* source bytes *)
    erewrite gt_reference_cells_ext; [exact Bytes|].
    intros index _; unfold ct_source_payload, ct_tail_word, ct_fixed_values.
    rewrite BaseIs, ColIs, RootIs, EpIs, DotIs, RowIs, ChanIs.
    rewrite (cs_source_word_value (ct_projection syntax ids) ids cs cfg context _ _ _ index Facts).
    reflexivity.
  - (* machine refinement via logged_anchor_exact_publish *)
    assert (RowsCap : (n <= gt_rows_cap s)%nat) by (rewrite Cap; unfold n; lia).
    rewrite <- TileIs in Valid; fold tile in Valid.
    rewrite <- Cap in Valid.
    pose proof (logged_anchor_exact_publish _ _
      (ordered_tile_conv_logged_anchor cs tile (gt_rows_cap s)
        (tc_view_words cfg context memory wview)
        (tc_view_words cfg context memory xview)
        n ShapeFacts Valid RowsCap)
      (fun index acc =>
        ep_word_affine (octp_base plan) (octp_column plan) (config_hardware cfg)
          (octp_root plan) (octp_epilogue plan) (octp_dot plan)
          [(octp_column plan, (index mod oc_out_plane cs)%nat);
           (octp_row plan, (index / oc_out_plane cs)%nat);
           (octp_channel plan, ((index / oc_out_plane cs) mod oc_out_channels cs)%nat)]
          index (ct_env_load cfg context memory (argument_environment arguments)) acc)
      (fun _ _ _ H => H)) as [Hex Hmax].
    cbn [las_run las_finished las_step las_log las_outputs las_source ordered_tile_conv_logged_anchor] in Hex, Hmax.
    rewrite <- Cap in ShapeIs.
    rewrite <- ShapeIs in Hex, Hmax.
    split; [exact Hex | exact Hmax].
Qed.

(** * Proved native emission of the FP32 convolution with a channel bias and scalar epilogue (#1700).

    For a handle of [contraction.ordered_fp32_conv_epilogue] whose native plan
    ([ce_native_plan_of], forms/ordered_conv_epilogue/ConvEpiloguePlan.v)
    passes the gate below, the emitter prints the ordered-tile-sync
    candidate ([ots_candidate_module], forms/ordered_tile_sync) with
    [ots_conv] set and the epilogue [ots_ep] of the plan's kind: the weight is
    the operand [A], the input, read through the im2col map, is the operand
    [B], and the bias is the read-only view [D], read at the channel
    [r mod OC] of each output row [r]. The leaky and the two hard-swish
    epilogues are graphs of [OtsEpGraph] whose word is the legacy recipe's
    word ([ces_ep_word]). The Mish epilogue (software [exp]) and every other
    handle get no text: the legacy emitter, emit/OrderedConvEpiloguePrinter.v,
    was deleted at the parity rule of docs/TRUST_BOUNDARY.md (#1701).

    The labels:
    - [CesProved]: the text is the generic print of the proved candidate;
    - [CesProvedHinted]: that text with one added [nvvm.minctasm] attribute
      ([occupancy_hinted_emission]), which the theorem does not cover;
    - [CesRefused]: no text.

    Main theorems: [ces_emit_proved_sound], [ces_emit_refused] and
    [tracked_ces_emit_sound]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Arith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes NormalizedTypes FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation NormalizedInvocation OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 execution.IterationFootprints memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin
 integer.SubgroupCallerViews integer.I32SubgroupMemory cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvMachine ConvSourceTemplate ConvSourceFacts ConvSourceKernel ConvRecipe
 ConvEpilogueRecipe ConvEpilogueKernel.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter SubgroupNativeAdmission OccupancyHint.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission LaunchRefinement.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass
 NumericalExecutionHandle.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsNormalized OtsLayout OtsStructured OtsCandidate OtsCallerFacts OtsBridge
 OtsStage OtsPass.
From Kcert.Forms.ordered_conv_epilogue Require Import ConvEpiloguePlan.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext TrackedExecutionHistory.
From Kcert.Core Require Import OrderedTileGemmRefinement OrderedTileConvRefinement OrderedTileConvEmission OrderedTileSyncEmission
 OrderedTileConvSyncEmission TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

(** ** The source run of a selected epilogue plan
    The analogue of [oc_source_positioned]: the caller's five operands at
    their source positions, and the source's final memory, in which every
    active output holds the epilogue word of its convolution chain and of
    the bias word of its channel. *)
Theorem ce_source_positioned : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  ce_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites
    (session_schema _ session) function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cs:=ocp_conv (cep_conv plan) in let s:=gtp_shape (ocp_gemm (cep_conv plan)) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists px pw pb po pr tx tw tb ty tr rows output_view xview wview bview allocation final,
  let parameters:=subgroup_origin_parameters original in let gemm:=ocp_gemm (cep_conv plan) in
  (nth_error parameters pw=Some (gtp_a gemm,tw) /\ nth_error values pw=Some (FloatingMemrefBinding Binary32 wview) /\
   nth_error parameters px=Some (gtp_b gemm,tx) /\ nth_error values px=Some (FloatingMemrefBinding Binary32 xview) /\
   nth_error parameters pb=Some (cep_bias_id plan,tb) /\ nth_error values pb=Some (FloatingMemrefBinding Binary32 bview) /\
   nth_error parameters po=Some (gtp_c gemm,ty) /\ nth_error values po=Some (FloatingMemrefBinding Binary32 output_view) /\
   nth_error parameters pr=Some (gtp_rows gemm,tr) /\ nth_error values pr=Some (ScalarBinding (Bits Index (Z.of_nat rows)))) /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let W:=tc_view_words cfg context memory wview in let X:=tc_view_words cfg context memory xview in
  let B:=tc_view_words cfg context memory bview in
  s=oc_gemm_shape cs (gt_rows_cap s) /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (ce_kind_word (cep_kind plan) (oc_chain cs W X (index/oc_out_plane cs)%nat (index mod oc_out_plane cs)%nat)
        (B ((index/oc_out_plane cs) mod oc_out_channels cs)%nat))) (seq 0 (rows*oc_out_plane cs)%nat)
      (allocation_cells allocation))).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    cs s cfg context memory.
  destruct (ce_native_plan_requires_full_recipe _ _ _ _ _ _ _ _ Selected)
    as [actual [decoded [recipe [requested [blocks [Origin [Bits [Ref [Requested [Matches [Flag [Geom [KindIs [BiasIs Extent]]]]]]]]]]]]]].
  injection Origin as <-.
  unfold ce_checked_reference in Ref.
  destruct (wf_parse_mapped function) as [mapped|]; [|discriminate].
  destruct (wf_mapped_headersb mapped); [|discriminate].
  destruct (wf_reference_function function mapped) as [reference|]; [|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded'|]; [|discriminate].
  destruct (ce_check_source _ _ _) as [recipe'|] eqn:Checked; [|discriminate].
  injection Ref as -> ->.
  pose proof (ce_check_source_positions _ _ _ _ Checked) as Positions; cbv zeta in Positions.
  destruct Positions as [Described [DotChecked [TailCode [Value [Literals [InputPosition [WeightPosition [OutputPosition
    [RowsPosition [Views [BiasView [BiasRead [NoAlias [bextent BiasFind]]]]]]]]]]]]]].
  set (syntax:=ces_syntax recipe) in *; set (ids:=ces_ids recipe) in *; set (tail:=ces_tail recipe) in *.
  unfold oc_plan_for_geometry in Geom.
  destruct (wf_launch_dimensions function) as [[block grid]|]; [|discriminate].
  destruct (gt_parameter_extent function (ces_input recipe)) as [x_extent|]; [|discriminate].
  destruct (gt_parameter_extent function (ces_weight recipe)) as [w_extent|]; [|discriminate].
  destruct (gt_parameter_extent function (ces_output recipe)) as [y_extent|]; [|discriminate].
  destruct (gt_site_upper (ces_rows recipe) (wf_rows syntax) sites) as [rows_upper|] eqn:RowsSite; [|discriminate].
  match type of Geom with (if ?g then _ else _)=_=>destruct g eqn:Gate; [|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Valid Print] Layout] Shared] BlockOk] GridOk] Extents].
  injection Geom as Econv.
  assert (ConvIs:cs=ces_shape recipe) by (unfold cs; rewrite <-Econv; reflexivity).
  assert (ShapeIs:s=oc_gemm_shape (ces_shape recipe) (Z.to_nat (rows_upper-1))) by (unfold s; rewrite <-Econv; reflexivity).
  set (parameters:=decoded_function_parameters decoded) in *.
  assert (FA:gtp_a (ocp_gemm (cep_conv plan))=fst (nth (ces_weight recipe) parameters (0%nat,ScalarType Index)))
    by (rewrite <-Econv; reflexivity).
  assert (FB:gtp_b (ocp_gemm (cep_conv plan))=fst (nth (ces_input recipe) parameters (0%nat,ScalarType Index)))
    by (rewrite <-Econv; reflexivity).
  assert (FC:gtp_c (ocp_gemm (cep_conv plan))=fst (nth (ces_output recipe) parameters (0%nat,ScalarType Index)))
    by (rewrite <-Econv; reflexivity).
  assert (FR:gtp_rows (ocp_gemm (cep_conv plan))=fst (nth (ces_rows recipe) parameters (0%nat,ScalarType Index)))
    by (rewrite <-Econv; reflexivity).
  pose proof (cs_source_checkb_sound _ _ _ DotChecked) as Facts.
  rewrite <-ConvIs in Facts, Extents.
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as ShapeFacts.
  pose proof (oc_out_plane_positive cs ShapeFacts) as OpPositive.
  pose proof (ocs_oc _ ShapeFacts) as OcPositive.
  unfold cs_views_checkb in Views; repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[XView WView] OutputView] ReadViews].
  destruct (ce_origin_matches_full _ _ Matches) as [Index [SameParameters Body]].
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|]; [|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape; [|discriminate]; injection Described as Same; subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run; unfold source_api_execute in Run; rewrite Input in Run.
  unfold source_api_run in Run; cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached; try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment; [exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index; apply serial_execution_context_checked; exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Body,Kernel_shape in Run.
  rewrite SameParameters in Contract,ParameterEnvironment.
  (* The caller bound on [rows]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  rewrite SameParameters in RowsBound.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (wf_position_from_sound _ _ _ _ RowsPosition) as [_ [tr RowsAt]]; rewrite Nat.sub_0_r in RowsAt.
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding; injection RowsBinding as <-.
  (* Views. *)
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment XView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment WView) as [wview [Hw _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BiasView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  change (wf_view (ce_dot_projection syntax)) with (wf_view syntax) in ViewBound, OutputView.
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]]; rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown; injection ViewKnown as <-.
  assert (Output:argument_view values (ces_output recipe)=Some output_view)
    by (unfold argument_view; rewrite ViewValue; reflexivity).
  assert (Sizes:cs_source_sizes cs rows) by exact (oc_plan_sizes cs rows_upper x_extent w_extent y_extent rows Extents ltac:(lia)).
  destruct (ce_source_kernel_bytes syntax ids cs tail parameters (ces_output recipe) cfg context Facts TailCode Value Literals
    OutputView ReadViews BiasRead (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session)
    values entries output_view xview wview bview rows budget [] final Contract NoAlias ParameterEnvironment Output ContextChecked
    Hx Hw Hb RowsKnown ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (oc_out_plane cs))=(n*oc_out_plane cs)%nat) by (unfold n; lia).
  rewrite Seq in Bytes.
  assert (Cap:gt_rows_cap s=Z.to_nat (rows_upper-1)) by (rewrite ShapeIs; reflexivity).
  (* The operand positions. *)
  destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [tx XAt]]; rewrite Nat.sub_0_r in XAt.
  destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [tw WAt]]; rewrite Nat.sub_0_r in WAt.
  destruct (find_iteration_view_sound _ _ _ _ _ BiasFind) as [tb [BAt _]].
  destruct (ParameterEnvironment _ _ _ XAt) as [x_binding [XValue XKnown]].
  rewrite Hx in XKnown; injection XKnown as <-.
  destruct (ParameterEnvironment _ _ _ WAt) as [w_binding [WValue WKnown]].
  rewrite Hw in WKnown; injection WKnown as <-.
  destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
  rewrite Hb in BKnown; injection BKnown as <-.
  rewrite (nth_error_nth _ _ _ WAt) in FA; rewrite (nth_error_nth _ _ _ XAt) in FB.
  rewrite (nth_error_nth _ _ _ ViewAt) in FC; rewrite (nth_error_nth _ _ _ RowsAt) in FR.
  cbn [fst] in FA,FB,FC,FR.
  exists (ces_input recipe),(ces_weight recipe),(ces_bias recipe),(ces_output recipe),(ces_rows recipe),tx,tw,tb,out_type,tr,
    n,output_view,xview,wview,bview,allocation,final.
  cbv zeta.
  split.
  { rewrite SameParameters,FA,FB,FC,FR,BiasIs.
    split; [exact WAt|split; [exact WValue|split; [exact XAt|split; [exact XValue|split; [exact BAt|split; [exact BValue|]]]]]].
    split; [exact ViewAt|split; [exact ViewValue|split; [exact RowsAt|]]].
    replace (Z.of_nat n) with rows by (unfold n; lia); exact RowsValue. }
  split; [exact Execute|split; [exact Present|]].
  split; [rewrite Cap; rewrite ConvIs; exact ShapeIs|].
  erewrite gt_reference_cells_ext; [exact Bytes|].
  intros index _; unfold ce_source_payload.
  rewrite (ce_source_word_value syntax ids cs tail cfg context _ _ _ _ index Facts), KindIs; reflexivity.
Qed.

(** ** The epilogue graphs
    Leaky: [(acc + bias) / divisor], then the product with [slope] where the
    quotient is not positive. Hard swish: the two orders of the clamped
    product of the checked recipe. *)
Definition ces_leaky_graph : list ote_op :=
  [OteBinary ComputeAdd OteAcc OteBias;
   OteBinary ComputeDivide (OteTmp 0) (OteLit 0);
   OteBinary ComputeMultiply (OteTmp 1) (OteLit 1);
   OteCompare FloatOrderedGreater (OteTmp 1) (OteLit 2);
   OteSelect 3 (OteTmp 1) (OteTmp 2)].
Definition ces_hardswish_graph (pattern:ch_pattern) : list ote_op :=
  match pattern with
  | ChReluHardSwish=>
    [OteBinary ComputeAdd OteAcc OteBias;
     OteCompare FloatOrderedLessEqual (OteTmp 0) (OteLit 0);
     OteSelect 1 (OteLit 0) (OteTmp 0);
     OteBinary ComputeAdd (OteTmp 2) (OteLit 1);
     OteBinary ComputeMultiply (OteTmp 3) (OteLit 2);
     OteCompare FloatOrderedGreater (OteLit 0) (OteTmp 4);
     OteSelect 5 (OteLit 0) (OteTmp 4);
     OteCompare FloatOrderedGreater (OteTmp 6) (OteLit 3);
     OteSelect 7 (OteLit 3) (OteTmp 6);
     OteBinary ComputeMultiply (OteTmp 2) (OteTmp 8)]
  | ChHardSwishRelu=>
    [OteBinary ComputeAdd OteAcc OteBias;
     OteBinary ComputeAdd (OteTmp 0) (OteLit 1);
     OteCompare FloatOrderedGreater (OteLit 0) (OteTmp 1);
     OteSelect 2 (OteLit 0) (OteTmp 1);
     OteCompare FloatOrderedGreater (OteTmp 3) (OteLit 3);
     OteSelect 4 (OteLit 3) (OteTmp 3);
     OteBinary ComputeMultiply (OteTmp 0) (OteTmp 5);
     OteBinary ComputeMultiply (OteTmp 6) (OteLit 2);
     OteCompare FloatOrderedLessEqual (OteTmp 7) (OteLit 0);
     OteSelect 8 (OteLit 0) (OteTmp 7)]
  end.

(** The epilogue of a recipe kind over a bias view of [extent] words. *)
Definition ces_ep_of (kind:ce_kind) (extent:Z) : option ots_ep_plan :=
  match kind with
  | CeLeaky literals=>Some {| ote_graph:=ces_leaky_graph; ote_lits:=[ce_divisor literals; ce_slope literals; 0%Z];
      ote_bias_extent:=extent |}
  | CeHardSwish pattern=>Some {| ote_graph:=ces_hardswish_graph pattern; ote_lits:=[0%Z; ch_three; ch_sixth; ch_upper pattern];
      ote_bias_extent:=extent |}
  | CeMish _=>None end.

(** The graph's word is the recipe's word. *)
Theorem ces_ep_word : forall kind extent ep,
  ces_ep_of kind extent=Some ep -> forall acc bias, ote_word ep acc bias=ce_kind_word kind acc bias.
Proof.
  intros [literals|[|]|literals] extent ep Of acc bias; cbn [ces_ep_of] in Of; try discriminate; injection Of as <-;
    unfold ote_word; cbn; unfold ce_word, ch_word, ch_relu, ch_clamp, ch_compare, ote_compare.
  - destruct (floating_compute_compare _ _ _ _) as [[|]|]; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The candidate plan
    The callers are [(input, weight, bias, output, rows)], parameters [0 .. 4]. *)
Definition ces_plan_of_print_plan (selector:kernel_selector) (limit:nat) (plan:ce_print_plan) (ep:ots_ep_plan) : ots_plan :=
  let gemm:=ocp_gemm (cep_conv plan) in
  {| ots_shape:=gtp_shape gemm; ots_tile:=ocs_tile limit (ocp_conv (cep_conv plan)) (gtp_shape gemm) (gtp_tile gemm);
     ots_a_extent:=gtp_a_extent gemm; ots_b_extent:=gtp_b_extent gemm; ots_c_extent:=gtp_c_extent gemm;
     ots_symbol:=selector_function selector; ots_module:=selector_module selector;
     ots_wide:=false; ots_late:=true; ots_conv:=Some (ocp_conv (cep_conv plan)); ots_ep:=Some ep |}.

Definition ces_positionsb (plan:ce_print_plan) :=
  let gemm:=ocp_gemm (cep_conv plan) in
  Nat.eqb (gtp_b gemm) 0 && Nat.eqb (gtp_a gemm) 1 && Nat.eqb (cep_bias_id plan) 2 && Nat.eqb (gtp_c gemm) 3 &&
  Nat.eqb (gtp_rows gemm) 4.
Definition ces_emit_gateb (selector:kernel_selector) (limit:nat) (plan:ce_print_plan) (ep:ots_ep_plan) :=
  ces_positionsb plan && ocs_coveredb (ocp_conv (cep_conv plan)) && ots_ep_checkb ep &&
  ots_gateb (ces_plan_of_print_plan selector limit plan ep) limit.
Lemma ces_emit_gate_parts : forall selector limit plan ep, ces_emit_gateb selector limit plan ep=true ->
  ces_positionsb plan=true /\ ots_ep_checkb ep=true.
Proof. intros selector limit plan ep Gate; unfold ces_emit_gateb in Gate; rewrite !Bool.andb_true_iff in Gate; tauto. Qed.

Lemma ces_plan_ep_on : forall selector limit plan ep, ots_ep_checkb ep=true ->
  ots_ep_on (ces_plan_of_print_plan selector limit plan ep)=Some (ep,ocp_conv (cep_conv plan)).
Proof. intros selector limit plan ep Checked; unfold ots_ep_on; cbn [ces_plan_of_print_plan ots_ep ots_conv]; rewrite Checked; reflexivity. Qed.

(** ** The native plan, as the deleted legacy epilogue path computed it *)
Definition ces_native_print_plan target session (handle:source_handle target session) (include_noalias:bool) (integers:list Z)
  : option ce_print_plan :=
  let schema:=session_schema _ session in let source:=stage_source _ _ _ _ _ handle in
  let parameters:=ots_emit_parameters target session handle in
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan (source_contract_index target) parameters schema source,
    contract_native_alignment_plan parameters schema source with
  | Some sites,Some _=>match gt_module_function source with
    | Some function=>ce_native_plan_of (Some (source_api_native_origin target session)) (ots_emit_bits target) integers
        (ots_emit_flags target session handle include_noalias) sites schema function
    | None=>None end
  | _,_=>None end else None.

(** ** The source obligation for the handle's stage *)
Theorem ces_handle_source_form_of : forall target session (handle:source_handle target session) include_noalias integers plan ep
  selector limit,
  ces_native_print_plan target session handle include_noalias integers=Some plan ->
  ces_ep_of (cep_kind plan) (cep_bias_extent plan)=Some ep ->
  ces_positionsb plan=true -> ots_ep_checkb ep=true ->
  source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)=ots_signature (ces_plan_of_print_plan selector limit plan ep) ->
  ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) (ces_plan_of_print_plan selector limit plan ep).
Proof.
  intros target session handle include_noalias integers plan ep selector limit Native EpOf Positions Checked Parameters.
  pose proof (ces_plan_ep_on selector limit plan ep Checked) as On.
  set (P:=ces_plan_of_print_plan selector limit plan ep) in *.
  unfold ces_native_print_plan in Native; cbv zeta in Native.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:BoundPlan; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _); [|discriminate].
  destruct (gt_module_function _) as [function|]; [|discriminate].
  set (original:=source_api_native_origin target session) in *.
  destruct (ce_native_plan_requires_full_recipe _ _ _ _ _ _ _ _ Native)
    as [actual [decoded [recipe [requested [blocks [Origin [_ [Ref [_ [Matches [Flag [Geom _]]]]]]]]]]]].
  injection Origin as Same; rewrite <-Same in Matches.
  destruct (ce_origin_matches_full _ _ Matches) as [Index0 _].
  assert (IndexIs:source_contract_index target=Index64) by exact Index0.
  assert (Flags:ots_emit_flags target session handle include_noalias=
    native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)).
  { unfold ots_emit_flags in Flag |- *; destruct include_noalias.
    - unfold ots_emit_parameters; rewrite <-(stage_parameters _ _ _ _ _ handle); reflexivity.
    - exfalso; rewrite ots_map_false_nth in Flag; discriminate. }
  rewrite Flags in Native.
  rewrite IndexIs in BoundPlan; unfold ots_emit_parameters in BoundPlan; rewrite <-(stage_parameters _ _ _ _ _ handle) in BoundPlan.
  (* The convolution of the plan. *)
  unfold ce_checked_reference in Ref.
  destruct (wf_parse_mapped function) as [mapped|]; [|discriminate].
  destruct (wf_mapped_headersb mapped); [|discriminate].
  destruct (wf_reference_function function mapped) as [reference|]; [|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded'|]; [|discriminate].
  destruct (ce_check_source _ _ _) as [recipe'|] eqn:Recipe; [|discriminate].
  injection Ref as -> ->.
  pose proof (ce_check_source_positions _ _ _ _ Recipe) as Facts0; cbv zeta in Facts0.
  destruct Facts0 as [_ [DotChecked _]].
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ (cs_source_checkb_sound _ _ _ DotChecked))) as ShapeFacts.
  assert (ConvIs:ocp_conv (cep_conv plan)=ces_shape recipe).
  { unfold oc_plan_for_geometry in Geom.
    destruct (wf_launch_dimensions function) as [[block grid]|]; [|discriminate].
    destruct (gt_parameter_extent function _); [|discriminate].
    destruct (gt_parameter_extent function _); [|discriminate].
    destruct (gt_parameter_extent function _); [|discriminate].
    destruct (gt_site_upper _ _ sites); [|discriminate].
    match type of Geom with (if ?g then _ else _)=_=>destruct g; [|discriminate] end.
    injection Geom as <-; reflexivity. }
  rewrite <-ConvIs in ShapeFacts.
  intros values entries memory va vb vc vd alloc_c rows kact spare Caller Values Counted Found Outcome.
  assert (Caller0:source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) (serial_input values entries)).
  { apply (proj2 (source_stage_same_signature _ _ _ _ _ _ _ (stage_parameters _ _ _ _ _ handle) _)); exact Caller. }
  pose proof (stage_refinement _ _ _ _ _ handle _ _ Caller0 Outcome) as Outcome0.
  pose proof Caller0 as [values' [entries' [SameInput [Contract Global]]]].
  injection SameInput as <- <-.
  assert (Input:source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true).
  { unfold source_api_input_check; apply Bool.andb_true_iff; split; [apply check_input_contract_spec; exact Contract|exact Global]. }
  pose proof (ce_source_positioned target session (ots_emit_bits target) integers sites (stage_source _ _ _ _ _ handle) function plan
    values entries Native BoundPlan Input) as Positioned; cbv zeta in Positioned.
  destruct Positioned as [px [pw [pb [po [pr [tx [tw [tb [ty [tr [rows' [output_view [xview [wview [bview [allocation [final [[PW [VW [PX [VX [PB [VB [PO [VO [PR VR]]]]]]]]] [Execute [Present [ShapeIs Bytes]]]]]]]]]]]]]]]]]]]]].
  (* The operands are at the candidate's positions. *)
  pose proof Positions as Pos; unfold ces_positionsb in Pos; cbv zeta in Pos; rewrite !Bool.andb_true_iff, !Nat.eqb_eq in Pos.
  destruct Pos as [[[[B0 A1] D2] C3] R4].
  change (subgroup_origin_parameters (source_api_native_origin target session)) with (checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))
    in PW, PX, PB, PO, PR.
  rewrite (stage_parameters _ _ _ _ _ handle) in PW, PX, PB, PO, PR.
  change (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    with (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) in PW, PX, PB, PO, PR.
  rewrite Parameters in PW, PX, PB, PO, PR.
  apply ots_signature_position in PW, PX, PB, PO, PR.
  rewrite A1 in PW; rewrite B0 in PX; rewrite D2 in PB; rewrite C3 in PO; rewrite R4 in PR; subst pw px pb po pr.
  assert (ValuesAt:ots_values P va vb vc vd rows kact spare=
    [FloatingMemrefBinding Binary32 vb; FloatingMemrefBinding Binary32 va; FloatingMemrefBinding Binary32 vd;
     FloatingMemrefBinding Binary32 vc; ScalarBinding (Bits Index (Z.of_nat rows))]).
  { unfold ots_values; rewrite On; reflexivity. }
  rewrite Values, ValuesAt in VW, VX, VB, VO, VR; cbn in VW, VX, VB, VO, VR.
  injection VW as VW; injection VX as VX; injection VB as VB; injection VO as VO; injection VR as VR.
  apply Nat2Z.inj in VR; subst wview xview bview output_view rows'.
  cbn [ots_count_ok P ces_plan_of_print_plan ots_conv] in Counted; subst kact.
  rewrite Found in Present; injection Present as <-.
  (* The serial source is deterministic. *)
  pose proof Execute as Run; unfold source_api_execute in Run; rewrite Input in Run.
  unfold source_api_run in Run; cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached; try discriminate.
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ (session_admission _ session) _ _ _ _ _ _
    Contract Global Attached Run Outcome0) as Same_memory.
  unfold ots_core_form, ots_ep_apply; rewrite On.
  assert (Columns:gt_columns (ots_shape P)=oc_out_plane (ocp_conv (cep_conv plan))) by (cbn [P ces_plan_of_print_plan ots_shape]; rewrite ShapeIs; reflexivity).
  rewrite Columns.
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Same_memory|].
  eapply byte_memory_equiv_trans; [apply caller_result_equiv; exact Bytes|].
  eapply byte_memory_equiv_trans; [apply ots_caller_result_output; [reflexivity|exact Found]|].
  erewrite gt_reference_cells_ext; [apply byte_memory_equiv_refl|].
  intros index _; cbv beta; f_equal.
  rewrite (ces_ep_word _ _ _ EpOf); f_equal.
  cbn [P ces_plan_of_print_plan ots_shape].
  rewrite <-(oc_gemm_output (ocp_conv (cep_conv plan)) (gt_rows_cap (gtp_shape (ocp_gemm (cep_conv plan))))), <-ShapeIs
    by first [exact (ocs_oc _ ShapeFacts)|apply Nat.mod_upper_bound; pose proof (oc_out_plane_positive _ ShapeFacts); lia].
  apply ots_gt_output_ext; intros k _; [reflexivity|symmetry; apply ots_b_operand_conv; reflexivity].
Qed.

Definition ces_handle_source_form target session (handle:source_handle target session) include_noalias integers plan ep
  (Native:ces_native_print_plan target session handle include_noalias integers=Some plan)
  (EpOf:ces_ep_of (cep_kind plan) (cep_bias_extent plan)=Some ep)
  (Positions:ces_positionsb plan=true) (Checked:ots_ep_checkb ep=true)
  : option (ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
      (stage_checked _ _ _ _ _ handle) (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep)) :=
  match ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep)) as same
    return (ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep))=same -> option _) with
  | true=>fun Same=>Some (ces_handle_source_form_of target session handle include_noalias integers plan ep _ _ Native EpOf Positions
      Checked (proj1 (ots_parameters_equalb_spec _ _) Same))
  | false=>fun _=>None end eq_refl.

(** ** The step the emitter checks, with the plan's occupancy hint *)
Definition ces_handle_step target session (handle:source_handle target session) include_noalias integers
  : option (@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) *
      option Z) :=
  match ces_native_print_plan target session handle include_noalias integers as native
    return (ces_native_print_plan target session handle include_noalias integers=native -> option (_ * option Z))
  with
  | Some plan=>fun Native=>
    match ces_ep_of (cep_kind plan) (cep_bias_extent plan) as found
      return (ces_ep_of (cep_kind plan) (cep_bias_extent plan)=found -> option (_ * option Z))
    with
    | Some ep=>fun EpOf=>
      match ces_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan ep as gate
        return (ces_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan ep=gate -> option (_ * option Z))
      with
      | true=>fun Gate=>
        match prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
          (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep) (ots_emit_limit target session)
          (ces_handle_source_form target session handle include_noalias integers plan ep Native EpOf
            (proj1 (ces_emit_gate_parts _ _ _ _ Gate)) (proj2 (ces_emit_gate_parts _ _ _ _ Gate))) with
        | Some step=>Some (step,ocs_hint (ocp_conv (cep_conv plan)) (gtp_tile (ocp_gemm (cep_conv plan))) (gtp_blocks (ocp_gemm (cep_conv plan))))
        | None=>None end
      | false=>fun _=>None end eq_refl
    | None=>fun _=>None end eq_refl
  | None=>fun _=>None end eq_refl.

(** ** The dispatching emitter *)
Inductive ces_emit_label := CesProved | CesProvedHinted | CesRefused.

Definition ces_emit_proved target session (handle:source_handle target session) include_noalias integers
  : option (ces_emit_label * string) :=
  match ces_handle_step target session handle include_noalias integers with
  | Some (step,hint)=>match ots_emit_candidate target session handle include_noalias (exact_execution_source _ _ step) with
    | Some text=>match hint with
      | None=>Some (CesProved,text)
      | Some blocks=>match occupancy_hinted_emission blocks text with
        | Some hinted=>Some (CesProvedHinted,hinted)
        | None=>None end end
    | None=>None end
  | None=>None end.

Definition source_api_emit_native_bounds_conv_epilogue_ots target session (handle:source_handle target session) include_noalias
  (integers:list Z) : ces_emit_label * option string :=
  match ces_emit_proved target session handle include_noalias integers with
  | Some (label,text)=>(label,Some text)
  | None=>(CesRefused,None) end.

Definition ces_label_text (label:ces_emit_label) (printed text:string) : Prop :=
  match label with
  | CesProved=>text=printed
  | CesProvedHinted=>exists blocks,occupancy_hinted_emission blocks printed=Some text
  | CesRefused=>False end.

(** ** Headline theorems *)
Lemma ces_handle_step_some : forall target session (handle:source_handle target session) include_noalias integers step hint,
  ces_handle_step target session handle include_noalias integers=Some (step,hint) ->
  exists plan ep source_form,
    ces_native_print_plan target session handle include_noalias integers=Some plan /\
    ces_ep_of (cep_kind plan) (cep_bias_extent plan)=Some ep /\
    ces_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan ep=true /\
    prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
      (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep) (ots_emit_limit target session)
      source_form=Some step.
Proof.
  intros target session handle include_noalias integers step hint Step; unfold ces_handle_step in Step.
  apply ots_dependent_option_some in Step as [[plan [Native Step]]|[_ Step]]; [|discriminate].
  apply ots_dependent_option_some in Step as [[ep [EpOf Step]]|[_ Step]]; [|discriminate].
  apply ots_dependent_if_some in Step as [[Gate Step]|[_ Step]]; [|discriminate].
  destruct (prepare_ots_existing_step _ _ _ _ _ _ _) as [prepared|] eqn:Prepared; [|discriminate].
  injection Step as <- _.
  exists plan, ep; eexists; split; [exact Native|split; [exact EpOf|split; [exact Gate|exact Prepared]]].
Qed.

(** A proved label: the text is the generic print of the proved candidate
    (with the occupancy attribute added under [CesProvedHinted]), and every
    finished execution of the candidate refines the handle's stage and the
    session's original serial source. *)
Theorem ces_emit_proved_sound : forall target session (handle:source_handle target session) include_noalias integers label text,
  ces_emit_proved target session handle include_noalias integers=Some (label,text) ->
  exists plan ep (step:@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))) printed,
    let candidate:=ots_candidate_module (ces_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan ep) in
    ces_native_print_plan target session handle include_noalias integers=Some plan /\
    ces_ep_of (cep_kind plan) (cep_bias_extent plan)=Some ep /\
    ces_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan ep=true /\
    exact_execution_source _ _ step=candidate /\
    ots_emit_candidate target session handle include_noalias candidate=Some printed /\ ces_label_text label printed text /\
    execution_stage_refines target (stage_source _ _ _ _ _ handle) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) (exact_execution_checked _ _ step) /\
    execution_stage_refines target (session_original _ session) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (exact_execution_checked _ _ step).
Proof.
  intros target session handle include_noalias integers label text Emitted; unfold ces_emit_proved in Emitted.
  destruct (ces_handle_step target session handle include_noalias integers) as [[step hint]|] eqn:Step; [|discriminate].
  destruct (ots_emit_candidate _ _ _ _ _) as [printed|] eqn:Printed; [|discriminate].
  destruct (ces_handle_step_some _ _ _ _ _ _ _ Step) as [plan [ep [source_form [Native [EpOf [Gate Prepared]]]]]].
  pose proof (prepare_ots_existing_step_source _ _ _ _ _ _ _ _ Prepared) as Source.
  exists plan, ep, step, printed; cbv zeta.
  split; [exact Native|]; split; [exact EpOf|]; split; [exact Gate|]; split; [exact Source|];
    split; [rewrite <-Source; exact Printed|]; split.
  - destruct hint as [blocks|].
    + destruct (occupancy_hinted_emission blocks printed) as [hinted|] eqn:Hinted; [|discriminate].
      injection Emitted as <- <-; exists blocks; exact Hinted.
    + injection Emitted as <- <-; reflexivity.
  - split; [exact (exact_execution_refinement _ _ step)|].
    exact (ots_step_refines_original _ _ handle _ _ (exact_execution_refinement _ _ step)).
Qed.

(** The refused label has no text, and every other label is a proved emission. *)
Theorem ces_emit_refused : forall target session (handle:source_handle target session) include_noalias integers label out,
  source_api_emit_native_bounds_conv_epilogue_ots target session handle include_noalias integers=(label,out) ->
  (label=CesRefused /\ out=None) \/
  (exists text,out=Some text /\ ces_emit_proved target session handle include_noalias integers=Some (label,text)).
Proof.
  intros target session handle include_noalias integers label out Emitted.
  unfold source_api_emit_native_bounds_conv_epilogue_ots in Emitted.
  destruct (ces_emit_proved _ _ _ _ _) as [[found text]|]; injection Emitted as <- <-; [right; exists text|left]; split; reflexivity.
Qed.

(** The Mish epilogue is refused: no text, the refused label. *)
Theorem ces_mish_refused : forall target session (handle:source_handle target session) include_noalias integers plan literals,
  ces_native_print_plan target session handle include_noalias integers=Some plan -> cep_kind plan=CeMish literals ->
  source_api_emit_native_bounds_conv_epilogue_ots target session handle include_noalias integers=(CesRefused,None).
Proof.
  intros target session handle include_noalias integers plan literals Native Kind.
  unfold source_api_emit_native_bounds_conv_epilogue_ots, ces_emit_proved.
  destruct (ces_handle_step target session handle include_noalias integers) as [[step hint]|] eqn:Step; [|reflexivity].
  destruct (ces_handle_step_some _ _ _ _ _ _ _ Step) as [plan' [ep [_ [Native' [EpOf _]]]]].
  rewrite Native in Native'; injection Native' as <-.
  rewrite Kind in EpOf; discriminate.
Qed.

(** ** Tracked handles, as in [tracked_emit_native_bounds_conv_tiles_ots] *)
Section Tracked.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_conv_epilogue_ots (handle:tracked_execution_handle context) include_noalias (integers:list Z)
  : ces_emit_label * option string :=
  match ots_tracked_source_handle context handle with
  | Some current=>match ces_emit_proved target session current include_noalias integers with
    | Some (label,text)=>(label,Some text)
    | None=>(CesRefused,None) end
  | None=>(CesRefused,None) end.

Theorem tracked_ces_emit_sound : forall handle include_noalias integers label out,
  tracked_emit_native_bounds_conv_epilogue_ots handle include_noalias integers=(label,out) ->
  (label=CesRefused /\ out=None) \/
  (exists current text,out=Some text /\ ots_tracked_source_handle context handle=Some current /\
    tracked_execution_is_exact context handle=true /\
    existT (fun source=>checked_execution_stage target source (session_selector _ session) (session_schema _ session))
      (tracked_execution_source context handle) (tracked_execution_checked context handle)=
    existT _ (stage_source _ _ _ _ _ current) (ExistingExecutionStage (stage_checked _ _ _ _ _ current)) /\
    ces_emit_proved target session current include_noalias integers=Some (label,text)).
Proof.
  intros handle include_noalias integers label out Emitted; unfold tracked_emit_native_bounds_conv_epilogue_ots in Emitted.
  destruct (ots_tracked_source_handle context handle) as [current|] eqn:Found; [|left; injection Emitted as <- <-; split; reflexivity].
  destruct (ces_emit_proved target session current include_noalias integers) as [[found text]|] eqn:Proved;
    injection Emitted as <- <-; [right|left; split; reflexivity].
  destruct (ots_tracked_source_handle_stage context handle current Found) as [Exact [_ Checked]].
  exists current, text; split; [reflexivity|]; split; [reflexivity|]; split; [exact Exact|]; split; [exact Checked|exact Proved].
Qed.
End Tracked.

(** ** The gate accepts a convolution with its epilogue
    The convolution of [ocs_example_print_plan] with a leaky epilogue over a
    bias of [8] words: the gate accepts the plan and its candidate decodes,
    with the bias at parameter [2]. *)
Definition ces_example_print_plan : ce_print_plan :=
  {| cep_conv:={| ocp_conv:=ocs_example_conv;
       ocp_gemm:={| gtp_shape:=oc_gemm_shape ocs_example_conv 16;
         gtp_tile:={| gt_bm:=8; gt_bn:=64; gt_bk:=4; gt_wm:=8; gt_wn:=64; gt_lm:=2 |};
         gtp_blocks:=1; gtp_register_vector_store:=false; gtp_group_m:=false; gtp_stagger_k8:=false;
         gtp_a:=1; gtp_b:=0; gtp_c:=3; gtp_rows:=4; gtp_count:=0;
         gtp_a_extent:=144; gtp_b_extent:=400; gtp_c_extent:=1024 |} |};
     cep_bias_id:=2; cep_bias_extent:=8;
     cep_kind:=CeLeaky {| ce_divisor:=1073741824; ce_slope:=1036831949 |} |}.
Definition ces_example_selector : kernel_selector := {| selector_module:="kernels"; selector_function:="conv_epilogue" |}.

Theorem ces_emit_gate_complete :
  exists ep, ces_ep_of (cep_kind ces_example_print_plan) (cep_bias_extent ces_example_print_plan)=Some ep /\
  ces_emit_gateb ces_example_selector ots_example_limit ces_example_print_plan ep=true /\
  let plan:=ces_plan_of_print_plan ces_example_selector ots_example_limit ces_example_print_plan ep in
  ots_ep_on plan<>None /\
  exists decoded,
    decode_normalized_module Index64 (ots_candidate_module plan)=Some (ots_decoded_module (ots_module plan) decoded) /\
    decoded_function_parameters decoded=ots_signature plan /\
    decoded_function_body decoded=ots_structured_body plan.
Proof.
  eexists; split; [reflexivity|].
  assert (Gate:ces_emit_gateb ces_example_selector ots_example_limit ces_example_print_plan
    {| ote_graph:=ces_leaky_graph; ote_lits:=[1073741824; 1036831949; 0]%Z; ote_bias_extent:=8 |}=true)
    by (vm_compute; reflexivity).
  split; [exact Gate|]; cbv zeta.
  split; [vm_compute; discriminate|].
  unfold ces_emit_gateb in Gate; apply Bool.andb_true_iff in Gate as [_ Gate].
  destruct (ots_gateb_sound _ _ Gate) as [Hv [Hp [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid _]]]]]]]]]].
  destruct (ots_decode_module (ces_plan_of_print_plan ces_example_selector ots_example_limit ces_example_print_plan
      {| ote_graph:=ces_leaky_graph; ote_lits:=[1073741824; 1036831949; 0]%Z; ote_bias_extent:=8 |}) ots_example_limit
    Hv Hp Hops Hmask Harith
    ltac:(cbn; discriminate) ltac:(cbn; discriminate) ltac:(split; vm_compute; congruence) ltac:(split; vm_compute; congruence)
    ltac:(split; vm_compute; congruence) HM HN HP Hgrid Hnl)
    as [decoded [_ [Hmod [_ [_ [_ [_ [Hparams [_ [_ [Hbody _]]]]]]]]]]].
  exists decoded; split; [exact Hmod|split; [exact Hparams|exact Hbody]].
Qed.

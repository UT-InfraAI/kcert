(** Native ordered FP32 tiled GEMM kernels with a general scalar epilogue
    (contraction.ordered_fp32_tiles_epilogue) refine the immutable admitted
    source. For every caller accepted by the original contract: the source
    run writes, at every active output, the epilogue's word of the declared
    k-ascending chain, and nothing else; the tiled machine has a finished run;
    and every maximal machine run is finished and, publishing each active
    output through the same epilogue, publishes exactly the source's word.

    The epilogue word [ge_word] evaluates the source's own epilogue
    instructions with the IR's instruction semantics, on the chain, the
    output coordinates, the root literals and the caller's view words. No
    device premise is involved. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix GemmSourceEvent
 GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueSource GemmEpilogueEvent GemmEpilogueKernel GemmEpilogueRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
Import ListNotations.

Theorem source_api_ordered_gemm_epilogue_refinement : forall target (session:source_session target) bits integers sites source
  function plan values entries,
  let original:=source_api_native_origin target session in
  ge_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=gtp_shape (gep_gemm plan) in let tile:=gtp_tile (gep_gemm plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview env allocation final,
  parameter_environment (subgroup_origin_parameters original) values env /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  let word:=fun index acc=>ge_word (gep_root plan) (gep_epilogue plan) (gep_dot plan) (gep_row plan) (gep_column plan)
    (gt_columns s) (ge_event_load cfg context env memory) (index/gt_columns s) (index mod gt_columns s) acc in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (word index (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s)))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,gt_run s tile A B rows kact actions gt_initial state /\ gt_finished s tile state) /\
  (forall actions state,gt_run s tile A B rows kact actions gt_initial state ->
    (forall action next,~gt_machine_step s tile A B rows kact action state next) ->
    gt_finished s tile state /\
    forall index,(index<rows*gt_columns s)%nat ->
      gt_log_word (ge_publish_log word (gt_log state)) index=
        Some (word index (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s)))).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s tile cfg context memory.
  destruct (ge_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [erecipe [requested [blocks [Origin [Bits [Recipe [Requested [Matches [Flag [TileIs [BlocksIs [EpilogueIs [RootIs [DotIs [RowIs [ColumnIs [block [grid [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent [RowsSite [CountSite [ViewsIs [ShapeIs [Valid [Printable [Layout [Block [Grid Extents]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;fold tile in TileIs,Valid,Printable.
  destruct (ge_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (ge_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [Epilogue [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition [ViewPositions [Views [TailChecked [RowsAt CountAt]]]]]]]]]]]]]]].
  set (recipe:=ger_gemm erecipe) in *.
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *;set (epilogue:=ger_epilogue erecipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (ge_source_checkb_sound _ _ _ _ _ _ Epilogue SourceChecked) as FactsE.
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
  fold s in Extents;rewrite ShapeIs in Extents.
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
  (* the chain of every output is the machine's declared word *)
  assert (EventValue:forall index,
    gm_source_word form arith (ge_projection syntax ids) d cfg context memory aview bview kact index=
    gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia).
    exact (gm_source_word_value form arith (ge_projection syntax ids) d _ cfg context memory aview bview k index
      ColumnsPositive Consistent). }
  set (load:=ge_event_load cfg context (argument_environment arguments) memory).
  assert (SourceWord:forall index,
    ge_source_word form arith syntax d cfg context epilogue load memory aview bview kact index=
    ge_word (wf_root syntax) epilogue (ge_dot syntax) (wf_row syntax) (wf_column syntax) (gt_columns s) load
      (index/gt_columns s) (index mod gt_columns s)
      (gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
        (index/gt_columns s) (index mod gt_columns s))).
  { intros index;rewrite <-EventValue,Columns.
    unfold ge_source_word,gm_source_word,gm_masked_word;cbv zeta.
    change (gm_mask_of (ge_projection syntax ids)) with GtMaskNone;cbn [gm_keep_z].
    rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,!Nat2Z.id;reflexivity. }
  exists n,k,output_view,aview,bview,(argument_environment arguments),allocation,final.
  split;[rewrite SameParameters;exact ParameterEnvironment|split;[exact Execute|split;[exact Present|]]].
  cbv zeta.
  rewrite RootIs,EpilogueIs,DotIs,RowIs,ColumnIs.
  fold syntax recipe epilogue.
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold ge_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    pose proof (gt_validb_geometry _ _ Valid) as Geometry;rewrite <-TileIs in Geometry;fold s in Geometry.
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap];unfold n;lia).
    split.
    + exact (gt_finished_run_exists s tile _ _ n k RowsCap).
    + intros actions state Runs Maximal.
      pose proof (gt_maximal_finished s tile _ _ n k state Maximal) as Done.
      split;[exact Done|].
      intros index Below.
      assert (Positive:(0<gt_columns s)%nat) by (rewrite Columns;exact ColumnsPositive).
      pose proof (Nat.div_mod_eq index (gt_columns s)) as Split.
      assert (R:(index/gt_columns s<n)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
      pose proof (ge_epilogue_publication s tile _ _ n k actions state (wf_root syntax) epilogue (ge_dot syntax) (wf_row syntax)
        (wf_column syntax) load Geometry RowsCap Runs Done ((index/gt_columns s)%nat) ((index mod gt_columns s)%nat) R
        (Nat.mod_upper_bound index (gt_columns s) ltac:(lia))) as W.
      replace (index/gt_columns s*gt_columns s+index mod gt_columns s)%nat with index in W by lia.
      exact W.
Qed.

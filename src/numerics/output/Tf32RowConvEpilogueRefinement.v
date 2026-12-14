(** * The row-run TF32 convolution kernel with a general scalar epilogue refines the source under value premises.

    [source_api_tf32_row_conv_epilogue_refinement_views_at]: for every caller accepted by the original contract, the
    source run writes, at every active output, the epilogue's word of the declared sequential TF32 chain of that
    output, and nothing else; the generalized convolution machine on the row-run tiles has a finished run; and every
    maximal run is finished and logs, for every output, a word equal to the source chain or within
    [tg_output_budget_at] of it. The native kernel (emit/Tf32RowConvEpiloguePrinter.v) publishes, at each output, the
    source's epilogue applied to that logged word; the store correspondence is the existing native printer boundary.
    The plan is selected only when the contract's value premises discharge the operand guard, so the guard-free
    kernel is the machine's run on every tile (Tf32ConvDischarge.v), as for the plain row-run stage.

    The epilogue word [tge_epilogue_word] evaluates the source's epilogue instructions with the IR's instruction
    semantics (analyses/epilogue/ScalarEpilogueWord.v) on the chain word, the output coordinates, the root literals
    and the caller's view words. The device premises are hypotheses, never axioms; the A100 theorem is the A100
    instance of the profile theorem, checked by conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvRuns Tf32ConvDischarge Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent Tf32ConvEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvRefinement.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

(** The words the epilogue loads, read from the caller's view at each view's parameter position. *)
Definition tge_values_load cfg context memory (values:list runtime_binding) (views:list (nat*nat)) : nat->nat->option Z :=
  fun view n=>match find (fun entry=>Nat.eqb (fst entry) view) views with
    | Some (_,position)=>match argument_view values position with
      | Some descriptor=>Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
      | None=>None end
    | None=>None end.

(** The epilogue's word at output [idx = r*OP + j] (channel [r mod OC]) of a chain word [c]. *)
Definition tge_epilogue_word hw syntax ids s epilogue (load:nat->nat->option Z) (idx:nat) (c:Z) : Z :=
  let lout:=Z.of_nat (tg_out_plane s) in let oc:=Z.of_nat (tg_out_channels s) in
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  ep_word hw (wf_root syntax) epilogue (tge_dot syntax) (tge_fixed_values syntax ids r j (r mod oc)) idx load c.

(** The epilogue word of a checked recipe on the caller's memory. *)
Definition tge_recipe_word cfg context memory values s (recipe:tge_recipe) :=
  tge_epilogue_word (config_hardware cfg) (tgr_syntax (tger_conv recipe)) (tgr_ids (tger_conv recipe)) s (tger_epilogue recipe)
    (tge_values_load cfg context memory values (tger_views recipe)).

Lemma tge_view_positions_find : forall parameters views positions,
  tge_view_positions parameters views=Some positions ->
  forall view,In view views -> exists position,
    find (fun entry=>Nat.eqb (fst entry) view) positions=Some (view,position) /\
    wf_parameter_position parameters view=Some position.
Proof.
  intros parameters views;induction views as [|v rest IH];intros positions Positions view Member;[contradiction|].
  cbn [tge_view_positions] in Positions.
  destruct (wf_parameter_position parameters v) as [p|] eqn:At;[|discriminate].
  destruct (tge_view_positions parameters rest) as [others|] eqn:Others;[|discriminate].
  injection Positions as <-;cbn [find fst].
  destruct (Nat.eqb_spec v view) as [<-|Differ].
  - exists p;split;[reflexivity|exact At].
  - destruct Member as [Same|Member];[contradiction|].
    exact (IH _ eq_refl view Member).
Qed.

(** The epilogue's loads through the parameter environment equal the loads through the caller's values at the
    recipe's positions. *)
Lemma tge_values_load_agree : forall cfg context memory parameters values env views positions,
  parameter_environment parameters values env ->
  tge_view_positions parameters views=Some positions ->
  (forall view,In view views -> exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  forall view n,In view views ->
  tge_event_load cfg context env memory view n=tge_values_load cfg context memory values positions view n.
Proof.
  intros cfg context memory parameters values env views positions Environment Positions Fp32 view n Member.
  destruct (tge_view_positions_find _ _ _ Positions _ Member) as [position [Found At]].
  destruct (Fp32 _ Member) as [descriptor Bound].
  destruct (wf_position_from_sound _ _ _ _ At) as [_ [ty ParameterAt]];rewrite Nat.sub_0_r in ParameterAt.
  destruct (Environment _ _ _ ParameterAt) as [binding [Value Known]].
  rewrite Bound in Known;injection Known as <-.
  unfold tge_event_load,tge_values_load;rewrite Bound,Found;unfold argument_view;rewrite Value;reflexivity.
Qed.

Lemma tre_native_plan_discharge_words : forall premises origin bits flags sites aligned function plan erecipe,
  tre_native_plan_of premises origin bits flags sites aligned function=Some plan -> tge_check_recipe function=Some erecipe ->
  tg_premise_coversb premises (tgr_input_position (tger_conv erecipe))=true /\
  tg_premise_coversb premises (tgr_weight_position (tger_conv erecipe))=true.
Proof.
  intros premises origin bits flags sites aligned function plan erecipe Selected Recipe.
  destruct (tre_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as [Discharge _].
  unfold tge_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge;exact Discharge.
Qed.

Lemma tre_geometry_of_valid : forall original recipe aligned g,
  tg_shape_validb (tgr_shape recipe)=true ->
  tre_geometry_of original recipe aligned=Some g ->
  tg_geometry_validb (tgr_shape recipe) g=true.
Proof.
  intros original recipe aligned g Shape Geometry.
  unfold tre_geometry_of in Geometry.
  destruct (tr_legacy_classb _) eqn:Window.
  - injection Geometry as <-;exact (tr_geometry_valid _ Shape).
  - destruct (tre_direct_classb _);[|discriminate].
    destruct (tg_splitb _).
    { destruct (tg_select_geometry _ _) as [geometry|] eqn:Selected;[|discriminate].
      destruct (Nat.eqb (tg_trows geometry) 1);[|discriminate].
      injection Geometry as <-;eapply tg_select_geometry_valid;exact Selected. }
    destruct (_ && _ && _) eqn:Checked;[|discriminate].
    injection Geometry as <-.
    apply Bool.andb_true_iff in Checked as [Checked _].
    apply Bool.andb_true_iff in Checked as [Fit _].
    unfold tg_geometry_fitsb in Fit.
    now apply Bool.andb_true_iff in Fit as [_ Fit].
Qed.

(** Both words in the vector written to shared memory have the same PTX D
    row and hence the same bias index. The output-row origin [batch*oc] and
    channel-block origin [block] are the components of the printer's [tbo]. *)
Lemma tre_staged_pair_channel : forall batch oc block warp_row warp_height i lane h e,
  (lane<32)%nat -> (h<2)%nat -> (e<2)%nat ->
  let row:=(lane/4 + 8*h)%nat in let col:=(2*(lane mod 4)+e)%nat in
  let channel:=(block + warp_row*warp_height + 16*i + row)%nat in
  (channel<oc)%nat ->
  ptx_d_lane row col=lane /\ ptx_d_register row col=(2*h+e)%nat /\
  ((batch*oc + block + warp_row*warp_height + lane/4 + (16*i+8*h)) mod oc = channel)%nat.
Proof.
  intros batch oc block warp_row warp_height i lane h e Lane Half Word row col channel Active.
  pose proof (ptx_d_layout lane (2*h+e) Lane ltac:(lia)) as Layout.
  rewrite (tc_div_eq _ 2 h e Word eq_refl),(tc_mod_eq _ 2 h e Word eq_refl) in Layout.
  destruct Layout as [LaneAt RegAt];split;[exact LaneAt|split;[exact RegAt|]].
  replace (batch*oc + block + warp_row*warp_height + lane/4 + (16*i+8*h))%nat
    with (channel+batch*oc)%nat by (unfold channel,row;lia).
  rewrite Nat.mod_add by lia;apply Nat.mod_small;exact Active.
Qed.

(** The A100 instances below are checked by conversion against the profile theorems; the budget recursion is
    compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem source_api_tf32_row_conv_epilogue_refinement_views_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) premises bits sites aligned source function plan values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tre_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites aligned function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall erecipe,tge_check_recipe function=Some erecipe ->
  let recipe:=tger_conv erecipe in
  let s:=tgp_shape (trep_conv plan) in let g:=tgp_geometry (trep_conv plan) in let grid:=tgp_grid (trep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tg_value_word s cfg context memory xview wview xview idx))) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session premises bits sites aligned source function plan values entries native Conforming Responds
    original Selected BoundPlan Input erecipe Given recipe s g grid cfg context memory word.
  destruct (tre_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected)
    as [_ [actual [found [Origin [Bits [Found [Class [Matches [Flag [ShapeIs [GeometryIs [_ [EpilogueIs [RootIs [DotIs [RowIs
      [ColumnIs [ChannelIs [block [gridz [input_extent [weight_extent [output_extent [upper [Dimensions [Block [GridPositive
      [GridIs [InputExtent [WeightExtent [OutputExtent [Upper ViewExtents]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into ERecipe.
  fold recipe in Class,Matches,Flag,ShapeIs,GeometryIs,InputExtent,WeightExtent,OutputExtent,Upper.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tge_check_recipe_sound _ _ ERecipe) as [Decoded SourceRecipe].
  fold recipe in Decoded,SourceRecipe.
  destruct (tge_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [Epilogue [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition
      [ViewPositions [Views [TailViewsChecked RowsAt]]]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;
    assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  set (epilogue:=tger_epilogue erecipe) in *.
  pose proof (tge_source_checkb_sound _ _ _ _ Epilogue SourceChecked) as FactsE.
  pose proof (tgef_conv _ _ _ _ FactsE) as Facts.
  pose proof (tgef_no_bias _ _ _ _ FactsE) as NoBias.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  assert (GeometryValid:tg_geometry_validb s g=true).
  { rewrite <-SIs; eapply tre_geometry_of_valid;[rewrite SIs;exact (tgf_shape _ _ _ Facts)|exact GeometryIs]. }
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  unfold tge_views_checkb in TailViewsChecked;apply Bool.andb_true_iff in TailViewsChecked as [TailViews TailRead].
  unfold tg_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tgr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  unfold tre_rows_upper in Upper.
  destruct (find _ sites) as [[[position identity] upper']|] eqn:SiteFound;[|discriminate].
  injection Upper as ->.
  destruct (find_some _ _ SiteFound) as [Member SiteChecked].
  unfold tg_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered] _].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tg_sizes_boundb in SizeBound.
  apply Z.ltb_lt in SitePositive,SizeBound;apply Z.leb_le in Covered,InputCovered,WeightCovered,BatchCovered.
  repeat rewrite tc_fast_z_spec in SizeBound;rewrite !tc_fast_z_spec in Covered,InputCovered,WeightCovered,BatchCovered.
  rewrite SIs in SizeBound,Covered,InputCovered,WeightCovered,BatchCovered.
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
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source. *)
  assert (Sizes:tge_source_sizes s rows).
  { unfold tge_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tg_in_channels s*tg_plane s)<=(upper-1)*Z.of_nat (tg_in_channels s*tg_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tg_out_plane s)<=(upper-1)*Z.of_nat (tg_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tg_in_channels s*tg_plane s)) in *;set (B:=Z.of_nat (tg_out_plane s)) in *.
    set (C:=(Z.of_nat (tg_out_channels s)*Z.of_nat (tg_terms s))%Z) in *.
    set (D:=(Z.of_nat (tg_terms s)*Z.of_nat (tg_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  destruct (tge_source_kernel_bytes syntax ids s parameters (tgr_output_position recipe) cfg context epilogue FactsE
    OutputView ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead
    (argument_environment arguments) (session_schema _ session) values entries output_view xview wview rows budget [] final
    Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  (* The epilogue's loads. *)
  assert (Loads:forall view k,In view (ep_tail_views epilogue) ->
    tge_event_load cfg context (argument_environment arguments) memory view k=
    tge_values_load cfg context memory values (tger_views erecipe) view k).
  { apply (tge_values_load_agree cfg context memory parameters values _ _ _ ParameterEnvironment ViewPositions).
    intros view InTail.
    assert (Fp32:subgroup_caller_fp32_viewb parameters view=true) by (exact (proj1 (forallb_forall _ _) TailViews view InTail)).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment Fp32) as [descriptor [TailBound _]].
    exists descriptor;exact TailBound. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tge_source_payload syntax ids s cfg context epilogue
      (tge_event_load cfg context (argument_environment arguments) (listed_memory entries)) (listed_memory entries) xview wview)).
    - exact Bytes.
    - intros o _;unfold tge_source_payload,tge_source_word;f_equal.
      unfold word,tge_recipe_word,tge_epilogue_word;fold epilogue;fold recipe;fold syntax;fold ids.
      rewrite (ep_word_load_ext _ _ _ _ _ _ _ _ _ Loads).
      f_equal.
      unfold tg_value_word;exact (tg_source_word_value (tge_projection syntax ids) ids s cfg context memory xview wview xview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tg_shape_validb s=true) by exact (tgf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tg_finished_run_exists native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds
      (Valid wview) (Valid xview) tg_initial (tg_initial_inv native s g n grid _ _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tg_run_inv_preserved native s g n grid _ _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tg_initial_inv native s g n grid _ _ _ GridPos) Runs) as Inv.
    pose proof (tg_maximal_finished native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds
      (Valid wview) (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tg_finished_outputs_related_at params Admissible native s g n grid _ _ _ state Conforming ShapeValid GeometryValid GridPos
      (Valid wview) (Valid xview) Inv Done idx Idx).
Qed.

Theorem source_api_tf32_row_conv_epilogue_refinement_views : forall target (session:source_session target) premises bits sites aligned
  source function plan values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tre_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites aligned function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall erecipe,tge_check_recipe function=Some erecipe ->
  let recipe:=tger_conv erecipe in
  let s:=tgp_shape (trep_conv plan) in let g:=tgp_geometry (trep_conv plan) in let grid:=tgp_grid (trep_conv plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tge_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tg_value_word s cfg context memory xview wview xview idx))) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tg_run native s g rows grid w x x actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x x action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview xview rows state).
Proof. exact (source_api_tf32_row_conv_epilogue_refinement_views_at _ a100_tc_profile_admissible). Qed.

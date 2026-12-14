(** * The phase-interleaved row-run TF32 convolution kernel refines the source under value premises.

    [source_api_tf32_row_conv_interleave_refinement_views_at]: for every caller accepted by the original contract,
    the source run writes, at the interleaved index [tgi_index_address idx] of every active output [idx], the
    epilogue's word of the declared sequential TF32 chain of that output, and nothing else; distinct outputs have
    distinct interleaved indices, all within the output view; the generalized convolution machine on the row-run
    tiles has a finished run; and every maximal run is finished and logs, for every output, a word equal to the source
    chain or within [tg_output_budget_at] of it. The native kernel (emit/Tf32RowConvInterleavePrinter.v) publishes,
    at each output's interleaved index, the source's epilogue applied to that logged word; the store correspondence
    is the existing native printer boundary. The epilogue word is the epilogue stage's ([tge_recipe_word]), so the
    relation is that of Tf32RowConvEpilogueRefinement.v composed with the pure index map of
    Tf32ConvInterleaveIndex.v. The device premises are hypotheses, never axioms; the A100 theorem is the A100
    instance of the profile theorem, checked by conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32ConvPacked Tf32ConvUnguarded.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvRuns Tf32ConvDischarge Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent Tf32ConvEpilogueKernel Tf32ConvInterleaveTemplate Tf32ConvInterleaveIndex Tf32ConvInterleaveEvent Tf32ConvInterleaveKernel Tf32ConvInterleaveCrop Tf32ConvInterleaveCropIndex Tf32ConvPackedRuns.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvPackedNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvRefinement Tf32RowConvEpilogueRefinement.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

Lemma tri_native_plan_discharge_words : forall premises origin bits flags sites grid function plan irecipe,
  tri_native_plan_of premises origin bits flags sites grid function=Some plan -> tgi_check_recipe function=Some irecipe ->
  tg_premise_coversb premises (tgr_input_position (tger_conv (tgir_epilogue irecipe)))=true /\
  tg_premise_coversb premises (tgr_weight_position (tger_conv (tgir_epilogue irecipe)))=true.
Proof.
  intros premises origin bits flags sites grid function plan irecipe Selected Recipe.
  destruct (tri_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as [Discharge _].
  unfold tgi_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge;exact Discharge.
Qed.

(** The interleaved indices of the first [n] outputs of a checked recipe: distinct, and each [idx] decodes back
    ([tgi_decode_address]): the interleave is a pure, injective index map. *)
Theorem tri_index_address_injective : forall s l crop idx idx' a,
  tgi_layout_validb s l=true -> tgi_crop_validb l crop=true ->
  tgi_index_address s l crop idx=Some a -> tgi_index_address s l crop idx'=Some a -> idx=idx'.
Proof.
  intros s l crop idx idx' a Valid Crop H H'.
  pose proof (tgi_layout_validb_facts _ _ Valid) as LF.
  unfold tgi_index_address in H,H'. set (op:=Z.of_nat (tg_out_plane s)) in *.
  assert (P:(0<op)%Z) by (destruct LF;nia).
  destruct (tgi_live_address_injective _ _ _ _ _ _ _ _ a LF Crop
    (Z.div_pos (Z.of_nat idx) op ltac:(lia) P) (Z.div_pos (Z.of_nat idx') op ltac:(lia) P)
    (Z.mod_pos_bound _ _ P) (Z.mod_pos_bound _ _ P) H H') as [Q R].
  apply Nat2Z.inj;rewrite (Z.div_mod (Z.of_nat idx) op),(Z.div_mod (Z.of_nat idx') op) by lia;rewrite Q,R;reflexivity.
Qed.

Definition tri_run (crop:option tgi_crop) := match crop with None=>tg_run | Some _=>tgk_run_guarded end.
Definition tri_step (crop:option tgi_crop) := match crop with None=>tg_step | Some _=>tgk_step_guarded end.
Definition tri_finished (crop:option tgi_crop) := match crop with None=>tg_finished | Some _=>tgk_finished end.
Definition tri_native_run (crop:option tgi_crop) := match crop with None=>tg_run_native | Some _=>tgk_run end.
Definition tri_native_step (crop:option tgi_crop) := match crop with None=>tg_step_native | Some _=>tgk_step end.

(** The A100 instances below are checked by conversion against the profile theorems; the budget recursion is
    compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem source_api_tf32_row_conv_interleave_refinement_views_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) premises bits sites requested source function plan values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tri_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites requested function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall irecipe,tgi_check_recipe function=Some irecipe ->
  let erecipe:=tgir_epilogue irecipe in let recipe:=tger_conv erecipe in
  let s:=tgp_shape (trep_conv (trip_epilogue plan)) in let g:=tgp_geometry (trep_conv (trip_epilogue plan)) in
  let l:=tgir_layout irecipe in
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
    (tgi_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tg_value_word s cfg context memory xview wview xview idx))) (tgi_index_address s l (tgir_crop irecipe))
      (rev (seq 0 (rows*tg_out_plane s))) (allocation_cells allocation))) /\
  (tgi_layout_validb s l=true /\ tgi_crop_validb l (tgir_crop irecipe)=true) /\
  (forall idx addr,(idx<rows*tg_out_plane s)%nat -> tgi_index_address s l (tgir_crop irecipe) idx=Some addr ->
      (0<=addr<tgp_output_extent (trep_conv (trip_epilogue plan)))%Z) /\
  forall grid,(0<grid)%nat ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tri_run (tgir_crop irecipe) native s g rows grid w x x actions tg_initial state /\ tri_finished (tgir_crop irecipe) s g rows grid state) /\
  (forall actions state,tri_run (tgir_crop irecipe) native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tri_step (tgir_crop irecipe) native s g rows grid w x x action state next) ->
    tri_finished (tgir_crop irecipe) s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session premises bits sites requested source function plan values entries native Conforming
    Responds original Selected BoundPlan Input irecipe Given erecipe recipe s g l cfg context memory word.
  pose proof (tri_native_plan_requires_recipe _ _ _ _ _ _ _ _ Selected) as Requires;cbv zeta in Requires.
  destruct Requires as [_ [actual [found [Origin [Bits [Found [Class [Matches [Flag [ShapeIs [GeometryIs [_ [EpilogueIs
    [LayoutIs [CropIs [input_extent [weight_extent [output_extent [upper [GridRange [GridIs
    [InputExtent [WeightExtent [OutputExtent [OutputExtentIs [Upper Extent]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into IRecipe.
  fold erecipe recipe in Class,Matches,Flag,ShapeIs,GeometryIs,InputExtent,WeightExtent,OutputExtent,Upper,Extent.
  fold l in Extent.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tgi_check_recipe_sound _ _ IRecipe) as [Decoded [SourceRecipe _]].
  fold erecipe recipe in Decoded,SourceRecipe.
  destruct (tgi_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [CropValid [Ids [SourceShape [Tail [XIs [LayoutOf [SourceChecked [InputPosition [WeightPosition [OutputPosition
      [RowsPosition [ViewPositions [Views [TailViewsChecked RowsAt]]]]]]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;
    assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  set (epilogue:=tger_epilogue erecipe) in *.
  pose proof (tgi_source_checkb_sound _ _ _ _ _ _ _ Tail LayoutOf SourceChecked) as FactsI.
  pose proof (tgif_conv _ _ _ _ _ _ _ FactsI) as Facts.
  pose proof (tgif_no_bias _ _ _ _ _ _ _ FactsI) as NoBias.
  pose proof (tgif_layout _ _ _ _ _ _ _ FactsI) as LayoutValid;fold l in LayoutValid.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  assert (GeometryValid:tg_geometry_validb s g=true) by (rewrite GeometryIs;apply tr_geometry_valid;exact (tgf_shape _ _ _ Facts)).
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  unfold tge_views_checkb in TailViewsChecked;apply Bool.andb_true_iff in TailViewsChecked as [TailViews TailRead].
  unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  destruct (tgi_describe_sound _ _ _ Described) as [Kernel_shape CropFacts].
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
  (* The interleaved span of the accepted rows. *)
  pose proof (tgs_oc _ Shape) as OcRange.
  pose proof (tgi_layout_validb_facts _ _ LayoutValid) as LF.
  assert (SpanPositive:(0<tgi_span l)%Z).
  { destruct LF as [Oct Wq Hq Sh _ Sw _ _];unfold tgi_span.
    apply Z.mul_pos_pos;[apply Z.mul_pos_pos;[apply Z.mul_pos_pos;[apply Z.mul_pos_pos|]|]|];lia. }
  set (crop:=tgir_crop irecipe) in *.
  assert (Dense:tri_address_extentb s l upper (tri_virtual_extent crop output_extent)=true).
  { destruct crop;cbn [tri_store_extentb] in Extent;repeat rewrite Bool.andb_true_iff in Extent;tauto. }
  assert (CropExtent:match crop with None=>(output_extent<4611686018427387904)%Z | Some c=>
      crop_capacity c=output_extent /\
      (((upper-2)/Z.of_nat (tg_out_channels s)+1)*tgi_output_span l crop<=output_extent)%Z end).
  { destruct crop;unfold tri_store_extentb in Extent; try unfold tri_address_extentb in Extent;
    repeat rewrite Bool.andb_true_iff in Extent;repeat rewrite Z.eqb_eq in Extent;
    repeat rewrite Z.leb_le in Extent;repeat rewrite Z.ltb_lt in Extent;tauto. }
  clear Extent;rename Dense into Extent.
  unfold tri_address_extentb in Extent;apply Bool.andb_true_iff in Extent as [Extent ExtentSmall].
  apply Z.leb_le in Extent;apply Z.ltb_lt in ExtentSmall.
  try rewrite SIs in Extent.
  assert (SpanRows:(((rows-1)/Z.of_nat (tg_out_channels s)+1)*tgi_span l<=tri_virtual_extent crop output_extent)%Z).
  { eapply Z.le_trans;[|exact Extent].
    apply Z.mul_le_mono_nonneg_r;[lia|].
    apply Z.add_le_mono_r,Z.div_le_mono;lia. }
  assert (Fits:tgi_crop_fits s l crop rows).
  { destruct crop as [c|];[|exact I]. destruct CropExtent as [Cap Ext].
    unfold tgi_crop_fits;rewrite Cap. eapply Z.le_trans;[|exact Ext].
    apply Z.mul_le_mono_nonneg_r.
    - destruct LF; destruct (tgi_crop_dimensions _ _ CropValid) as [_ [_ [_ [_ [HH [WW _]]]]]].
      cbn [tgi_output_span];nia.
    - apply Z.add_le_mono_r,Z.div_le_mono;lia. }
  destruct (tgi_source_kernel_bytes syntax ids s parameters (tgr_output_position recipe) cfg context epilogue _ _ _ crop CropValid CropFacts FactsI
    OutputView ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead
    (argument_environment arguments) (session_schema _ session) values entries output_view xview wview rows budget [] final
    Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Fits Sizes ltac:(unfold l in *;lia) Run)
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
  { assert (Payload:forall o,tge_source_payload syntax ids s cfg context epilogue
        (tge_event_load cfg context (argument_environment arguments) (listed_memory entries)) (listed_memory entries) xview wview o=
      encode_integer (config_byte_order cfg) Store32 (word o (tg_value_word s cfg context memory xview wview xview o))).
    { intros o;unfold tge_source_payload,tge_source_word;f_equal.
      unfold word,tge_recipe_word,tge_epilogue_word;fold epilogue;fold recipe;fold syntax;fold ids.
      rewrite (ep_word_load_ext _ _ _ _ _ _ _ _ _ Loads).
      f_equal.
      unfold tg_value_word;exact (tg_source_word_value (tge_projection syntax ids) ids s cfg context memory xview wview xview o Facts). }
    assert (Ext:forall outputs cells,tgi_reference_cells (tge_source_payload syntax ids s cfg context epilogue
        (tge_event_load cfg context (argument_environment arguments) (listed_memory entries)) (listed_memory entries) xview wview)
        (tgi_index_address s l (tgir_crop irecipe)) outputs cells=
      tgi_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
        (word idx (tg_value_word s cfg context memory xview wview xview idx))) (tgi_index_address s l (tgir_crop irecipe)) outputs cells).
    { intros outputs cells;induction outputs as [|o rest IH];cbn [tgi_reference_cells];[reflexivity|rewrite IH,Payload;reflexivity]. }
    rewrite <-Ext;exact Bytes. }
  split;[exact (conj LayoutValid CropValid)|split].
  { intros idx addr Idx Hit.
    pose proof (tg_out_plane_positive s Shape) as LoutPos.
    unfold tgi_index_address in Hit.
    set (lout:=Z.of_nat (tg_out_plane s)).
    assert (R:(0<=Z.of_nat idx/lout<rows)%Z).
    { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|]].
      unfold lout;rewrite <-(Z2Nat.id rows) by lia;fold n;nia. }
    destruct (tgi_crop_address_bound _ _ _ crop rows (Z.of_nat idx/lout) (Z.of_nat idx mod lout) addr LF CropValid
      R (Z.mod_pos_bound (Z.of_nat idx) lout ltac:(unfold lout;lia)) Hit) as [Low High].
    rewrite OutputExtentIs. split;[exact Low|].
    destruct crop as [c|];cbn [tgi_crop_fits tri_virtual_extent tgi_output_span] in *;lia. }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tg_shape_validb s=true) by exact (tgf_shape _ _ _ Facts).
  intros grid GridPos;cbv zeta.
  destruct crop as [c|].
  { split.
    - exact (tgk_guarded_run_exists native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible
        Conforming Responds (Valid wview) (Valid xview)).
    - intros actions state Runs Stuck.
      pose proof (tgk_run_inv_preserved native s g n grid _ _ _ ShapeValid GeometryValid GridPos actions tg_initial state
        (tgk_initial_inv native s g n grid _ _ _ GridPos) Runs) as Inv.
      pose proof (tgk_maximal_finished native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible
        Conforming Responds (Valid wview) (Valid xview) state Inv Stuck) as Done.
      split;[exact Done|intros idx Idx].
      exact (tgk_finished_outputs_related_at params Admissible native s g n grid _ _ _ ShapeValid GeometryValid GridPos
        Conforming (Valid wview) (Valid xview) state Inv Done idx Idx). }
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

Theorem source_api_tf32_row_conv_interleave_refinement_views : forall target (session:source_session target) premises bits sites
  requested source function plan values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tri_native_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites requested function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall irecipe,tgi_check_recipe function=Some irecipe ->
  let erecipe:=tgir_epilogue irecipe in let recipe:=tger_conv erecipe in
  let s:=tgp_shape (trep_conv (trip_epilogue plan)) in let g:=tgp_geometry (trep_conv (trip_epilogue plan)) in
  let l:=tgir_layout irecipe in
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
    (tgi_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tg_value_word s cfg context memory xview wview xview idx))) (tgi_index_address s l (tgir_crop irecipe))
      (rev (seq 0 (rows*tg_out_plane s))) (allocation_cells allocation))) /\
  (tgi_layout_validb s l=true /\ tgi_crop_validb l (tgir_crop irecipe)=true) /\
  (forall idx addr,(idx<rows*tg_out_plane s)%nat -> tgi_index_address s l (tgir_crop irecipe) idx=Some addr ->
      (0<=addr<tgp_output_extent (trep_conv (trip_epilogue plan)))%Z) /\
  forall grid,(0<grid)%nat ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tri_run (tgir_crop irecipe) native s g rows grid w x x actions tg_initial state /\ tri_finished (tgir_crop irecipe) s g rows grid state) /\
  (forall actions state,tri_run (tgir_crop irecipe) native s g rows grid w x x actions tg_initial state ->
    (forall action next,~tri_step (tgir_crop irecipe) native s g rows grid w x x action state next) ->
    tri_finished (tgir_crop irecipe) s g rows grid state /\ tg_outputs_related s cfg context memory xview wview xview rows state).
Proof. exact (source_api_tf32_row_conv_interleave_refinement_views_at _ a100_tc_profile_admissible). Qed.

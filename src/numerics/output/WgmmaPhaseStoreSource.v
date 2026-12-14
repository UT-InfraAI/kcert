(** The serial scatter writes the scalar epilogue at exactly the live phase addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent Tf32ConvEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission WgmmaConvPrinter WgmmaConvEpiloguePrinter.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32RowConvEpilogueRefinement.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveKernel WgmmaPhaseStoreRecipe WgmmaPhaseStoreEvent.
From Kcert.Emit Require Import WgmmaPhaseStorePrinter.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreRefinement.

Definition wci_index s m := tg_scatter_index s (wci_store m).
Lemma wci_index_is_phase_index s m i :
  wci_index s m i=wc_store_index s (wci_store m) i.
Proof. unfold wci_index,tg_scatter_index,wc_store_index. rewrite Nat2Z.inj_div,Nat2Z.inj_mod;reflexivity. Qed.
Definition tg_scatter_reference s address cfg context memory values erecipe output_view xview wview allocation rows :=
  subgroup_output_memory memory (view_allocation output_view) allocation
    (tgi_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (tge_recipe_word cfg context memory values s erecipe idx (tg_value_word s cfg context memory xview wview xview idx)))
      (tg_scatter_index s address) (rev (seq 0 (rows*tg_out_plane s))) (allocation_cells allocation)).

Definition wci_reference s m := tg_scatter_reference s (wci_store m).

Theorem tg_scatter_session_refinement target (session:source_session target) sites source erecipe
    ie we oe upper address body (room:Z->Prop) values entries :
  let original:=source_api_native_origin target session in
  let recipe:=tger_conv erecipe in let s:=tgr_shape recipe in let syntax:=tgr_syntax recipe in
  let decoded:=tgr_decoded recipe in let epilogue:=tger_epilogue erecipe in
  tg_origin_matchesb original recipe=true ->
  nth (tgr_output_position recipe)
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) false=true ->
  decoded_body (decoded_function_region decoded)=wf_kernel_with syntax (body syntax) ->
  (exists dense,tge_source_recipe (decoded_function_parameters decoded) dense=
    Some (syntax,tgr_ids recipe,s,(tgr_input_position recipe,tgr_weight_position recipe,tgr_output_position recipe,tgr_rows_position recipe),
      epilogue,tger_views erecipe)) ->
  tre_rows_upper recipe ie we oe sites=Some upper ->
  (forall rows,(0<=rows<=upper-1)%Z -> room rows) ->
  tg_scatter_event syntax (tgr_ids recipe) s (source_contract_memory target) (source_subgroup_context target) epilogue
    address body room ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (tg_scatter_reference s address cfg context memory values erecipe output_view xview wview allocation rows) /\
  tg_shape_validb s=true /\ room (Z.of_nat rows).
Proof.
  intros original recipe shape kernel decoded ep Matches Flag Kernel_shape [dense SourceRecipe] Upper
    RoomAt Store BoundPlan Input cfg context memory.
  subst shape kernel decoded ep.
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
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  unfold tge_views_checkb in TailViewsChecked;apply Bool.andb_true_iff in TailViewsChecked as [TailViews TailRead].
  unfold tg_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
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
  assert (Room:room rows) by (apply RoomAt;lia).
  destruct (tg_scatter_source_bytes syntax ids s parameters (tgr_output_position recipe) cfg context epilogue
    address body room Facts NoBias OutputView ReadViews
    (ex_intro _ out_type ViewAt) TailViews TailRead Store
    (argument_environment arguments) (session_schema _ session) values entries output_view xview wview rows budget [] final
    Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Room Sizes Run)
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
  set (word:=tge_recipe_word cfg context memory values s erecipe).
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
        (tg_scatter_index s address) outputs cells=
      tgi_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
        (word idx (tg_value_word s cfg context memory xview wview xview idx))) (tg_scatter_index s address) outputs cells).
    { intros outputs cells;induction outputs as [|o rest IH];cbn [tgi_reference_cells];[reflexivity|rewrite IH,Payload;reflexivity]. }
    unfold tg_scatter_reference;fold word;rewrite <-Ext;exact Bytes. }
  split;[exact (tgf_shape _ _ _ Facts)|].
  replace (Z.of_nat n) with rows by (unfold n;lia). exact Room.
Qed.

Theorem wci_source_refinement target (session:source_session target) bits sites source function plan ir values entries :
  let original:=source_api_native_origin target session in
  wci_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some (plan,ir) ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let erecipe:=wcir_ep ir in let recipe:=tger_conv erecipe in let s:=tgr_shape recipe in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (wci_reference s (wcir_map ir) cfg context memory values erecipe output_view xview wview allocation rows) /\
  tg_shape_validb s=true.
Proof.
  intros original Selected BoundPlan Input erecipe recipe s cfg context memory.
  destruct (wci_plan_sound _ _ _ _ _ _ _ Selected) as [Checked [Matches [Flag [grid [block [pp [ie [we [oe [upper
    [views [Plan [Upper [Cap Fits]]]]]]]]]]]]]].
  destruct (wci_check_recipe_sound _ _ Checked) as [_ [_ [Kernel [Sink [Map [dense SourceRecipe]]]]]].
  assert (Room:forall rows,(0<=rows<=upper-1)%Z -> wci_room s (wcir_map ir) rows).
  { intros rows Rows. unfold wci_room.
    unfold tre_rows_upper in Upper.
    destruct (find _ sites) as [[[position identity] upper']|] eqn:SiteFound;[|discriminate].
    injection Upper as <-.
    destruct (find_some _ _ SiteFound) as [_ SiteChecked].
    unfold tg_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
    destruct SiteChecked as [[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered]
      WeightCovered] BatchCovered] _].
    apply Z.leb_le in Covered;rewrite tc_fast_z_spec in Covered.
    unfold wci_map_validb in Map. repeat rewrite Bool.andb_true_iff in Map.
    destruct Map as [[[[Y X] _] _] _]. unfold wci_axis_validb in Y,X.
    repeat rewrite Bool.andb_true_iff in Y,X.
    assert (H:(0<wci_height (wcir_map ir))%Z) by (apply Z.ltb_lt;tauto).
    assert (W:(0<wci_width (wcir_map ir))%Z) by (apply Z.ltb_lt;tauto).
    subst oe. split.
    + eapply Z.le_trans;[|exact Covered];apply Z.mul_le_mono_nonneg_r;lia.
    + pose proof (wci_rows_out_mono (wcir_map ir) rows (upper'-1) Rows) as Mono.
      eapply Z.le_trans;[|exact Fits];apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;lia]. }
  destruct (tge_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [_ [_ [_ [Epilogue [SourceChecked _]]]]].
  assert (Store:tg_scatter_event (tgr_syntax recipe) (tgr_ids recipe) s cfg context (tger_epilogue erecipe)
    (wci_store (wcir_map ir)) (wci_column (wcir_sink ir)) (wci_room s (wcir_map ir))).
  { apply wci_source_store;[now apply tge_source_checkb_sound|exact Sink|exact Map]. }
  unfold wci_reference.
  pose proof (tg_scatter_session_refinement target session sites source erecipe ie we oe upper (wci_store (wcir_map ir))
    (wci_column (wcir_sink ir)) (wci_room s (wcir_map ir)) values entries Matches Flag Kernel (ex_intro _ dense SourceRecipe)
    Upper Room Store BoundPlan Input) as Refined.
  destruct Refined as [rows [output [xview [wview [allocation [final [Rows [X [W [O [Run [Present [Equal [Shape _]]]]]]]]]]]]]].
  exists rows,output,xview,wview,allocation,final. repeat split;assumption.
Qed.

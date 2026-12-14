(** Native TF32 phase-convolution kernels with a general scalar epilogue
    (contraction.tf32_phase_epilogue, emit/Tf32PhaseEpiloguePrinter.v) refine the immutable
    admitted source numerically. For every caller accepted by the original contract: the source
    run writes, at every active output, the epilogue's word of the declared sequential TF32 chain
    of that output, and nothing else; the phase machine has a finished run; and every maximal
    machine run is finished and logs, for every output, a word equal to the source chain or within
    [tq_output_budget] FP32 units of it. The native kernel publishes, at each output, the same
    epilogue applied to that logged word (the printer prints the source's own epilogue
    instructions at both output stores of the phase kernel; the store correspondence is the
    existing native printer boundary of spec/machine/Tf32PhaseConvContraction.v).

    The epilogue word [tqe_epilogue_word] evaluates the source's epilogue instructions with the
    IR's instruction semantics (analyses/epilogue/ScalarEpilogueWord.v) on the chain word, the
    output coordinates, the root literals and the caller's view words. The device premises are
    hypotheses, never axioms.

    [source_api_tf32_phase_epilogue_refinement_views_at] states the same at every admissible TF32
    m16n8k8 profile ([tc_profile_admissible], #577), with the premises at the profile and the relation
    [tq_outputs_related_at] over the profile budget; the A100 theorem is its A100 instance, checked by
    conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseBody Tf32PhaseKernel Tf32PhaseValues Tf32PhaseRecipe Tf32PhaseOutput Tf32PhaseRuns Tf32PhaseEpilogueTemplate Tf32PhaseEpilogueEvent Tf32PhaseEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32PhaseConvNumerics.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32PhaseConvNativeRefinement.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

(** The words the epilogue loads, read from the caller's view at each view's parameter position. *)
Definition tqe_values_load cfg context memory (values:list runtime_binding) (views:list (nat*nat)) : nat->nat->option Z :=
  fun view n=>match find (fun entry=>Nat.eqb (fst entry) view) views with
    | Some (_,position)=>match argument_view values position with
      | Some descriptor=>Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
      | None=>None end
    | None=>None end.

(** The epilogue's word at output [idx = r*OP + j] (channel [r mod OC]) of a chain word [c]. *)
Definition tqe_epilogue_word hw syntax ids s epilogue (load:nat->nat->option Z) (idx:nat) (c:Z) : Z :=
  let lout:=Z.of_nat (tq_out_plane s) in let oc:=Z.of_nat (tq_out_channels s) in
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  ep_word hw (wf_root syntax) epilogue (tqe_dot syntax) (tqe_fixed_values syntax ids r j (r mod oc)) idx load c.

(** The epilogue word of a checked recipe on the caller's memory. *)
Definition tqe_recipe_word cfg context memory values s (recipe:tqe_recipe) :=
  tqe_epilogue_word (config_hardware cfg) (tqr_syntax (tqer_phase recipe)) (tqr_ids (tqer_phase recipe)) s (tqer_epilogue recipe)
    (tqe_values_load cfg context memory values (tqer_views recipe)).

Lemma tqe_view_positions_find : forall parameters views positions,
  tqe_view_positions parameters views=Some positions ->
  forall view,In view views -> exists position,
    find (fun entry=>Nat.eqb (fst entry) view) positions=Some (view,position) /\
    wf_parameter_position parameters view=Some position.
Proof.
  intros parameters views;induction views as [|v rest IH];intros positions Positions view Member;[contradiction|].
  cbn [tqe_view_positions] in Positions.
  destruct (wf_parameter_position parameters v) as [p|] eqn:At;[|discriminate].
  destruct (tqe_view_positions parameters rest) as [others|] eqn:Others;[|discriminate].
  injection Positions as <-;cbn [find fst].
  destruct (Nat.eqb_spec v view) as [<-|Differ].
  - exists p;split;[reflexivity|exact At].
  - destruct Member as [Same|Member];[contradiction|].
    exact (IH _ eq_refl view Member).
Qed.

(** The epilogue's loads through the parameter environment equal the loads through the caller's
    values at the recipe's positions. *)
Lemma tqe_values_load_agree : forall cfg context memory parameters values env views positions,
  parameter_environment parameters values env ->
  tqe_view_positions parameters views=Some positions ->
  (forall view,In view views -> exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  forall view n,In view views ->
  tqe_event_load cfg context env memory view n=tqe_values_load cfg context memory values positions view n.
Proof.
  intros cfg context memory parameters values env views positions Environment Positions Fp32 view n Member.
  destruct (tqe_view_positions_find _ _ _ Positions _ Member) as [position [Found At]].
  destruct (Fp32 _ Member) as [descriptor Bound].
  destruct (wf_position_from_sound _ _ _ _ At) as [_ [ty ParameterAt]];rewrite Nat.sub_0_r in ParameterAt.
  destruct (Environment _ _ _ ParameterAt) as [binding [Value Known]].
  rewrite Bound in Known;injection Known as <-.
  unfold tqe_event_load,tqe_values_load;rewrite Bound,Found;unfold argument_view;rewrite Value;reflexivity.
Qed.

Theorem source_api_tf32_phase_epilogue_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tqe_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tq_run native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    erecipe Given recipe s g grid cfg context memory word.
  destruct (tqe_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [found [Origin [Bits [Found [Matches [Flag [ShapeIs [GeometryIs [EpilogueIs [RootIs [DotIs [RowIs [ColumnIs [ChannelIs
      [block [gridz [input_extent [weight_extent [output_extent [upper [Dimensions [Block [GridPositive [GridIs [InputExtent
      [WeightExtent [OutputExtent [Upper ViewExtents]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite Given in Found;injection Found as Same;subst found;rename Given into ERecipe.
  fold recipe in Matches,Flag,ShapeIs,GeometryIs,InputExtent,WeightExtent,OutputExtent,Upper.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tqe_check_recipe_sound _ _ ERecipe) as [Decoded SourceRecipe].
  fold recipe in Decoded,SourceRecipe.
  destruct (tqe_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [Epilogue [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition
      [ViewPositions [Views [TailViewsChecked RowsAt]]]]]]]]]]]].
  set (syntax:=tqr_syntax recipe) in *;set (ids:=tqr_ids recipe) in *;set (s:=tqr_shape recipe) in *;
    assert (SIs:tqr_shape recipe=s) by reflexivity;clearbody s.
  set (epilogue:=tqer_epilogue erecipe) in *.
  pose proof (tqe_source_checkb_sound _ _ _ _ Epilogue SourceChecked) as FactsE.
  pose proof (tqef_phase _ _ _ _ FactsE) as Facts.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ Facts)) as Shape.
  pose proof (tq_select_geometry_valid _ _ _ GeometryIs) as GeometryValid.
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] _] ReadViews].
  cbn [tgi_base tq_load_ids tgi_has_bias] in InputView,WeightView,ReadViews.
  unfold tqe_views_checkb in TailViewsChecked;apply Bool.andb_true_iff in TailViewsChecked as [TailViews TailRead].
  unfold tq_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tqr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  unfold tqe_rows_upper in Upper.
  destruct (find _ sites) as [[[position identity] upper']|] eqn:SiteFound;[|discriminate].
  injection Upper as ->.
  destruct (find_some _ _ SiteFound) as [Member SiteChecked].
  unfold tq_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tq_sizes_boundb in SizeBound.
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
  assert (Output:argument_view values (tqr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source and of the window axes. *)
  assert (Sizes:tqe_source_sizes s rows).
  { unfold tqe_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tq_in_channels s*tq_plane s)<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tq_out_plane s)<=(upper-1)*Z.of_nat (tq_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tq_in_channels s*tq_plane s)) in *;set (B:=Z.of_nat (tq_out_plane s)) in *.
    set (C:=(Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z) in *.
    set (D:=(Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  assert (Small:tq_axes_small s).
  { assert (0<=(upper-1)*Z.of_nat (tq_in_channels s*tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=(upper-1)*Z.of_nat (tq_out_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=Z.of_nat (tq_terms s)*Z.of_nat (tq_plane s))%Z by (apply Z.mul_nonneg_nonneg;lia).
    unfold tq_axes_small;lia. }
  destruct (tqe_source_kernel_bytes syntax ids s parameters (tqr_output_position recipe) cfg context epilogue FactsE Small
    OutputView ReadViews (ex_intro _ out_type ViewAt) TailViews TailRead (argument_environment arguments) (session_schema _ session)
    values entries output_view xview wview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tq_out_plane s))=(n*tq_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  assert (InputArgument:argument_view values (tqr_input_position recipe)=Some xview).
  { destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
    destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
    rewrite Hx in InputKnown;injection InputKnown as <-;unfold argument_view;rewrite InputValue;reflexivity. }
  assert (WeightArgument:argument_view values (tqr_weight_position recipe)=Some wview).
  { destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
    destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
    rewrite Hw in WeightKnown;injection WeightKnown as <-;unfold argument_view;rewrite WeightValue;reflexivity. }
  (* The epilogue's loads. *)
  assert (Loads:forall view k,In view (ep_tail_views epilogue) ->
    tqe_event_load cfg context (argument_environment arguments) memory view k=
    tqe_values_load cfg context memory values (tqer_views erecipe) view k).
  { apply (tqe_values_load_agree cfg context memory parameters values _ _ _ ParameterEnvironment ViewPositions).
    intros view InTail.
    assert (Fp32:subgroup_caller_fp32_viewb parameters view=true) by (exact (proj1 (forallb_forall _ _) TailViews view InTail)).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment Fp32) as [descriptor [TailBound _]].
    exists descriptor;exact TailBound. }
  pose proof RowsValue as RowsArgument.
  replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  exists n,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact Output|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tqe_source_payload syntax ids s cfg context epilogue
      (tqe_event_load cfg context (argument_environment arguments) (listed_memory entries)) (listed_memory entries) xview wview)).
    - exact Bytes.
    - intros o _;unfold tqe_source_payload,tqe_source_word;f_equal.
      unfold word,tqe_recipe_word,tqe_epilogue_word;fold epilogue;fold recipe;fold syntax;fold ids.
      rewrite (ep_word_load_ext _ _ _ _ _ _ _ _ _ Loads).
      f_equal.
      exact (tq_source_word_value (tqe_projection syntax ids) ids s cfg context memory xview wview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tq_shape_validb s=true) by exact (tqf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tq_finished_run_exists native s g n grid _ _ ShapeValid GeometryValid GridPos _ Admissible Conforming Responds (Valid wview)
      (Valid xview) tg_initial (tq_initial_inv native s g n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tq_run_inv_preserved native s g n grid _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tq_initial_inv native s g n grid _ _ GridPos) Runs) as Inv.
    pose proof (tq_maximal_finished native s g n grid _ _ ShapeValid GeometryValid GridPos _ Admissible Conforming Responds (Valid wview)
      (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tq_finished_outputs_related_at params Admissible native s g n grid _ _ state Conforming ShapeValid GeometryValid GridPos (Valid wview)
      (Valid xview) Inv Done idx Idx).
Qed.
Theorem source_api_tf32_phase_epilogue_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tqe_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tq_run native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_epilogue_refinement_views_at _ a100_tc_profile_admissible). Qed.

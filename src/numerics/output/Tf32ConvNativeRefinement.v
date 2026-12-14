(** Native TF32 tensor-core convolution kernels (emit/Tf32ConvPrinter.v) refine the immutable
    admitted source numerically. For every caller accepted by the original contract: the source run
    writes the declared word of every output and nothing else; the TF32 machine has a finished run;
    and every maximal machine run is finished and publishes exactly one word per output: the bias
    epilogue (one FP32 addition of the channel's bias word with a bias, else the word itself) of a
    chain that equals the source chain or lies within [tg_output_budget] FP32 units of it. The
    source chain is the FP32 FMA chain of the inside (unpadded) terms.

    The theorem has the shape of [source_api_tf32_mma_refinement] (#366). The two device premises are
    hypotheses, never axioms: [a100_mma_tf32_numerical_conformance] (the measured envelope of
    mma.sync.m16n8k8 f32.tf32) and [mma_tf32_native_responds] (the instruction produces a word). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

(** The declared source word of output element [idx = r*OP + j] over the caller's initial words. *)
Definition tg_value_word s cfg context memory xview wview bview (idx:nat) : Z :=
  let r:=(idx/tg_out_plane s)%nat in
  tg_source_value s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
    (tc_view_words cfg context memory bview) (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s).
Definition tg_value_payload s cfg context memory xview wview bview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tg_value_word s cfg context memory xview wview bview idx).

(** The published outputs of a machine state: the epilogue of a chain related to the source chain. *)
Definition tg_outputs_related s cfg context memory xview wview bview rows (state:tg_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
  let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
  let j:=(idx mod tg_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) chain.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The relation under a TF32 m16n8k8 profile (#561). *)
Definition tg_outputs_related_at params s cfg context memory xview wview bview rows (state:tg_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  forall idx,(idx<rows*tg_out_plane s)%nat ->
  let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
  let j:=(idx mod tg_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) chain.
Lemma tg_outputs_related_profile : forall s cfg context memory xview wview bview rows state,
  tg_outputs_related s cfg context memory xview wview bview rows state<->tg_outputs_related_at a100_mma_tf32_envelope_parameters s cfg context memory xview wview bview rows state.
Proof. reflexivity. Qed.

Lemma tg_reference_cells_ext : forall first second outputs cells,(forall o,In o outputs -> first o=second o) ->
  warp_fold_reference_cells first outputs cells=warp_fold_reference_cells second outputs cells.
Proof.
  intros first second outputs cells Same;induction outputs as [|o rest IH];[reflexivity|].
  cbn [warp_fold_reference_cells];rewrite IH by (intros;apply Same;right;assumption);rewrite Same by (left;reflexivity);reflexivity.
Qed.

Lemma tg_select_geometry_valid : forall limit s g,tg_select_geometry limit s=Some g -> tg_geometry_validb s g=true.
Proof.
  intros limit s g Selected;unfold tg_select_geometry in Selected.
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  destruct (filter (tg_geometry_fitsb limit s) _) as [|first rest] eqn:Filtered.
  - (* no candidate fits the A stages: the whole-buffer epilogue (#431) *)
    destruct (filter (tg_geometry_fits_wideb limit s) _) as [|wide others] eqn:Wide;[discriminate|].
    injection Selected as <-.
    assert (In wide (filter (tg_geometry_fits_wideb limit s) (map (tg_geometry_of s) (tg_candidates s)))) as Member
      by (rewrite Wide;left;reflexivity).
    apply filter_In in Member as [_ Fits].
    unfold tg_geometry_fits_wideb in Fits;repeat rewrite Bool.andb_true_iff in Fits;tauto.
  - injection Selected as <-.
    assert (In first (filter (tg_geometry_fitsb limit s) (map (tg_geometry_of s) (tg_candidates s)))) as Member
      by (rewrite Filtered;left;reflexivity).
    apply filter_In in Member as [_ Fits].
    unfold tg_geometry_fitsb in Fits;repeat rewrite Bool.andb_true_iff in Fits;tauto.
Qed.

(** The refinement, naming the caller views at the recipe's input and weight argument positions
    (#462: the value premises of those arguments reach the machine words through them). *)
Lemma tg_conv_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values
  entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists recipe rows output_view xview wview bview allocation final,
  source_contract_index target=Index64 /\ tg_check_recipe function=Some recipe /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    s g grid cfg context memory.
  destruct (tg_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag [ShapeIs [GeometryIs [block [gridz [input_extent [weight_extent
      [output_extent [bias_extent [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent [BiasExtent
      Site]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;clearbody s;subst s.
  fold g in GeometryIs.
  destruct (tg_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tg_source_recipe_sound _ _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views
      [RowsAt BiasPosition]]]]]]]]]].
  set (syntax:=tgr_syntax recipe) in *;set (ids:=tgr_ids recipe) in *;set (s:=tgr_shape recipe) in *;assert (SIs:tgr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tg_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_select_geometry_valid _ _ _ GeometryIs) as GeometryValid.
  unfold tg_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[[InputView WeightView] OutputView] BiasView] ReadViews].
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
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tg_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered] BiasCovered].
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
  assert (BiasBound:exists bview,tg_bias s=true -> argument_environment arguments (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 bview)).
  { destruct (tg_bias s) eqn:Bias;[|exists xview;intros X;discriminate X].
    rewrite <-(tgf_bias _ _ _ Facts) in Bias;rewrite Bias in BiasView.
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BiasView) as [bview [Hb _]].
    exists bview;intros _;exact Hb. }
  destruct BiasBound as [bview Hb].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (tgr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  destruct (wf_position_from_sound _ _ _ _ InputPosition) as [_ [in_type InputAt]];rewrite Nat.sub_0_r in InputAt.
  destruct (ParameterEnvironment _ _ _ InputAt) as [input_binding [InputValue InputKnown]].
  rewrite Hx in InputKnown;injection InputKnown as <-.
  assert (InputArgument:argument_view values (tgr_input_position recipe)=Some xview)
    by (unfold argument_view;rewrite InputValue;reflexivity).
  destruct (wf_position_from_sound _ _ _ _ WeightPosition) as [_ [weight_type WeightAt]];rewrite Nat.sub_0_r in WeightAt.
  destruct (ParameterEnvironment _ _ _ WeightAt) as [weight_binding [WeightValue WeightKnown]].
  rewrite Hw in WeightKnown;injection WeightKnown as <-.
  assert (WeightArgument:argument_view values (tgr_weight_position recipe)=Some wview)
    by (unfold argument_view;rewrite WeightValue;reflexivity).
  (* Index sizes of the source. *)
  assert (Sizes:tg_source_sizes s rows).
  { unfold tg_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tg_in_channels s*tg_plane s)<=(upper-1)*Z.of_nat (tg_in_channels s*tg_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tg_out_plane s)<=(upper-1)*Z.of_nat (tg_out_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tg_in_channels s*tg_plane s)) in *;set (B:=Z.of_nat (tg_out_plane s)) in *.
    set (C:=(Z.of_nat (tg_out_channels s)*Z.of_nat (tg_terms s))%Z) in *.
    set (D:=(Z.of_nat (tg_terms s)*Z.of_nat (tg_plane s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  destruct (tg_source_kernel_bytes syntax ids s parameters (tgr_output_position recipe) cfg context Facts
    OutputView ReadViews (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view xview wview bview rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw Hb RowsKnown
    ltac:(lia) Sizes Run) as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tg_out_plane s))=(n*tg_out_plane s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists recipe,n,output_view,xview,wview,bview,allocation,final.
  split;[exact Index|split;[exact Recipe|split;[exact InputArgument|split;[exact WeightArgument|]]]].
  split;[exact Execute|split;[exact Present|split]].
  { rewrite <-(tg_reference_cells_ext (tg_source_payload ids s cfg context memory xview wview bview)
      (tg_value_payload s cfg context memory xview wview bview)).
    - exact Bytes.
    - intros o _;unfold tg_source_payload,tg_value_payload,tg_value_word;f_equal.
      exact (tg_source_word_value syntax ids s cfg context memory xview wview bview o Facts). }
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tg_shape_validb s=true) by exact (tgf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tg_finished_run_exists native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) tg_initial (tg_initial_inv native s g n grid _ _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tg_run_inv_preserved native s g n grid _ _ _ ShapeValid GeometryValid GridPos actions tg_initial state
      (tg_initial_inv native s g n grid _ _ _ GridPos) Runs) as Inv.
    pose proof (tg_maximal_finished native s g n grid _ _ _ ShapeValid GeometryValid GridPos params Admissible Conforming Responds (Valid wview)
      (Valid xview) state Inv Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r b oc j.
    exact (tg_finished_outputs_related_at params Admissible native s g n grid _ _ _ state Conforming ShapeValid GeometryValid GridPos (Valid wview)
      (Valid xview) Inv Done idx Idx).
Qed.
Lemma tg_conv_refinement_views : forall target (session:source_session target) bits sites source function plan values
  entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists recipe rows output_view xview wview bview allocation final,
  source_contract_index target=Index64 /\ tg_check_recipe function=Some recipe /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (tg_conv_refinement_views_at _ a100_tc_profile_admissible). Qed.

Theorem source_api_tf32_conv_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values
  entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    s g grid cfg context memory.
  destruct (tg_conv_refinement_views_at params Admissible target session bits sites source function plan values entries native Conforming Responds
    Selected BoundPlan Input) as [recipe [rows [output_view [xview [wview [bview [allocation [final [_ [_ [_ [_ Rest]]]]]]]]]]]].
  exists rows,output_view,xview,wview,bview,allocation,final;exact Rest.
Qed.
Theorem source_api_tf32_conv_refinement : forall target (session:source_session target) bits sites source function plan values
  entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (exists actions state,tg_run native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (source_api_tf32_conv_refinement_at _ a100_tc_profile_admissible). Qed.


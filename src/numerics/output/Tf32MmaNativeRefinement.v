(** Native TF32 tensor-core Conv1d kernels (#366) refine the immutable admitted
    source numerically. For every caller accepted by the original contract:
    the source run writes the declared sequential TF32 chain of every output
    and nothing else; the TF32 machine has a finished run; and every maximal
    machine run is finished and publishes exactly one word per output, equal
    to the source word or within [tc_output_budget] FP32 units of it.

    The two device premises are hypotheses, never axioms:
    [a100_mma_tf32_numerical_conformance] (the measured envelope of
    mma.sync.m16n8k8 f32.tf32) and [mma_tf32_native_responds] (the instruction
    produces a word). *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32MmaRuns Tf32SourceTemplate Tf32SourceFacts Tf32SourceKernel Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

(** The published outputs of a machine state are related to the source words. *)
Definition tc_outputs_related s cfg context memory xview wview rows (state:tc_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tc_out_length s)%nat ->
  let r:=(idx/tc_out_length s)%nat in
  exists v,tc_log_word (tc_log state) idx=Some v /\
    tc_output_related (tc_output_budget s w x (r/tc_out_channels s) (r mod tc_out_channels s) (idx mod tc_out_length s))
      (tc_source_word s cfg context memory xview wview idx) v.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The relation under a TF32 m16n8k8 profile (#561). *)
Definition tc_outputs_related_at params s cfg context memory xview wview rows (state:tc_state) :=
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  forall idx,(idx<rows*tc_out_length s)%nat ->
  let r:=(idx/tc_out_length s)%nat in
  exists v,tc_log_word (tc_log state) idx=Some v /\
    tc_output_related (tc_output_budget_at params s w x (r/tc_out_channels s) (r mod tc_out_channels s) (idx mod tc_out_length s))
      (tc_source_word s cfg context memory xview wview idx) v.
Lemma tc_outputs_related_profile : forall s cfg context memory xview wview rows state,
  tc_outputs_related s cfg context memory xview wview rows state<->tc_outputs_related_at a100_mma_tf32_envelope_parameters s cfg context memory xview wview rows state.
Proof. reflexivity. Qed.

Lemma tc_rows_area : forall s rows upper,tc_shape_facts s -> (0<=rows<upper)%Z ->
  (Z.of_nat (tc_active_batches s (Z.to_nat (upper-1))*tc_in_channels s*tc_length s)<2147483648)%Z ->
  (rows*Z.of_nat (tc_in_channels s*tc_length s)<=512*2147483648)%Z.
Proof.
  intros s rows upper Shape Rows Area.
  set (n:=Z.to_nat rows).
  assert (RowsN:rows=Z.of_nat n) by (unfold n;lia).
  assert (Le:(n<=Z.to_nat (upper-1))%nat) by (unfold n;lia).
  pose proof (tcs_oc16 _ Shape);pose proof (tcs_warps _ Shape);pose proof (tcs_oc_max _ Shape).
  set (OC:=tc_out_channels s) in *.
  assert (Ceil:(n<=OC*tc_active_batches s n)%nat).
  { unfold tc_active_batches;fold OC;pose proof (Nat.div_mod (n+OC-1) OC ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n+OC-1) OC ltac:(lia));lia. }
  assert (Mono:(tc_active_batches s n<=tc_active_batches s (Z.to_nat (upper-1)))%nat).
  { unfold tc_active_batches;apply Nat.Div0.div_le_mono;lia. }
  rewrite RowsN,<-Nat2Z.inj_mul.
  apply (Z.le_trans _ (Z.of_nat (OC*(tc_active_batches s (Z.to_nat (upper-1))*tc_in_channels s*tc_length s)))).
  - apply Nat2Z.inj_le;apply (Nat.le_trans _ (OC*tc_active_batches s n*(tc_in_channels s*tc_length s)));[nia|].
    rewrite <-!Nat.mul_assoc;apply Nat.mul_le_mono_l,Nat.mul_le_mono_r,Mono.
  - rewrite Nat2Z.inj_mul;apply Z.mul_le_mono_nonneg;lia.
Qed.

Theorem source_api_tf32_mma_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan values entries
  native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tcp_shape plan in let grid:=tcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tc_source_payload s cfg context memory xview wview) (seq 0 (rows*tc_out_length s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tc_run native s rows grid w x actions tc_initial state /\ tc_finished s rows grid state) /\
  (forall actions state,tc_run native s rows grid w x actions tc_initial state ->
    (forall action next,~tc_step native s rows grid w x action state next) ->
    tc_finished s rows grid state /\ tc_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming Responds original Selected BoundPlan Input
    s grid cfg context memory.
  destruct (tc_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Recipe [Matches [Flag [ShapeIs [block [gridz [input_extent [weight_extent [output_extent
      [Dimensions [Block [GridPositive [GridIs [InputExtent [WeightExtent [OutputExtent Site]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;clearbody s;subst s.
  destruct (tc_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (tc_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [SourceShape [SourceChecked [InputPosition [WeightPosition [OutputPosition [RowsPosition [Views RowsAt]]]]]]]]].
  set (syntax:=tcr_syntax recipe) in *;set (ids:=tcr_ids recipe) in *;set (s:=tcr_shape recipe) in *;assert (SIs:tcr_shape recipe=s) by reflexivity;clearbody s.
  pose proof (tc_source_checkb_sound _ _ _ SourceChecked) as Facts.
  pose proof (tc_shape_validb_facts _ (tsf_shape _ _ _ Facts)) as Shape.
  unfold tc_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[InputView WeightView] OutputView] ReadViews].
  unfold tc_origin_matchesb in Matches.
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
  set (parameters:=decoded_function_parameters (tcr_decoded recipe)) in *.
  (* The caller bound on [rows]. *)
  apply existsb_exists in Site as [[[position identity] upper] [Member SiteChecked]].
  unfold tc_bound_siteb in SiteChecked;repeat rewrite Bool.andb_true_iff in SiteChecked.
  destruct SiteChecked as [[[[[[[SitePosition SiteIdentity] SitePositive] Covered] SizeBound] InputCovered] WeightCovered]
    BatchCovered].
  apply Nat.eqb_eq in SitePosition,SiteIdentity;subst position identity.
  unfold tc_sizes_boundb in SizeBound.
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
  assert (Output:argument_view values (tcr_output_position recipe)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Index sizes of the source. *)
  pose proof (tcs_oc_max _ Shape) as OcMax;pose proof (tcs_terms _ Shape) as TermsMax;pose proof (tcs_ic8 _ Shape) as Ic8.
  pose proof (tcs_blocks _ Shape) as Blocks;pose proof (tcs_kernel _ Shape) as Kernel;pose proof (tcs_length _ Shape) as Length.
  assert (Sizes:tc_source_sizes s rows).
  { unfold tc_source_sizes.
    assert (RowsIn:(rows*Z.of_nat (tc_in_channels s*tc_length s)<=(upper-1)*Z.of_nat (tc_in_channels s*tc_length s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowsOut:(rows*Z.of_nat (tc_out_length s)<=(upper-1)*Z.of_nat (tc_out_length s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    set (A:=Z.of_nat (tc_in_channels s*tc_length s)) in *;set (B:=Z.of_nat (tc_out_length s)) in *.
    set (C:=(Z.of_nat (tc_out_channels s)*Z.of_nat (tc_terms s))%Z) in *.
    set (D:=(Z.of_nat (tc_terms s)*Z.of_nat (tc_length s))%Z) in *.
    set (E:=(rows*A)%Z) in *;set (F:=((upper-1)*A)%Z) in *;set (G:=(rows*B)%Z) in *;set (H:=((upper-1)*B)%Z) in *.
    lia. }
  destruct (tc_source_kernel_bytes syntax ids s parameters (tcr_output_position recipe) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view xview wview
    rows budget [] final Contract Flag ParameterEnvironment Output ContextChecked Hx Hw RowsKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows).
  assert (Seq:Z.to_nat (rows*Z.of_nat (tc_out_length s))=(n*tc_out_length s)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
  exists n,output_view,xview,wview,allocation,final.
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  (* The machine. *)
  assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
    by (intros view i;apply tc_load_word_valid).
  assert (ShapeValid:tc_shape_validb s=true) by exact (tsf_shape _ _ _ Facts).
  assert (GridPos:(0<grid)%nat) by (unfold grid;rewrite GridIs;lia).
  cbv zeta.
  split.
  - exact (tc_finished_run_exists native s n grid _ _ ShapeValid GridPos params Admissible Conforming Responds (Valid wview) (Valid xview) tc_initial
      (tc_initial_inv native s n grid _ _ GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tc_run_inv_preserved native s n grid _ _ ShapeValid GridPos actions tc_initial state
      (tc_initial_inv native s n grid _ _ GridPos) Runs) as Inv.
    pose proof (tc_maximal_finished native s n grid _ _ ShapeValid GridPos params Admissible Conforming Responds (Valid wview) (Valid xview) state Inv
      Maximal) as Done.
    split;[exact Done|].
    intros idx Idx r.
    assert (LoutPos:(0<tc_out_length s)%nat) by (unfold tc_out_length;lia).
    assert (OcPos:(0<tc_out_channels s)%nat) by (pose proof (tcs_warps _ Shape);pose proof (tcs_oc16 _ Shape);lia).
    rewrite (tc_source_word_value s cfg context memory xview wview idx OcPos LoutPos).
    exact (tc_finished_outputs_related_at params Admissible native s n grid _ _ state Conforming ShapeValid GridPos (Valid wview) (Valid xview) Inv Done idx Idx).
Qed.
Theorem source_api_tf32_mma_refinement : forall target (session:source_session target) bits sites source function plan values entries
  native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tc_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=tcp_shape plan in let grid:=tcp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tc_source_payload s cfg context memory xview wview) (seq 0 (rows*tc_out_length s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tc_run native s rows grid w x actions tc_initial state /\ tc_finished s rows grid state) /\
  (forall actions state,tc_run native s rows grid w x actions tc_initial state ->
    (forall action next,~tc_step native s rows grid w x action state next) ->
    tc_finished s rows grid state /\ tc_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_mma_refinement_at _ a100_tc_profile_admissible). Qed.

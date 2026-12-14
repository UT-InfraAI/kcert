(** * Proved native emission of the implicit-GEMM FP32 convolution (#1700).

    For a handle of [contraction.ordered_fp32_conv] whose native plan
    ([oc_native_plan_of], the plan emit/OrderedTileConvPrinter.v would print)
    passes the gate below, the emitter prints the ordered-tile-sync candidate
    ([ots_candidate_module], forms/ordered_tile_sync) with [ots_conv] set: the
    weight is the operand [A] and the input, read through the im2col map, is
    the operand [B]. Every other handle keeps the legacy text.

    The labels:
    - [OcsProved]: the text is the generic print of the proved candidate;
    - [OcsProvedHinted]: that text with one added [nvvm.minctasm] attribute
      ([occupancy_hinted_emission]), which the theorem does not cover;
    - [OcsLegacy]: the text of the legacy emitter.

    Main theorems: [ocs_emit_proved_sound], [ocs_emit_fallback] and
    [tracked_ocs_emit_sound]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Arith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes NormalizedTypes.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation NormalizedInvocation OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvMachine ConvSourceTemplate ConvSourceFacts ConvSourceKernel ConvRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter SubgroupNativeAdmission OccupancyHint.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission LaunchRefinement.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass
 NumericalExecutionHandle.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsCandidate OtsCallerFacts OtsBridge OtsStage OtsPass.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext TrackedExecutionHistory.
From Kcert.Core Require Import OrderedTileGemmRefinement OrderedTileConvRefinement OrderedTileConvEmission OrderedTileSyncEmission
 TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

(** ** The recipe: K window, occupancy hint and covered shapes
    Cost choices, not proof obligations. The grid and the block size do not
    depend on the K window, so the candidate may use its own.
    - A 1x1 kernel whose terms fill the caller's window once and a bit runs
      the main loop for one iteration; it gets windows of 16 and no hint.
    - A larger kernel gets windows of 8 when the caller's window is smaller,
      or leaves a remainder after two or more windows.
    - Kernels of 25 or more taps and 200 or more terms keep the legacy text,
      which reads the term offsets from a shared table. *)
Definition ocs_single_window cs (t:gt_tile) :=
  Nat.eqb (oc_taps cs) 1 && Nat.eqb (oc_terms cs/gt_bk t) 1 && Nat.leb 32 (oc_terms cs).
Definition ocs_window cs (t:gt_tile) : nat :=
  if Nat.eqb (oc_taps cs) 1 then if ocs_single_window cs t then 16 else gt_bk t
  else if Nat.ltb (gt_bk t) 8 || (Nat.leb (2*gt_bk t) (oc_terms cs) && negb (Nat.eqb (oc_terms cs mod gt_bk t) 0)) then 8
  else gt_bk t.
Definition ocs_tile (limit:nat) cs s (t:gt_tile) : gt_tile :=
  let own:={|gt_bm:=gt_bm t;gt_bn:=gt_bn t;gt_bk:=ocs_window cs t;gt_wm:=gt_wm t;gt_wn:=gt_wn t;gt_lm:=gt_lm t|} in
  if gt_validb s own && gt_print_tileb limit own then own else t.
Definition ocs_hint cs (t:gt_tile) (blocks:nat) : option Z :=
  if ocs_single_window cs t then None else Some (tc_fast_z blocks).
Definition ocs_coveredb cs := negb (Nat.leb 25 (oc_taps cs) && Nat.leb 200 (oc_terms cs)).

(** ** Shapes measured below the parity threshold (#1700)
    Not part of the recipe: the convolutions whose proved text measured below
    0.95x of the legacy text on A100 or GH200 under the parity rule of
    docs/TRUST_BOUNDARY.md (ci/printer_parity.json, evidence
    docs/validation/printer_parity/1700-conv-a100.json and 1700-conv-gh200.json)
    keep the legacy text. Each entry is the convolution and the stage's seven
    integers; the comment names the legacy text (SHA-256 prefix) and the
    measured ratios. The redesign of the occupancy hint that these shapes point
    to is #1734. *)
Definition ocs_conv_shape oc ic d h w kd kh kw : oc_shape :=
  {| oc_out_channels:=oc; oc_in_channels:=ic; oc_depth:=d; oc_height:=h; oc_width:=w; oc_kernel_d:=kd; oc_kernel_h:=kh; oc_kernel_w:=kw |}.
Definition ocs_kept_legacy_shapes : list (oc_shape * list Z) := [
  (* f5c05cc48b5c: A100 0.735x, GH200 0.793x *)
  (ocs_conv_shape 24 3 24 32 32 3 3 3, [24;64;24;24;64;2;1]%Z);
  (* c37c92bc2d2d: A100 0.810x, GH200 0.788x *)
  (ocs_conv_shape 16 3 16 32 32 3 3 3, [16;64;24;16;64;2;1]%Z);
  (* 40502b2ca2e0: A100 0.864x, GH200 0.869x *)
  (ocs_conv_shape 16 6 1 14 14 1 5 5, [16;64;8;16;64;2;1]%Z);
  (* 0b994b6c7f78: A100 0.911x, GH200 0.988x *)
  (ocs_conv_shape 96 48 1 57 57 1 3 3, [96;64;8;48;32;4;1]%Z);
  (* 4744fb13d934: A100 0.938x (no GH200 cell) *)
  (ocs_conv_shape 64 64 1 226 226 1 3 3, [64;128;16;16;64;2;1]%Z);
  (* c6f5e5ef01d9: A100 1.083x, GH200 0.754x *)
  (ocs_conv_shape 64 16 1 256 256 1 3 3, [32;64;40;16;64;2;1]%Z)].
Definition ocs_shape_eqb (a b:oc_shape) :=
  Nat.eqb (oc_out_channels a) (oc_out_channels b) && Nat.eqb (oc_in_channels a) (oc_in_channels b) &&
  Nat.eqb (oc_depth a) (oc_depth b) && Nat.eqb (oc_height a) (oc_height b) && Nat.eqb (oc_width a) (oc_width b) &&
  Nat.eqb (oc_kernel_d a) (oc_kernel_d b) && Nat.eqb (oc_kernel_h a) (oc_kernel_h b) && Nat.eqb (oc_kernel_w a) (oc_kernel_w b).
Fixpoint ocs_integers_eqb (a b:list Z) : bool :=
  match a,b with
  | [],[]=>true
  | x::a',y::b'=>Z.eqb x y && ocs_integers_eqb a' b'
  | _,_=>false end.
Definition ocs_kept_legacyb (cs:oc_shape) (integers:list Z) :=
  existsb (fun entry=>ocs_shape_eqb (fst entry) cs && ocs_integers_eqb (snd entry) integers) ocs_kept_legacy_shapes.

Definition ocs_plan_of_print_plan (selector:kernel_selector) (limit:nat) (plan:oc_print_plan) : ots_plan :=
  let gemm:=ocp_gemm plan in
  {| ots_shape:=gtp_shape gemm; ots_tile:=ocs_tile limit (ocp_conv plan) (gtp_shape gemm) (gtp_tile gemm);
     ots_a_extent:=gtp_a_extent gemm; ots_b_extent:=gtp_b_extent gemm; ots_c_extent:=gtp_c_extent gemm;
     ots_symbol:=selector_function selector; ots_module:=selector_module selector;
     ots_wide:=false; ots_late:=true; ots_conv:=Some (ocp_conv plan); ots_ep:=None |}.

(** The callers are [(input, weight, output, rows)], parameters [0 .. 3]. *)
Definition ocs_positionsb (plan:oc_print_plan) :=
  let gemm:=ocp_gemm plan in
  Nat.eqb (gtp_b gemm) 0 && Nat.eqb (gtp_a gemm) 1 && Nat.eqb (gtp_c gemm) 2 && Nat.eqb (gtp_rows gemm) 3.
Definition ocs_emit_gateb (selector:kernel_selector) (limit:nat) (plan:oc_print_plan) :=
  ocs_positionsb plan && ocs_coveredb (ocp_conv plan) && ots_gateb (ocs_plan_of_print_plan selector limit plan) limit.
Lemma ocs_emit_gate_positions : forall selector limit plan, ocs_emit_gateb selector limit plan=true -> ocs_positionsb plan=true.
Proof. intros selector limit plan Gate; unfold ocs_emit_gateb in Gate; rewrite !Bool.andb_true_iff in Gate; tauto. Qed.

(** ** The native plan, as the legacy conv path computes it *)
Definition ocs_native_print_plan target session (handle:source_handle target session) (include_noalias:bool) (integers:list Z)
  : option oc_print_plan :=
  let schema:=session_schema _ session in let source:=stage_source _ _ _ _ _ handle in
  let parameters:=ots_emit_parameters target session handle in
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan (source_contract_index target) parameters schema source,
    contract_native_alignment_plan parameters schema source with
  | Some sites,Some _=>match gt_module_function source with
    | Some function=>oc_native_plan_of (Some (source_api_native_origin target session)) (ots_emit_bits target) integers
        (ots_emit_flags target session handle include_noalias) sites function
    | None=>None end
  | _,_=>None end else None.

(** ** The source obligation for the handle's stage *)
Theorem ocs_handle_source_form_of : forall target session (handle:source_handle target session) include_noalias integers plan
  selector limit,
  ocs_native_print_plan target session handle include_noalias integers=Some plan ->
  ocs_positionsb plan=true ->
  source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)=ots_signature (ocs_plan_of_print_plan selector limit plan) ->
  ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) (ocs_plan_of_print_plan selector limit plan).
Proof.
  intros target session handle include_noalias integers plan selector limit Native Positions Parameters.
  unfold ocs_native_print_plan in Native; cbv zeta in Native.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:BoundPlan; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _); [|discriminate].
  destruct (gt_module_function _) as [function|]; [|discriminate].
  set (original:=source_api_native_origin target session) in *.
  destruct (oc_native_plan_requires_recipe _ _ _ _ _ _ _ Native)
    as [actual [recipe [requested [blocks [Origin [_ [Recipe [_ [Matches [Flag [_ [ConvIs _]]]]]]]]]]]].
  injection Origin as Same; rewrite <-Same in Matches.
  destruct (cs_check_recipe_sound _ _ Recipe) as [_ SourceRecipe].
  destruct (cs_source_recipe_sound _ _ _ _ _ _ _ _ SourceRecipe) as [_ [_ [_ [SourceChecked _]]]].
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ (cs_source_checkb_sound _ _ _ SourceChecked))) as ShapeFacts.
  rewrite <-ConvIs in ShapeFacts.
  assert (Index:source_contract_index target=Index64).
  { unfold cs_origin_matchesb in Matches.
    change (subgroup_origin_index original) with (source_contract_index target) in Matches.
    destruct (source_contract_index target); first [reflexivity|discriminate]. }
  assert (Flags:ots_emit_flags target session handle include_noalias=
    native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)).
  { unfold ots_emit_flags in Flag |- *; destruct include_noalias.
    - unfold ots_emit_parameters; rewrite <-(stage_parameters _ _ _ _ _ handle); reflexivity.
    - exfalso; rewrite ots_map_false_nth in Flag; discriminate. }
  rewrite Flags in Native.
  rewrite Index in BoundPlan; unfold ots_emit_parameters in BoundPlan; rewrite <-(stage_parameters _ _ _ _ _ handle) in BoundPlan.
  intros values entries memory va vb vc vd alloc_c rows kact spare Caller Values Counted Found Outcome.
  assert (Caller0:source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) (serial_input values entries)).
  { apply (proj2 (source_stage_same_signature _ _ _ _ _ _ _ (stage_parameters _ _ _ _ _ handle) _)); exact Caller. }
  pose proof (stage_refinement _ _ _ _ _ handle _ _ Caller0 Outcome) as Outcome0.
  pose proof Caller0 as [values' [entries' [SameInput [Contract Global]]]].
  injection SameInput as <- <-.
  assert (Input:source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true).
  { unfold source_api_input_check; apply Bool.andb_true_iff; split; [apply check_input_contract_spec; exact Contract|exact Global]. }
  pose proof (oc_source_positioned target session (ots_emit_bits target) integers sites (stage_source _ _ _ _ _ handle) function plan
    values entries Native BoundPlan Input) as Positioned; cbv zeta in Positioned.
  destruct Positioned as [px [pw [po [pr [tx [tw [ty [rows' [output_view [xview [wview [allocation [final
    [[PW [VW [PX [VX [PO [VO [PR VR]]]]]]] [Execute [Present [ShapeIs [Bytes _]]]]]]]]]]]]]]]]]].
  (* The operands are at the candidate's positions. *)
  pose proof Positions as Pos; unfold ocs_positionsb in Pos; cbv zeta in Pos; rewrite !Bool.andb_true_iff, !Nat.eqb_eq in Pos.
  destruct Pos as [[[B0 A1] C2] R3].
  change (subgroup_origin_parameters (source_api_native_origin target session)) with (checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))
    in PW, PX, PO, PR.
  rewrite (stage_parameters _ _ _ _ _ handle) in PW, PX, PO, PR.
  change (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    with (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) in PW, PX, PO, PR.
  rewrite Parameters in PW, PX, PO, PR.
  apply ots_signature_position in PW, PX, PO, PR.
  rewrite A1 in PW; rewrite B0 in PX; rewrite C2 in PO; rewrite R3 in PR; subst pw px po pr.
  rewrite Values in VW, VX, VO, VR; cbn in VW, VX, VO, VR.
  injection VW as VW; injection VX as VX; injection VO as VO; injection VR as VR.
  apply Nat2Z.inj in VR; subst wview xview output_view rows'.
  cbn [ots_count_ok ocs_plan_of_print_plan ots_conv] in Counted; subst kact.
  rewrite Found in Present; injection Present as <-.
  (* The serial source is deterministic. *)
  pose proof Execute as Run; unfold source_api_execute in Run; rewrite Input in Run.
  unfold source_api_run in Run; cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached; try discriminate.
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ (session_admission _ session) _ _ _ _ _ _
    Contract Global Attached Run Outcome0) as Same_memory.
  unfold ots_core_form, ots_ep_apply, ots_ep_on; cbn [ocs_plan_of_print_plan ots_shape ots_ep].
  assert (Columns:gt_columns (gtp_shape (ocp_gemm plan))=oc_out_plane (ocp_conv plan)) by (rewrite ShapeIs; reflexivity).
  rewrite Columns.
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Same_memory|].
  eapply byte_memory_equiv_trans; [apply caller_result_equiv; exact Bytes|].
  eapply byte_memory_equiv_trans; [apply ots_caller_result_output; [reflexivity|exact Found]|].
  erewrite gt_reference_cells_ext; [apply byte_memory_equiv_refl|].
  intros index _; cbv beta; f_equal.
  rewrite <-(oc_gemm_output (ocp_conv plan) (gt_rows_cap (gtp_shape (ocp_gemm plan)))), <-ShapeIs
    by first [exact (ocs_oc _ ShapeFacts)|apply Nat.mod_upper_bound; pose proof (oc_out_plane_positive _ ShapeFacts); lia].
  apply ots_gt_output_ext; intros k _; [reflexivity|symmetry; apply ots_b_operand_conv; reflexivity].
Qed.

Definition ocs_handle_source_form target session (handle:source_handle target session) include_noalias integers plan
  (Native:ocs_native_print_plan target session handle include_noalias integers=Some plan) (Positions:ocs_positionsb plan=true)
  : option (ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
      (stage_checked _ _ _ _ _ handle) (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan)) :=
  match ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan)) as same
    return (ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan))=same -> option _) with
  | true=>fun Same=>Some (ocs_handle_source_form_of target session handle include_noalias integers plan _ _ Native Positions
      (proj1 (ots_parameters_equalb_spec _ _) Same))
  | false=>fun _=>None end eq_refl.

(** ** The step the emitter checks, with the plan's occupancy hint *)
Definition ocs_handle_step target session (handle:source_handle target session) include_noalias integers
  : option (@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) *
      option Z) :=
  match ocs_native_print_plan target session handle include_noalias integers as native
    return (ocs_native_print_plan target session handle include_noalias integers=native -> option (_ * option Z))
  with
  | Some plan=>fun Native=>
    match ocs_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan as gate
      return (ocs_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=gate -> option (_ * option Z))
    with
    | true=>fun Gate=>
      match prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
        (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan) (ots_emit_limit target session)
        (ocs_handle_source_form target session handle include_noalias integers plan Native (ocs_emit_gate_positions _ _ _ Gate)) with
      | Some step=>Some (step,ocs_hint (ocp_conv plan) (gtp_tile (ocp_gemm plan)) (gtp_blocks (ocp_gemm plan)))
      | None=>None end
    | false=>fun _=>None end eq_refl
  | None=>fun _=>None end eq_refl.

(** ** The dispatching emitter *)
Inductive ocs_emit_label := OcsProved | OcsProvedHinted | OcsLegacy.

(** Whether the handle's convolution is a shape of [ocs_kept_legacy_shapes]. *)
Definition ocs_kept_legacy target session (handle:source_handle target session) include_noalias integers : bool :=
  match ocs_native_print_plan target session handle include_noalias integers with
  | Some plan=>ocs_kept_legacyb (ocp_conv plan) integers
  | None=>false end.

Definition ocs_emit_proved target session (handle:source_handle target session) include_noalias integers
  : option (ocs_emit_label * string) :=
  if ocs_kept_legacy target session handle include_noalias integers then None else
  match ocs_handle_step target session handle include_noalias integers with
  | Some (step,hint)=>match ots_emit_candidate target session handle include_noalias (exact_execution_source _ _ step) with
    | Some text=>match hint with
      | None=>Some (OcsProved,text)
      | Some blocks=>match occupancy_hinted_emission blocks text with
        | Some hinted=>Some (OcsProvedHinted,hinted)
        | None=>None end end
    | None=>None end
  | None=>None end.

Definition source_api_emit_native_bounds_conv_tiles_ots target session (handle:source_handle target session) include_noalias
  (integers:list Z) : ocs_emit_label * option string :=
  match ocs_emit_proved target session handle include_noalias integers with
  | Some (label,text)=>(label,Some text)
  | None=>(OcsLegacy,source_api_emit_native_bounds_conv_tiles target session handle include_noalias integers) end.

(** What a label says of a text, given the proved candidate's own print. *)
Definition ocs_label_text (label:ocs_emit_label) (printed text:string) : Prop :=
  match label with
  | OcsProved=>text=printed
  | OcsProvedHinted=>exists blocks,occupancy_hinted_emission blocks printed=Some text
  | OcsLegacy=>False end.

(** ** Headline theorems *)
Lemma ocs_handle_step_some : forall target session (handle:source_handle target session) include_noalias integers step hint,
  ocs_handle_step target session handle include_noalias integers=Some (step,hint) ->
  exists plan source_form,
    ocs_native_print_plan target session handle include_noalias integers=Some plan /\
    ocs_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=true /\
    prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
      (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan) (ots_emit_limit target session)
      source_form=Some step.
Proof.
  intros target session handle include_noalias integers step hint Step; unfold ocs_handle_step in Step.
  apply ots_dependent_option_some in Step as [[plan [Native Step]]|[_ Step]]; [|discriminate].
  apply ots_dependent_if_some in Step as [[Gate Step]|[_ Step]]; [|discriminate].
  destruct (prepare_ots_existing_step _ _ _ _ _ _ _) as [prepared|] eqn:Prepared; [|discriminate].
  injection Step as <- _.
  exists plan; eexists; split; [exact Native|split; [exact Gate|exact Prepared]].
Qed.

(** A proved label: the text is the generic print of the proved candidate
    (with the occupancy attribute added under [OcsProvedHinted]), and every
    finished execution of the candidate refines the handle's stage and the
    session's original serial source. *)
Theorem ocs_emit_proved_sound : forall target session (handle:source_handle target session) include_noalias integers label text,
  ocs_emit_proved target session handle include_noalias integers=Some (label,text) ->
  exists plan (step:@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))) printed,
    let candidate:=ots_candidate_module (ocs_plan_of_print_plan (ots_emit_selector target session) (ots_emit_limit target session) plan) in
    ocs_native_print_plan target session handle include_noalias integers=Some plan /\
    ocs_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=true /\
    exact_execution_source _ _ step=candidate /\
    ots_emit_candidate target session handle include_noalias candidate=Some printed /\ ocs_label_text label printed text /\
    execution_stage_refines target (stage_source _ _ _ _ _ handle) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) (exact_execution_checked _ _ step) /\
    execution_stage_refines target (session_original _ session) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (exact_execution_checked _ _ step).
Proof.
  intros target session handle include_noalias integers label text Emitted; unfold ocs_emit_proved in Emitted.
  destruct (ocs_kept_legacy target session handle include_noalias integers); [discriminate|].
  destruct (ocs_handle_step target session handle include_noalias integers) as [[step hint]|] eqn:Step; [|discriminate].
  destruct (ots_emit_candidate _ _ _ _ _) as [printed|] eqn:Printed; [|discriminate].
  destruct (ocs_handle_step_some _ _ _ _ _ _ _ Step) as [plan [source_form [Native [Gate Prepared]]]].
  pose proof (prepare_ots_existing_step_source _ _ _ _ _ _ _ _ Prepared) as Source.
  exists plan, step, printed; cbv zeta.
  split; [exact Native|]; split; [exact Gate|]; split; [exact Source|]; split; [rewrite <-Source; exact Printed|]; split.
  - destruct hint as [blocks|].
    + destruct (occupancy_hinted_emission blocks printed) as [hinted|] eqn:Hinted; [|discriminate].
      injection Emitted as <- <-; exists blocks; exact Hinted.
    + injection Emitted as <- <-; reflexivity.
  - split; [exact (exact_execution_refinement _ _ step)|].
    exact (ots_step_refines_original _ _ handle _ _ (exact_execution_refinement _ _ step)).
Qed.

(** The legacy label keeps the legacy text, and every other label is a proved emission. *)
Theorem ocs_emit_fallback : forall target session (handle:source_handle target session) include_noalias integers label out,
  source_api_emit_native_bounds_conv_tiles_ots target session handle include_noalias integers=(label,out) ->
  (label=OcsLegacy /\ out=source_api_emit_native_bounds_conv_tiles target session handle include_noalias integers) \/
  (exists text,out=Some text /\ ocs_emit_proved target session handle include_noalias integers=Some (label,text)).
Proof.
  intros target session handle include_noalias integers label out Emitted.
  unfold source_api_emit_native_bounds_conv_tiles_ots in Emitted.
  destruct (ocs_emit_proved _ _ _ _ _) as [[found text]|]; injection Emitted as <- <-; [right; exists text|left]; split; reflexivity.
Qed.

(** A listed shape gets the legacy text and the legacy label. *)
Theorem ocs_kept_legacy_emits_legacy : forall target session (handle:source_handle target session) include_noalias integers,
  ocs_kept_legacy target session handle include_noalias integers=true ->
  source_api_emit_native_bounds_conv_tiles_ots target session handle include_noalias integers=
    (OcsLegacy,source_api_emit_native_bounds_conv_tiles target session handle include_noalias integers).
Proof.
  intros target session handle include_noalias integers Kept.
  unfold source_api_emit_native_bounds_conv_tiles_ots, ocs_emit_proved; rewrite Kept; reflexivity.
Qed.

(** A hinted text is the candidate's print plus exactly the one attribute. *)
Theorem ocs_hinted_inserts_attribute : forall printed text,
  ocs_label_text OcsProvedHinted printed text ->
  exists blocks prefix,printed=(prefix ++ occupancy_module_suffix)%string /\
    text=(prefix ++ occupancy_declaration blocks ++ occupancy_module_suffix)%string.
Proof.
  intros printed text [blocks Hinted].
  destruct (occupancy_hinted_emission_inserts_attribute _ _ _ Hinted) as [_ [_ [prefix [Printed Text]]]].
  exists blocks, prefix; split; assumption.
Qed.

(** ** Tracked handles, as in [tracked_emit_native_bounds_tiles_ots] *)
Section Tracked.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_conv_tiles_ots (handle:tracked_execution_handle context) include_noalias (integers:list Z)
  : ocs_emit_label * option string :=
  match ots_tracked_source_handle context handle with
  | Some current=>match ocs_emit_proved target session current include_noalias integers with
    | Some (label,text)=>(label,Some text)
    | None=>(OcsLegacy,tracked_emit_native_bounds_conv_tiles context handle include_noalias integers) end
  | None=>(OcsLegacy,tracked_emit_native_bounds_conv_tiles context handle include_noalias integers) end.

(** A legacy label is the legacy text; any other label is [ocs_emit_proved]
    on the tracked handle's own source and stage ([ocs_emit_proved_sound]). *)
Theorem tracked_ocs_emit_sound : forall handle include_noalias integers label out,
  tracked_emit_native_bounds_conv_tiles_ots handle include_noalias integers=(label,out) ->
  (label=OcsLegacy /\ out=tracked_emit_native_bounds_conv_tiles context handle include_noalias integers) \/
  (exists current text,out=Some text /\ ots_tracked_source_handle context handle=Some current /\
    tracked_execution_is_exact context handle=true /\
    existT (fun source=>checked_execution_stage target source (session_selector _ session) (session_schema _ session))
      (tracked_execution_source context handle) (tracked_execution_checked context handle)=
    existT _ (stage_source _ _ _ _ _ current) (ExistingExecutionStage (stage_checked _ _ _ _ _ current)) /\
    ocs_emit_proved target session current include_noalias integers=Some (label,text)).
Proof.
  intros handle include_noalias integers label out Emitted; unfold tracked_emit_native_bounds_conv_tiles_ots in Emitted.
  destruct (ots_tracked_source_handle context handle) as [current|] eqn:Found; [|left; injection Emitted as <- <-; split; reflexivity].
  destruct (ocs_emit_proved target session current include_noalias integers) as [[found text]|] eqn:Proved;
    injection Emitted as <- <-; [right|left; split; reflexivity].
  destruct (ots_tracked_source_handle_stage context handle current Found) as [Exact [_ Checked]].
  exists current, text; split; [reflexivity|]; split; [reflexivity|]; split; [exact Exact|]; split; [exact Checked|exact Proved].
Qed.
End Tracked.

(** ** The gate accepts a convolution
    [2] input and [8] output channels, a [3 x 3] kernel on a [10 x 10] input
    and batch [2], with the caller windows of [4]: the recipe widens them to
    [8], the gate accepts the plan and its candidate decodes. *)
Definition ocs_example_conv : oc_shape :=
  {| oc_out_channels:=8; oc_in_channels:=2; oc_depth:=1; oc_height:=10; oc_width:=10; oc_kernel_d:=1; oc_kernel_h:=3; oc_kernel_w:=3 |}.
Definition ocs_example_print_plan : oc_print_plan :=
  {| ocp_conv:=ocs_example_conv;
     ocp_gemm:={| gtp_shape:=oc_gemm_shape ocs_example_conv 16;
       gtp_tile:={| gt_bm:=8; gt_bn:=64; gt_bk:=4; gt_wm:=8; gt_wn:=64; gt_lm:=2 |};
       gtp_blocks:=1; gtp_register_vector_store:=false; gtp_group_m:=false; gtp_stagger_k8:=false;
       gtp_a:=1; gtp_b:=0; gtp_c:=2; gtp_rows:=3; gtp_count:=3;
       gtp_a_extent:=144; gtp_b_extent:=400; gtp_c_extent:=1024 |} |}.
Definition ocs_example_plan : ots_plan :=
  ocs_plan_of_print_plan {| selector_module:="kernels"; selector_function:="conv" |} ots_example_limit ocs_example_print_plan.

Theorem ocs_emit_gate_complete :
  ocs_emit_gateb {| selector_module:="kernels"; selector_function:="conv" |} ots_example_limit ocs_example_print_plan=true /\
  gt_bk (ots_tile ocs_example_plan)=8%nat /\
  exists decoded,
    decode_normalized_module Index64 (ots_candidate_module ocs_example_plan)=Some (ots_decoded_module (ots_module ocs_example_plan) decoded) /\
    decoded_function_parameters decoded=ots_signature ocs_example_plan /\
    decoded_function_body decoded=ots_structured_body ocs_example_plan.
Proof.
  assert (Gate:ocs_emit_gateb {| selector_module:="kernels"; selector_function:="conv" |} ots_example_limit ocs_example_print_plan=true)
    by (vm_compute; reflexivity).
  split; [exact Gate|split; [vm_compute; reflexivity|]].
  unfold ocs_emit_gateb in Gate; apply Bool.andb_true_iff in Gate as [_ Gate].
  destruct (ots_gateb_sound _ _ Gate) as [Hv [Hp [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid _]]]]]]]]]].
  destruct (ots_decode_module ocs_example_plan ots_example_limit Hv Hp Hops Hmask Harith
    ltac:(cbn; discriminate) ltac:(cbn; discriminate) ltac:(split; vm_compute; congruence) ltac:(split; vm_compute; congruence)
    ltac:(split; vm_compute; congruence) HM HN HP Hgrid Hnl)
    as [decoded [_ [Hmod [_ [_ [_ [_ [Hparams [_ [_ [Hbody _]]]]]]]]]]].
  exists decoded; split; [exact Hmod|split; [exact Hparams|exact Hbody]].
Qed.

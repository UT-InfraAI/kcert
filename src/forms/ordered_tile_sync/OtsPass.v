(** * The ordered-tile-sync staging pass, up to the emit/ boundary
    (KCert #1649 Phase 1). Modelled on [row_scan_stage.StagedPass].

    [prepare_ots_exact_step] takes the plan the emit side selects (shape,
    tile, extents, symbol) and the shared-memory limit, gates the plan on the
    maintainer's gate set, checks the contract, builds
    [ots_candidate_module plan], certifies its owned preparation, checks the
    selected kernel's body, parameters and declarations against the proved
    form, and returns an exact execution step whose refinement is
    [OtsStage.ots_refines]. Any failed check returns [None] (the legacy
    kernel stays).

    The one input not computed here is [source_proof]: a proof, for the
    current source stage, of [ots_source_form] (the source stage's outcome
    has the output form of [core/OrderedTileGemmRefinement.v]). Forms cannot
    import core, so it is a parameter; the emit/core side supplies it from
    [source_api_ordered_tile_gemm_refinement]. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Strings.String Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes FloatingBits
  StructuredIR NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref StaticAttributions LaunchContext OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import base.ContractArguments execution.StructuredEquality.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation
  NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsSeed OtsPrologue OtsCandidate OtsCallerFacts OtsStage.
Import ListNotations.
Open Scope Z_scope.

Definition ordered_tile_sync_entry_name : string := "contraction.ordered_fp32_tiles_sync"%string.

(** ** Decidable equalities (as in [StagedPass]) *)
Definition ots_parameter_eqb (first second : nat * runtime_type) :=
  Nat.eqb (fst first) (fst second) && runtime_type_eqb (snd first) (snd second).
Lemma ots_parameter_eqb_spec : forall first second, ots_parameter_eqb first second = true <-> first = second.
Proof.
  intros [a x] [b y]; unfold ots_parameter_eqb; cbn; rewrite Bool.andb_true_iff, Nat.eqb_eq, runtime_type_eqb_spec.
  split; [intros [-> ->]; reflexivity | intros Same; injection Same; auto].
Qed.
Definition ots_parameters_equalb := list_equalb ots_parameter_eqb.
Lemma ots_parameters_equalb_spec : forall first second, ots_parameters_equalb first second = true <-> first = second.
Proof. apply list_equalb_spec, ots_parameter_eqb_spec. Qed.

Definition ots_attribution_eqb (first second : static_attribution) :=
  Nat.eqb (attribution_identity first) (attribution_identity second) &&
  match attribution_kind_id first, attribution_kind_id second with
  | WorkgroupAttribution, WorkgroupAttribution => true | PrivateAttribution, PrivateAttribution => true | _, _ => false end &&
  storage_eqb (attribution_element first) (attribution_element second) &&
  match attribution_format first, attribution_format second with
  | Some lhs, Some rhs => floating_format_eqb lhs rhs | None, None => true | _, _ => false end &&
  Z.eqb (attribution_offset first) (attribution_offset second) &&
  list_equalb Z.eqb (attribution_extents first) (attribution_extents second) &&
  list_equalb Z.eqb (attribution_strides first) (attribution_strides second).
Lemma ots_attribution_eqb_spec : forall first second, ots_attribution_eqb first second = true <-> first = second.
Proof.
  intros [i k e f o x t] [i' k' e' f' o' x' t']; unfold ots_attribution_eqb; cbn [attribution_identity attribution_kind_id
    attribution_element attribution_format attribution_offset attribution_extents attribution_strides].
  rewrite !Bool.andb_true_iff, Nat.eqb_eq, storage_eqb_spec, Z.eqb_eq, !(list_equalb_spec _ Z.eqb Z.eqb_eq).
  split.
  - intros [[[[[[I K] E] F] O] X] T]; subst i' e' o' x' t'.
    destruct k, k'; try discriminate; (destruct f as [[| | | |]|], f' as [[| | | |]|]; try discriminate); reflexivity.
  - intros Same; injection Same as <- <- <- <- <- <- <-.
    split; [split; [split; [split; [split; [split; [reflexivity | destruct k; reflexivity] | reflexivity] |
      destruct f as [[| | | |]|]; reflexivity] | reflexivity] | reflexivity] | reflexivity].
Qed.
Definition ots_declarations_check (declarations : list static_attribution) bt t :=
  list_equalb ots_attribution_eqb declarations (ots_declarations bt t).
Lemma ots_declarations_check_sound : forall declarations bt t,
  ots_declarations_check declarations bt t = true -> declarations = ots_declarations bt t.
Proof. intros d bt t Check; exact (proj1 (list_equalb_spec _ ots_attribution_eqb ots_attribution_eqb_spec _ _) Check). Qed.

(** ** The gate *)
Definition ots_arithb (arith : gt_arithmetic) := match arith with GtFma | GtMulAdd => true | _ => false end.
Definition ots_maskb (mask : gt_mask_kind) := match mask with GtMaskNone => true | _ => false end.

Definition ots_layout_eqb (first second : gt_layout) :=
  Bool.eqb (gt_a_transposed first) (gt_a_transposed second) && Bool.eqb (gt_b_transposed first) (gt_b_transposed second) &&
  Nat.eqb (gt_b_pitch first) (gt_b_pitch second) && Nat.eqb (gt_batch_rows first) (gt_batch_rows second) &&
  Nat.eqb (gt_batch_stride first) (gt_batch_stride second) && Bool.eqb (gt_a_batched first) (gt_a_batched second) &&
  Nat.eqb (gt_a_batch_stride first) (gt_a_batch_stride second) && Bool.eqb (gt_batch_shift first) (gt_batch_shift second).
Lemma ots_layout_eqb_sound : forall first second, ots_layout_eqb first second = true -> first = second.
Proof.
  intros [a b q rb sb ab sa sh] [a' b' q' rb' sb' ab' sa' sh']; unfold ots_layout_eqb; cbn.
  rewrite !Bool.andb_true_iff, !Bool.eqb_true_iff, !Nat.eqb_eq.
  intros [[[[[[[-> ->] ->] ->] ->] ->] ->] ->]; reflexivity.
Qed.

(** The convolution gate: the shape is the implicit GEMM of [cs], and no
    address computation of the kernel wraps. *)
Definition ots_convb (cs : oc_shape) (s : gt_shape) :=
  Nat.eqb (gt_columns s) (oc_out_plane cs) && Nat.eqb (gt_pitch s) (oc_terms cs) &&
  match gt_arith s with GtFma => true | _ => false end && ots_layout_eqb (gt_operands s) (oc_layout cs) &&
  ots_maskb (gt_mask s) && oc_shape_validb cs &&
  (tc_fast_z (oc_out_channels cs) <? 2^31) && (tc_fast_z (oc_in_channels cs * oc_plane cs) <? 2^31).
Lemma ots_convb_sound : forall cs s, ots_convb cs s = true -> ots_conv_ok cs s.
Proof.
  intros cs s Check; unfold ots_convb in Check; rewrite !tc_fast_z_spec, !Bool.andb_true_iff in Check.
  destruct Check as [[[[[[[Columns Pitch] Arith] Layout] Mask] Valid] Rows] Batch].
  apply Nat.eqb_eq in Columns, Pitch; apply ots_layout_eqb_sound in Layout; apply Z.ltb_lt in Rows, Batch.
  constructor; [| exact (oc_shape_validb_facts cs Valid) | exact Rows | exact Batch].
  destruct s as [cap n p arith ops mask]; cbn [gt_columns gt_pitch gt_arith gt_operands gt_mask gt_rows_cap] in *.
  unfold ots_maskb in Mask; destruct arith; try discriminate; destruct mask; try discriminate; subst; reflexivity.
Qed.
(** The GEMM gate: row-major operands, or (#1750) a batched row-major [B]
    whose batches hold a whole [P x N] matrix, with the batch words below [2^60],
    or (#1750 S2) an unbatched transposed [B] of pitch [Q >= P], with [N * Q]
    below [2^60] and the tile's column passes dividing [BN]. *)
Definition ots_btb (s : gt_shape) (t : gt_tile) :=
  let l := gt_operands s in
  Nat.leb (gt_pitch s) (gt_b_pitch l) && (tc_fast_z (gt_b_pitch l) <? 2^30) &&
  (tc_fast_z (gt_columns s) * tc_fast_z (gt_b_pitch l) <? 2^60) &&
  Nat.eqb (gt_bn t mod ots_bt_cols t) 0.
Definition ots_gemm_okb (s : gt_shape) (t : gt_tile) :=
  let l := gt_operands s in
  match gt_batch_rows l with
  | O =>
    negb (gt_a_transposed l) && Nat.eqb (gt_batch_stride l) 0 && negb (gt_a_batched l) &&
    Nat.eqb (gt_a_batch_stride l) 0 && negb (gt_batch_shift l) &&
    (if gt_b_transposed l then ots_btb s t else Nat.eqb (gt_b_pitch l) 0)
  | S _ =>
    negb (gt_a_transposed l) && negb (gt_b_transposed l) && Nat.eqb (gt_b_pitch l) 0 &&
    negb (gt_a_batched l) && Nat.eqb (gt_a_batch_stride l) 0 && negb (gt_batch_shift l) &&
    (tc_fast_z (gt_pitch s) * tc_fast_z (gt_columns s) <=? tc_fast_z (gt_batch_stride l)) &&
    (tc_fast_z (gt_batch_rows l) <? 2^31) &&
    (tc_fast_z (ots_gemm_batches s) * tc_fast_z (gt_batch_stride l) <? 2^60)
  end.
Lemma ots_gemm_okb_sound : forall s t, ots_gemm_okb s t = true -> ots_gemm_ok s t.
Proof.
  intros s t; unfold ots_gemm_okb; cbv zeta; destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb.
  - rewrite !Bool.andb_true_iff, !Bool.negb_true_iff.
    intros [[[[[At _] Ab] _] Sh] Btc].
    constructor; try assumption; [|rewrite Rb; exact I].
    intros Bt; rewrite Bt in Btc; unfold ots_btb in Btc; rewrite !tc_fast_z_spec, !Bool.andb_true_iff in Btc.
    destruct Btc as [[[Pq Q30] NQ] Cols]; apply Nat.leb_le in Pq; apply Z.ltb_lt in Q30, NQ; apply Nat.eqb_eq in Cols.
    split; [exact Rb | split; [exact Pq | split; [exact Q30 | split; [rewrite Nat2Z.inj_mul; exact NQ | exact Cols]]]].
  - rewrite !tc_fast_z_spec, !Bool.andb_true_iff, !Bool.negb_true_iff.
    intros [[[[[[[[At Bt] _] Ab] _] Sh] Words] Rows] Total].
    apply Z.leb_le in Words; apply Z.ltb_lt in Rows, Total.
    constructor; try assumption; [intros Bt'; rewrite Bt in Bt'; discriminate | rewrite Rb].
    split; [lia | split; [exact Rows | rewrite Nat2Z.inj_mul; exact Total]].
Qed.
Definition ots_layoutb (plan : ots_plan) :=
  match ots_conv plan with None => ots_gemm_okb (ots_shape plan) (ots_tile plan) | Some cs => ots_convb cs (ots_shape plan) end.
Lemma ots_layoutb_sound : forall plan, ots_layoutb plan = true -> ots_layout_ok plan.
Proof.
  intros plan; unfold ots_layoutb, ots_layout_ok; destruct (ots_conv plan); [apply ots_convb_sound | apply ots_gemm_okb_sound].
Qed.

(** Row-major (or batched-B, #1750) or convolution operands, no mask, FMA or multiply-add, [M, N, P < 2^30], [NL <= 1024]
    (the maintainer's gate set), plus the tile, grid and extent checks the
    headline takes. The [nat -> Z] conversions use [tc_fast_z] (equal to
    [Z.of_nat], [tc_fast_z_spec]): extracted [Z.of_nat] recurses once per
    unit, and [M * N] is about 5e7 for the bench shapes. *)
Definition ots_gateb (plan : ots_plan) (limit : nat) :=
  let s := ots_shape plan in let t := ots_tile plan in
  let M := gt_rows_cap s in let N := gt_columns s in let P := gt_pitch s in
  gt_validb s t && gt_print_tileb limit t && ots_layoutb plan && ots_maskb (gt_mask s) &&
  ots_arithb (gt_arith s) && Nat.leb (ots_nl t) 1024 &&
  (tc_fast_z M <? 2^30) && (tc_fast_z N <? 2^30) && (tc_fast_z P <? 2^30) && (tc_fast_z (gt_grid s t) <? 2^31) &&
  (tc_fast_z (ots_a_words plan) <=? ots_a_extent plan) && (tc_fast_z (ots_b_size plan P) <=? ots_b_extent plan) &&
  (tc_fast_z (M * N) <=? ots_c_extent plan) &&
  (4 * ots_a_extent plan <? 2^63) && (4 * ots_b_extent plan <? 2^63) && (4 * ots_c_extent plan <? 2^63) &&
  (tc_fast_z (ots_d_words plan) <=? ots_d_extent plan) && (4 * ots_d_extent plan <? 2^63).

Lemma ots_gateb_sound : forall plan limit, ots_gateb plan limit = true ->
  let s := ots_shape plan in let t := ots_tile plan in
  let M := gt_rows_cap s in let N := gt_columns s in let P := gt_pitch s in
  gt_validb s t = true /\ gt_print_tileb limit t = true /\ ots_layout_ok plan /\ gt_mask s = GtMaskNone /\
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) /\ (ots_nl t <= 1024)%nat /\
  Z.of_nat M < 2^30 /\ Z.of_nat N < 2^30 /\ Z.of_nat P < 2^30 /\ Z.of_nat (gt_grid s t) < 2^31 /\
  Z.of_nat (ots_a_words plan) <= ots_a_extent plan /\ Z.of_nat (ots_b_size plan P) <= ots_b_extent plan /\ Z.of_nat (M * N) <= ots_c_extent plan /\
  4 * ots_a_extent plan < 2^63 /\ 4 * ots_b_extent plan < 2^63 /\ 4 * ots_c_extent plan < 2^63 /\
  Z.of_nat (ots_d_words plan) <= ots_d_extent plan /\ 4 * ots_d_extent plan < 2^63.
Proof.
  intros plan limit Gate; unfold ots_gateb in Gate; cbv zeta in *.
  rewrite !tc_fast_z_spec, !Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[[[[[[[[[[[[V Pr] Rm] Mk] Ar] Nl] HM] HN] HP] HG] EA] EB] EC] BA] BB] BC] ED] BD].
  apply Z.ltb_lt in HM, HN, HP, HG, BA, BB, BC, BD; apply Z.leb_le in EA, EB, EC, ED; apply Nat.leb_le in Nl.
  repeat split; try assumption.
  - exact (ots_layoutb_sound _ Rm).
  - unfold ots_maskb in Mk; destruct (gt_mask _); first [reflexivity | discriminate].
  - unfold ots_arithb in Ar; destruct (gt_arith _); first [left; reflexivity | right; reflexivity | discriminate].
Qed.

(** ** The pass *)
Definition prepare_ots_exact_step target (session : source_session target) source
  (checked : checked_execution_stage target source (session_selector _ session) (session_schema _ session))
  (plan : ots_plan) (limit : nat)
  (source_proof : forall previous : checked_source_stage target source (session_selector _ session) (session_schema _ session),
     option (ots_source_form target source (session_selector _ session) (session_schema _ session) previous plan)) :
  option (@exact_execution_step target session source checked).
Proof.
  destruct checked as [previous|original original_selector previous shape owned]; [|exact None].
  destruct (ots_gateb plan limit) eqn:Gate; [|exact None].
  destruct (ots_gateb_sound plan limit Gate) as [Hvalid [Hprint [Hops [Hmask [Harith [Hnl [HM [HN [HP [Hgrid
    [Hea [Heb [Hec [Ba [Bb [Bc [Hed Bd]]]]]]]]]]]]]]]]].
  destruct (index_width_eqb (source_contract_index target) Index64) eqn:Index; [|exact None].
  apply index_width_eqb_spec in Index.
  destruct (Z.eqb (config_alignment (source_contract_memory target) Store32) 4) eqn:Alignment; [|exact None].
  apply Z.eqb_eq in Alignment.
  destruct (ots_schema_ok plan (session_schema _ session)) eqn:Schema; [|exact None].
  destruct (ots_parameters_equalb (source_stage_parameters _ _ _ _ previous) (ots_signature plan)) eqn:Previous; [|exact None].
  apply ots_parameters_equalb_spec in Previous.
  set (shape := ots_launch (gt_grid (ots_shape plan) (ots_tile plan)) (gt_threads (ots_tile plan))).
  destruct (certify_owned_source_preparation target (ots_candidate_module plan) (session_selector _ session) shape)
    as [prepared|]; [|exact None].
  destruct (structured_region_equalb (decoded_body (decoded_function_region (owned_preparation_kernel _ _ _ _ prepared)))
    (ots_structured_body plan)) eqn:Body; [|exact None].
  apply structured_region_equalb_spec in Body.
  destruct (ots_parameters_equalb (decoded_function_parameters (owned_preparation_kernel _ _ _ _ prepared)) (ots_signature plan))
    eqn:Signature; [|exact None].
  apply ots_parameters_equalb_spec in Signature.
  destruct (ots_declarations_check (decoded_function_attributions (owned_preparation_kernel _ _ _ _ prepared)) (ots_btr plan) (ots_tile plan))
    eqn:Declarations; [|exact None].
  apply ots_declarations_check_sound in Declarations.
  destruct (source_proof previous) as [Form|]; [|exact None].
  pose (stage := ots_owned target source (session_selector _ session) (session_schema _ session) previous plan limit
    (ots_candidate_module plan) prepared Hvalid Hprint Hops Harith Hnl HM HN HP Hgrid Hea Heb Hec Ba Bb Bc Hed Bd
    Index Alignment Schema Previous Body Signature Declarations).
  refine (Some {| exact_execution_source := ots_candidate_module plan;
    exact_execution_checked := OwnedExecutionStage source (session_selector _ session) previous shape stage;
    exact_execution_parameters := _;
    exact_execution_refinement := ots_refines target source (session_selector _ session) (session_schema _ session) previous plan
      limit (ots_candidate_module plan) prepared Hvalid Hprint Hops Hmask Harith Hnl HM HN HP Hgrid Hea Heb Hec Ba Bb Bc Hed Bd
      Index Alignment Schema Previous Body Signature Declarations Form |}).
  cbn [execution_stage_parameters]; rewrite Previous; symmetry; exact Signature.
Defined.

Theorem ots_pass_refuses_gate : forall target session source checked plan limit source_proof,
  ots_gateb plan limit = false -> prepare_ots_exact_step target session source checked plan limit source_proof = None.
Proof.
  intros target session source [previous|original original_selector previous shape owned] plan limit source_proof Gate;
    unfold prepare_ots_exact_step; [|reflexivity].
  generalize (ots_gateb_sound plan limit); rewrite Gate; reflexivity.
Qed.

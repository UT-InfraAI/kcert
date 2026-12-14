(** * Proved native emission of the register-staged ordered FP32 tiled GEMM
    (KCert #1649, PR A).

    For a handle produced by [contraction.ordered_fp32_tiles] whose native
    plan ([gt_native_plan_of], the plan the hand printer of
    emit/OrderedTileGemmPrinter.v would print) selects the register-staged
    double buffer (the only staging since the cp.async ring was retired,
    #1697) with none of the opt-in variants, and
    whose plan passes the ordered-tile-sync gate, the emitter
    [source_api_emit_native_bounds_tiles_ots] prints the proved normalized
    candidate [ots_candidate_module] (forms/ordered_tile_sync) with the
    generic contract-bounds printer (no hand printer, native origin [None]),
    and labels it [OtsProved]. Every other handle keeps exactly the legacy
    text of [source_api_emit_native_bounds_tiles], labelled
    [LegacyUnverified].

    - [ots_source_positioned]: [source_api_ordered_tile_gemm_refinement]
      (core/OrderedTileGemmRefinement.v), re-proved with the parameter
      positions of the five source operands exposed;
    - [ots_handle_source_form_of]: the source obligation [ots_source_form]
      of the ordered-tile-sync stage, for the handle's own stage
      ([stage_checked handle]), from the positioned theorem, the handle's
      refinement of the session's initial stage and determinism of the
      serial source;
    - [prepare_ots_existing_step]: [prepare_ots_exact_step] at an existing
      stage, taking the source obligation for that one stage
      ([prepare_ots_exact_step_existing] is the conversion);
    - [ots_emit_proved_sound], [ots_emit_fallback], [ots_emit_gate_complete]
      and [ots_emit_complete];
    - [tracked_emit_native_bounds_tiles_ots]: the same emitter for tracked
      execution handles (an FP32 session under the exact policy), with
      [tracked_ots_emit_proved_sound] and [tracked_ots_emit_fallback]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Arith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes NormalizedTypes.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation NormalizedInvocation OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory cache.ReadonlyCacheChecks int4.NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter SubgroupNativeAdmission TargetMacroPrinter OccupancyHint.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission LaunchRefinement.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass
 NumericalExecutionHandle.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsStructured OtsSeed OtsCandidate OtsCallerFacts OtsBridge OtsStage OtsPass.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext TrackedExecutionHistory.
From Kcert.Core Require Import OrderedTileGemmRefinement OrderedTileGemmEmission TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

(** ** The ordered-tile-sync plan of a native print plan *)
(** The kernel and its GPU module are the selector's; the caller layout is
    the wide one ([A, B, C, rows, n, count]) when the count is parameter [5].
    The main loop stores and fetches the next window before its k-steps
    ([ots_late], a cost choice of #1698: about 128 registers instead of 255). *)
Definition ots_plan_of_print_plan (selector:kernel_selector) (plan:gt_print_plan) : ots_plan :=
  {| ots_shape:=gtp_shape plan; ots_tile:=gtp_tile plan;
     ots_a_extent:=gtp_a_extent plan; ots_b_extent:=gtp_b_extent plan; ots_c_extent:=gtp_c_extent plan;
     ots_symbol:=selector_function selector; ots_module:=selector_module selector;
     ots_wide:=Nat.eqb (gtp_count plan) 5; ots_late:=true; ots_conv:=None; ots_ep:=None |}.

(** The kernel and module of the candidate are the session's selected ones, the
    shared-memory limit the one [gt_native_plan_of] checks [gt_print_tileb]
    against ([subgroup_origin_workgroup_bytes (source_api_native_origin ..)]). *)
Definition ots_emit_selector target (session:source_session target) : kernel_selector := session_selector _ session.
Definition ots_emit_limit target (session:source_session target) : nat :=
  subgroup_origin_workgroup_bytes (source_api_native_origin target session).

(** ** The emission gate
    The maintainer's set: the register-staged double buffer with no opt-in
    variant (no register vector store, no group-M, no K8
    stagger) and [ots_gateb] (row-major, no mask, FMA or multiply-add,
    [M, N, P < 2^30], [NL <= 1024], grid [< 2^31], plus the tile and extent
    checks the headline takes). One addition the proof forces:
    [ots_positionsb], the source's A, B, C and rows are the parameters
    [0, 1, 2, 3] and its count is parameter [4] (five parameters) or [5]
    (the wide layout, whose index parameter [4] the kernel does not read,
    as the legacy kernel does not): the candidate's operand orders. *)
Definition ots_positionsb (plan:gt_print_plan) :=
  Nat.eqb (gtp_a plan) 0 && Nat.eqb (gtp_b plan) 1 && Nat.eqb (gtp_c plan) 2 &&
  Nat.eqb (gtp_rows plan) 3 && (Nat.eqb (gtp_count plan) 4 || Nat.eqb (gtp_count plan) 5).
(** The candidate builds every caller-sized constant with [tc_fast_z]
    (forms/ordered_tile_sync), so no cost bound on the plan's constants is
    needed: until #1698 plans with constants above [2^20] kept the legacy
    text. *)
(** ** Shapes measured below the parity threshold (#1698)
    Not part of the recipe: the GEMMs whose proved text measured below 0.95x
    of the legacy text on A100 or GH200 under the parity rule of
    docs/TRUST_BOUNDARY.md (ci/printer_parity.json) keep the legacy text, as
    the convolutions of [ocs_kept_legacy_shapes] do (#1700). An entry is the
    plan's [M] (rows cap), [N], [P], the tile [BM; BN; BK; WM; WN; LM] and the
    requested blocks, then the layout as four 0/1 flags (user review 028):
    batched B ([gt_batch_rows] nonzero), batched A, transposed A, transposed
    B, so a listed shape keeps legacy only in its own layout. The comment
    names the legacy text (SHA-256 prefix) and the measured ratios. The
    batched-B shapes (#1750 S1) are the A100 and GH200 cells below 0.95x
    (docs/validation/printer_parity/1750-s1-a100.json, 1750-s1-gh200.json);
    the transposed-B shapes (#1750 S2a) the A100 cells below 0.95x of the
    S2 measurement (parity rule, byte-identical texts), whose records join
    the end-of-wave parity batch (user, 2026-12-09). *)
Definition ots_flag (b:bool) : nat := if b then 1%nat else 0%nat.
Definition ots_plan_key (plan:gt_print_plan) : list Z :=
  let s:=gtp_shape plan in let t:=gtp_tile plan in let o:=gt_operands s in
  List.map tc_fast_z
    [gt_rows_cap s; gt_columns s; gt_pitch s; gt_bm t; gt_bn t; gt_bk t; gt_wm t; gt_wn t; gt_lm t; gtp_blocks plan;
     ots_flag (negb (Nat.eqb (gt_batch_rows o) 0)); ots_flag (gt_a_batched o);
     ots_flag (gt_a_transposed o); ots_flag (gt_b_transposed o)].
Definition ots_kept_legacy_shapes : list (list Z) := [
  (* small_k_matmul 0525637a6359: A100 0.894x, GH200 0.927x *)
  [32768; 32768; 64; 128; 128; 16; 32; 64; 4; 2; 0; 0; 0; 0];
  (* tall_skinny_matmul 2c1c5ee3cc93: A100 0.941x, GH200 0.966x *)
  [32768; 32768; 32; 128; 128; 16; 32; 64; 4; 2; 0; 0; 0; 0];
  (* tensor_3d_matmul 953088555818: A100 0.969x, GH200 0.893x *)
  [16384; 768; 2048; 128; 128; 16; 32; 64; 4; 2; 0; 0; 0; 0];
  (* gemm_layouts full_fp32_nn 6c9aa342c1bd: A100 0.980x, GH200 0.943x *)
  [2048; 2048; 2048; 128; 128; 16; 32; 64; 4; 2; 0; 0; 0; 0];
  (* l3 model_31 501a5e3a81b0: A100 0.897x (no GH200 cell) *)
  [16384; 16384; 32; 64; 64; 16; 32; 32; 4; 2; 0; 0; 0; 0];
  (* l3 model_47 3bd0f298716f: A100 0.924x, GH200 1.003x *)
  [204800; 32; 512; 32; 32; 16; 32; 32; 4; 1; 0; 0; 0; 0];
  (* l3 model_26_tf32 6d39a643be40: A100 0.9496x with allocation control (#1706; 0.9522x
     without), A100 cells only *)
  [40; 3136; 160; 32; 64; 8; 16; 32; 4; 1; 0; 0; 0; 0];
  (* batched B (#1750 S1), legacy b6047d8cc352: A100 0.9800x; GH200 0.9068x *)
  [160; 12544; 32; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 0d34c34419de: A100 0.9274x; no GH200 cell *)
  [512; 160; 512; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1926d8c782e2: A100 0.9315x; no GH200 cell *)
  [512; 160; 544; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy adc5e83c0ed2: A100 0.9321x; no GH200 cell *)
  [512; 160; 576; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b393425f066e: A100 0.9303x; no GH200 cell *)
  [512; 160; 608; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 15825fe2842d: A100 0.9393x; no GH200 cell *)
  [512; 160; 640; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9262dc540e57: A100 0.9274x; no GH200 cell *)
  [512; 160; 672; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 8ad67c045826: A100 0.9281x; no GH200 cell *)
  [512; 160; 704; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy a75c26a9f538: A100 0.9301x; no GH200 cell *)
  [512; 160; 736; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy d40f2792ace2: A100 0.9281x; no GH200 cell *)
  [512; 160; 768; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 2ba2ce1fb7d1: A100 0.9280x; no GH200 cell *)
  [512; 160; 800; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b840c09bc6f9: A100 0.9281x; no GH200 cell *)
  [512; 160; 832; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 5200d5004779: A100 0.9280x; no GH200 cell *)
  [512; 160; 864; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1d84a03828bb, 6b64924fa6a3: A100 0.9289x, 0.9292x; GH200 1.1287x *)
  [512; 160; 896; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 10ce193bd222, ee4d462d2cda: A100 0.9306x, 0.9317x; GH200 1.1375x *)
  [512; 160; 928; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 015edf76e543, cab007da09b4: A100 0.9303x, 0.9324x; GH200 1.1370x *)
  [512; 160; 960; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 6087827b3697, c1b37096bde6: A100 0.9301x, 0.9303x; GH200 1.1298x *)
  [512; 160; 992; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 13c8bb2d04de: A100 0.9304x; GH200 1.1411x *)
  [512; 160; 1024; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy a2780c3ac47b: A100 0.9336x; GH200 1.1282x *)
  [512; 160; 1056; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy c028ca50ff81: A100 0.9341x; GH200 1.1362x *)
  [512; 160; 1088; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy de9f59651b2f: A100 0.9337x; GH200 1.1304x *)
  [512; 160; 1120; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 6671c5eae331: A100 0.9343x; GH200 1.1294x *)
  [512; 160; 1152; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 7e1d0d6102de: A100 0.9354x; GH200 1.1320x *)
  [512; 160; 1184; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy de16b423ee91: A100 0.9352x; GH200 1.1365x *)
  [512; 160; 1216; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 2c02d328e230: A100 0.9354x; GH200 1.1332x *)
  [512; 160; 1248; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 8dbc3f892f89: A100 0.9370x; GH200 1.1306x *)
  [512; 160; 1280; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy cb147c45ee6c: A100 0.9353x; GH200 1.1312x *)
  [512; 160; 1312; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b7d2de341091: A100 0.9357x; GH200 1.1310x *)
  [512; 160; 1344; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 08d9c6036eea: A100 0.9360x; GH200 1.1329x *)
  [512; 160; 1376; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9c285e7c35ef: A100 0.9374x; GH200 1.1294x *)
  [512; 160; 1408; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy cdc28e4f3e4f: A100 0.9423x; GH200 1.1312x *)
  [512; 160; 1440; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b5b8377f764f: A100 0.9473x; GH200 1.1321x *)
  [512; 160; 1472; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 19c88c48c417: A100 0.9444x; no GH200 cell *)
  [512; 160; 1632; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy aa132d5ef322: A100 0.9443x; no GH200 cell *)
  [512; 160; 1664; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 0d67a66b8ee7: A100 0.9440x; no GH200 cell *)
  [512; 160; 1696; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1cdacf0364bd: A100 0.9433x; no GH200 cell *)
  [512; 160; 1728; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 2fc3c612a2e5: A100 0.9440x; no GH200 cell *)
  [512; 160; 1760; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1b1429014dd7: A100 0.9446x; no GH200 cell *)
  [512; 160; 1792; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 75f6c82e756d: A100 0.9437x; no GH200 cell *)
  [512; 160; 1824; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 8c90e2277603: A100 0.9442x; no GH200 cell *)
  [512; 160; 1856; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy e0111903e708: A100 0.9442x; no GH200 cell *)
  [512; 160; 1888; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 62a48f472478: A100 0.9416x; GH200 0.9725x *)
  [512; 490; 256; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 7aaed918b39d: A100 0.9333x; no GH200 cell *)
  [512; 490; 320; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 20ed8086d900: A100 0.9327x; no GH200 cell *)
  [512; 490; 384; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy d5b0f520eba2: no A100 cell; GH200 0.9457x *)
  [512; 490; 576; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy c9456b04c4cf: no A100 cell; GH200 0.9466x *)
  [512; 490; 608; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 6cf771776030: A100 0.9470x; GH200 0.9888x *)
  [512; 490; 640; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 2007018e568c: no A100 cell; GH200 0.9462x *)
  [512; 490; 640; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy a5ae7aa51bcb: no A100 cell; GH200 0.9459x *)
  [512; 490; 672; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9be58f665926: no A100 cell; GH200 0.9446x *)
  [512; 490; 704; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 3495dd447fb1: no A100 cell; GH200 0.9451x *)
  [512; 490; 736; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 8de65add9619: no A100 cell; GH200 0.9469x *)
  [512; 490; 768; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b2249aa4c44e: no A100 cell; GH200 0.9480x *)
  [512; 490; 800; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 2aede6726ba6: no A100 cell; GH200 0.9487x *)
  [512; 490; 832; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 02c2c6a3be63: no A100 cell; GH200 0.9471x *)
  [512; 490; 864; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 5a724cc3f94b: no A100 cell; GH200 0.9454x *)
  [512; 490; 896; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy c4745ceba7de: no A100 cell; GH200 0.9474x *)
  [512; 490; 928; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy be6c6364035d: no A100 cell; GH200 0.9480x *)
  [512; 490; 960; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy e57d9c1991e6: no A100 cell; GH200 0.9471x *)
  [512; 490; 992; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 668ba6b67e3d: no A100 cell; GH200 0.9480x *)
  [512; 490; 1024; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 787a8f6ca835: no A100 cell; GH200 0.9476x *)
  [512; 490; 1056; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 78eb2c5763e2: no A100 cell; GH200 0.9330x *)
  [512; 490; 1088; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy ed31d8184b3d: no A100 cell; GH200 0.9235x *)
  [512; 490; 1120; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy d2d18fe8e238: no A100 cell; GH200 0.9136x *)
  [512; 490; 1152; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 8e594ef5bd30: no A100 cell; GH200 0.9421x *)
  [512; 490; 1184; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy db0a56434a80: A100 0.8903x; GH200 0.9825x *)
  [512; 1960; 384; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 527c709d011c: A100 0.8760x; GH200 0.9849x *)
  [512; 1960; 480; 32; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy cab8e1c63b35, fbdd574071d1: A100 0.9489x; GH200 1.1108x *)
  [640; 196; 192; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy fe3f9d1b8183: A100 0.9457x; no GH200 cell *)
  [640; 196; 512; 64; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 5189e43ba2f5: A100 0.9321x; no GH200 cell *)
  [800; 196; 480; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 6246c86cfd75: A100 0.9374x; no GH200 cell *)
  [800; 225; 240; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 60d0fcd63441: no A100 cell; GH200 0.9444x *)
  [960; 196; 576; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9b445552453d: A100 0.9459x; no GH200 cell *)
  [960; 784; 192; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy a120e206bbb3: A100 0.9189x; GH200 0.9958x *)
  [960; 12544; 16; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 3ff44685727d: A100 0.9055x; no GH200 cell *)
  [960; 12544; 16; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 81755266b51b: A100 0.9186x; no GH200 cell *)
  [960; 14400; 16; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 7918b8fec461: A100 0.9120x; GH200 0.8904x *)
  [960; 14400; 16; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy c455255616a2: A100 0.9313x; no GH200 cell *)
  [1120; 196; 672; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 83d0148132ca: A100 0.9427x; GH200 1.0272x *)
  [1280; 196; 512; 64; 64; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 3b0a5acc4568: A100 0.9475x; GH200 1.0206x *)
  [1280; 196; 528; 64; 64; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 82d0f642734d: no A100 cell; GH200 0.8862x *)
  [1280; 3136; 128; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 20daef0eb341, a55c031ad8dd: A100 0.9235x, 0.9238x; GH200 0.9908x *)
  [1440; 3136; 24; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy b3632416ab19: A100 0.9382x; GH200 1.0517x *)
  [1440; 3600; 24; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 4057bb255abf: A100 0.9398x; no GH200 cell *)
  [1600; 196; 512; 32; 64; 8; 16; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy dd0dac13a882: no A100 cell; GH200 0.9303x *)
  [2048; 25088; 128; 64; 128; 16; 32; 64; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9645144975cc: no A100 cell; GH200 0.9416x *)
  [2048; 31360; 128; 64; 128; 16; 32; 64; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1baffd0a5fa0: A100 0.9392x; GH200 0.9821x *)
  [2400; 3136; 24; 16; 64; 8; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 7f9a9e488c71: no A100 cell; GH200 0.9205x *)
  [4096; 4096; 128; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy e1fefcd65fa2: no A100 cell; GH200 0.9413x *)
  [4096; 4096; 256; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9e4fb80ca40e: no A100 cell; GH200 0.9190x *)
  [4096; 4096; 512; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 7d2c85b0d0dd: no A100 cell; GH200 0.8948x *)
  [4096; 7840; 128; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 6ae756583a8c, 7218aa13b056: A100 0.9707x; GH200 0.9477x *)
  [4096; 7840; 256; 64; 128; 16; 32; 64; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 4ff81900e8f3: no A100 cell; GH200 0.8983x *)
  [4096; 7840; 256; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy c45a39cd3134: A100 0.9393x; no GH200 cell *)
  [5120; 160; 160; 64; 32; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy bf72a28811f4: no A100 cell; GH200 0.9276x *)
  [8192; 490; 512; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy a4a4bff4afcb: no A100 cell; GH200 0.9132x *)
  [8192; 1024; 256; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 5cb7e6132481: no A100 cell; GH200 0.9387x *)
  [8192; 1024; 512; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9555f6e499b2: no A100 cell; GH200 0.9222x *)
  [8192; 1024; 1024; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 9a4f3f711b1f: A100 0.8776x; no GH200 cell *)
  [8192; 3969; 32; 64; 64; 16; 32; 32; 4; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 3dbb7cfa8878: no A100 cell; GH200 0.9012x *)
  [16384; 256; 512; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 59df6aafca80: no A100 cell; GH200 0.9322x *)
  [16384; 256; 1024; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 5c591f5ee24a: A100 0.9478x; no GH200 cell *)
  [65536; 512; 100; 32; 128; 16; 16; 64; 2; 1; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy d7eaf8b46044: A100 0.9752x; GH200 0.9119x *)
  [65536; 2048; 1024; 128; 128; 16; 32; 64; 4; 2; 1; 0; 0; 0];
  (* batched B (#1750 S1), legacy 1ac3212ab69c: A100 0.9840x; GH200 0.9282x *)
  [196608; 1024; 64; 64; 128; 8; 32; 64; 4; 2; 1; 0; 0; 0];
  (* transposed B (#1750 S2a), legacy 3555353a53ed, ac8624742fc7: A100 0.9177x, 0.9179x *)
  [490; 768; 1536; 64; 64; 16; 32; 32; 4; 2; 0; 0; 0; 1];
  (* transposed B (#1750 S2a), legacy 6ddec0938000: A100 0.9337x; sm_90 SASS occupancy 11 vs 12 blocks per SM *)
  [2654208; 32; 27; 64; 32; 16; 32; 32; 4; 1; 0; 0; 0; 1]
]%Z.
Fixpoint ots_key_eqb (a b:list Z) : bool :=
  match a,b with
  | [],[]=>true
  | x::a',y::b'=>Z.eqb x y && ots_key_eqb a' b'
  | _,_=>false end.
Definition ots_kept_legacyb (plan:gt_print_plan) :=
  existsb (ots_key_eqb (ots_plan_key plan)) ots_kept_legacy_shapes.

Definition ots_emit_gateb (selector:kernel_selector) (limit:nat) (plan:gt_print_plan) :=
  negb (gtp_register_vector_store plan) && negb (gtp_group_m plan) &&
  negb (gtp_stagger_k8 plan) && ots_positionsb plan && negb (ots_kept_legacyb plan) &&
  ots_gateb (ots_plan_of_print_plan selector plan) limit.

Lemma ots_emit_gateb_sound : forall selector limit plan, ots_emit_gateb selector limit plan = true ->
  gtp_register_vector_store plan = false /\ gtp_group_m plan = false /\
  gtp_stagger_k8 plan = false /\
  gtp_a plan = 0%nat /\ gtp_b plan = 1%nat /\ gtp_c plan = 2%nat /\ gtp_rows plan = 3%nat /\
  (gtp_count plan = 4%nat \/ gtp_count plan = 5%nat) /\
  ots_gateb (ots_plan_of_print_plan selector plan) limit = true.
Proof.
  intros selector limit plan Gate; unfold ots_emit_gateb, ots_positionsb in Gate.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Bool.negb_true_iff, !Nat.eqb_eq in Gate.
  repeat match goal with H:_ /\ _ |- _=>destruct H end; repeat split; assumption.
Qed.

(** The count parameter of the plan the gate builds is the print plan's. *)
Lemma ots_count_param_of_print_plan : forall selector plan,
  (gtp_count plan = 4%nat \/ gtp_count plan = 5%nat) ->
  ots_count_param (ots_plan_of_print_plan selector plan) = gtp_count plan.
Proof. intros selector plan [Same|Same]; unfold ots_count_param; cbn [ots_wide ots_plan_of_print_plan]; rewrite Same; reflexivity. Qed.

(** The caller values of [ots_values] at the positions the source reads. *)
Lemma ots_values_at : forall plan va vb vc vd rows kact spare, ots_conv plan=None ->
  let values:=ots_values plan va vb vc vd rows kact spare in
  nth_error values 0=Some (FloatingMemrefBinding Binary32 va) /\ nth_error values 1=Some (FloatingMemrefBinding Binary32 vb) /\
  nth_error values 2=Some (FloatingMemrefBinding Binary32 vc) /\ nth_error values 3=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (ots_count_param plan)=Some (ScalarBinding (Bits Index (Z.of_nat kact))).
Proof. intros plan va vb vc vd rows kact spare Gemm; unfold ots_values, ots_count_param; rewrite Gemm; destruct (ots_wide plan); repeat split. Qed.

(** ** The native plan, as the legacy tiles path computes it *)
Definition ots_emit_bits target : Z :=
  match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z.
Definition ots_emit_parameters target session (handle:source_handle target session) :=
  checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle).
Definition ots_emit_flags target session (handle:source_handle target session) (include_noalias:bool) :=
  if include_noalias then native_noalias_mask (map snd (ots_emit_parameters target session handle)) (session_schema _ session)
  else map (fun _=>false) (ots_emit_parameters target session handle).
Definition ots_native_print_plan target session (handle:source_handle target session) (include_noalias:bool) (integers:list Z)
  : option gt_print_plan :=
  let schema:=session_schema _ session in let source:=stage_source _ _ _ _ _ handle in
  let parameters:=ots_emit_parameters target session handle in
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan (source_contract_index target) parameters schema source,
    contract_native_alignment_plan parameters schema source with
  | Some sites,Some _=>match gt_module_function source with
    | Some function=>gt_native_plan_of (Some (source_api_native_origin target session)) (ots_emit_bits target) integers
        (ots_emit_flags target session handle include_noalias) sites function
    | None=>None end
  | _,_=>None end else None.

(** The fields of a native plan, by their source parameter positions. *)
Lemma ots_native_plan_fields : forall origin bits integers flags sites function plan,
  gt_native_plan_of origin bits integers flags sites function=Some plan ->
  exists recipe,gm_check_recipe function=Some recipe /\
  let parameters:=decoded_function_parameters (gmr_decoded recipe) in let positions:=gmr_positions recipe in
  gtp_a plan=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index)) /\
  gtp_b plan=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index)) /\
  gtp_c plan=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index)) /\
  gtp_rows plan=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index)) /\
  gtp_count plan=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index)).
Proof.
  intros origin bits integers flags sites function plan Selected;unfold gt_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile (gt_split_ordered_request integers)) as [[tile blocks]|];[|discriminate].
  destruct (gm_origin_matchesb original recipe && _);[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _));[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _));[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _));[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites);[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites);[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g;[|discriminate] end.
  injection Selected as <-.
  exists recipe;split;[reflexivity|];cbn;repeat split.
Qed.

(** ** The source refinement with the operand positions exposed
    [source_api_ordered_tile_gemm_refinement] (core/OrderedTileGemmRefinement.v),
    re-proved by the same steps, with the parameter positions of A, B, C,
    rows and count (whose SSA identities the print plan records) and the
    caller's values at those positions exposed. Only the source bytes are
    restated; the machine half is unchanged and not needed here. *)
Theorem ots_source_positioned : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  gt_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=gtp_shape plan in let tile:=gtp_tile plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists pa pb pc prows pcount ta tb tc rows kact output_view aview bview allocation final,
  nth_error (subgroup_origin_parameters original) pa=Some (gtp_a plan,ta) /\
  nth_error values pa=Some (FloatingMemrefBinding Binary32 aview) /\
  nth_error (subgroup_origin_parameters original) pb=Some (gtp_b plan,tb) /\
  nth_error values pb=Some (FloatingMemrefBinding Binary32 bview) /\
  nth_error (subgroup_origin_parameters original) pc=Some (gtp_c plan,tc) /\
  nth_error values pc=Some (FloatingMemrefBinding Binary32 output_view) /\
  nth_error (subgroup_origin_parameters original) prows=Some (gtp_rows plan,ScalarType Index) /\
  nth_error values prows=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error (subgroup_origin_parameters original) pcount=Some (gtp_count plan,ScalarType Index) /\
  nth_error values pcount=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s tile cfg context memory.
  destruct (gt_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [requested [blocks [Origin [Bits [Recipe [Requested [Matches [Flag [TileIs [BlocksIs
      [block [grid [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Valid [Printable [Layout [Block [Grid [Extents [_ _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  destruct (ots_native_plan_fields _ _ _ _ _ _ _ Selected) as [recipe' [Recipe' Fields]].
  rewrite Recipe in Recipe';injection Recipe' as <-.
  cbv zeta in Fields;destruct Fields as [FA [FB [FC [FR FK]]]].
  fold s in ShapeIs;fold tile in TileIs,Valid,Printable.
  destruct (gm_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
  destruct (gm_source_recipe_sound _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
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
      (gsf_ab_batched _ _ _ _ _ Facts)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  (* The machine shape is the source's. *)
  assert (MachineShape:s=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }

  (* The operand positions. *)
  destruct (wf_position_from_sound _ _ _ _ APosition) as [_ [ta AAt]];rewrite Nat.sub_0_r in AAt.
  destruct (wf_position_from_sound _ _ _ _ BPosition) as [_ [tb BAt]];rewrite Nat.sub_0_r in BAt.
  destruct (ParameterEnvironment _ _ _ AAt) as [a_binding [AValue AKnown]].
  rewrite Ha in AKnown;injection AKnown as <-.
  destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
  rewrite Hb in BKnown;injection BKnown as <-.
  rewrite (nth_error_nth _ _ _ AAt) in FA.
  rewrite (nth_error_nth _ _ _ BAt) in FB.
  rewrite (nth_error_nth _ _ _ ViewAt) in FC.
  rewrite (nth_error_nth _ _ _ RowsAt) in FR.
  rewrite (nth_error_nth _ _ _ CountAt) in FK.
  cbn [fst] in FA,FB,FC,FR,FK.
  exists (gpos_a positions),(gpos_b positions),(gpos_c positions),(gpos_rows positions),(gpos_count positions),ta,tb,out_type,
    n,k,output_view,aview,bview,allocation,final.
  rewrite SameParameters.
  split;[rewrite FA;exact AAt|];split;[exact AValue|].
  split;[rewrite FB;exact BAt|];split;[exact BValue|].
  split;[rewrite FC;exact ViewAt|];split;[exact ViewValue|].
  split;[rewrite FR;exact RowsAt|];split;[replace (Z.of_nat n) with rows by (unfold n;lia);exact RowsValue|].
  split;[rewrite FK;exact CountAt|];split;[replace (Z.of_nat k) with kact by (unfold k;lia);exact CountValue|].
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
  rewrite Columns.
  erewrite gt_reference_cells_ext;[exact Bytes|].
  intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
Qed.

(** ** The pass at an existing stage
    [prepare_ots_exact_step] at [ExistingExecutionStage previous], taking the
    source obligation for [previous] alone: the same checks in the same
    order. [prepare_ots_exact_step_existing] is the conversion. *)
Definition prepare_ots_existing_step target (session : source_session target) source
  (previous : checked_source_stage target source (session_selector _ session) (session_schema _ session))
  (plan : ots_plan) (limit : nat)
  (source_form : option (ots_source_form target source (session_selector _ session) (session_schema _ session) previous plan)) :
  option (@exact_execution_step target session source (ExistingExecutionStage previous)).
Proof.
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
  destruct source_form as [Form|]; [|exact None].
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

Theorem prepare_ots_exact_step_existing : forall target session source previous plan limit source_proof,
  prepare_ots_exact_step target session source (ExistingExecutionStage previous) plan limit source_proof =
  prepare_ots_existing_step target session source previous plan limit (source_proof previous).
Proof. reflexivity. Qed.

(** A dependent [if] (as [destruct .. eqn:] builds) that returns [Some]. *)
Lemma ots_dependent_if_some : forall (b:bool) (T:Type) (f:b=true->option T) (g:b=false->option T) (y:T),
  (if b as x return (b=x->option T) then f else g) eq_refl=Some y ->
  (exists E,f E=Some y) \/ (exists E,g E=Some y).
Proof. intros b T f g y; destruct b; intros H; [left|right]; exists eq_refl; exact H. Qed.

Ltac ots_step_cases H :=
  repeat (cbv beta zeta in H;
    first [ apply ots_dependent_if_some in H; destruct H as [[? H]|[? H]]; [|discriminate H]
          | match type of H with
            | (match ?x with _=>_ end)=Some _=>destruct x; [|discriminate H]
            | (match ?x with _=>_ end)=Some _=>destruct x
            end ]).

(** Every step the pass returns prints the candidate. *)
Theorem prepare_ots_existing_step_source : forall target session source previous plan limit source_form step,
  prepare_ots_existing_step target session source previous plan limit source_form=Some step ->
  exact_execution_source _ _ step=ots_candidate_module plan.
Proof.
  intros target session source previous plan limit source_form step Prepared.
  unfold prepare_ots_existing_step in Prepared.
  ots_step_cases Prepared.
  injection Prepared as <-;reflexivity.
Qed.

(** ** The source obligation for the handle's stage *)
Lemma ots_map_false_nth : forall (l:list (nat*runtime_type)) n, nth n (map (fun _=>false) l) false=false.
Proof. induction l as [|x l IH]; intros [|n]; cbn; auto. Qed.

Lemma ots_signature_position : forall plan position id ty,
  nth_error (ots_signature plan) position=Some (id,ty) -> position=id.
Proof.
  intros plan position id ty At; unfold ots_signature in At; destruct (ots_conv plan) as [cs|]; [destruct (ots_ep_on plan)|destruct (ots_wide plan)];
    (destruct position as [|[|[|[|[|[|position]]]]]]; cbn in At;
     try (injection At as Same _; rewrite <-Same; reflexivity); try discriminate; destruct position; discriminate).
Qed.

Lemma ots_caller_result_output : forall input entries out allocation cells,
  input_caller input=entries -> listed_memory entries out=Some allocation ->
  byte_memory_equiv (caller_result input (subgroup_output_memory (listed_memory entries) out allocation cells))
    (subgroup_output_memory (listed_memory entries) out allocation cells).
Proof.
  intros input entries out allocation cells Caller Found id; unfold caller_result, subgroup_output_memory; rewrite Caller.
  destruct (existsb _ entries) eqn:Listed.
  - destruct (replace_allocation _ _ _ id); [apply allocation_equiv_refl|exact I].
  - assert (None_id:listed_memory entries id=None).
    { destruct (listed_memory entries id) eqn:L; [|reflexivity]. exfalso.
      assert (E:existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true)
        by (apply ots_caller_listed; rewrite L; discriminate).
      congruence. }
    assert (Other:id<>out) by (intros ->; congruence).
    unfold replace_allocation; rewrite (proj2 (Nat.eqb_neq _ _) Other), None_id; exact I.
Qed.

(** For a native plan of the handle whose operands are at the candidate's
    positions ([ots_positionsb]) and whose stage has the candidate's signature, the handle's own
    stage has the output form of [source_api_ordered_tile_gemm_refinement]:
    each of its outcomes is (by [stage_refinement]) an outcome of the
    session's serial source, which is deterministic and has that form. *)
Theorem ots_handle_source_form_of : forall target session (handle:source_handle target session) include_noalias integers plan
  selector,
  ots_native_print_plan target session handle include_noalias integers=Some plan ->
  ots_positionsb plan=true ->
  source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)=ots_signature (ots_plan_of_print_plan selector plan) ->
  ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) (ots_plan_of_print_plan selector plan).
Proof.
  intros target session handle include_noalias integers plan selector Native Positions Parameters.
  unfold ots_native_print_plan in Native; cbv zeta in Native.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:BoundPlan; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _); [|discriminate].
  destruct (gt_module_function _) as [function|]; [|discriminate].
  set (original:=source_api_native_origin target session) in *.
  destruct (gt_native_plan_requires_recipe _ _ _ _ _ _ _ Native)
    as [actual [recipe [requested [blocks [Origin [_ [_ [_ [Matches [Flag _]]]]]]]]]].
  injection Origin as Same; rewrite <-Same in Matches.
  assert (Index:source_contract_index target=Index64).
  { unfold gm_origin_matchesb in Matches.
    change (subgroup_origin_index original) with (source_contract_index target) in Matches.
    destruct (source_contract_index target); first [reflexivity|discriminate]. }
  assert (Flags:ots_emit_flags target session handle include_noalias=
    native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)).
  { unfold ots_emit_flags in Flag |- *; destruct include_noalias.
    - unfold ots_emit_parameters; rewrite <-(stage_parameters _ _ _ _ _ handle); reflexivity.
    - exfalso; rewrite ots_map_false_nth in Flag; discriminate. }
  rewrite Flags in Native.
  rewrite Index in BoundPlan; unfold ots_emit_parameters in BoundPlan; rewrite <-(stage_parameters _ _ _ _ _ handle) in BoundPlan.
  intros values entries memory va vb vc vd alloc_c rows kact spare Caller Values _ Found Outcome.
  assert (Caller0:source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) (serial_input values entries)).
  { apply (proj2 (source_stage_same_signature _ _ _ _ _ _ _ (stage_parameters _ _ _ _ _ handle) _)); exact Caller. }
  pose proof (stage_refinement _ _ _ _ _ handle _ _ Caller0 Outcome) as Outcome0.
  pose proof Caller0 as [values' [entries' [SameInput [Contract Global]]]].
  injection SameInput as <- <-.
  assert (Input:source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true).
  { unfold source_api_input_check; apply Bool.andb_true_iff; split; [apply check_input_contract_spec; exact Contract|exact Global]. }
  pose proof (ots_source_positioned target session (ots_emit_bits target) integers sites (stage_source _ _ _ _ _ handle) function plan
    values entries Native BoundPlan Input) as Positioned; cbv zeta in Positioned.
  destruct Positioned as [pa [pb [pc [prows [pcount [ta [tb [tc [rows' [kact' [output_view [aview [bview [allocation [final
    [PA [VA [PB [VB [PC [VC [PR [VR [PK [VK [Execute [Present Bytes]]]]]]]]]]]]]]]]]]]]]]]]]]].
  (* The operands are at the candidate's positions. *)
  pose proof Positions as Pos; unfold ots_positionsb in Pos; rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Nat.eqb_eq in Pos.
  destruct Pos as [[[[A0 B1] C2] R3] K45].
  change (subgroup_origin_parameters (source_api_native_origin target session)) with (checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))
    in PA, PB, PC, PR, PK.
  rewrite (stage_parameters _ _ _ _ _ handle) in PA, PB, PC, PR, PK.
  change (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    with (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) in PA, PB, PC, PR, PK.
  rewrite Parameters in PA, PB, PC, PR, PK.
  apply ots_signature_position in PA, PB, PC, PR, PK.
  rewrite A0 in PA; rewrite B1 in PB; rewrite C2 in PC; rewrite R3 in PR;
    rewrite <-(ots_count_param_of_print_plan selector plan K45) in PK.
  subst pa pb pc prows pcount.
  destruct (ots_values_at (ots_plan_of_print_plan selector plan) va vb vc vd rows kact spare eq_refl) as [Va [Vb [Vc [Vr Vk]]]].
  rewrite Values in VA, VB, VC, VR, VK.
  rewrite Va in VA; rewrite Vb in VB; rewrite Vc in VC; rewrite Vr in VR; rewrite Vk in VK.
  injection VA as VA; injection VB as VB; injection VC as VC; injection VR as VR; injection VK as VK.
  apply Nat2Z.inj in VR; apply Nat2Z.inj in VK.
  subst aview bview output_view rows' kact'.
  rewrite Found in Present; injection Present as <-.
  (* The serial source is deterministic. *)
  pose proof Execute as Run; unfold source_api_execute in Run; rewrite Input in Run.
  unfold source_api_run in Run; cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached; try discriminate.
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ (session_admission _ session) _ _ _ _ _ _
    Contract Global Attached Run Outcome0) as Same_memory.
  cbv zeta in Bytes; unfold ots_core_form, ots_ep_apply, ots_ep_on; cbn [ots_plan_of_print_plan ots_ep].
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Same_memory|].
  eapply byte_memory_equiv_trans; [apply caller_result_equiv; exact Bytes|].
  apply ots_caller_result_output; [reflexivity|exact Found].
Qed.

(** The candidate's refinement of the handle's stage composes with the
    handle's refinement of the session's initial (serial) stage. *)
Theorem ots_step_refines_original : forall target session (handle:source_handle target session) candidate
  (checked:checked_execution_stage target candidate (session_selector _ session) (session_schema _ session)),
  execution_stage_refines target (stage_source _ _ _ _ _ handle) candidate (session_selector _ session) (session_schema _ session)
    (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) checked ->
  execution_stage_refines target (session_original _ session) candidate (session_selector _ session) (session_schema _ session)
    (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) checked.
Proof.
  intros target session handle candidate checked Refines input memory Caller Outcome.
  cbn [execution_stage_callers execution_stage_outcome] in Caller |- *.
  apply (stage_refinement _ _ _ _ _ handle _ _ Caller).
  apply Refines; [|exact Outcome].
  cbn [execution_stage_callers].
  apply (proj1 (source_stage_same_signature _ _ _ _ _ _ _ (stage_parameters _ _ _ _ _ handle) _)); exact Caller.
Qed.

(** ** The step the emitter checks *)
Lemma ots_emit_gate_positions : forall selector limit plan, ots_emit_gateb selector limit plan=true -> ots_positionsb plan=true.
Proof.
  intros selector limit plan Gate; unfold ots_emit_gateb in Gate.
  rewrite !Bool.andb_true_iff in Gate; tauto.
Qed.

(** The source obligation, once the stage's signature is the candidate's. *)
Definition ots_handle_source_form target session (handle:source_handle target session) include_noalias integers plan
  (Native:ots_native_print_plan target session handle include_noalias integers=Some plan) (Positions:ots_positionsb plan=true)
  : option (ots_source_form target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
      (stage_checked _ _ _ _ _ handle) (ots_plan_of_print_plan (ots_emit_selector target session) plan)) :=
  match ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ots_plan_of_print_plan (ots_emit_selector target session) plan)) as same
    return (ots_parameters_equalb (source_stage_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
      (ots_signature (ots_plan_of_print_plan (ots_emit_selector target session) plan))=same -> option _) with
  | true=>fun Same=>Some (ots_handle_source_form_of target session handle include_noalias integers plan _ Native Positions
      (proj1 (ots_parameters_equalb_spec _ _) Same))
  | false=>fun _=>None end eq_refl.

Definition ots_handle_step target session (handle:source_handle target session) include_noalias integers
  : option (@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))) :=
  match ots_native_print_plan target session handle include_noalias integers as native
    return (ots_native_print_plan target session handle include_noalias integers=native ->
      option (@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))))
  with
  | Some plan=>fun Native=>
    match ots_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan as gate
      return (ots_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=gate ->
        option (@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))))
    with
    | true=>fun Gate=>prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
        (ots_plan_of_print_plan (ots_emit_selector target session) plan) (ots_emit_limit target session)
        (ots_handle_source_form target session handle include_noalias integers plan Native (ots_emit_gate_positions _ _ _ Gate))
    | false=>fun _=>None end eq_refl
  | None=>fun _=>None end eq_refl.

(** ** The dispatching emitter *)
Inductive ots_emit_label := OtsProved | LegacyUnverified.

(** The generic contract-bounds printer of the non-tiled path
    ([source_api_emit_native_bounds]) with no native origin, so that no hand
    printer (tiled or otherwise) is applied to the candidate. *)
Definition ots_emit_candidate target session (handle:source_handle target session) include_noalias (candidate:normalized_module) :=
  print_contract_bounds_module_checked_with_macros (ots_emit_bits target)
    (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target)
    include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) candidate.

Definition source_api_emit_native_bounds_tiles_ots target session (handle:source_handle target session) include_noalias
  (integers:list Z) :=
  match ots_handle_step target session handle include_noalias integers with
  | Some step=>match ots_emit_candidate target session handle include_noalias (exact_execution_source _ _ step) with
    | Some text=>(OtsProved,Some text)
    | None=>(LegacyUnverified,source_api_emit_native_bounds_tiles target session handle include_noalias integers) end
  | None=>(LegacyUnverified,source_api_emit_native_bounds_tiles target session handle include_noalias integers) end.

(** ** Headline theorems *)
Lemma ots_dependent_option_some : forall (A T:Type) (o:option A) (f:forall a,o=Some a->option T) (g:o=None->option T) (y:T),
  (match o as x return (o=x->option T) with Some a=>f a | None=>g end) eq_refl=Some y ->
  (exists a E,f a E=Some y) \/ (exists E,g E=Some y).
Proof. intros A T o f g y; destruct o as [a|]; intros H; [left; exists a, eq_refl|right; exists eq_refl]; exact H. Qed.

Lemma ots_handle_step_some : forall target session (handle:source_handle target session) include_noalias integers step,
  ots_handle_step target session handle include_noalias integers=Some step ->
  exists plan source_form,
    ots_native_print_plan target session handle include_noalias integers=Some plan /\
    ots_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=true /\
    prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
      (ots_plan_of_print_plan (ots_emit_selector target session) plan) (ots_emit_limit target session) source_form=Some step.
Proof.
  intros target session handle include_noalias integers step Step; unfold ots_handle_step in Step.
  apply ots_dependent_option_some in Step as [[plan [Native Step]]|[_ Step]]; [|discriminate].
  apply ots_dependent_if_some in Step as [[Gate Step]|[_ Step]]; [|discriminate].
  exists plan; eexists; split; [exact Native|split; [exact Gate|exact Step]].
Qed.

(** If the emitter labels its text [OtsProved], the text is the generic print
    of the proved candidate for the handle's native plan, that plan passes
    the emission gate, the ordered-tile-sync pass accepted the stage, and the
    candidate's every finished execution refines both the handle's stage and
    the session's original serial source. *)
Theorem ots_emit_proved_sound : forall target session (handle:source_handle target session) include_noalias integers out,
  source_api_emit_native_bounds_tiles_ots target session handle include_noalias integers=(OtsProved,out) ->
  exists plan (step:@exact_execution_step target session (stage_source _ _ _ _ _ handle) (ExistingExecutionStage (stage_checked _ _ _ _ _ handle))),
    let selector:=ots_emit_selector target session in let limit:=ots_emit_limit target session in
    let candidate:=ots_candidate_module (ots_plan_of_print_plan selector plan) in
    ots_native_print_plan target session handle include_noalias integers=Some plan /\
    ots_emit_gateb selector limit plan=true /\
    (exists source_form,prepare_ots_existing_step target session (stage_source _ _ _ _ _ handle) (stage_checked _ _ _ _ _ handle)
      (ots_plan_of_print_plan selector plan) limit source_form=Some step) /\
    exact_execution_source _ _ step=candidate /\
    out=ots_emit_candidate target session handle include_noalias candidate /\ out<>None /\
    execution_stage_refines target (stage_source _ _ _ _ _ handle) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (stage_checked _ _ _ _ _ handle)) (exact_execution_checked _ _ step) /\
    execution_stage_refines target (session_original _ session) (exact_execution_source _ _ step)
      (session_selector _ session) (session_schema _ session)
      (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (exact_execution_checked _ _ step).
Proof.
  intros target session handle include_noalias integers out Emitted.
  unfold source_api_emit_native_bounds_tiles_ots in Emitted.
  destruct (ots_handle_step target session handle include_noalias integers) as [step|] eqn:Step; [|discriminate].
  destruct (ots_emit_candidate _ _ _ _ _) as [text|] eqn:Printed; [|discriminate].
  injection Emitted as <-.
  destruct (ots_handle_step_some _ _ _ _ _ _ Step) as [plan [source_form [Native [Gate Prepared]]]].
  pose proof (prepare_ots_existing_step_source _ _ _ _ _ _ _ _ Prepared) as Source.
  exists plan, step; cbv zeta.
  split; [exact Native|]; split; [exact Gate|]; split; [exists source_form; exact Prepared|].
  split; [exact Source|].
  split; [rewrite <-Source; symmetry; exact Printed|]; split; [discriminate|].
  split; [exact (exact_execution_refinement _ _ step)|].
  exact (ots_step_refines_original _ _ handle _ _ (exact_execution_refinement _ _ step)).
Qed.

(** Every other result is exactly the legacy text. *)
Theorem ots_emit_fallback : forall target session (handle:source_handle target session) include_noalias integers out,
  source_api_emit_native_bounds_tiles_ots target session handle include_noalias integers=(LegacyUnverified,out) ->
  out=source_api_emit_native_bounds_tiles target session handle include_noalias integers.
Proof.
  intros target session handle include_noalias integers out Emitted.
  unfold source_api_emit_native_bounds_tiles_ots in Emitted.
  destruct (ots_handle_step _ _ _ _ _) as [step|]; [destruct (ots_emit_candidate _ _ _ _ _)|];
    first [discriminate|injection Emitted as <-; reflexivity].
Qed.

(** The label is [OtsProved] exactly when the pass returns a step and the
    candidate prints. *)
Theorem ots_emit_complete : forall target session (handle:source_handle target session) include_noalias integers,
  fst (source_api_emit_native_bounds_tiles_ots target session handle include_noalias integers)=OtsProved <->
  exists step,ots_handle_step target session handle include_noalias integers=Some step /\
    ots_emit_candidate target session handle include_noalias (exact_execution_source _ _ step)<>None.
Proof.
  intros target session handle include_noalias integers; unfold source_api_emit_native_bounds_tiles_ots.
  destruct (ots_handle_step _ _ _ _ _) as [step|].
  - destruct (ots_emit_candidate _ _ _ _ _) eqn:Printed; cbn [fst]; split.
    + intros _; exists step; split; [reflexivity|rewrite Printed; discriminate].
    + reflexivity.
    + discriminate.
    + intros [step' [Same Some_text]]; injection Same as <-; contradiction.
  - cbn [fst]; split; [discriminate|intros [step [Same _]]; discriminate].
Qed.

(** ** Non-vacuity of the gate
    The print plan of an ordered-tile-sync plan with every opt-in flag off
    and the operands at the plan's positions ([0 .. 4], or [0 .. 3] and [5]
    in the wide layout): for a plan with the late loop order, its gate is
    [ots_gateb] of the plan itself. *)
Definition ots_print_plan_of (plan:ots_plan) : gt_print_plan :=
  {| gtp_shape:=ots_shape plan; gtp_tile:=ots_tile plan; gtp_blocks:=1;
     gtp_register_vector_store:=false; gtp_group_m:=false; gtp_stagger_k8:=false;
     gtp_a:=0; gtp_b:=1; gtp_c:=2; gtp_rows:=3; gtp_count:=ots_count_param plan;
     gtp_a_extent:=ots_a_extent plan; gtp_b_extent:=ots_b_extent plan; gtp_c_extent:=ots_c_extent plan |}.

Lemma ots_print_plan_of_roundtrip : forall plan, ots_late plan=true -> ots_conv plan=None -> ots_ep plan=None ->
  ots_plan_of_print_plan (ots_selector plan) (ots_print_plan_of plan)=plan.
Proof. intros [s t a b c symbol module [|] late conv ep]; cbn; intros -> -> ->; reflexivity. Qed.

Lemma ots_emit_gateb_print_plan_of : forall plan limit, ots_late plan=true -> ots_conv plan=None -> ots_ep plan=None ->
  ots_emit_gateb (ots_selector plan) limit (ots_print_plan_of plan)=negb (ots_kept_legacyb (ots_print_plan_of plan)) && ots_gateb plan limit.
Proof.
  intros plan limit Order Gemm NoEp; unfold ots_emit_gateb; rewrite ots_print_plan_of_roundtrip by assumption.
  assert (Positions:ots_positionsb (ots_print_plan_of plan)=true)
    by (unfold ots_positionsb, ots_print_plan_of, ots_count_param; cbn [gtp_a gtp_b gtp_c gtp_rows gtp_count];
        destruct (ots_wide plan); reflexivity).
  rewrite Positions; reflexivity.
Qed.

(** The example plans of forms/ordered_tile_sync with the late loop order the emitter uses. *)
Definition ots_late_plan (plan:ots_plan) : ots_plan :=
  {| ots_shape:=ots_shape plan; ots_tile:=ots_tile plan; ots_a_extent:=ots_a_extent plan; ots_b_extent:=ots_b_extent plan;
     ots_c_extent:=ots_c_extent plan; ots_symbol:=ots_symbol plan; ots_module:=ots_module plan; ots_wide:=ots_wide plan;
     ots_late:=true; ots_conv:=ots_conv plan; ots_ep:=ots_ep plan |}.

Theorem ots_emit_gate_complete :
  ots_emit_gateb (ots_selector (ots_late_plan ots_example_plan)) ots_example_limit (ots_print_plan_of (ots_late_plan ots_example_plan))=true /\
  ots_plan_of_print_plan (ots_selector (ots_late_plan ots_example_plan)) (ots_print_plan_of (ots_late_plan ots_example_plan))=(ots_late_plan ots_example_plan) /\
  ots_emit_gateb (ots_selector (ots_late_plan ots_tiny_example_plan)) ots_tiny_example_limit (ots_print_plan_of (ots_late_plan ots_tiny_example_plan))=true /\
  ots_plan_of_print_plan (ots_selector (ots_late_plan ots_tiny_example_plan)) (ots_print_plan_of (ots_late_plan ots_tiny_example_plan))=(ots_late_plan ots_tiny_example_plan) /\
  ots_emit_gateb (ots_selector (ots_late_plan ots_wide_example_plan)) ots_example_limit (ots_print_plan_of (ots_late_plan ots_wide_example_plan))=true /\
  ots_plan_of_print_plan (ots_selector (ots_late_plan ots_wide_example_plan)) (ots_print_plan_of (ots_late_plan ots_wide_example_plan))=(ots_late_plan ots_wide_example_plan).
Proof.
  split; [vm_compute; reflexivity|split; [reflexivity|split; [vm_compute; reflexivity|split; [reflexivity|
    split; [vm_compute; reflexivity|reflexivity]]]]].
Qed.

(** ** Tracked (numerical-context) handles
    An FP32 session under the exact policy keeps its stages as tracked
    execution handles ([tracked_execution_handle], the public boundary's
    [Numerical_core]), so the emitter above is reached through this adapter.
    A tracked handle that retains its exact history and whose stage is an
    existing source stage is a source handle: the same source, stage and
    caller signature, and the retained refinement of the session's serial
    stage. [tracked_emit_native_bounds_tiles_ots] runs the emitter on that
    handle and keeps its [OtsProved] text. Every other result is exactly the
    legacy text of [tracked_emit_native_bounds_tiles]. *)
Section Tracked.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).

Definition ots_tracked_parameters (handle:tracked_execution_handle context) :
  execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
    execution_stage_parameters _ _ _ _ (execution_handle_checked context (tracked_execution_core context handle)) :=
  tracked_native_parameters_preserved context handle.
Definition ots_tracked_source_handle (handle:tracked_execution_handle context) : option (source_handle target session) :=
  match tracked_execution_exact context handle with
  | Some history=>
    match execution_handle_checked context (tracked_execution_core context handle) as checked
      return (execution_stage_refines target (session_original _ session) (tracked_execution_source context handle)
          (session_selector _ session) (session_schema _ session)
          (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) checked ->
        execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
          execution_stage_parameters _ _ _ _ checked -> option (source_handle target session)) with
    | ExistingExecutionStage previous=>fun Refines Parameters=>
      Some {| stage_source:=tracked_execution_source context handle; stage_checked:=previous;
        stage_parameters:=Parameters; stage_refinement:=Refines;
        stage_generation:=tracked_execution_generation context handle |}
    | OwnedExecutionStage _ _ _ _ _=>fun _ _=>None end
    (retained_execution_exact context _ history) (ots_tracked_parameters handle)
  | None=>None end.

Definition tracked_emit_native_bounds_tiles_ots (handle:tracked_execution_handle context) include_noalias (integers:list Z) :=
  match ots_tracked_source_handle handle with
  | Some current=>match source_api_emit_native_bounds_tiles_ots target session current include_noalias integers with
    | (OtsProved,text)=>(OtsProved,text)
    | (LegacyUnverified,_)=>(LegacyUnverified,tracked_emit_native_bounds_tiles context handle include_noalias integers) end
  | None=>(LegacyUnverified,tracked_emit_native_bounds_tiles context handle include_noalias integers) end.

(** The source handle is the tracked handle's own source and stage. *)
Theorem ots_tracked_source_handle_stage : forall handle current,
  ots_tracked_source_handle handle=Some current ->
  tracked_execution_is_exact context handle=true /\
  stage_source _ _ _ _ _ current=tracked_execution_source context handle /\
  existT (fun source=>checked_execution_stage target source (session_selector _ session) (session_schema _ session))
      (tracked_execution_source context handle) (tracked_execution_checked context handle)=
    existT _ (stage_source _ _ _ _ _ current) (ExistingExecutionStage (stage_checked _ _ _ _ _ current)).
Proof.
  intros handle current Found; unfold ots_tracked_source_handle in Found.
  unfold tracked_execution_is_exact.
  destruct (tracked_execution_exact context handle) as [history|]; [|discriminate].
  revert Found.
  generalize (retained_execution_exact context _ history) (ots_tracked_parameters handle).
  unfold tracked_execution_checked.
  destruct (execution_handle_checked context (tracked_execution_core context handle)) as [previous|]; [|discriminate].
  intros Refines Parameters Found; injection Found as <-; repeat split.
Qed.

(** [OtsProved] text is the proved candidate's print for the tracked
    handle's own stage, with the guarantees of [ots_emit_proved_sound]. *)
Theorem tracked_ots_emit_proved_sound : forall handle include_noalias integers out,
  tracked_emit_native_bounds_tiles_ots handle include_noalias integers=(OtsProved,out) ->
  exists current,ots_tracked_source_handle handle=Some current /\
    tracked_execution_is_exact context handle=true /\
    stage_source _ _ _ _ _ current=tracked_execution_source context handle /\
    existT (fun source=>checked_execution_stage target source (session_selector _ session) (session_schema _ session))
      (tracked_execution_source context handle) (tracked_execution_checked context handle)=
    existT _ (stage_source _ _ _ _ _ current) (ExistingExecutionStage (stage_checked _ _ _ _ _ current)) /\
    source_api_emit_native_bounds_tiles_ots target session current include_noalias integers=(OtsProved,out) /\
    exists plan (step:@exact_execution_step target session (stage_source _ _ _ _ _ current) (ExistingExecutionStage (stage_checked _ _ _ _ _ current))),
      out=ots_emit_candidate target session current include_noalias (exact_execution_source _ _ step) /\ out<>None /\
      exact_execution_source _ _ step=ots_candidate_module (ots_plan_of_print_plan (ots_emit_selector target session) plan) /\
      ots_emit_gateb (ots_emit_selector target session) (ots_emit_limit target session) plan=true /\
      execution_stage_refines target (session_original _ session) (exact_execution_source _ _ step)
        (session_selector _ session) (session_schema _ session)
        (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (exact_execution_checked _ _ step).
Proof.
  intros handle include_noalias integers out Emitted.
  unfold tracked_emit_native_bounds_tiles_ots in Emitted.
  destruct (ots_tracked_source_handle handle) as [current|] eqn:Found; [|discriminate].
  destruct (source_api_emit_native_bounds_tiles_ots target session current include_noalias integers) as [[|] text] eqn:Proved;
    [|discriminate]; injection Emitted as <-.
  destruct (ots_tracked_source_handle_stage handle current Found) as [Exact [Source Checked]].
  exists current; split; [reflexivity|]; split; [exact Exact|]; split; [exact Source|]; split; [exact Checked|].
  split; [exact Proved|].
  destruct (ots_emit_proved_sound _ _ _ _ _ _ Proved) as [plan [step Facts]]; cbv zeta in Facts.
  destruct Facts as [_ [Gate [_ [Candidate [Printed [Some_text [_ Original]]]]]]].
  exists plan, step; rewrite <-Candidate in Printed.
  split; [exact Printed|]; split; [exact Some_text|]; split; [exact Candidate|]; split; [exact Gate|exact Original].
Qed.

(** Every other result is exactly the legacy tracked text. *)
Theorem tracked_ots_emit_fallback : forall handle include_noalias integers out,
  tracked_emit_native_bounds_tiles_ots handle include_noalias integers=(LegacyUnverified,out) ->
  out=tracked_emit_native_bounds_tiles context handle include_noalias integers.
Proof.
  intros handle include_noalias integers out Emitted.
  unfold tracked_emit_native_bounds_tiles_ots in Emitted.
  destruct (ots_tracked_source_handle handle) as [current|]; [|injection Emitted as <-; reflexivity].
  destruct (source_api_emit_native_bounds_tiles_ots _ _ _ _ _) as [[|] text]; [discriminate|injection Emitted as <-; reflexivity].
Qed.
End Tracked.

(** A listed shape keeps the legacy text and the legacy label. *)
Theorem ots_kept_legacy_emits_legacy : forall target session (handle:source_handle target session) include_noalias integers plan,
  ots_native_print_plan target session handle include_noalias integers=Some plan -> ots_kept_legacyb plan=true ->
  source_api_emit_native_bounds_tiles_ots target session handle include_noalias integers=
    (LegacyUnverified,source_api_emit_native_bounds_tiles target session handle include_noalias integers).
Proof.
  intros target session handle include_noalias integers plan Native Kept.
  unfold source_api_emit_native_bounds_tiles_ots.
  destruct (ots_handle_step target session handle include_noalias integers) as [step|] eqn:Step; [|reflexivity].
  destruct (ots_handle_step_some _ _ _ _ _ _ Step) as [plan' [_ [Native' [Gate _]]]].
  rewrite Native in Native'; injection Native' as <-.
  unfold ots_emit_gateb in Gate; rewrite !Bool.andb_true_iff in Gate; destruct Gate as [[_ NotKept] _].
  rewrite Kept in NotKept; discriminate.
Qed.

(** ** The occupancy hint (#1698)
    A cost choice, not a proof obligation: a proved text gets the occupancy
    attribute of emit/OccupancyHint.v with the blocks of the request itself
    (its seventh integer, the [nvvm.minctasm] the legacy text prints), as the
    convolution emitter does ([ocs_hint]; its redesign is #1734). The
    theorems above cover the text without the attribute. *)
Definition ots_hint (integers:list Z) : option Z :=
  match gt_requested_tile (gt_split_ordered_request integers) with
  | Some (_,blocks)=>Some (tc_fast_z blocks)
  | None=>None end.

Inductive ots_hinted_label := OtsHintedProved | OtsHintedProvedHinted | OtsHintedLegacy.

(** Applied to the result of [source_api_emit_native_bounds_tiles_ots] or of
    [tracked_emit_native_bounds_tiles_ots]: a proved text gets the hint when
    one is requested and the text admits it, and keeps its own text
    otherwise; a legacy result is unchanged. *)
Definition ots_hinted_emission (integers:list Z) (result:ots_emit_label * option string) : ots_hinted_label * option string :=
  match result with
  | (OtsProved,Some text)=>match ots_hint integers with
    | Some blocks=>match occupancy_hinted_emission blocks text with
      | Some hinted=>(OtsHintedProvedHinted,Some hinted)
      | None=>(OtsHintedProved,Some text) end
    | None=>(OtsHintedProved,Some text) end
  | (OtsProved,None)=>(OtsHintedProved,None)
  | (LegacyUnverified,out)=>(OtsHintedLegacy,out) end.

(** The hinted text is the proved text plus exactly the one attribute. *)
Theorem ots_hinted_emission_hinted : forall integers result text,
  ots_hinted_emission integers result=(OtsHintedProvedHinted,Some text) ->
  exists printed blocks prefix,result=(OtsProved,Some printed) /\ ots_hint integers=Some blocks /\
    occupancy_hinted_emission blocks printed=Some text /\
    printed=(prefix ++ occupancy_module_suffix)%string /\
    text=(prefix ++ occupancy_declaration blocks ++ occupancy_module_suffix)%string.
Proof.
  intros integers [[|] [printed|]] text Emitted; cbn in Emitted; try discriminate.
  destruct (ots_hint integers) as [blocks|] eqn:Hint; [|discriminate].
  destruct (occupancy_hinted_emission blocks printed) as [hinted|] eqn:Hinted; [|discriminate].
  injection Emitted as <-.
  destruct (occupancy_hinted_emission_inserts_attribute _ _ _ Hinted) as [_ [_ [prefix [Printed Text]]]].
  exists printed, blocks, prefix; repeat split; assumption.
Qed.

(** A plain proved label keeps the proved result; a legacy label keeps the legacy result. *)
Theorem ots_hinted_emission_proved : forall integers result out,
  ots_hinted_emission integers result=(OtsHintedProved,out) -> result=(OtsProved,out).
Proof.
  intros integers [[|] [printed|]] out Emitted; cbn in Emitted; try discriminate.
  - destruct (ots_hint integers) as [blocks|]; [destruct (occupancy_hinted_emission blocks printed)|];
      first [discriminate|injection Emitted as <-; reflexivity].
  - injection Emitted as <-; reflexivity.
Qed.
Theorem ots_hinted_emission_legacy : forall integers result out,
  ots_hinted_emission integers result=(OtsHintedLegacy,out) -> result=(LegacyUnverified,out).
Proof.
  intros integers [[|] [printed|]] out Emitted; cbn in Emitted; try discriminate.
  - destruct (ots_hint integers) as [blocks|]; [destruct (occupancy_hinted_emission blocks printed)|]; discriminate.
  - injection Emitted as <-; reflexivity.
  - injection Emitted as <-; reflexivity.
Qed.

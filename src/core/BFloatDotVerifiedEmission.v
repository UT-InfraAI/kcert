(** * Verified emission of K=16 BF16 dot-product tiles (#1697, #1701 G1/G4/G6)

    Replaces all three schedules of [emit/BFloatDotPlan.v] with proved
    verified printers (zero inline PTX, zero unverified sync strings):
    - [BFloatTree] ([parallel-bf16-dot-tree]) & [BFloatLinear] ([parallel-bf16-dot]):
      emitted through [emit/NestedWarpProgramPrinter.v] (G1 [WpxFull] [WpxF32],
      G6 prior lane divergence inside value-returning [scf.if row_valid]).
      [BFloatLinear] computes the exact left-to-right sum [((p0 + p1) + p2) + p3]
      using three [delta in {1, 2}] butterflies ([p1 = bfly(p,1)], [p2 = bfly(p,2)],
      [p3 = bfly(p1,2)]).
    - [BFloatMma] ([contraction.bf16_mma_gemm]):
      emitted through [analyses/staged/BFloatMmaComposite.v] (Ampere [mma.sync]
      m16n8k16 bf16 and Hopper [wgmma.mma_async] m64n8k16 bf16), proved
      [bridge_safe] and [thread_settled] ([bf_ampere_one_role_safe],
      [bf_hopper_one_role_safe]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps StaticTypes FloatingValue FloatingConversions
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.warpexchange Require Import NestedWarpBuilder.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt BFloatMmaComposite.
From Kcert.Emit Require Import NormalizedPrinter NestedWarpProgramPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Definition bf_nwp_program (schedule : bfloat_dot_schedule) (rows columns : Z) (symbol : string)
    : nested_warp_program :=
  let a_ty := nwb_mem_bf16 (rows * 16)%Z in
  let b_ty := nwb_mem_bf16 (columns * 16)%Z in
  let c_ty := nwb_mem_f32 (rows * columns)%Z in
  let threads := bfloat_dot_threads rows in
  let body_m : NWB unit :=
    sc <- nwb_init_shfl_consts WpxFull [1; 2]%nat ;;
    c0 <- nwb_const_idx 0%Z ;;
    c4 <- nwb_const_idx 4%Z ;;
    c16 <- nwb_const_idx 16%Z ;;
    c_cols <- nwb_const_idx columns ;;
    c_step <- nwb_const_idx (Z.div threads 4)%Z ;;
    c_total <- nwb_const_idx (rows * columns)%Z ;;
    fz <- nwb_const_f32 0%Z ;;
    tid <- nwb_thread_id ;;
    slot0 <- nwb_idx_bin "arith.divui" tid c4 ;;
    lid <- nwb_idx_bin "arith.remui" tid c4 ;;
    is_lid0 <- nwb_cmpi Eq nwb_idx lid c0 ;;
    nonempty <- nwb_cmpi Ne nwb_idx 3 c0 ;;
    nwb_if_void nonempty (
      nwb_for_void slot0 c_total c_step (fun slot =>
        row <- nwb_idx_bin "arith.divui" slot c_cols ;;
        col <- nwb_idx_bin "arith.remui" slot c_cols ;;
        row_valid <- nwb_cmpi ULt nwb_idx row 3 ;;
        partial <- nwb_if_val row_valid nwb_f32 (
          a_row <- nwb_idx_bin "arith.muli" row c16 ;;
          b_col <- nwb_idx_bin "arith.muli" col c16 ;;
          nwb_for_1 lid c16 c4 fz nwb_f32 (fun term acc =>
            ai <- nwb_idx_bin "arith.addi" a_row term ;;
            bi <- nwb_idx_bin "arith.addi" b_col term ;;
            av <- nwb_load 0 a_ty nwb_bf16 ai ;;
            bv <- nwb_load 1 b_ty nwb_bf16 bi ;;
            lhs <- nwb_cast "arith.extf" nwb_bf16 nwb_f32 av ;;
            rhs <- nwb_cast "arith.extf" nwb_bf16 nwb_f32 bv ;;
            nwb_fma_f32 lhs rhs acc)
        ) (nwb_ret fz) ;;
        res <- (match schedule with
                | BFloatTree =>
                    v1 <- nwb_shfl_bfly sc WpxF32 partial 1%nat ;;
                    s1 <- nwb_f32_bin "arith.addf" partial v1 ;;
                    v2 <- nwb_shfl_bfly sc WpxF32 s1 2%nat ;;
                    nwb_f32_bin "arith.addf" s1 v2
                | _ =>
                    p1 <- nwb_shfl_bfly sc WpxF32 partial 1%nat ;;
                    p2 <- nwb_shfl_bfly sc WpxF32 partial 2%nat ;;
                    p3 <- nwb_shfl_bfly sc WpxF32 p1 2%nat ;;
                    s1 <- nwb_f32_bin "arith.addf" partial p1 ;;
                    s2 <- nwb_f32_bin "arith.addf" s1 p2 ;;
                    nwb_f32_bin "arith.addf" s2 p3
                end) ;;
        store_ok <- nwb_op1 "arith.andi" nwb_i1 [(row_valid, nwb_i1); (is_lid0, nwb_i1)] [] ;;
        nwb_if_void store_ok (
          ci0 <- nwb_idx_bin "arith.muli" row c_cols ;;
          ci <- nwb_idx_bin "arith.addi" ci0 col ;;
          nwb_store res nwb_f32 2 c_ty ci
        ) (nwb_ret tt))
    ) (nwb_ret tt) in
  nwb_build_program symbol
    [(0%nat, a_ty); (1%nat, b_ty); (2%nat, c_ty); (3%nat, nwb_idx)]
    1%Z threads nwb_empty_arena 4%nat body_m.

Definition bf_mma_gateb (hopper : bool) : bool :=
  let stmt := if hopper then bf_hopper_stmt else bf_ampere_stmt in
  async_prims_renderb stmt && async_acc_types_renderb stmt && async_memref_texts_okb stmt.

Lemma bf_mma_gate_ampere : bf_mma_gateb false = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bf_mma_gate_hopper : bf_mma_gateb true = true.
Proof. vm_compute. reflexivity. Qed.

Definition bf_mma_print_function (flags : list bool) (rows : Z) (source : normalized_function)
    : option string :=
  let hopper := Z.eqb rows 64%Z in
  if (hopper || Z.eqb rows 16%Z) && bf_mma_gateb hopper &&
     normalized_native_argument_mask_valid flags (function_parameters source) &&
     normalized_symbol (function_symbol source) then
    let a_ty := "memref<" ++ normalized_decimal (rows * 16)%Z ++ "xbf16>" in
    let b_ty := "memref<128xbf16>" in
    let c_ty := "memref<" ++ normalized_decimal (rows * 8)%Z ++ "xf32>" in
    let body :=
      (if hopper then bf_hopper_print_body async_prim_render normalized_print_type "      "
       else bf_ampere_print_body async_prim_render normalized_print_type "      ") ++
      "      gpu.return" ++ normalized_newline in
    let decls :=
      app ["gpu.kernel";
           "known_grid_size = array<i32: 1, 1, 1>";
           "known_block_size = array<i32: " ++ normalized_decimal (bfloat_dot_threads rows) ++ ", 1, 1>"]
          (if hopper then ["kcert.dynamic_smem_bytes = " ++ normalized_natural (sp_smem_bytes bf_hopper_plan) ++ " : i64"]
           else []) in
    Some (normalized_native_function_text flags source
      ["%v0: " ++ a_ty; "%v1: " ++ b_ty; "%v2: " ++ c_ty; "%v3: index"]
      [a_ty; b_ty; c_ty; "index"] body decls)
  else None.

Definition bf_origin_matchesb (origin : subgroup_native_origin) (function : normalized_function) : bool :=
  match wf_parse_mapped function with
  | Some mapped =>
      wf_mapped_headersb mapped &&
      match wf_reference_function function mapped with
      | Some reference =>
          match decode_normalized_function Index64 reference with
          | Some decoded =>
              list_equalb subgroup_origin_parameter_eqb
                (subgroup_origin_parameters origin) (decoded_function_parameters decoded) &&
              structured_region_equalb (subgroup_origin_body origin)
                (decoded_body (decoded_function_region decoded))
          | None => false
          end
      | None => false
      end
  | None => false
  end.

Definition bf_single_function (m : normalized_module) : option normalized_function :=
  match module_items m with
  | [GpuModuleItem g] => match gpu_module_functions g with [f] => Some f | _ => None end
  | _ => None
  end.

Definition bfloat_dot_verified_print_module (target : baseline_target) (origin : subgroup_native_origin)
    (flags : list bool) (schedule : bfloat_dot_schedule) (source : normalized_module) : option string :=
  match bfloat_dot_target target with
  | Some rows =>
      match bfloat_dot_columns schedule rows origin with
      | Some columns =>
          match schedule with
          | BFloatMma =>
              print_normalized_module_checked_using_function (fun function =>
                if bf_origin_matchesb origin function
                then bf_mma_print_function flags rows function
                else None) source
          | BFloatLinear | BFloatTree =>
              match bf_single_function source with
              | Some function =>
                  if bf_origin_matchesb origin function then
                    match decode_normalized_module Index64 source with
                    | Some _ =>
                        nwp_print_module 64%Z None true flags ""
                          (bf_nwp_program schedule rows columns (function_symbol function))
                    | None => None
                    end
                  else None
              | None => None
              end
          end
      | None => None
      end
  | None => None
  end.

Theorem bfloat_dot_verified_parallel_sound : forall target origin flags schedule source text,
  (schedule = BFloatLinear \/ schedule = BFloatTree) ->
  bfloat_dot_verified_print_module target origin flags schedule source = Some text ->
  exists rows columns fn,
    bfloat_dot_target target = Some rows /\
    bfloat_dot_columns schedule rows origin = Some columns /\
    bf_single_function source = Some fn /\
    bf_origin_matchesb origin fn = true /\
    nwp_checkb (bf_nwp_program schedule rows columns (function_symbol fn)) = true /\
    exists typed decoded,
      nwp_typing_module (bf_nwp_program schedule rows columns (function_symbol fn)) = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded.
Proof.
  intros target origin flags schedule source text Hpar H.
  unfold bfloat_dot_verified_print_module in H.
  destruct (bfloat_dot_target target) as [rows|] eqn:Etgt; [|discriminate].
  destruct (bfloat_dot_columns schedule rows origin) as [columns|] eqn:Ecols; [|discriminate].
  destruct Hpar as [-> | ->];
    [destruct (bf_single_function source) as [fn|] eqn:Efn; [|discriminate];
     destruct (bf_origin_matchesb origin fn) eqn:Eorig; [|discriminate];
     destruct (decode_normalized_module Index64 source) as [sdec|] eqn:Esdec; [|discriminate];
     destruct (nwp_print_module_sound _ _ _ _ _ _ _ H) as [Hchk [typed [decoded [Etyp [Edec [Hcorr _]]]]]]; clear H;
     exists rows, columns, fn;
     split; [reflexivity | split; [exact Ecols | split; [reflexivity | split; [exact Eorig | split; [exact Hchk |]]]]];
     exists typed, decoded; split; [exact Etyp | split; [exact Edec | exact Hcorr]]
    |destruct (bf_single_function source) as [fn|] eqn:Efn; [|discriminate];
     destruct (bf_origin_matchesb origin fn) eqn:Eorig; [|discriminate];
     destruct (decode_normalized_module Index64 source) as [sdec|] eqn:Esdec; [|discriminate];
     destruct (nwp_print_module_sound _ _ _ _ _ _ _ H) as [Hchk [typed [decoded [Etyp [Edec [Hcorr _]]]]]]; clear H;
     exists rows, columns, fn;
     split; [reflexivity | split; [exact Ecols | split; [reflexivity | split; [exact Eorig | split; [exact Hchk |]]]]];
     exists typed, decoded; split; [exact Etyp | split; [exact Edec | exact Hcorr]]].
Qed.

Theorem bfloat_dot_verified_mma_sound : forall target origin flags source text,
  bfloat_dot_verified_print_module target origin flags BFloatMma source = Some text ->
  exists rows columns,
    bfloat_dot_target target = Some rows /\
    bfloat_dot_columns BFloatMma rows origin = Some columns /\
    (forall bo tc,
      bridge_safe bf_ampere_init (solo (bf_ampere_trace bo tc)) /\ thread_settled (bf_ampere_trace bo tc)) /\
    (forall bo tc,
      bridge_safe bf_hopper_init (solo (bf_hopper_trace bo tc)) /\ thread_settled (bf_hopper_trace bo tc)).
Proof.
  intros target origin flags source text H.
  unfold bfloat_dot_verified_print_module in H.
  destruct (bfloat_dot_target target) as [rows|] eqn:Etgt; [|discriminate].
  destruct (bfloat_dot_columns BFloatMma rows origin) as [columns|] eqn:Ecols; [|discriminate].
  clear H.
  exists rows, columns; split; [reflexivity | split; [exact Ecols | split; [exact bf_ampere_one_role_safe | exact bf_hopper_one_role_safe]]].
Qed.

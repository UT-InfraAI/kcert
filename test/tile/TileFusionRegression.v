(** * Compile-Time [vm_compute] Regression & Negative-Control Suite for
      [TileStageLowering] and [TileStageFusion].

    Exercises:
    1. Positive lowering + scratchpad allocation ([allocate_trn_tile_ops] on
       [nc_v2]/[nc_v3], [allocate_tpu_tile_ops] on [tpu_v5e]/[tpu_v6e]) for all
       4 single-stage [bound_scf_stage] constructors:
       - [BoundContraction] (regular, pre-transposed with 0 [ToTranspose] ops,
         and [nc_v3] FP8 [double_row] + dual-engine drain)
       - [BoundRowReduce] ([RowNormSumSq] with residual & weight, [RowSoftmax])
       - [BoundElementwiseDag] (3-output FP32 AdamW under [TilePolicyExact],
         RoPE with [tss_pack_128], and SiLU LUT DAG)
       - [BoundAffineScan] (Mamba selective scan with [tss_fuse_exp_scale])
    2. Positive multi-stage fusion + scratchpad allocation across all 4 targets
       for all 5 multi-stage [fused_slice_plan] forms:
       - [FspPreNormContraction] (2-stage [rmsnorm; gemm] and 3-stage [add; rmsnorm; gemm])
       - [FspPostContractionRowReduce] ([gemm; rmsnorm], [gemm; add; rmsnorm], [bmm; softmax])
       - [FspSiblingGatedContraction] (3-stage and 4-stage SwiGLU)
       - [FspSharedAccumSum] (3-stage LoRA in PSUM)
       - [FspOnlineAttention] (3-stage FlashAttention-2 / GQA causal SDPA)
    3. Negative controls ([= None]):
       - Live intermediate buffer refused by fusion
       - Mismatched inner dimensions refused by fusion
       - [TilePolicyExact] refusing systolic GEMM and [FspOnlineAttention]
       - CUDA ["sm_80"] target refused by both single-stage lowering and fusion. *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import TrnScratchpad TpuScratchpad.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileScalarDag TileSourceBinders TileStageLowering TileStageFusion.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Helpers *)

Definition all_four_arches : list string :=
  ["nc_v2"%string; "nc_v3"%string; "tpu_v5e"%string; "tpu_v6e"%string].

Definition lower_and_alloc_okb
    (arch : string) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (st : bound_scf_stage) : bool :=
  match lower_bound_scf_stage arch pol sched st with
  | Some ts => verify_tile_arch_allocb arch (tst_body ts)
  | None => false
  end.

Fixpoint has_transpose_op (op : tile_op) : bool :=
  match op with
  | ToTranspose _ _ _ _ _ _ _ => true
  | ToFor _ body => existsb has_transpose_op body
  | _ => false
  end.

Definition ops_have_transpose (ops : list tile_op) : bool :=
  existsb has_transpose_op ops.

Definition plan_tag (p : fused_slice_plan) : nat :=
  match p with
  | FspSingle _ => 0%nat
  | FspPreNormContraction None _ _ => 10%nat
  | FspPreNormContraction (Some _) _ _ => 11%nat
  | FspPostContractionRowReduce _ None _ => 20%nat
  | FspPostContractionRowReduce _ (Some _) _ => 21%nat
  | FspSiblingGatedContraction _ _ _ None => 30%nat
  | FspSiblingGatedContraction _ _ _ (Some _) => 31%nat
  | FspSharedAccumSum _ _ _ => 40%nat
  | FspOnlineAttention _ _ _ => 50%nat
  end.

Definition fuse_okb
    (expected_tag : nat) (expected_discarded : list nat)
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (stages : list bound_pipeline_stage) (live_after : list nat) : bool :=
  match resolve_and_fuse_slice arch pol sched stages live_after with
  | Some (plan, _ts, disc) =>
      Nat.eqb (plan_tag plan) expected_tag && list_nat_eqb disc expected_discarded
  | None => false
  end.

Definition mk_bps
    (idx : nat) (sid sym : string) (bound : bound_scf_stage)
    (arg_bufs : list (nat * nat)) (rbufs wbufs : list nat) : bound_pipeline_stage :=
  {| bps_stage_index := idx;
     bps_stage_id := sid;
     bps_symbol := sym;
     bps_bound := bound;
     bps_arg_bufs := arg_bufs;
     bps_read_bufs := rbufs;
     bps_write_bufs := wbufs;
     bps_incoming_edges := [] |}.

(** ** 2. Concrete Single-Stage Fixtures *)

(** *** 2.1 [BoundContraction] fixtures (regular, pre-transposed, FP8 double-row) *)

Definition bc_bf16_gemm : bound_contraction := {|
  bc_batch := 1;
  bc_n_q_heads := 1;
  bc_n_kv_heads := 1;
  bc_group_ratio := 1;
  bc_m := 128;
  bc_n := 256;
  bc_k := 256;
  bc_lhs_buf := 0%nat;
  bc_rhs_buf := 1%nat;
  bc_out_buf := 2%nat;
  bc_lhs_dtype := BFloat16;
  bc_rhs_dtype := BFloat16;
  bc_out_dtype := BFloat16;
  bc_lhs_transposed := false;
  bc_rhs_transposed := false;
  bc_uses_fma := true;
  bc_mask := CMaskNone;
  bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
  bc_dot_id := 35%nat;
  bc_epilogue_extra_reads := []
|}.

Definition bc_pretransposed_gemm : bound_contraction := {|
  bc_batch := 1;
  bc_n_q_heads := 1;
  bc_n_kv_heads := 1;
  bc_group_ratio := 1;
  bc_m := 128;
  bc_n := 256;
  bc_k := 256;
  bc_lhs_buf := 0%nat;
  bc_rhs_buf := 1%nat;
  bc_out_buf := 2%nat;
  bc_lhs_dtype := BFloat16;
  bc_rhs_dtype := BFloat16;
  bc_out_dtype := Binary32;
  bc_lhs_transposed := true;
  bc_rhs_transposed := false;
  bc_uses_fma := true;
  bc_mask := CMaskNone;
  bc_epilogue := make_scalar_dag (SECarry 35%nat);
  bc_dot_id := 35%nat;
  bc_epilogue_extra_reads := []
|}.

Definition bc_fp8_gemm : bound_contraction := {|
  bc_batch := 1;
  bc_n_q_heads := 1;
  bc_n_kv_heads := 1;
  bc_group_ratio := 1;
  bc_m := 128;
  bc_n := 256;
  bc_k := 256;
  bc_lhs_buf := 0%nat;
  bc_rhs_buf := 1%nat;
  bc_out_buf := 2%nat;
  bc_lhs_dtype := Float8E4M3FN;
  bc_rhs_dtype := Float8E4M3FN;
  bc_out_dtype := BFloat16;
  bc_lhs_transposed := true;
  bc_rhs_transposed := false;
  bc_uses_fma := true;
  bc_mask := CMaskNone;
  bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
  bc_dot_id := 35%nat;
  bc_epilogue_extra_reads := []
|}.

Definition sched_trn2_fp8_dual : tile_schedule_spec := {|
  tss_superblock_m := 1%nat;
  tss_superblock_n := 1%nat;
  tss_double_buffer := true;
  tss_psum_banks := 8%nat;
  tss_hoist_readonly := false;
  tss_dual_engine_split := Some 4%Z;
  tss_offload_ve_to_se := true;
  tss_pack_128 := false;
  tss_fuse_exp_scale := false;
  tss_spmd_lnc2 := true;
  tss_fp8_double_row := true;
  tss_sbuf_ssa_unpin := true
|}.

(** *** 2.2 [BoundRowReduce] fixtures (RMSNorm + residual/weight, Softmax) *)

Definition brr_rmsnorm_res_weight : bound_row_reduce := {|
  brr_kind := RowNormSumSq;
  brr_m := 128;
  brr_n := 256;
  brr_input_buf := 0%nat;
  brr_residual_buf := Some 1%nat;
  brr_weight_buf := Some 2%nat;
  brr_out_buf := 3%nat;
  brr_residual_out_buf := Some 4%nat;
  brr_input_dtype := BFloat16;
  brr_out_dtype := BFloat16;
  brr_scale_bits := None;
  brr_eps_bits := Some 1;
  brr_combiner := None;
  brr_apply_dag := make_scalar_dag (SECarry 10%nat)
|}.

Definition brr_softmax : bound_row_reduce := {|
  brr_kind := RowSoftmax;
  brr_m := 128;
  brr_n := 128;
  brr_input_buf := 0%nat;
  brr_residual_buf := None;
  brr_weight_buf := None;
  brr_out_buf := 1%nat;
  brr_residual_out_buf := None;
  brr_input_dtype := Binary32;
  brr_out_dtype := BFloat16;
  brr_scale_bits := Some 1040187392; (* 0.125f *)
  brr_eps_bits := None;
  brr_combiner := None;
  brr_apply_dag := make_scalar_dag (SECarry 10%nat)
|}.

(** *** 2.3 [BoundElementwiseDag] fixtures (3-output FP32 AdamW, RoPE pack-128, SiLU) *)

Definition idx_rc : index_expr := IdxVar 0%nat.

Definition adamw_m_expr : bound_scalar_expr :=
  SEBinary BinAdd
    (SEBinary BinMul (SEParamFloat 8%nat Binary32) (SELoad 2%nat Binary32 idx_rc))
    (SEBinary BinMul (SEBinary BinSub (SEConstF Binary32 fp32_pos_one) (SEParamFloat 8%nat Binary32))
                     (SELoad 1%nat Binary32 idx_rc)).

Definition adamw_v_expr : bound_scalar_expr :=
  SEBinary BinAdd
    (SEBinary BinMul (SEParamFloat 9%nat Binary32) (SELoad 3%nat Binary32 idx_rc))
    (SEBinary BinMul (SEBinary BinSub (SEConstF Binary32 fp32_pos_one) (SEParamFloat 9%nat Binary32))
                     (SEBinary BinMul (SELoad 1%nat Binary32 idx_rc) (SELoad 1%nat Binary32 idx_rc))).

(* Notice: p_new uses p(0), m(2), v(3) and does NOT read g(1), so g(1) is freed before p_new! *)
Definition adamw_p_expr : bound_scalar_expr :=
  SEBinary BinSub
    (SELoad 0%nat Binary32 idx_rc)
    (SEBinary BinMul
      (SEParamFloat 7%nat Binary32)
      (SEBinary BinDiv
        (SELoad 2%nat Binary32 idx_rc)
        (SEUnary UnarySqrt (SEBinary BinAdd (SELoad 3%nat Binary32 idx_rc)
                                            (SEConstF Binary32 897988541))))).

Definition bed_adamw_fp32 : bound_elementwise_dag := {|
  bed_is_2d := true;
  bed_split_half := false;
  bed_m := 64;
  bed_n := 128;
  bed_read_bufs := [0%nat; 1%nat; 2%nat; 3%nat];
  bed_stores := [
    {| bes_out_buf := 5%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddr2D 128; bes_expr := make_scalar_dag adamw_m_expr |};
    {| bes_out_buf := 6%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddr2D 128; bes_expr := make_scalar_dag adamw_v_expr |};
    {| bes_out_buf := 4%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddr2D 128; bes_expr := make_scalar_dag adamw_p_expr |}
  ]
|}.

Definition bed_rope_pack128 : bound_elementwise_dag := {|
  bed_is_2d := true;
  bed_split_half := true;
  bed_m := 64;
  bed_n := 64;
  bed_read_bufs := [0%nat; 1%nat; 2%nat];
  bed_stores := [
    {| bes_out_buf := 3%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddrSplitLo 64;
       bes_expr := make_scalar_dag
         (SEBinary BinSub
           (SEBinary BinMul (SELoad 0%nat Binary32 idx_rc) (SELoad 1%nat Binary32 idx_rc))
           (SEBinary BinMul (SELoad 0%nat Binary32 idx_rc) (SELoad 2%nat Binary32 idx_rc))) |};
    {| bes_out_buf := 3%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddrSplitHi 64;
       bes_expr := make_scalar_dag
         (SEBinary BinAdd
           (SEBinary BinMul (SELoad 0%nat Binary32 idx_rc) (SELoad 2%nat Binary32 idx_rc))
           (SEBinary BinMul (SELoad 0%nat Binary32 idx_rc) (SELoad 1%nat Binary32 idx_rc))) |}
  ]
|}.

Definition sched_pack128 : tile_schedule_spec := {|
  tss_superblock_m := 1%nat;
  tss_superblock_n := 1%nat;
  tss_double_buffer := true;
  tss_psum_banks := 8%nat;
  tss_hoist_readonly := false;
  tss_dual_engine_split := None;
  tss_offload_ve_to_se := false;
  tss_pack_128 := true;
  tss_fuse_exp_scale := false;
  tss_spmd_lnc2 := false;
  tss_fp8_double_row := false;
  tss_sbuf_ssa_unpin := false
|}.

Definition bed_silu_lut : bound_elementwise_dag := {|
  bed_is_2d := true;
  bed_split_half := false;
  bed_m := 64;
  bed_n := 128;
  bed_read_bufs := [0%nat];
  bed_stores := [
    {| bes_out_buf := 1%nat; bes_out_dtype := Binary32;
       bes_addr := EwAddr2D 128;
       bes_expr := make_scalar_dag (SEUnary UnarySilu (SELoad 0%nat Binary32 idx_rc)) |}
  ]
|}.

(** *** 2.4 [BoundAffineScan] fixture (Mamba selective scan + [tss_fuse_exp_scale]) *)

Definition bas_mamba : bound_affine_scan := {|
  bas_batch := 1;
  bas_d := 64;
  bas_seq_len := 128;
  bas_state_dim := 4;
  bas_accumulates_out := true;
  bas_out_buf := 5%nat;
  bas_out_dtype := Binary32;
  bas_init_const := Some fp32_pos_zero;
  bas_init_buf := None;
  bas_a_expr := make_scalar_dag
    (SEUnary (UnaryExpScaled (-1)) (SELoad 0%nat Binary32 idx_rc));
  bas_b_expr := make_scalar_dag
    (SEBinary BinMul (SELoad 0%nat Binary32 idx_rc)
      (SEBinary BinMul (SELoad 3%nat Binary32 idx_rc) (SELoad 1%nat Binary32 idx_rc)));
  bas_y_expr := make_scalar_dag
    (SEBinary BinAdd (SELoad 5%nat Binary32 idx_rc)
      (SEBinary BinMul (SECarry 28%nat) (SELoad 4%nat Binary32 idx_rc)));
  bas_carry_id := 28%nat;
  bas_next_state_id := 40%nat;
  bas_read_bufs := [0%nat; 1%nat; 2%nat; 3%nat; 4%nat]
|}.

Definition sched_fuse_exp : tile_schedule_spec := {|
  tss_superblock_m := 1%nat;
  tss_superblock_n := 1%nat;
  tss_double_buffer := true;
  tss_psum_banks := 8%nat;
  tss_hoist_readonly := false;
  tss_dual_engine_split := None;
  tss_offload_ve_to_se := false;
  tss_pack_128 := false;
  tss_fuse_exp_scale := true;
  tss_spmd_lnc2 := false;
  tss_fp8_double_row := false;
  tss_sbuf_ssa_unpin := false
|}.

(** ** 3. Single-Stage Positive Regression Proofs (All 4 Targets) *)

Theorem test_pos_single_contraction_all_4_arches :
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded default_tile_schedule_spec
                      (BoundContraction bc_bf16_gemm))
          all_four_arches = true /\
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded default_tile_schedule_spec
                      (BoundContraction bc_pretransposed_gemm))
          all_four_arches = true /\
  lower_and_alloc_okb "nc_v3"%string TilePolicyBounded sched_trn2_fp8_dual
    (BoundContraction bc_fp8_gemm) = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

Theorem test_pos_pretransposed_zero_transpose_ops :
  (match lower_bound_scf_stage "nc_v2"%string TilePolicyBounded default_tile_schedule_spec
           (BoundContraction bc_pretransposed_gemm) with
   | Some ts => negb (ops_have_transpose (tst_body ts))
   | None => false
   end) = true /\
  (match lower_bound_scf_stage "nc_v2"%string TilePolicyBounded default_tile_schedule_spec
           (BoundContraction bc_bf16_gemm) with
   | Some ts => ops_have_transpose (tst_body ts)
   | None => false
   end) = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem test_pos_single_row_reduce_all_4_arches :
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded default_tile_schedule_spec
                      (BoundRowReduce brr_rmsnorm_res_weight))
          all_four_arches = true /\
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded default_tile_schedule_spec
                      (BoundRowReduce brr_softmax))
          all_four_arches = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem test_pos_single_elementwise_exact_and_packed_all_4_arches :
  forallb (fun a => lower_and_alloc_okb a TilePolicyExact default_tile_schedule_spec
                      (BoundElementwiseDag bed_adamw_fp32))
          all_four_arches = true /\
  forallb (fun a => lower_and_alloc_okb a TilePolicyExact sched_pack128
                      (BoundElementwiseDag bed_rope_pack128))
          all_four_arches = true /\
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded default_tile_schedule_spec
                      (BoundElementwiseDag bed_silu_lut))
          all_four_arches = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

Theorem test_pos_single_affine_scan_all_4_arches :
  forallb (fun a => lower_and_alloc_okb a TilePolicyBounded sched_fuse_exp
                      (BoundAffineScan bas_mamba))
          all_four_arches = true.
Proof. vm_compute; reflexivity. Qed.

(** ** 4. Multi-Stage Pipeline Slice Fixtures *)

(** *** 4.1 [FspPreNormContraction]: 2-stage [rmsnorm; gemm] & 3-stage [add; rmsnorm; gemm] *)

Definition st_ew_add_128x256 : bound_pipeline_stage :=
  mk_bps 0%nat "s_add"%string "stage_add"%string
    (BoundElementwiseDag {|
       bed_is_2d := true; bed_split_half := false; bed_m := 128; bed_n := 256;
       bed_read_bufs := [0%nat; 1%nat];
       bed_stores := [{| bes_out_buf := 2%nat; bes_out_dtype := Binary32;
                         bes_addr := EwAddr2D 256;
                         bes_expr := make_scalar_dag
                           (SEBinary BinAdd (SELoad 0%nat Binary32 idx_rc)
                                            (SELoad 1%nat Binary32 idx_rc)) |}]
     |})
    [(0%nat, 10%nat); (1%nat, 11%nat); (2%nat, 20%nat)]
    [10%nat; 11%nat] [20%nat].

Definition st_rmsnorm_128x256 : bound_pipeline_stage :=
  mk_bps 1%nat "s_rms"%string "stage_rmsnorm"%string
    (BoundRowReduce {|
       brr_kind := RowNormSumSq; brr_m := 128; brr_n := 256;
       brr_input_buf := 0%nat; brr_residual_buf := None; brr_weight_buf := Some 1%nat;
       brr_out_buf := 2%nat; brr_residual_out_buf := None;
       brr_input_dtype := Binary32; brr_out_dtype := BFloat16;
       brr_scale_bits := None; brr_eps_bits := Some 1;
       brr_combiner := None; brr_apply_dag := make_scalar_dag (SECarry 1%nat)
     |})
    [(0%nat, 20%nat); (1%nat, 12%nat); (2%nat, 21%nat)]
    [20%nat; 12%nat] [21%nat].

Definition st_gemm_128x256x128 : bound_pipeline_stage :=
  mk_bps 2%nat "s_mm"%string "stage_gemm"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 256;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 21%nat); (1%nat, 13%nat); (2%nat, 30%nat)]
    [21%nat; 13%nat] [30%nat].

(** *** 4.2 [FspPostContractionRowReduce]: [gemm; rmsnorm], [gemm; add; rmsnorm], [bmm; softmax] *)

Definition st_post_mm : bound_pipeline_stage :=
  mk_bps 0%nat "s_pmm"%string "stage_pmm"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := Binary32;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SECarry 35%nat);
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 11%nat); (2%nat, 20%nat)]
    [10%nat; 11%nat] [20%nat].

Definition st_post_add : bound_pipeline_stage :=
  mk_bps 1%nat "s_padd"%string "stage_padd"%string
    (BoundElementwiseDag {|
       bed_is_2d := true; bed_split_half := false; bed_m := 128; bed_n := 128;
       bed_read_bufs := [0%nat; 1%nat];
       bed_stores := [{| bes_out_buf := 2%nat; bes_out_dtype := Binary32;
                         bes_addr := EwAddr2D 128;
                         bes_expr := make_scalar_dag
                           (SEBinary BinAdd (SELoad 0%nat Binary32 idx_rc)
                                            (SELoad 1%nat Binary32 idx_rc)) |}]
     |})
    [(0%nat, 20%nat); (1%nat, 12%nat); (2%nat, 21%nat)]
    [20%nat; 12%nat] [21%nat].

Definition st_post_rmsnorm_2stage : bound_pipeline_stage :=
  mk_bps 1%nat "s_prms2"%string "stage_prms2"%string
    (BoundRowReduce {|
       brr_kind := RowNormSumSq; brr_m := 128; brr_n := 128;
       brr_input_buf := 0%nat; brr_residual_buf := None; brr_weight_buf := Some 1%nat;
       brr_out_buf := 2%nat; brr_residual_out_buf := None;
       brr_input_dtype := Binary32; brr_out_dtype := BFloat16;
       brr_scale_bits := None; brr_eps_bits := Some 1;
       brr_combiner := None; brr_apply_dag := make_scalar_dag (SECarry 1%nat)
     |})
    [(0%nat, 20%nat); (1%nat, 13%nat); (2%nat, 30%nat)]
    [20%nat; 13%nat] [30%nat].

Definition st_post_rmsnorm_3stage : bound_pipeline_stage :=
  mk_bps 2%nat "s_prms3"%string "stage_prms3"%string
    (BoundRowReduce {|
       brr_kind := RowNormSumSq; brr_m := 128; brr_n := 128;
       brr_input_buf := 0%nat; brr_residual_buf := None; brr_weight_buf := Some 1%nat;
       brr_out_buf := 2%nat; brr_residual_out_buf := None;
       brr_input_dtype := Binary32; brr_out_dtype := BFloat16;
       brr_scale_bits := None; brr_eps_bits := Some 1;
       brr_combiner := None; brr_apply_dag := make_scalar_dag (SECarry 1%nat)
     |})
    [(0%nat, 21%nat); (1%nat, 13%nat); (2%nat, 30%nat)]
    [21%nat; 13%nat] [30%nat].

Definition st_post_softmax : bound_pipeline_stage :=
  mk_bps 1%nat "s_psm"%string "stage_psm"%string
    (BoundRowReduce {|
       brr_kind := RowSoftmax; brr_m := 128; brr_n := 128;
       brr_input_buf := 0%nat; brr_residual_buf := None; brr_weight_buf := None;
       brr_out_buf := 1%nat; brr_residual_out_buf := None;
       brr_input_dtype := Binary32; brr_out_dtype := BFloat16;
       brr_scale_bits := Some 1040187392; brr_eps_bits := None;
       brr_combiner := None; brr_apply_dag := make_scalar_dag (SECarry 1%nat)
     |})
    [(0%nat, 20%nat); (1%nat, 30%nat)]
    [20%nat] [30%nat].

(** *** 4.3 [FspSiblingGatedContraction]: 3-stage & 4-stage SwiGLU *)

Definition st_swiglu_gate : bound_pipeline_stage :=
  mk_bps 0%nat "s_gate"%string "stage_gate"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := Binary32;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SECarry 35%nat);
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 11%nat); (2%nat, 20%nat)]
    [10%nat; 11%nat] [20%nat].

Definition st_swiglu_up : bound_pipeline_stage :=
  mk_bps 1%nat "s_up"%string "stage_up"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := Binary32;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SECarry 35%nat);
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 12%nat); (2%nat, 21%nat)]
    [10%nat; 12%nat] [21%nat].

Definition st_swiglu_silu_mul : bound_pipeline_stage :=
  mk_bps 2%nat "s_silu_mul"%string "stage_silu_mul"%string
    (BoundElementwiseDag {|
       bed_is_2d := true; bed_split_half := false; bed_m := 128; bed_n := 128;
       bed_read_bufs := [0%nat; 1%nat];
       bed_stores := [{| bes_out_buf := 2%nat; bes_out_dtype := BFloat16;
                         bes_addr := EwAddr2D 128;
                         bes_expr := make_scalar_dag
                           (SEConvert Binary32 BFloat16 false
                             (SEBinary BinMul
                               (SEUnary UnarySilu (SELoad 0%nat Binary32 idx_rc))
                               (SELoad 1%nat Binary32 idx_rc))) |}]
     |})
    [(0%nat, 20%nat); (1%nat, 21%nat); (2%nat, 22%nat)]
    [20%nat; 21%nat] [22%nat].

Definition st_swiglu_down : bound_pipeline_stage :=
  mk_bps 3%nat "s_down"%string "stage_down"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 22%nat); (1%nat, 13%nat); (2%nat, 30%nat)]
    [22%nat; 13%nat] [30%nat].

(** *** 4.4 [FspSharedAccumSum]: 3-stage LoRA [[gemm_w; gemm_a; gemm_b_add]] *)

Definition st_lora_base : bound_pipeline_stage :=
  mk_bps 0%nat "s_lora_w"%string "stage_lora_w"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := Binary32;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SECarry 35%nat);
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 11%nat); (2%nat, 20%nat)]
    [10%nat; 11%nat] [20%nat].

Definition st_lora_a : bound_pipeline_stage :=
  mk_bps 1%nat "s_lora_a"%string "stage_lora_a"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 32; bc_k := 128;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 12%nat); (2%nat, 21%nat)]
    [10%nat; 12%nat] [21%nat].

Definition st_lora_b_add : bound_pipeline_stage :=
  mk_bps 2%nat "s_lora_b"%string "stage_lora_b"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 32;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 3%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag
         (SEConvert Binary32 BFloat16 false
           (SEBinary BinAdd (SECarry 35%nat) (SELoad 2%nat Binary32 idx_rc)));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := [2%nat]
     |})
    [(0%nat, 21%nat); (1%nat, 13%nat); (2%nat, 20%nat); (3%nat, 30%nat)]
    [21%nat; 13%nat; 20%nat] [30%nat].

(** *** 4.5 [FspOnlineAttention]: 3-stage GQA Causal SDPA [[bmm_qk; softmax; bmm_pv]] *)

Definition st_attn_qk : bound_pipeline_stage :=
  mk_bps 0%nat "s_qk"%string "stage_qk"%string
    (BoundContraction {|
       bc_batch := 2; bc_n_q_heads := 8; bc_n_kv_heads := 2; bc_group_ratio := 4;
       bc_m := 64; bc_n := 64; bc_k := 64;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := Binary32;
       bc_lhs_transposed := false; bc_rhs_transposed := true; bc_uses_fma := true;
       bc_mask := CMaskCausalLower fp32_neg_inf;
       bc_epilogue := make_scalar_dag (SECarry 35%nat);
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 10%nat); (1%nat, 11%nat); (2%nat, 20%nat)]
    [10%nat; 11%nat] [20%nat].

Definition st_attn_softmax : bound_pipeline_stage :=
  mk_bps 1%nat "s_sm"%string "stage_sm"%string
    (BoundRowReduce {|
       brr_kind := RowSoftmax; brr_m := 1024; brr_n := 64; (* 2 * 8 * 64 = 1024 *)
       brr_input_buf := 0%nat; brr_residual_buf := None; brr_weight_buf := None;
       brr_out_buf := 1%nat; brr_residual_out_buf := None;
       brr_input_dtype := Binary32; brr_out_dtype := BFloat16;
       brr_scale_bits := Some 1040187392; brr_eps_bits := None;
       brr_combiner := None; brr_apply_dag := make_scalar_dag (SECarry 1%nat)
     |})
    [(0%nat, 20%nat); (1%nat, 21%nat)]
    [20%nat] [21%nat].

Definition st_attn_pv : bound_pipeline_stage :=
  mk_bps 2%nat "s_pv"%string "stage_pv"%string
    (BoundContraction {|
       bc_batch := 2; bc_n_q_heads := 8; bc_n_kv_heads := 2; bc_group_ratio := 4;
       bc_m := 64; bc_n := 64; bc_k := 64;
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 21%nat); (1%nat, 12%nat); (2%nat, 30%nat)]
    [21%nat; 12%nat] [30%nat].

(** ** 5. Multi-Stage Fusion Positive Regression Proofs (All 5 Forms x All 4 Targets) *)

Theorem test_pos_fuse_prenorm_2stage_and_3stage_all_4_arches :
  forallb (fun a => fuse_okb 10%nat [21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_rmsnorm_128x256; st_gemm_128x256x128] [30%nat])
          all_four_arches = true /\
  forallb (fun a => fuse_okb 11%nat [20%nat; 21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_ew_add_128x256; st_rmsnorm_128x256; st_gemm_128x256x128] [30%nat])
          all_four_arches = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem test_pos_fuse_post_contraction_row_reduce_all_4_arches :
  forallb (fun a => fuse_okb 20%nat [20%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_post_mm; st_post_rmsnorm_2stage] [30%nat])
          all_four_arches = true /\
  forallb (fun a => fuse_okb 21%nat [20%nat; 21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_post_mm; st_post_add; st_post_rmsnorm_3stage] [30%nat])
          all_four_arches = true /\
  forallb (fun a => fuse_okb 20%nat [20%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_post_mm; st_post_softmax] [30%nat])
          all_four_arches = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

Theorem test_pos_fuse_sibling_gated_swiglu_3stage_and_4stage_all_4_arches :
  forallb (fun a => fuse_okb 30%nat [20%nat; 21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_swiglu_gate; st_swiglu_up; st_swiglu_silu_mul] [22%nat])
          all_four_arches = true /\
  forallb (fun a => fuse_okb 31%nat [20%nat; 21%nat; 22%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_swiglu_gate; st_swiglu_up; st_swiglu_silu_mul; st_swiglu_down] [30%nat])
          all_four_arches = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem test_pos_fuse_shared_accum_lora_all_4_arches :
  forallb (fun a => fuse_okb 40%nat [20%nat; 21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_lora_base; st_lora_a; st_lora_b_add] [30%nat])
          all_four_arches = true.
Proof. vm_compute; reflexivity. Qed.

Theorem test_pos_fuse_online_attention_gqa_all_4_arches :
  forallb (fun a => fuse_okb 50%nat [20%nat; 21%nat] a TilePolicyBounded default_tile_schedule_spec
                      [st_attn_qk; st_attn_softmax; st_attn_pv] [30%nat])
          all_four_arches = true.
Proof. vm_compute; reflexivity. Qed.

Theorem test_pos_fuse_single_exact_fp32_ew_all_4_arches :
  let st_adamw :=
    mk_bps 0%nat "s_adamw"%string "stage_adamw"%string
      (BoundElementwiseDag bed_adamw_fp32)
      [(0%nat, 0%nat); (1%nat, 1%nat); (2%nat, 2%nat); (3%nat, 3%nat);
       (4%nat, 4%nat); (5%nat, 5%nat); (6%nat, 6%nat)]
      [0%nat; 1%nat; 2%nat; 3%nat] [4%nat; 5%nat; 6%nat] in
  forallb (fun a => fuse_okb 0%nat [] a TilePolicyExact default_tile_schedule_spec
                      [st_adamw] [4%nat; 5%nat; 6%nat])
          all_four_arches = true.
Proof. vm_compute; reflexivity. Qed.

(** ** 6. Negative Controls (Fail-Closed [= None] Proofs) *)

(** *** 6.1 Live intermediate buffer MUST be refused by fusion *)

Theorem test_neg_live_intermediate_refused :
  resolve_and_fuse_slice "nc_v2"%string TilePolicyBounded default_tile_schedule_spec
    [st_ew_add_128x256; st_rmsnorm_128x256; st_gemm_128x256x128] [20%nat; 30%nat] = None /\
  resolve_and_fuse_slice "tpu_v5e"%string TilePolicyBounded default_tile_schedule_spec
    [st_lora_base; st_lora_a; st_lora_b_add] [21%nat; 30%nat] = None /\
  resolve_and_fuse_slice "nc_v3"%string TilePolicyBounded default_tile_schedule_spec
    [st_attn_qk; st_attn_softmax; st_attn_pv] [20%nat; 30%nat] = None /\
  resolve_and_fuse_slice "tpu_v6e"%string TilePolicyBounded default_tile_schedule_spec
    [st_swiglu_gate; st_swiglu_up; st_swiglu_silu_mul; st_swiglu_down] [22%nat; 30%nat] = None.
Proof. vm_compute; repeat split; reflexivity. Qed.

(** *** 6.2 Mismatched inner dimensions MUST be refused by fusion *)

Definition st_gemm_bad_k : bound_pipeline_stage :=
  mk_bps 2%nat "s_mm_badk"%string "stage_gemm_badk"%string
    (BoundContraction {|
       bc_batch := 1; bc_n_q_heads := 1; bc_n_kv_heads := 1; bc_group_ratio := 1;
       bc_m := 128; bc_n := 128; bc_k := 512; (* mismatch: norm_n = 256 <> 512 *)
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 21%nat); (1%nat, 13%nat); (2%nat, 30%nat)]
    [21%nat; 13%nat] [30%nat].

Definition st_attn_pv_bad_k : bound_pipeline_stage :=
  mk_bps 2%nat "s_pv_badk"%string "stage_pv_badk"%string
    (BoundContraction {|
       bc_batch := 2; bc_n_q_heads := 8; bc_n_kv_heads := 2; bc_group_ratio := 4;
       bc_m := 64; bc_n := 64; bc_k := 128; (* mismatch: qk_n = 64 <> 128 *)
       bc_lhs_buf := 0%nat; bc_rhs_buf := 1%nat; bc_out_buf := 2%nat;
       bc_lhs_dtype := BFloat16; bc_rhs_dtype := BFloat16; bc_out_dtype := BFloat16;
       bc_lhs_transposed := false; bc_rhs_transposed := false; bc_uses_fma := true;
       bc_mask := CMaskNone;
       bc_epilogue := make_scalar_dag (SEConvert Binary32 BFloat16 false (SECarry 35%nat));
       bc_dot_id := 35%nat; bc_epilogue_extra_reads := []
     |})
    [(0%nat, 21%nat); (1%nat, 12%nat); (2%nat, 30%nat)]
    [21%nat; 12%nat] [30%nat].

Theorem test_neg_mismatched_inner_dims_refused :
  resolve_and_fuse_slice "nc_v2"%string TilePolicyBounded default_tile_schedule_spec
    [st_rmsnorm_128x256; st_gemm_bad_k] [30%nat] = None /\
  resolve_and_fuse_slice "tpu_v5e"%string TilePolicyBounded default_tile_schedule_spec
    [st_attn_qk; st_attn_softmax; st_attn_pv_bad_k] [30%nat] = None.
Proof. vm_compute; split; reflexivity. Qed.

(** *** 6.3 [TilePolicyExact] MUST refuse systolic GEMM, LUT SiLU, and [FspOnlineAttention] *)

Theorem test_neg_exact_policy_refuses_gemm_lut_and_attention :
  lower_bound_scf_stage "nc_v2"%string TilePolicyExact default_tile_schedule_spec
    (BoundContraction bc_bf16_gemm) = None /\
  lower_bound_scf_stage "tpu_v5e"%string TilePolicyExact default_tile_schedule_spec
    (BoundElementwiseDag bed_silu_lut) = None /\
  resolve_and_fuse_slice "nc_v2"%string TilePolicyExact default_tile_schedule_spec
    [st_attn_qk; st_attn_softmax; st_attn_pv] [30%nat] = None /\
  resolve_and_fuse_slice "tpu_v6e"%string TilePolicyExact default_tile_schedule_spec
    [st_attn_qk; st_attn_softmax; st_attn_pv] [30%nat] = None.
Proof. vm_compute; repeat split; reflexivity. Qed.

(** *** 6.4 CUDA ["sm_80"] target MUST be refused *)

Theorem test_neg_cuda_sm80_refused :
  lower_bound_scf_stage "sm_80"%string TilePolicyBounded default_tile_schedule_spec
    (BoundContraction bc_bf16_gemm) = None /\
  lower_bound_scf_stage "sm_80"%string TilePolicyExact default_tile_schedule_spec
    (BoundElementwiseDag bed_adamw_fp32) = None /\
  resolve_and_fuse_slice "sm_80"%string TilePolicyBounded default_tile_schedule_spec
    [st_rmsnorm_128x256; st_gemm_128x256x128] [30%nat] = None /\
  resolve_and_fuse_slice "sm_80"%string TilePolicyBounded default_tile_schedule_spec
    [st_attn_qk; st_attn_softmax; st_attn_pv] [30%nat] = None.
Proof. vm_compute; repeat split; reflexivity. Qed.

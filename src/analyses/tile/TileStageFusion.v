(** * Verified Multi-Stage [@pipeline] Scratchpad Fusion for Trainium & TPU.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides:
    1. Multi-stage fusion plan ADT ([fused_slice_plan]) covering single stages
       and all 5 multi-stage scratchpad-resident fusion families:
       - [FspSingle]: single bound stage
       - [FspPreNormContraction]: [[rmsnorm; gemm]] and [[add; rmsnorm; gemm]]
       - [FspPostContractionRowReduce]: [[gemm; rmsnorm]], [[gemm; add; rmsnorm]],
         and [[bmm; softmax]]
       - [FspSiblingGatedContraction]: 3-stage [[gemm_gate; gemm_up; silu_mul]]
         and 4-stage [[gemm_gate; gemm_up; silu_mul; gemm_down]] (SwiGLU)
       - [FspSharedAccumSum]: 3-stage [[gemm_w; gemm_a; gemm_b_add]] (LoRA in PSUM)
       - [FspOnlineAttention]: 3-stage [[bmm_qk; softmax; bmm_pv]]
         (FlashAttention-2 / GQA causal SDPA)
    2. Dead-intermediate liveness-gated fusion resolver and scratchpad-verified
       lowerer ([resolve_and_fuse_slice]):
       - Refuses fusion whenever any discarded internal buffer is live after the
         slice ([fuse_rejects_live_intermediate]).
       - Verifies target schedule legality, numerical policy compliance, and
         full scratchpad allocation via [allocate_trn_tile_ops] ([nc_v2]/[nc_v3])
         or [allocate_tpu_tile_ops] ([tpu_v5e]/[tpu_v6e]).
    3. Closed soundness and numerical composition theorems:
       - [resolve_and_fuse_slice_sound]
       - [fuse_rejects_live_intermediate]
       - [fsp_prenorm_contraction_error_bound] ([QArith] dot perturbation)
       - [fsp_shared_accum_sum_exact_linearity] and
         [fsp_shared_accum_sum_error_bound] ([(XW) + (XA)B = X(W + AB)] + [QArith]). *)

From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs
  Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TrnTensorEngine
  TpuScratchpad TpuDmaLifecycle.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnFusedNumericsTheory TrnNkibenchComputeTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileScalarDag TileSourceBinders TileStageLowering.
Import ListNotations.
Local Open Scope list_scope.

(** ** 1. Multi-Stage Fused Slice Plan ADT *)

Inductive fused_slice_plan : Type :=
| FspSingle (st : bound_pipeline_stage)
| FspPreNormContraction
    (res_add_opt : option bound_pipeline_stage)
    (norm_st : bound_pipeline_stage)
    (mm_st : bound_pipeline_stage)
| FspPostContractionRowReduce
    (mm_st : bound_pipeline_stage)
    (res_add_opt : option bound_pipeline_stage)
    (red_st : bound_pipeline_stage)
| FspSiblingGatedContraction
    (gate_st up_st elem_st : bound_pipeline_stage)
    (down_opt : option bound_pipeline_stage)
| FspSharedAccumSum
    (base_mm lowrank_a lowrank_b_add : bound_pipeline_stage)
| FspOnlineAttention
    (qk_st softmax_st pv_st : bound_pipeline_stage).

(** ** 2. Pipeline Buffer-ID & Stage Matching Helpers *)

Definition stage_param_buf (st : bound_pipeline_stage) (param_pos : nat) : option nat :=
  lookup_arg_buf (bps_arg_bufs st) param_pos.

Definition stage_find_param_for_buf (st : bound_pipeline_stage) (bid : nat) : option nat :=
  option_map fst (find (fun p => Nat.eqb (snd p) bid) (bps_arg_bufs st)).

Definition contraction_dims_posb (c : bound_contraction) : bool :=
  (0 <? bc_batch c)%Z && (0 <? bc_n_q_heads c)%Z && (0 <? bc_n_kv_heads c)%Z &&
  (0 <? bc_group_ratio c)%Z && (0 <? bc_m c)%Z && (0 <? bc_n c)%Z && (0 <? bc_k c)%Z.

Definition row_reduce_dims_posb (r : bound_row_reduce) : bool :=
  (0 <? brr_m r)%Z && (0 <? brr_n r)%Z.

Definition row_reduce_is_normb (r : bound_row_reduce) : bool :=
  match brr_kind r with
  | RowNormSumSq | RowNormSum => true
  | RowSoftmax => false
  end.

Definition ew_dims_posb (e : bound_elementwise_dag) : bool :=
  (0 <? bed_m e)%Z && (0 <? bed_n e)%Z.

Definition contraction_total_rows (c : bound_contraction) : Z :=
  (bc_batch c * bc_n_q_heads c * bc_m c)%Z.

(** *** 2.1 Matcher: [FspPreNormContraction] *)

Definition match_pre_norm_contraction
    (res_add_opt : option bound_pipeline_stage)
    (norm_st mm_st : bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match bps_bound norm_st, bps_bound mm_st with
  | BoundRowReduce nr, BoundContraction mc =>
      if row_reduce_is_normb nr && row_reduce_dims_posb nr && contraction_dims_posb mc &&
         (brr_m nr =? contraction_total_rows mc)%Z && (brr_n nr =? bc_k mc)%Z then
        match stage_param_buf norm_st (brr_input_buf nr),
              stage_param_buf norm_st (brr_out_buf nr),
              stage_param_buf mm_st (bc_lhs_buf mc),
              stage_param_buf mm_st (bc_rhs_buf mc),
              stage_param_buf mm_st (bc_out_buf mc) with
        | Some norm_in_bid, Some norm_out_bid,
          Some mm_lhs_bid, Some mm_rhs_bid, Some mm_out_bid =>
            if Nat.eqb norm_out_bid mm_lhs_bid &&
               negb (Nat.eqb norm_out_bid mm_rhs_bid) &&
               negb (Nat.eqb norm_out_bid mm_out_bid) then
              match res_add_opt with
              | None =>
                  Some (FspPreNormContraction None norm_st mm_st, [norm_out_bid])
              | Some add_st =>
                  match bps_bound add_st, brr_residual_buf nr with
                  | BoundElementwiseDag ae, None =>
                      match bed_stores ae with
                      | [s_add] =>
                          if ew_dims_posb ae &&
                             (bed_m ae * bed_n ae =? brr_m nr * brr_n nr)%Z then
                            match stage_param_buf add_st (bes_out_buf s_add) with
                            | Some add_out_bid =>
                                if Nat.eqb add_out_bid norm_in_bid &&
                                   negb (Nat.eqb add_out_bid norm_out_bid) &&
                                   negb (nat_inb add_out_bid (bps_read_bufs mm_st)) &&
                                   negb (Nat.eqb add_out_bid mm_out_bid) then
                                  Some (FspPreNormContraction (Some add_st) norm_st mm_st,
                                        [add_out_bid; norm_out_bid])
                                else None
                            | None => None
                            end
                          else None
                      | _ => None
                      end
                  | _, _ => None
                  end
              end
            else None
        | _, _, _, _, _ => None
        end
      else None
  | _, _ => None
  end.

(** *** 2.2 Matcher: [FspPostContractionRowReduce] *)

Definition match_post_contraction_row_reduce
    (mm_st : bound_pipeline_stage)
    (res_add_opt : option bound_pipeline_stage)
    (red_st : bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match bps_bound mm_st, bps_bound red_st with
  | BoundContraction mc, BoundRowReduce rr =>
      if contraction_dims_posb mc && row_reduce_dims_posb rr &&
         (brr_m rr =? contraction_total_rows mc)%Z && (brr_n rr =? bc_n mc)%Z then
        match stage_param_buf mm_st (bc_out_buf mc),
              stage_param_buf red_st (brr_input_buf rr),
              stage_param_buf red_st (brr_out_buf rr) with
        | Some mm_out_bid, Some red_in_bid, Some red_out_bid =>
            match res_add_opt with
            | None =>
                if Nat.eqb mm_out_bid red_in_bid &&
                   negb (Nat.eqb mm_out_bid red_out_bid) then
                  Some (FspPostContractionRowReduce mm_st None red_st, [mm_out_bid])
                else None
            | Some add_st =>
                match bps_bound add_st, brr_residual_buf rr with
                | BoundElementwiseDag ae, None =>
                    match bed_stores ae with
                    | [s_add] =>
                        if ew_dims_posb ae &&
                           (bed_m ae * bed_n ae =? brr_m rr * brr_n rr)%Z then
                          match stage_param_buf add_st (bes_out_buf s_add) with
                          | Some add_out_bid =>
                              if nat_inb mm_out_bid (bps_read_bufs add_st) &&
                                 Nat.eqb add_out_bid red_in_bid &&
                                 negb (Nat.eqb mm_out_bid add_out_bid) &&
                                 negb (nat_inb mm_out_bid (bps_read_bufs red_st)) &&
                                 negb (Nat.eqb mm_out_bid red_out_bid) &&
                                 negb (Nat.eqb add_out_bid red_out_bid) then
                                Some (FspPostContractionRowReduce mm_st (Some add_st) red_st,
                                      [mm_out_bid; add_out_bid])
                              else None
                          | None => None
                          end
                        else None
                    | _ => None
                    end
                | _, _ => None
                end
            end
        | _, _, _ => None
        end
      else None
  | _, _ => None
  end.

(** *** 2.3 Matcher: [FspSiblingGatedContraction] *)

Definition match_sibling_gated_contraction
    (gate_st up_st elem_st : bound_pipeline_stage)
    (down_opt : option bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match bps_bound gate_st, bps_bound up_st, bps_bound elem_st with
  | BoundContraction gc, BoundContraction uc, BoundElementwiseDag ec =>
      match bed_stores ec with
      | [s_elem] =>
          if contraction_dims_posb gc && contraction_dims_posb uc && ew_dims_posb ec &&
             (bc_batch gc =? bc_batch uc)%Z && (bc_n_q_heads gc =? bc_n_q_heads uc)%Z &&
             (bc_m gc =? bc_m uc)%Z && (bc_k gc =? bc_k uc)%Z && (bc_n gc =? bc_n uc)%Z &&
             (bed_m ec * bed_n ec =? contraction_total_rows gc * bc_n gc)%Z then
            match stage_param_buf gate_st (bc_lhs_buf gc),
                  stage_param_buf up_st (bc_lhs_buf uc),
                  stage_param_buf gate_st (bc_out_buf gc),
                  stage_param_buf up_st (bc_out_buf uc),
                  stage_param_buf elem_st (bes_out_buf s_elem) with
            | Some gate_lhs_bid, Some up_lhs_bid,
              Some gate_out_bid, Some up_out_bid, Some elem_out_bid =>
                if Nat.eqb gate_lhs_bid up_lhs_bid &&
                   negb (Nat.eqb gate_out_bid up_out_bid) &&
                   nat_inb gate_out_bid (bps_read_bufs elem_st) &&
                   nat_inb up_out_bid (bps_read_bufs elem_st) &&
                   negb (Nat.eqb elem_out_bid gate_out_bid) &&
                   negb (Nat.eqb elem_out_bid up_out_bid) then
                  match down_opt with
                  | None =>
                      Some (FspSiblingGatedContraction gate_st up_st elem_st None,
                            [gate_out_bid; up_out_bid])
                  | Some down_st =>
                      match bps_bound down_st with
                      | BoundContraction dc =>
                          if contraction_dims_posb dc &&
                             (contraction_total_rows dc =? contraction_total_rows gc)%Z &&
                             (bc_k dc =? bc_n gc)%Z then
                            match stage_param_buf down_st (bc_lhs_buf dc),
                                  stage_param_buf down_st (bc_rhs_buf dc),
                                  stage_param_buf down_st (bc_out_buf dc) with
                            | Some down_lhs_bid, Some down_rhs_bid, Some down_out_bid =>
                                if Nat.eqb elem_out_bid down_lhs_bid &&
                                   negb (Nat.eqb elem_out_bid down_rhs_bid) &&
                                   negb (Nat.eqb elem_out_bid down_out_bid) &&
                                   negb (nat_inb gate_out_bid (bps_read_bufs down_st)) &&
                                   negb (nat_inb up_out_bid (bps_read_bufs down_st)) &&
                                   negb (Nat.eqb gate_out_bid down_out_bid) &&
                                   negb (Nat.eqb up_out_bid down_out_bid) then
                                  Some (FspSiblingGatedContraction gate_st up_st elem_st (Some down_st),
                                        [gate_out_bid; up_out_bid; elem_out_bid])
                                else None
                            | _, _, _ => None
                            end
                          else None
                      | _ => None
                      end
                  end
                else None
            | _, _, _, _, _ => None
            end
          else None
      | _ => None
      end
  | _, _, _ => None
  end.

(** *** 2.4 Matcher: [FspSharedAccumSum] (LoRA) *)

Definition match_shared_accum_sum
    (base_mm lowrank_a lowrank_b_add : bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match bps_bound base_mm, bps_bound lowrank_a, bps_bound lowrank_b_add with
  | BoundContraction wc, BoundContraction ac, BoundContraction bc =>
      if contraction_dims_posb wc && contraction_dims_posb ac && contraction_dims_posb bc &&
         (bc_batch wc =? bc_batch ac)%Z && (bc_n_q_heads wc =? bc_n_q_heads ac)%Z &&
         (bc_m wc =? bc_m ac)%Z && (bc_k wc =? bc_k ac)%Z &&
         (bc_batch wc =? bc_batch bc)%Z && (bc_n_q_heads wc =? bc_n_q_heads bc)%Z &&
         (bc_m wc =? bc_m bc)%Z && (bc_n wc =? bc_n bc)%Z && (bc_k bc =? bc_n ac)%Z then
        match stage_param_buf base_mm (bc_lhs_buf wc),
              stage_param_buf lowrank_a (bc_lhs_buf ac),
              stage_param_buf base_mm (bc_out_buf wc),
              stage_param_buf lowrank_a (bc_out_buf ac),
              stage_param_buf lowrank_b_add (bc_lhs_buf bc),
              stage_param_buf lowrank_b_add (bc_rhs_buf bc),
              stage_param_buf lowrank_b_add (bc_out_buf bc) with
        | Some w_lhs_bid, Some a_lhs_bid,
          Some w_out_bid, Some h_bid,
          Some b_lhs_bid, Some b_rhs_bid, Some b_out_bid =>
            if Nat.eqb w_lhs_bid a_lhs_bid &&
               Nat.eqb h_bid b_lhs_bid &&
               nat_inb w_out_bid (bps_read_bufs lowrank_b_add) &&
               negb (Nat.eqb w_out_bid h_bid) &&
               negb (Nat.eqb w_out_bid b_rhs_bid) &&
               negb (Nat.eqb w_out_bid b_out_bid) &&
               negb (Nat.eqb h_bid b_rhs_bid) &&
               negb (Nat.eqb h_bid b_out_bid) then
              Some (FspSharedAccumSum base_mm lowrank_a lowrank_b_add, [w_out_bid; h_bid])
            else None
        | _, _, _, _, _, _, _ => None
        end
      else None
  | _, _, _ => None
  end.

(** *** 2.5 Matcher: [FspOnlineAttention] *)

Definition match_online_attention
    (qk_st softmax_st pv_st : bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match bps_bound qk_st, bps_bound softmax_st, bps_bound pv_st with
  | BoundContraction qkc, BoundRowReduce smr, BoundContraction pvc =>
      match brr_kind smr with
      | RowSoftmax =>
          if contraction_dims_posb qkc && row_reduce_dims_posb smr && contraction_dims_posb pvc &&
             (brr_m smr =? contraction_total_rows qkc)%Z && (brr_n smr =? bc_n qkc)%Z &&
             (bc_batch pvc =? bc_batch qkc)%Z && (bc_n_q_heads pvc =? bc_n_q_heads qkc)%Z &&
             (bc_n_kv_heads pvc =? bc_n_kv_heads qkc)%Z &&
             (bc_group_ratio pvc =? bc_group_ratio qkc)%Z &&
             (bc_m pvc =? bc_m qkc)%Z && (bc_k pvc =? bc_n qkc)%Z then
            match stage_param_buf qk_st (bc_out_buf qkc),
                  stage_param_buf softmax_st (brr_input_buf smr),
                  stage_param_buf softmax_st (brr_out_buf smr),
                  stage_param_buf pv_st (bc_lhs_buf pvc),
                  stage_param_buf pv_st (bc_rhs_buf pvc),
                  stage_param_buf pv_st (bc_out_buf pvc) with
            | Some qk_out_bid, Some sm_in_bid, Some sm_out_bid,
              Some pv_lhs_bid, Some pv_rhs_bid, Some pv_out_bid =>
                if Nat.eqb qk_out_bid sm_in_bid &&
                   Nat.eqb sm_out_bid pv_lhs_bid &&
                   negb (Nat.eqb qk_out_bid sm_out_bid) &&
                   negb (nat_inb qk_out_bid (bps_read_bufs pv_st)) &&
                   negb (Nat.eqb qk_out_bid pv_out_bid) &&
                   negb (Nat.eqb sm_out_bid pv_rhs_bid) &&
                   negb (Nat.eqb sm_out_bid pv_out_bid) then
                  Some (FspOnlineAttention qk_st softmax_st pv_st, [qk_out_bid; sm_out_bid])
                else None
            | _, _, _, _, _, _ => None
            end
          else None
      | _ => None
      end
  | _, _, _ => None
  end.

(** *** 2.6 Top-Level Pattern Matcher *)

Definition match_fused_slice_plan (stages : list bound_pipeline_stage)
    : option (fused_slice_plan * list nat) :=
  match stages with
  | [s0] => Some (FspSingle s0, [])
  | [s0; s1] =>
      match match_pre_norm_contraction None s0 s1 with
      | Some res => Some res
      | None => match_post_contraction_row_reduce s0 None s1
      end
  | [s0; s1; s2] =>
      match match_online_attention s0 s1 s2 with
      | Some res => Some res
      | None =>
          match match_shared_accum_sum s0 s1 s2 with
          | Some res => Some res
          | None =>
              match match_sibling_gated_contraction s0 s1 s2 None with
              | Some res => Some res
              | None =>
                  match match_pre_norm_contraction (Some s0) s1 s2 with
                  | Some res => Some res
                  | None => match_post_contraction_row_reduce s0 (Some s1) s2
                  end
              end
          end
      end
  | [s0; s1; s2; s3] =>
      match_sibling_gated_contraction s0 s1 s2 (Some s3)
  | _ => None
  end.

(** ** 3. Fused Tile-IR Lowerers (Zero HBM Spill on Discarded Intermediates) *)

(** *** 3.1 Lowering [FspPreNormContraction] *)

Definition lower_fsp_pre_norm_contraction
    (arch : string) (sched : tile_schedule_spec)
    (res_add_opt : option bound_pipeline_stage)
    (norm_st mm_st : bound_pipeline_stage)
    : option tile_stage :=
  match bps_bound norm_st, bps_bound mm_st with
  | BoundRowReduce nr, BoundContraction mc =>
      match floating_format_to_tile_dtype (brr_input_dtype nr),
            floating_format_to_tile_dtype (bc_lhs_dtype mc),
            floating_format_to_tile_dtype (bc_rhs_dtype mc),
            floating_format_to_tile_dtype (bc_out_dtype mc) with
      | Some x_dt, Some lhs_dt, Some rhs_dt, Some out_dt =>
          let m_nat := Z.to_nat (bc_m mc) in
          let k_nat := Z.to_nat (bc_k mc) in
          let n_nat := Z.to_nat (bc_n mc) in
          let tile_m := clamped_tile_dim m_nat (arch_tile_p_max arch) in
          let tile_k := clamped_tile_dim k_nat (arch_tile_k_max arch sched lhs_dt) in
          let tile_n := clamped_tile_dim n_nat (arch_tile_f_max arch) in
          let sh_x := mk_tile_shape tile_m tile_k x_dt in
          let sh_mk_f32 := mk_tile_shape tile_m tile_k TileF32 in
          let sh_vec := mk_tile_shape tile_m 1%nat TileF32 in
          let sh_norm := mk_tile_shape tile_m tile_k lhs_dt in
          let sh_norm_t := trn_safe_k_shape arch tile_k tile_m lhs_dt in
          let sh_rhs := trn_safe_k_shape arch tile_k tile_n rhs_dt in
          let sh_acc := mk_tile_shape tile_m tile_n TileF32 in
          let sh_out := mk_tile_shape tile_m tile_n out_dt in
          let needs_lhs_t := tile_arch_is_trn arch && negb (bc_lhs_transposed mc) in
          let x_arg_bid :=
            match res_add_opt with
            | Some add_st =>
                match bps_read_bufs add_st with
                | b0 :: _ => b0
                | [] => brr_input_buf nr
                end
            | None =>
                match stage_param_buf norm_st (brr_input_buf nr) with
                | Some b => b
                | None => brr_input_buf nr
                end
            end in
          let res_arg_opt :=
            match res_add_opt with
            | Some add_st =>
                match bps_read_bufs add_st with
                | _ :: b1 :: _ => Some b1
                | _ => None
                end
            | None =>
                match brr_residual_buf nr with
                | Some rp => stage_param_buf norm_st rp
                | None => None
                end
            end in
          let w_norm_opt :=
            match brr_weight_buf nr with
            | Some wp => stage_param_buf norm_st wp
            | None => None
            end in
          let mm_rhs_bid :=
            match stage_param_buf mm_st (bc_rhs_buf mc) with
            | Some b => b
            | None => bc_rhs_buf mc
            end in
          let mm_out_bid :=
            match stage_param_buf mm_st (bc_out_buf mc) with
            | Some b => b
            | None => bc_out_buf mc
            end in
          let '(cur_x, pre_ops, pre_frees) :=
            match res_arg_opt with
            | Some res_bid =>
                (2%nat,
                 [ ToAllocTile 0%nat sh_x true;
                   ToHbmLoad 0%nat x_arg_bid sh_x true;
                   ToAllocTile 1%nat sh_x true;
                   ToHbmLoad 1%nat res_bid sh_x true;
                   ToAllocTile 2%nat sh_mk_f32 true;
                   ToElemBinary 2%nat 0%nat 1%nat TileBinAdd tile_m tile_k TileF32 ],
                 [ ToFreeTile 2%nat; ToFreeTile 1%nat; ToFreeTile 0%nat ])
            | None =>
                (0%nat,
                 [ ToAllocTile 0%nat sh_x true;
                   ToHbmLoad 0%nat x_arg_bid sh_x true ],
                 [ ToFreeTile 0%nat ])
            end in
          let eps_num := match brr_eps_bits nr with Some e => e | None => 1%Z end in
          let norm_ops :=
            match brr_kind nr with
            | RowNormSumSq =>
                [ ToAllocTile 3%nat sh_mk_f32 true;
                  ToElemBinary 3%nat cur_x cur_x TileBinMul tile_m tile_k TileF32;
                  ToAllocTile 4%nat sh_vec true;
                  ToRowReduce 4%nat 3%nat TileRedAdd tile_m tile_k;
                  ToElemScalar 4%nat 4%nat TileBinMul 1%Z (brr_n nr)
                    (Some (TileBinAdd, eps_num, 1000000%Z)) tile_m 1%nat false;
                  ToAllocTile 5%nat sh_vec true;
                  ToElemLut 5%nat 4%nat TileLutRsqrt 1%Z 1%Z tile_m 1%nat;
                  ToAllocTile 6%nat sh_mk_f32 true;
                  ToBroadcastRow 6%nat 5%nat tile_m tile_k TileF32;
                  ToAllocTile 7%nat sh_mk_f32 true;
                  ToElemBinary 7%nat cur_x 6%nat TileBinMul tile_m tile_k TileF32;
                  ToFreeTile 6%nat; ToFreeTile 5%nat; ToFreeTile 4%nat; ToFreeTile 3%nat ]
            | _ =>
                [ ToAllocTile 4%nat sh_vec true;
                  ToRowReduce 4%nat cur_x TileRedAdd tile_m tile_k;
                  ToElemScalar 4%nat 4%nat TileBinMul 1%Z (brr_n nr) None tile_m 1%nat false;
                  ToAllocTile 6%nat sh_mk_f32 true;
                  ToBroadcastRow 6%nat 4%nat tile_m tile_k TileF32;
                  ToAllocTile 7%nat sh_mk_f32 true;
                  ToElemBinary 7%nat cur_x 6%nat TileBinSub tile_m tile_k TileF32;
                  ToFreeTile 6%nat; ToFreeTile 4%nat ]
            end in
          let '(norm_final_ops, norm_final_frees) :=
            match w_norm_opt with
            | Some wb =>
                ([ ToAllocTile 8%nat sh_mk_f32 true;
                   ToHbmLoad 8%nat wb sh_mk_f32 true;
                   ToAllocTile 9%nat sh_mk_f32 true;
                   ToBroadcastRow 9%nat 8%nat tile_m tile_k TileF32;
                   ToAllocTile 10%nat sh_norm true;
                   ToElemBinary 10%nat 7%nat 9%nat TileBinMul tile_m tile_k lhs_dt;
                   ToFreeTile 9%nat; ToFreeTile 8%nat; ToFreeTile 7%nat ],
                 [ ToFreeTile 10%nat ])
            | None =>
                ([ ToAllocTile 10%nat sh_norm true;
                   ToElemUnaryExact 10%nat 7%nat (TileUnaryCast lhs_dt) tile_m tile_k false;
                   ToFreeTile 7%nat ],
                 [ ToFreeTile 10%nat ])
            end in
          let lhs_stat := if needs_lhs_t then 11%nat else 10%nat in
          let mm_ops :=
            [ ToAllocTile 12%nat sh_rhs true;
              ToHbmLoad 12%nat mm_rhs_bid sh_rhs true ] ++
            (if needs_lhs_t then
               [ ToAllocTile 11%nat sh_norm_t true;
                 ToTranspose 11%nat 1%Z 10%nat tile_m tile_k lhs_dt false ]
             else []) ++
            [ ToContraction 0%Z lhs_stat 12%nat tile_m tile_k tile_n lhs_dt false;
              ToAllocTile 13%nat sh_acc true;
              ToAccumDrain 13%nat 0%Z tile_m tile_n false;
              ToAllocTile 14%nat sh_out true;
              ToElemUnaryExact 14%nat 13%nat (TileUnaryCast out_dt) tile_m tile_n false;
              ToHbmStore mm_out_bid 14%nat sh_out;
              ToFreeTile 14%nat; ToFreeTile 13%nat ] ++
            (if needs_lhs_t then [ ToFreeTile 11%nat ] else []) ++
            [ ToFreeTile 12%nat ] in
          let raw_body := pre_ops ++ norm_ops ++ norm_final_ops ++ mm_ops ++ norm_final_frees ++ pre_frees in
          let final_body := apply_tile_schedule_passes sched raw_body in
          Some {| tst_name := "fused_prenorm_contraction"%string;
                  tst_inputs := [(x_arg_bid, sh_x); (mm_rhs_bid, sh_rhs)];
                  tst_outputs := [(mm_out_bid, sh_out)];
                  tst_m := m_nat;
                  tst_n := n_nat;
                  tst_k := k_nat;
                  tst_batch := Z.to_nat (bc_batch mc * bc_n_q_heads mc);
                  tst_body := final_body |}
      | _, _, _, _ => None
      end
  | _, _ => None
  end.

(** *** 3.2 Lowering [FspPostContractionRowReduce] *)

Definition lower_fsp_post_contraction_row_reduce
    (arch : string) (sched : tile_schedule_spec)
    (mm_st : bound_pipeline_stage)
    (res_add_opt : option bound_pipeline_stage)
    (red_st : bound_pipeline_stage)
    : option tile_stage :=
  match bps_bound mm_st, bps_bound red_st with
  | BoundContraction mc, BoundRowReduce rr =>
      match floating_format_to_tile_dtype (bc_lhs_dtype mc),
            floating_format_to_tile_dtype (bc_rhs_dtype mc),
            floating_format_to_tile_dtype (brr_out_dtype rr) with
      | Some lhs_dt, Some rhs_dt, Some out_dt =>
          let m_nat := Z.to_nat (bc_m mc) in
          let k_nat := Z.to_nat (bc_k mc) in
          let n_nat := Z.to_nat (bc_n mc) in
          let tile_m := clamped_tile_dim m_nat (arch_tile_p_max arch) in
          let tile_k := clamped_tile_dim k_nat (arch_tile_k_max arch sched lhs_dt) in
          let tile_n := clamped_tile_dim n_nat (arch_tile_f_max arch) in
          let needs_lhs_t := tile_arch_is_trn arch && negb (bc_lhs_transposed mc) in
          let sh_lhs_raw :=
            if bc_lhs_transposed mc then trn_safe_k_shape arch tile_k tile_m lhs_dt
            else mk_tile_shape tile_m tile_k lhs_dt in
          let sh_lhs_stat := trn_safe_k_shape arch tile_k tile_m lhs_dt in
          let sh_rhs := trn_safe_k_shape arch tile_k tile_n rhs_dt in
          let sh_mn_f32 := mk_tile_shape tile_m tile_n TileF32 in
          let sh_vec := mk_tile_shape tile_m 1%nat TileF32 in
          let sh_out := mk_tile_shape tile_m tile_n out_dt in
          let mm_lhs_bid :=
            match stage_param_buf mm_st (bc_lhs_buf mc) with Some b => b | None => bc_lhs_buf mc end in
          let mm_rhs_bid :=
            match stage_param_buf mm_st (bc_rhs_buf mc) with Some b => b | None => bc_rhs_buf mc end in
          let mm_out_bid :=
            match stage_param_buf mm_st (bc_out_buf mc) with Some b => b | None => bc_out_buf mc end in
          let red_out_bid :=
            match stage_param_buf red_st (brr_out_buf rr) with Some b => b | None => brr_out_buf rr end in
          let res_bid_opt :=
            match res_add_opt with
            | Some add_st =>
                find (fun b => negb (Nat.eqb b mm_out_bid)) (bps_read_bufs add_st)
            | None =>
                match brr_residual_buf rr with
                | Some rp => stage_param_buf red_st rp
                | None => None
                end
            end in
          let w_bid_opt :=
            match brr_weight_buf rr with
            | Some wp => stage_param_buf red_st wp
            | None => None
            end in
          let lhs_stat := if needs_lhs_t then 2%nat else 0%nat in
          let mm_ops :=
            [ ToAllocTile 0%nat sh_lhs_raw true;
              ToAllocTile 1%nat sh_rhs true;
              ToHbmLoad 0%nat mm_lhs_bid sh_lhs_raw true;
              ToHbmLoad 1%nat mm_rhs_bid sh_rhs true ] ++
            (if needs_lhs_t then
               [ ToAllocTile 2%nat sh_lhs_stat true;
                 ToTranspose 2%nat 1%Z 0%nat tile_m tile_k lhs_dt false ]
             else []) ++
            [ ToContraction 0%Z lhs_stat 1%nat tile_m tile_k tile_n lhs_dt false;
              ToAllocTile 3%nat sh_mn_f32 true;
              ToAccumDrain 3%nat 0%Z tile_m tile_n false ] ++
            (if needs_lhs_t then [ ToFreeTile 2%nat ] else []) ++
            [ ToFreeTile 1%nat; ToFreeTile 0%nat ] in
          let '(cur_h, add_ops, add_frees) :=
            match res_bid_opt with
            | Some rbid =>
                (5%nat,
                 [ ToAllocTile 4%nat sh_mn_f32 true;
                   ToHbmLoad 4%nat rbid sh_mn_f32 true;
                   ToAllocTile 5%nat sh_mn_f32 true;
                   ToElemBinary 5%nat 3%nat 4%nat TileBinAdd tile_m tile_n TileF32;
                   ToFreeTile 4%nat; ToFreeTile 3%nat ],
                 [ ToFreeTile 5%nat ])
            | None =>
                (3%nat, [], [ ToFreeTile 3%nat ])
            end in
          let red_ops :=
            match brr_kind rr with
            | RowNormSumSq =>
                let eps_num := match brr_eps_bits rr with Some e => e | None => 1%Z end in
                let core :=
                  [ ToAllocTile 6%nat sh_mn_f32 true;
                    ToElemBinary 6%nat cur_h cur_h TileBinMul tile_m tile_n TileF32;
                    ToAllocTile 7%nat sh_vec true;
                    ToRowReduce 7%nat 6%nat TileRedAdd tile_m tile_n;
                    ToElemScalar 7%nat 7%nat TileBinMul 1%Z (brr_n rr)
                      (Some (TileBinAdd, eps_num, 1000000%Z)) tile_m 1%nat false;
                    ToAllocTile 8%nat sh_vec true;
                    ToElemLut 8%nat 7%nat TileLutRsqrt 1%Z 1%Z tile_m 1%nat;
                    ToAllocTile 9%nat sh_mn_f32 true;
                    ToBroadcastRow 9%nat 8%nat tile_m tile_n TileF32;
                    ToAllocTile 10%nat sh_mn_f32 true;
                    ToElemBinary 10%nat cur_h 9%nat TileBinMul tile_m tile_n TileF32;
                    ToFreeTile 9%nat; ToFreeTile 8%nat; ToFreeTile 7%nat; ToFreeTile 6%nat ] in
                match w_bid_opt with
                | Some wb =>
                    core ++
                    [ ToAllocTile 11%nat sh_mn_f32 true;
                      ToHbmLoad 11%nat wb sh_mn_f32 true;
                      ToAllocTile 12%nat sh_mn_f32 true;
                      ToBroadcastRow 12%nat 11%nat tile_m tile_n TileF32;
                      ToAllocTile 13%nat sh_out true;
                      ToElemBinary 13%nat 10%nat 12%nat TileBinMul tile_m tile_n out_dt;
                      ToHbmStore red_out_bid 13%nat sh_out;
                      ToFreeTile 13%nat; ToFreeTile 12%nat; ToFreeTile 11%nat; ToFreeTile 10%nat ]
                | None =>
                    core ++
                    [ ToAllocTile 11%nat sh_out true;
                      ToElemUnaryExact 11%nat 10%nat (TileUnaryCast out_dt) tile_m tile_n false;
                      ToHbmStore red_out_bid 11%nat sh_out;
                      ToFreeTile 11%nat; ToFreeTile 10%nat ]
                end
            | RowNormSum =>
                [ ToAllocTile 7%nat sh_vec true;
                  ToRowReduce 7%nat cur_h TileRedAdd tile_m tile_n;
                  ToElemScalar 7%nat 7%nat TileBinMul 1%Z (brr_n rr) None tile_m 1%nat false;
                  ToAllocTile 9%nat sh_mn_f32 true;
                  ToBroadcastRow 9%nat 7%nat tile_m tile_n TileF32;
                  ToAllocTile 10%nat sh_out true;
                  ToElemBinary 10%nat cur_h 9%nat TileBinSub tile_m tile_n out_dt;
                  ToHbmStore red_out_bid 10%nat sh_out;
                  ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 7%nat ]
            | RowSoftmax =>
                let scale_ops :=
                  match brr_scale_bits rr with
                  | Some s => [ ToElemScalar cur_h cur_h TileBinMul s 1%Z None tile_m tile_n false ]
                  | None => []
                  end in
                scale_ops ++
                [ ToAllocTile 6%nat sh_vec true;
                  ToRowReduce 6%nat cur_h TileRedMax tile_m tile_n;
                  ToAllocTile 7%nat sh_mn_f32 true;
                  ToBroadcastRow 7%nat 6%nat tile_m tile_n TileF32;
                  ToAllocTile 8%nat sh_mn_f32 true;
                  ToElemBinary 8%nat cur_h 7%nat TileBinSub tile_m tile_n TileF32;
                  ToAllocTile 9%nat sh_mn_f32 true;
                  ToElemLut 9%nat 8%nat TileLutExp 1%Z 1%Z tile_m tile_n;
                  ToAllocTile 10%nat sh_vec true;
                  ToRowReduce 10%nat 9%nat TileRedAdd tile_m tile_n;
                  ToAllocTile 11%nat sh_vec true;
                  ToElemLut 11%nat 10%nat TileLutRecip 1%Z 1%Z tile_m 1%nat;
                  ToAllocTile 12%nat sh_mn_f32 true;
                  ToBroadcastRow 12%nat 11%nat tile_m tile_n TileF32;
                  ToAllocTile 13%nat sh_out true;
                  ToElemBinary 13%nat 9%nat 12%nat TileBinMul tile_m tile_n out_dt;
                  ToHbmStore red_out_bid 13%nat sh_out;
                  ToFreeTile 13%nat; ToFreeTile 12%nat; ToFreeTile 11%nat;
                  ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 8%nat;
                  ToFreeTile 7%nat; ToFreeTile 6%nat ]
            end in
          let raw_body := mm_ops ++ add_ops ++ red_ops ++ add_frees in
          let final_body := apply_tile_schedule_passes sched raw_body in
          Some {| tst_name := "fused_post_contraction_row_reduce"%string;
                  tst_inputs := [(mm_lhs_bid, sh_lhs_raw); (mm_rhs_bid, sh_rhs)];
                  tst_outputs := [(red_out_bid, sh_out)];
                  tst_m := m_nat;
                  tst_n := n_nat;
                  tst_k := k_nat;
                  tst_batch := Z.to_nat (bc_batch mc * bc_n_q_heads mc);
                  tst_body := final_body |}
      | _, _, _ => None
      end
  | _, _ => None
  end.

(** *** 3.3 Lowering [FspSiblingGatedContraction] (3-stage & 4-stage SwiGLU) *)

Definition lower_fsp_sibling_gated_contraction
    (arch : string) (sched : tile_schedule_spec)
    (gate_st up_st elem_st : bound_pipeline_stage)
    (down_opt : option bound_pipeline_stage)
    : option tile_stage :=
  match bps_bound gate_st, bps_bound up_st, bps_bound elem_st with
  | BoundContraction gc, BoundContraction uc, BoundElementwiseDag ec =>
      match bed_stores ec with
      | [s_elem] =>
          match floating_format_to_tile_dtype (bc_lhs_dtype gc),
                floating_format_to_tile_dtype (bc_rhs_dtype gc),
                floating_format_to_tile_dtype (bc_rhs_dtype uc),
                floating_format_to_tile_dtype (bes_out_dtype s_elem),
                stage_param_buf gate_st (bc_out_buf gc),
                stage_param_buf up_st (bc_out_buf uc) with
          | Some x_dt, Some wg_dt, Some wu_dt, Some hid_dt,
            Some gate_out_bid, Some up_out_bid =>
              match stage_find_param_for_buf elem_st gate_out_bid,
                    stage_find_param_for_buf elem_st up_out_bid with
              | Some gate_param, Some up_param =>
                  let m_nat := Z.to_nat (bc_m gc) in
                  let k_nat := Z.to_nat (bc_k gc) in
                  let h_nat := Z.to_nat (bc_n gc) in
                  let tile_m := clamped_tile_dim m_nat (arch_tile_p_max arch) in
                  let tile_k := clamped_tile_dim k_nat (arch_tile_k_max arch sched x_dt) in
                  let tile_h := clamped_tile_dim h_nat (arch_tile_k_max arch sched hid_dt) in
                  let needs_x_t := tile_arch_is_trn arch && negb (bc_lhs_transposed gc) in
                  let sh_x_raw :=
                    if bc_lhs_transposed gc then trn_safe_k_shape arch tile_k tile_m x_dt
                    else mk_tile_shape tile_m tile_k x_dt in
                  let sh_x_stat := trn_safe_k_shape arch tile_k tile_m x_dt in
                  let sh_wg := trn_safe_k_shape arch tile_k tile_h wg_dt in
                  let sh_wu := trn_safe_k_shape arch tile_k tile_h wu_dt in
                  let sh_mh_f32 := mk_tile_shape tile_m tile_h TileF32 in
                  let sh_hid := mk_tile_shape tile_m tile_h hid_dt in
                  let x_bid :=
                    match stage_param_buf gate_st (bc_lhs_buf gc) with Some b => b | None => bc_lhs_buf gc end in
                  let wg_bid :=
                    match stage_param_buf gate_st (bc_rhs_buf gc) with Some b => b | None => bc_rhs_buf gc end in
                  let wu_bid :=
                    match stage_param_buf up_st (bc_rhs_buf uc) with Some b => b | None => bc_rhs_buf uc end in
                  let elem_out_bid :=
                    match stage_param_buf elem_st (bes_out_buf s_elem) with Some b => b | None => bes_out_buf s_elem end in
                  let x_stat := if needs_x_t then 3%nat else 0%nat in
                  let dual_proj_ops :=
                    [ ToAllocTile 0%nat sh_x_raw true;
                      ToAllocTile 1%nat sh_wg true;
                      ToAllocTile 2%nat sh_wu true;
                      ToHbmLoad 0%nat x_bid sh_x_raw true;
                      ToHbmLoad 1%nat wg_bid sh_wg true;
                      ToHbmLoad 2%nat wu_bid sh_wu true ] ++
                    (if needs_x_t then
                       [ ToAllocTile 3%nat sh_x_stat true;
                         ToTranspose 3%nat 0%Z 0%nat tile_m tile_k x_dt false ]
                     else []) ++
                    [ ToContraction 1%Z x_stat 1%nat tile_m tile_k tile_h x_dt false;
                      ToContraction 2%Z x_stat 2%nat tile_m tile_k tile_h x_dt false;
                      ToAllocTile 4%nat sh_mh_f32 true;
                      ToAllocTile 5%nat sh_mh_f32 true;
                      ToAccumDrain 4%nat 1%Z tile_m tile_h false;
                      ToAccumDrain 5%nat 2%Z tile_m tile_h false ] ++
                    (if needs_x_t then [ ToFreeTile 3%nat ] else []) ++
                    [ ToFreeTile 2%nat; ToFreeTile 1%nat; ToFreeTile 0%nat ] in
                  let elem_buf_map := [(gate_param, 4%nat); (up_param, 5%nat)] in
                  match lower_scalar_expr_to_tile_ops tile_m tile_h elem_buf_map [] 6%nat
                          (bsd_expr (bes_expr s_elem)) with
                  | None => None
                  | Some (hid_tid, elem_ops, elem_temps, next_tid) =>
                      match down_opt with
                      | None =>
                          let raw_body :=
                            dual_proj_ops ++
                            elem_ops ++
                            [ ToHbmStore elem_out_bid hid_tid sh_hid ] ++
                            map ToFreeTile elem_temps ++
                            [ ToFreeTile 5%nat; ToFreeTile 4%nat ] in
                          let final_body := apply_tile_schedule_passes sched raw_body in
                          Some {| tst_name := "fused_sibling_gated_3stage"%string;
                                  tst_inputs := [(x_bid, sh_x_raw); (wg_bid, sh_wg); (wu_bid, sh_wu)];
                                  tst_outputs := [(elem_out_bid, sh_hid)];
                                  tst_m := m_nat;
                                  tst_n := h_nat;
                                  tst_k := k_nat;
                                  tst_batch := Z.to_nat (bc_batch gc * bc_n_q_heads gc);
                                  tst_body := final_body |}
                      | Some down_st =>
                          match bps_bound down_st with
                          | BoundContraction dc =>
                              match floating_format_to_tile_dtype (bc_rhs_dtype dc),
                                    floating_format_to_tile_dtype (bc_out_dtype dc) with
                              | Some wd_dt, Some out_dt =>
                                  let n_out_nat := Z.to_nat (bc_n dc) in
                                  let tile_n_out := clamped_tile_dim n_out_nat (arch_tile_f_max arch) in
                                  let needs_hid_t := tile_arch_is_trn arch && negb (bc_lhs_transposed dc) in
                                  let sh_hid_t := trn_safe_k_shape arch tile_h tile_m hid_dt in
                                  let sh_wd := trn_safe_k_shape arch tile_h tile_n_out wd_dt in
                                  let sh_out_f32 := mk_tile_shape tile_m tile_n_out TileF32 in
                                  let sh_out := mk_tile_shape tile_m tile_n_out out_dt in
                                  let wd_bid :=
                                    match stage_param_buf down_st (bc_rhs_buf dc) with
                                    | Some b => b | None => bc_rhs_buf dc end in
                                  let out_bid :=
                                    match stage_param_buf down_st (bc_out_buf dc) with
                                    | Some b => b | None => bc_out_buf dc end in
                                  let tid_wd := next_tid in
                                  let tid_hid_t := S next_tid in
                                  let tid_acc := S (S next_tid) in
                                  let tid_out := S (S (S next_tid)) in
                                  let hid_stat := if needs_hid_t then tid_hid_t else hid_tid in
                                  let down_ops :=
                                    [ ToAllocTile tid_wd sh_wd true;
                                      ToHbmLoad tid_wd wd_bid sh_wd true ] ++
                                    (if needs_hid_t then
                                       [ ToAllocTile tid_hid_t sh_hid_t true;
                                         ToTranspose tid_hid_t 0%Z hid_tid tile_m tile_h hid_dt false ]
                                     else []) ++
                                    [ ToContraction 3%Z hid_stat tid_wd tile_m tile_h tile_n_out hid_dt false;
                                      ToAllocTile tid_acc sh_out_f32 true;
                                      ToAccumDrain tid_acc 3%Z tile_m tile_n_out false;
                                      ToAllocTile tid_out sh_out true;
                                      ToElemUnaryExact tid_out tid_acc (TileUnaryCast out_dt)
                                        tile_m tile_n_out false;
                                      ToHbmStore out_bid tid_out sh_out;
                                      ToFreeTile tid_out; ToFreeTile tid_acc ] ++
                                    (if needs_hid_t then [ ToFreeTile tid_hid_t ] else []) ++
                                    [ ToFreeTile tid_wd ] in
                                  let raw_body :=
                                    dual_proj_ops ++
                                    elem_ops ++
                                    down_ops ++
                                    map ToFreeTile elem_temps ++
                                    [ ToFreeTile 5%nat; ToFreeTile 4%nat ] in
                                  let final_body := apply_tile_schedule_passes sched raw_body in
                                  Some {| tst_name := "fused_sibling_gated_swiglu_4stage"%string;
                                          tst_inputs := [(x_bid, sh_x_raw); (wg_bid, sh_wg);
                                                         (wu_bid, sh_wu); (wd_bid, sh_wd)];
                                          tst_outputs := [(out_bid, sh_out)];
                                          tst_m := m_nat;
                                          tst_n := n_out_nat;
                                          tst_k := k_nat;
                                          tst_batch := Z.to_nat (bc_batch gc * bc_n_q_heads gc);
                                          tst_body := final_body |}
                              | _, _ => None
                              end
                          | _ => None
                          end
                      end
                  end
              | _, _ => None
              end
          | _, _, _, _, _, _ => None
          end
      | _ => None
      end
  | _, _, _ => None
  end.

(** *** 3.4 Lowering [FspSharedAccumSum] (LoRA PSUM Accumulation) *)

Definition lower_fsp_shared_accum_sum
    (arch : string) (sched : tile_schedule_spec)
    (base_mm lowrank_a lowrank_b_add : bound_pipeline_stage)
    : option tile_stage :=
  match bps_bound base_mm, bps_bound lowrank_a, bps_bound lowrank_b_add with
  | BoundContraction wc, BoundContraction ac, BoundContraction bc =>
      match floating_format_to_tile_dtype (bc_lhs_dtype wc),
            floating_format_to_tile_dtype (bc_rhs_dtype wc),
            floating_format_to_tile_dtype (bc_rhs_dtype ac),
            floating_format_to_tile_dtype (bc_rhs_dtype bc),
            floating_format_to_tile_dtype (bc_out_dtype bc) with
      | Some x_dt, Some w_dt, Some a_dt, Some b_dt, Some out_dt =>
          let m_nat := Z.to_nat (bc_m wc) in
          let k_nat := Z.to_nat (bc_k wc) in
          let r_nat := Z.to_nat (bc_n ac) in
          let n_nat := Z.to_nat (bc_n wc) in
          let tile_m := clamped_tile_dim m_nat (arch_tile_p_max arch) in
          let tile_k := clamped_tile_dim k_nat (arch_tile_k_max arch sched x_dt) in
          let tile_r := clamped_tile_dim r_nat (arch_tile_k_max arch sched a_dt) in
          let tile_n := clamped_tile_dim n_nat (arch_tile_f_max arch) in
          let needs_x_t := tile_arch_is_trn arch && negb (bc_lhs_transposed wc) in
          let needs_h_t := tile_arch_is_trn arch && negb (bc_lhs_transposed bc) in
          let sh_x_raw :=
            if bc_lhs_transposed wc then trn_safe_k_shape arch tile_k tile_m x_dt
            else mk_tile_shape tile_m tile_k x_dt in
          let sh_x_stat := trn_safe_k_shape arch tile_k tile_m x_dt in
          let sh_a := trn_safe_k_shape arch tile_k tile_r a_dt in
          let sh_h := mk_tile_shape tile_m tile_r x_dt in
          let sh_h_t := trn_safe_k_shape arch tile_r tile_m x_dt in
          let sh_b := trn_safe_k_shape arch tile_r tile_n b_dt in
          let sh_w := trn_safe_k_shape arch tile_k tile_n w_dt in
          let sh_acc := mk_tile_shape tile_m tile_n TileF32 in
          let sh_out := mk_tile_shape tile_m tile_n out_dt in
          let x_bid :=
            match stage_param_buf base_mm (bc_lhs_buf wc) with Some b => b | None => bc_lhs_buf wc end in
          let w_bid :=
            match stage_param_buf base_mm (bc_rhs_buf wc) with Some b => b | None => bc_rhs_buf wc end in
          let a_bid :=
            match stage_param_buf lowrank_a (bc_rhs_buf ac) with Some b => b | None => bc_rhs_buf ac end in
          let b_bid :=
            match stage_param_buf lowrank_b_add (bc_rhs_buf bc) with Some b => b | None => bc_rhs_buf bc end in
          let out_bid :=
            match stage_param_buf lowrank_b_add (bc_out_buf bc) with Some b => b | None => bc_out_buf bc end in
          let x_stat := if needs_x_t then 1%nat else 0%nat in
          let h_stat := if needs_h_t then 4%nat else 3%nat in
          let raw_body :=
            (* Phase 1: H = X @ A in PSUM bank 1 -> drained to scratchpad tile 3 *)
            [ ToAllocTile 0%nat sh_x_raw true;
              ToAllocTile 2%nat sh_a true;
              ToHbmLoad 0%nat x_bid sh_x_raw true;
              ToHbmLoad 2%nat a_bid sh_a true ] ++
            (if needs_x_t then
               [ ToAllocTile 1%nat sh_x_stat true;
                 ToTranspose 1%nat 0%Z 0%nat tile_m tile_k x_dt false ]
             else []) ++
            [ ToContraction 1%Z x_stat 2%nat tile_m tile_k tile_r x_dt false;
              ToAllocTile 3%nat sh_h true;
              ToAccumDrain 3%nat 1%Z tile_m tile_r false;
              ToFreeTile 2%nat ] ++
            (* Phase 2: seed PSUM bank 2 with H @ B (accumulate = false) *)
            (if needs_h_t then
               [ ToAllocTile 4%nat sh_h_t true;
                 ToTranspose 4%nat 0%Z 3%nat tile_m tile_r x_dt false ]
             else []) ++
            [ ToAllocTile 5%nat sh_b true;
              ToHbmLoad 5%nat b_bid sh_b true;
              ToContraction 2%Z h_stat 5%nat tile_m tile_r tile_n x_dt false;
              ToFreeTile 5%nat ] ++
            (if needs_h_t then [ ToFreeTile 4%nat ] else []) ++
            [ ToFreeTile 3%nat;
              (* Phase 3: accumulate X @ W directly into PSUM bank 2 (accumulate = true) *)
              ToAllocTile 6%nat sh_w true;
              ToHbmLoad 6%nat w_bid sh_w true;
              ToContraction 2%Z x_stat 6%nat tile_m tile_k tile_n x_dt true;
              ToAllocTile 7%nat sh_acc true;
              ToAccumDrain 7%nat 2%Z tile_m tile_n false;
              ToAllocTile 8%nat sh_out true;
              ToElemUnaryExact 8%nat 7%nat (TileUnaryCast out_dt) tile_m tile_n false;
              ToHbmStore out_bid 8%nat sh_out;
              ToFreeTile 8%nat; ToFreeTile 7%nat; ToFreeTile 6%nat ] ++
            (if needs_x_t then [ ToFreeTile 1%nat ] else []) ++
            [ ToFreeTile 0%nat ] in
          let final_body := apply_tile_schedule_passes sched raw_body in
          Some {| tst_name := "fused_shared_accum_lora"%string;
                  tst_inputs := [(x_bid, sh_x_raw); (w_bid, sh_w); (a_bid, sh_a); (b_bid, sh_b)];
                  tst_outputs := [(out_bid, sh_out)];
                  tst_m := m_nat;
                  tst_n := n_nat;
                  tst_k := k_nat;
                  tst_batch := Z.to_nat (bc_batch wc * bc_n_q_heads wc);
                  tst_body := final_body |}
      | _, _, _, _, _ => None
      end
  | _, _, _ => None
  end.

(** *** 3.5 Lowering [FspOnlineAttention] (FlashAttention-2 / GQA Causal SDPA) *)

Definition lower_fsp_online_attention
    (arch : string) (sched : tile_schedule_spec)
    (qk_st softmax_st pv_st : bound_pipeline_stage)
    : option tile_stage :=
  match bps_bound qk_st, bps_bound softmax_st, bps_bound pv_st with
  | BoundContraction qkc, BoundRowReduce smr, BoundContraction pvc =>
      match floating_format_to_tile_dtype (bc_lhs_dtype qkc),
            floating_format_to_tile_dtype (bc_rhs_dtype qkc),
            floating_format_to_tile_dtype (bc_lhs_dtype pvc),
            floating_format_to_tile_dtype (bc_rhs_dtype pvc),
            floating_format_to_tile_dtype (bc_out_dtype pvc) with
      | Some q_dt, Some k_dt, Some p_dt, Some v_dt, Some o_dt =>
          let m_nat := Z.to_nat (bc_m qkc) in
          let d_nat := Z.to_nat (bc_k qkc) in
          let kv_nat := Z.to_nat (bc_n qkc) in
          let dv_nat := Z.to_nat (bc_n pvc) in
          let tile_q := clamped_tile_dim m_nat (arch_tile_p_max arch) in
          let tile_d := clamped_tile_dim d_nat (arch_tile_k_max arch sched q_dt) in
          let tile_kv := clamped_tile_dim kv_nat (arch_tile_k_max arch sched p_dt) in
          let tile_dv := clamped_tile_dim dv_nat (arch_tile_f_max arch) in
          let needs_q_t := tile_arch_is_trn arch && negb (bc_lhs_transposed qkc) in
          let needs_p_t := tile_arch_is_trn arch && negb (bc_lhs_transposed pvc) in
          let sh_q_raw :=
            if bc_lhs_transposed qkc then trn_safe_k_shape arch tile_d tile_q q_dt
            else mk_tile_shape tile_q tile_d q_dt in
          let sh_q_stat := trn_safe_k_shape arch tile_d tile_q q_dt in
          let sh_k := trn_safe_k_shape arch tile_d tile_kv k_dt in
          let sh_s := mk_tile_shape tile_q tile_kv TileF32 in
          let sh_vec := mk_tile_shape tile_q 1%nat TileF32 in
          let sh_p := mk_tile_shape tile_q tile_kv p_dt in
          let sh_p_stat := trn_safe_k_shape arch tile_kv tile_q p_dt in
          let sh_v := trn_safe_k_shape arch tile_kv tile_dv v_dt in
          let sh_o_f32 := mk_tile_shape tile_q tile_dv TileF32 in
          let sh_o := mk_tile_shape tile_q tile_dv o_dt in
          let q_bid :=
            match stage_param_buf qk_st (bc_lhs_buf qkc) with Some b => b | None => bc_lhs_buf qkc end in
          let k_bid :=
            match stage_param_buf qk_st (bc_rhs_buf qkc) with Some b => b | None => bc_rhs_buf qkc end in
          let v_bid :=
            match stage_param_buf pv_st (bc_rhs_buf pvc) with Some b => b | None => bc_rhs_buf pvc end in
          let o_bid :=
            match stage_param_buf pv_st (bc_out_buf pvc) with Some b => b | None => bc_out_buf pvc end in
          let q_stat := if needs_q_t then 2%nat else 0%nat in
          let p_stat := if needs_p_t then 12%nat else 11%nat in
          let scale_ops :=
            match brr_scale_bits smr with
            | Some s => [ ToElemScalar 3%nat 3%nat TileBinMul s 1%Z None tile_q tile_kv false ]
            | None => []
            end in
          let raw_body :=
            (* Phase 1: S = Q @ K in PSUM bank 0 -> scratchpad tile 3 *)
            [ ToAllocTile 0%nat sh_q_raw true;
              ToAllocTile 1%nat sh_k true;
              ToHbmLoad 0%nat q_bid sh_q_raw true;
              ToHbmLoad 1%nat k_bid sh_k true ] ++
            (if needs_q_t then
               [ ToAllocTile 2%nat sh_q_stat true;
                 ToTranspose 2%nat 1%Z 0%nat tile_q tile_d q_dt false ]
             else []) ++
            [ ToContraction 0%Z q_stat 1%nat tile_q tile_d tile_kv q_dt false;
              ToAllocTile 3%nat sh_s true;
              ToAccumDrain 3%nat 0%Z tile_q tile_kv false ] ++
            (if needs_q_t then [ ToFreeTile 2%nat ] else []) ++
            [ ToFreeTile 1%nat; ToFreeTile 0%nat ] ++
            (* Phase 2: Online Softmax in scratchpad (zero HBM spill of S or P) *)
            scale_ops ++
            [ ToAllocTile 4%nat sh_vec true;
              ToRowReduce 4%nat 3%nat TileRedMax tile_q tile_kv;
              ToAllocTile 5%nat sh_s true;
              ToBroadcastRow 5%nat 4%nat tile_q tile_kv TileF32;
              ToAllocTile 6%nat sh_s true;
              ToElemBinary 6%nat 3%nat 5%nat TileBinSub tile_q tile_kv TileF32;
              ToAllocTile 7%nat sh_s true;
              ToElemLut 7%nat 6%nat TileLutExp 1%Z 1%Z tile_q tile_kv;
              ToAllocTile 8%nat sh_vec true;
              ToRowReduce 8%nat 7%nat TileRedAdd tile_q tile_kv;
              ToAllocTile 9%nat sh_vec true;
              ToElemLut 9%nat 8%nat TileLutRecip 1%Z 1%Z tile_q 1%nat;
              ToAllocTile 10%nat sh_s true;
              ToBroadcastRow 10%nat 9%nat tile_q tile_kv TileF32;
              ToAllocTile 11%nat sh_p true;
              ToElemBinary 11%nat 7%nat 10%nat TileBinMul tile_q tile_kv p_dt;
              ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 8%nat;
              ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 5%nat;
              ToFreeTile 4%nat; ToFreeTile 3%nat ] ++
            (* Phase 3: O = P @ V in PSUM bank 0 -> drained & stored *)
            (if needs_p_t then
               [ ToAllocTile 12%nat sh_p_stat true;
                 ToTranspose 12%nat 1%Z 11%nat tile_q tile_kv p_dt false ]
             else []) ++
            [ ToAllocTile 13%nat sh_v true;
              ToHbmLoad 13%nat v_bid sh_v true;
              ToContraction 0%Z p_stat 13%nat tile_q tile_kv tile_dv p_dt false;
              ToAllocTile 14%nat sh_o_f32 true;
              ToAccumDrain 14%nat 0%Z tile_q tile_dv false;
              ToAllocTile 15%nat sh_o true;
              ToElemUnaryExact 15%nat 14%nat (TileUnaryCast o_dt) tile_q tile_dv false;
              ToHbmStore o_bid 15%nat sh_o;
              ToFreeTile 15%nat; ToFreeTile 14%nat; ToFreeTile 13%nat ] ++
            (if needs_p_t then [ ToFreeTile 12%nat ] else []) ++
            [ ToFreeTile 11%nat ] in
          let final_body := apply_tile_schedule_passes sched raw_body in
          Some {| tst_name := "fused_online_attention"%string;
                  tst_inputs := [(q_bid, sh_q_raw); (k_bid, sh_k); (v_bid, sh_v)];
                  tst_outputs := [(o_bid, sh_o)];
                  tst_m := m_nat;
                  tst_n := dv_nat;
                  tst_k := d_nat;
                  tst_batch := Z.to_nat (bc_batch qkc * bc_n_q_heads qkc);
                  tst_body := final_body |}
      | _, _, _, _, _ => None
      end
  | _, _, _ => None
  end.

(** ** 4. Target Scratchpad Allocation Verification Gate *)

Definition verify_tile_arch_allocb (arch : string) (ops : list tile_op) : bool :=
  if String.eqb arch "nc_v2"%string then
    is_some (allocate_trn_tile_ops TrnNCv2 ops)
  else if String.eqb arch "nc_v3"%string then
    is_some (allocate_trn_tile_ops TrnNCv3 ops)
  else if String.eqb arch "tpu_v5e"%string then
    is_some (allocate_tpu_tile_ops TpuV5e ops)
  else if String.eqb arch "tpu_v6e"%string then
    is_some (allocate_tpu_tile_ops TpuV6e ops)
  else false.

Definition tile_alloc_sound_prop (arch : string) (ops : list tile_op) : Prop :=
  (arch = "nc_v2"%string /\
   exists res st',
     allocate_trn_tile_ops TrnNCv2 ops = Some res /\
     trn_lifecycle_run TrnNCv2 (trn_sbuf_part_bytes TrnNCv2) trn_lifecycle_init (tar_trace res) = Some st' /\
     trn_lifecycle_inv (trn_sbuf_part_bytes TrnNCv2) st' /\
     (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty) /\
     trn_tile_ops_ports_legalb TrnNCv2 ops = true) \/
  (arch = "nc_v3"%string /\
   exists res st',
     allocate_trn_tile_ops TrnNCv3 ops = Some res /\
     trn_lifecycle_run TrnNCv3 (trn_sbuf_part_bytes TrnNCv3) trn_lifecycle_init (tar_trace res) = Some st' /\
     trn_lifecycle_inv (trn_sbuf_part_bytes TrnNCv3) st' /\
     (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty) /\
     trn_tile_ops_ports_legalb TrnNCv3 ops = true) \/
  (arch = "tpu_v5e"%string /\
   exists res st',
     allocate_tpu_tile_ops TpuV5e ops = Some res /\
     tpu_dma_run (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init (tpu_ar_trace res) = Some st' /\
     tpu_dma_inv (tpu_vmem_bytes_limit TpuV5e) st' /\
     (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle) /\
     (tpu_ar_peak_bytes res <= tpu_vmem_bytes_limit TpuV5e)%Z) \/
  (arch = "tpu_v6e"%string /\
   exists res st',
     allocate_tpu_tile_ops TpuV6e ops = Some res /\
     tpu_dma_run (tpu_vmem_bytes_limit TpuV6e) tpu_dma_init (tpu_ar_trace res) = Some st' /\
     tpu_dma_inv (tpu_vmem_bytes_limit TpuV6e) st' /\
     (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle) /\
     (tpu_ar_peak_bytes res <= tpu_vmem_bytes_limit TpuV6e)%Z).

Lemma verify_tile_arch_allocb_sound : forall arch ops,
  verify_tile_arch_allocb arch ops = true ->
  tile_alloc_sound_prop arch ops.
Proof.
  intros arch ops H.
  unfold verify_tile_arch_allocb in H.
  destruct (String.eqb arch "nc_v2"%string) eqn:E2.
  - apply String.eqb_eq in E2. subst arch.
    destruct (allocate_trn_tile_ops TrnNCv2 ops) as [res|] eqn:Ha; [|discriminate].
    destruct (allocate_trn_tile_ops_sound TrnNCv2 ops res Ha) as [st' [Hrun [Hinv [Hemp [_ Hports]]]]].
    left. split; [reflexivity|]. exists res, st'.
    split; [exact Ha | split; [exact Hrun | split; [exact Hinv | split; [exact Hemp | exact Hports]]]].
  - destruct (String.eqb arch "nc_v3"%string) eqn:E3.
    + apply String.eqb_eq in E3. subst arch.
      destruct (allocate_trn_tile_ops TrnNCv3 ops) as [res|] eqn:Ha; [|discriminate].
      destruct (allocate_trn_tile_ops_sound TrnNCv3 ops res Ha) as [st' [Hrun [Hinv [Hemp [_ Hports]]]]].
      right. left. split; [reflexivity|]. exists res, st'.
      split; [exact Ha | split; [exact Hrun | split; [exact Hinv | split; [exact Hemp | exact Hports]]]].
    + destruct (String.eqb arch "tpu_v5e"%string) eqn:E5.
      * apply String.eqb_eq in E5. subst arch.
        destruct (allocate_tpu_tile_ops TpuV5e ops) as [res|] eqn:Ha; [|discriminate].
        destruct (allocate_tpu_tile_ops_sound TpuV5e ops res Ha) as [st' [Hrun [Hinv [Hidle [_ Hpk]]]]].
        right. right. left. split; [reflexivity|]. exists res, st'.
        split; [exact Ha | split; [exact Hrun | split; [exact Hinv | split; [exact Hidle | exact Hpk]]]].
      * destruct (String.eqb arch "tpu_v6e"%string) eqn:E6; [|discriminate].
        apply String.eqb_eq in E6. subst arch.
        destruct (allocate_tpu_tile_ops TpuV6e ops) as [res|] eqn:Ha; [|discriminate].
        destruct (allocate_tpu_tile_ops_sound TpuV6e ops res Ha) as [st' [Hrun [Hinv [Hidle [_ Hpk]]]]].
        right. right. right. split; [reflexivity|]. exists res, st'.
        split; [exact Ha | split; [exact Hrun | split; [exact Hinv | split; [exact Hidle | exact Hpk]]]].
Qed.

(** ** 5. Unified Multi-Stage Fusion Resolver ([resolve_and_fuse_slice]) *)

Definition lower_fused_slice_plan
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (plan : fused_slice_plan) : option tile_stage :=
  match plan with
  | FspSingle st =>
      lower_bound_scf_stage arch pol sched (bps_bound st)
  | FspPreNormContraction res_add_opt norm_st mm_st =>
      lower_fsp_pre_norm_contraction arch sched res_add_opt norm_st mm_st
  | FspPostContractionRowReduce mm_st res_add_opt red_st =>
      lower_fsp_post_contraction_row_reduce arch sched mm_st res_add_opt red_st
  | FspSiblingGatedContraction gate_st up_st elem_st down_opt =>
      lower_fsp_sibling_gated_contraction arch sched gate_st up_st elem_st down_opt
  | FspSharedAccumSum base_mm lowrank_a lowrank_b_add =>
      lower_fsp_shared_accum_sum arch sched base_mm lowrank_a lowrank_b_add
  | FspOnlineAttention qk_st softmax_st pv_st =>
      lower_fsp_online_attention arch sched qk_st softmax_st pv_st
  end.

Definition discarded_dead_after_sliceb (discarded live_after_slice : list nat) : bool :=
  forallb (fun b => negb (nat_inb b live_after_slice)) discarded.

Definition resolve_and_fuse_slice
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (stages : list bound_pipeline_stage) (live_after_slice : list nat)
    : option (fused_slice_plan * tile_stage * list nat) :=
  if tile_schedule_target_legalb arch sched then
    match match_fused_slice_plan stages with
    | None => None
    | Some (plan, discarded) =>
        if discarded_dead_after_sliceb discarded live_after_slice then
          match lower_fused_slice_plan arch pol sched plan with
          | None => None
          | Some ts =>
              if tile_stage_policy_okb pol ts &&
                 verify_tile_arch_allocb arch (tst_body ts) then
                Some (plan, ts, discarded)
              else None
          end
        else None
    end
  else None.

(** ** 6. Closed Fusion Soundness & Dead-Intermediate Rejection Theorems *)

Theorem resolve_and_fuse_slice_sound :
  forall arch pol sched stages live_after_slice plan ts discarded,
    resolve_and_fuse_slice arch pol sched stages live_after_slice =
      Some (plan, ts, discarded) ->
    tile_schedule_target_legalb arch sched = true /\
    tile_stage_policy_okb pol ts = true /\
    (forall b, In b discarded -> ~ In b live_after_slice) /\
    verify_tile_arch_allocb arch (tst_body ts) = true /\
    tile_alloc_sound_prop arch (tst_body ts).
Proof.
  intros arch pol sched stages live_after_slice plan ts discarded H.
  unfold resolve_and_fuse_slice in H.
  destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
  destruct (match_fused_slice_plan stages) as [[pl disc]|] eqn:Hmat; [|discriminate].
  destruct (discarded_dead_after_sliceb disc live_after_slice) eqn:Hdead; [|discriminate].
  destruct (lower_fused_slice_plan arch pol sched pl) as [ts0|] eqn:Hlow; [|discriminate].
  destruct (tile_stage_policy_okb pol ts0 && verify_tile_arch_allocb arch (tst_body ts0))
    eqn:Hok; [|discriminate].
  injection H as <- <- <-.
  apply Bool.andb_true_iff in Hok as [Hpol Halloc].
  split; [reflexivity|].
  split; [exact Hpol|].
  split.
  - intros b Hb Hlive.
    unfold discarded_dead_after_sliceb in Hdead.
    rewrite forallb_forall in Hdead.
    specialize (Hdead b Hb).
    apply Bool.negb_true_iff in Hdead.
    apply (proj2 (nat_inb_spec b live_after_slice)) in Hlive.
    exact (Bool.diff_true_false (eq_trans (eq_sym Hlive) Hdead)).
  - split; [exact Halloc | apply verify_tile_arch_allocb_sound; exact Halloc].
Qed.

Theorem fuse_rejects_live_intermediate :
  forall arch pol sched stages live_after_slice plan discarded b,
    match_fused_slice_plan stages = Some (plan, discarded) ->
    In b discarded ->
    In b live_after_slice ->
    resolve_and_fuse_slice arch pol sched stages live_after_slice = None.
Proof.
  intros arch pol sched stages live_after_slice plan discarded b Hmat Hdisc Hlive.
  unfold resolve_and_fuse_slice.
  destruct (tile_schedule_target_legalb arch sched); [|reflexivity].
  rewrite Hmat.
  destruct (discarded_dead_after_sliceb discarded live_after_slice) eqn:Hdead; [|reflexivity].
  exfalso.
  unfold discarded_dead_after_sliceb in Hdead.
  rewrite forallb_forall in Hdead.
  specialize (Hdead b Hdisc).
  apply Bool.negb_true_iff in Hdead.
  apply (proj2 (nat_inb_spec b live_after_slice)) in Hlive.
  exact (Bool.diff_true_false (eq_trans (eq_sym Hlive) Hdead)).
Qed.

(** ** 7. Composed [QArith] Error-Propagation & Linearity Theorems *)

Section FusedNumericalComposition.

(** Composed [QArith] error-propagation theorem for [FspPreNormContraction]:
    composes upstream row-norm error [eps_norm], intermediate BF16 quantization
    [(u_bf16, eta_bf16)], and contraction accumulation error [eps_mma]. *)
Theorem fsp_prenorm_contraction_error_bound :
  forall (eps_norm eps_mma u_bf16 eta_bf16 y_hw : Q)
         (x_hw x_ref x_bf16 ws : list Q),
    (0 <= eps_norm)%Q ->
    (0 <= eps_mma)%Q ->
    (0 <= u_bf16)%Q ->
    length x_hw = length x_ref ->
    length x_bf16 = length x_ref ->
    length ws = length x_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_norm)%Q) (combine x_hw x_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q)
           (combine x_bf16 x_hw) ->
    (Qabs (y_hw - q_dot x_bf16 ws) <= eps_mma)%Q ->
    (Qabs (y_hw - q_dot x_ref ws) <=
      eps_mma + q_abs_weighted_sum ws (q_fused_input_err_terms eps_norm u_bf16 eta_bf16 x_ref))%Q.
Proof.
  intros eps_norm eps_mma u_bf16 eta_bf16 y_hw x_hw x_ref x_bf16 ws
         Hnorm Hmma Hu Hlh Hlb Hlw Herr Hbf Hdot_hw.
  assert (Htri :
    (Qabs (y_hw - q_dot x_ref ws) <=
     Qabs (y_hw - q_dot x_bf16 ws) + Qabs (q_dot x_bf16 ws - q_dot x_ref ws))%Q).
  { setoid_replace (y_hw - q_dot x_ref ws)%Q
      with ((y_hw - q_dot x_bf16 ws) + (q_dot x_bf16 ws - q_dot x_ref ws))%Q by ring.
    apply Qabs_triangle. }
  pose proof (trn_q_dot_perturbation_bound eps_norm u_bf16 eta_bf16 x_hw x_ref x_bf16 ws
                Hnorm Hu Hlh Hlb Hlw Herr Hbf) as Hpert.
  lra.
Qed.

(** Exact algebraic linearity for [FspSharedAccumSum] (LoRA):
    [(X W) + (X A) B = X (W + A B)]. *)
Theorem fsp_shared_accum_sum_exact_linearity :
  forall kp rank X W A B m n,
    (trn_logical_dot kp X W m n +
     trn_logical_dot rank (fun m' r => trn_logical_dot kp X A m' r) B m n =
     trn_logical_dot kp X (fun k n' => (W k n' + trn_logical_dot rank A B k n')%Z) m n)%Z.
Proof.
  exact trn_lora_exact_linearity.
Qed.

(** Composed [QArith] error-propagation theorem for [FspSharedAccumSum] (LoRA):
    composes low-rank intermediate [H = X A] error [eps_h], BF16 quantization
    [(u_bf16, eta_bf16)] on [H], and shared-PSUM accumulation error [eps_mma]
    for [Y = X W + H B]. *)
Theorem fsp_shared_accum_sum_error_bound :
  forall (eps_h eps_mma u_bf16 eta_bf16 y_hw : Q)
         (h_hw h_ref h_bf16 b_col x_row w_col : list Q),
    (0 <= eps_h)%Q ->
    (0 <= eps_mma)%Q ->
    (0 <= u_bf16)%Q ->
    length h_hw = length h_ref ->
    length h_bf16 = length h_ref ->
    length b_col = length h_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_h)%Q) (combine h_hw h_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q)
           (combine h_bf16 h_hw) ->
    (Qabs (y_hw - (q_dot h_bf16 b_col + q_dot x_row w_col)) <= eps_mma)%Q ->
    (Qabs (y_hw - (q_dot x_row w_col + q_dot h_ref b_col)) <=
      eps_mma + q_abs_weighted_sum b_col (q_fused_input_err_terms eps_h u_bf16 eta_bf16 h_ref))%Q.
Proof.
  intros eps_h eps_mma u_bf16 eta_bf16 y_hw h_hw h_ref h_bf16 b_col x_row w_col
         Hh Hmma Hu Hlh Hlb Hlw Herr Hbf Hsum_hw.
  assert (Htri :
    (Qabs (y_hw - (q_dot x_row w_col + q_dot h_ref b_col)) <=
     Qabs (y_hw - (q_dot h_bf16 b_col + q_dot x_row w_col)) +
     Qabs (q_dot h_bf16 b_col - q_dot h_ref b_col))%Q).
  { setoid_replace (y_hw - (q_dot x_row w_col + q_dot h_ref b_col))%Q
      with ((y_hw - (q_dot h_bf16 b_col + q_dot x_row w_col)) +
            (q_dot h_bf16 b_col - q_dot h_ref b_col))%Q by ring.
    apply Qabs_triangle. }
  pose proof (trn_q_dot_perturbation_bound eps_h u_bf16 eta_bf16 h_hw h_ref h_bf16 b_col
                Hh Hu Hlh Hlb Hlw Herr Hbf) as Hpert.
  lra.
Qed.

End FusedNumericalComposition.

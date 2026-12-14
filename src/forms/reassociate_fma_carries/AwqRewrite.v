(** * Normalized syntax generator for serial AWQ -> 32-carry FP16 reassociation.
    Transforms the single-accumulator serial AWQ word loop into 32 interleaved
    FP32 carries over 1024-element tiles, an optional static tail for remaining
    32-element lanes, and the descending 16, 8, 4, 2, 1 XOR reduction tree.
    This module only builds syntax; the registered pass re-admits the candidate
    and certifies its decoded refinement under [fp16-reassociated-fma/v1]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.reassociate_fma_carries Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Record awq_rewrite_info := {
  ari_base:nat;
  ari_W:Z;
  ari_zero:nat; ari_one:nat; ari_four:nat; ari_eight:nat;
  ari_initial:nat; ari_neg_one:nat; ari_mask:nat;
  ari_shifts:list nat;
  ari_qweight:nat; ari_qweight_ty:normalized_type;
  ari_qzeros:nat; ari_qzeros_ty:normalized_type;
  ari_scales:nat; ari_scales_ty:normalized_type;
  ari_activation:nat; ari_activation_ty:normalized_type;
  ari_weight_base:nat; ari_zero_base:nat; ari_scale_base:nat;
  ari_fold_result:nat;
  ari_fold_site:N;
  ari_mul_attrs:list (string*normalized_attribute);
  ari_add_attrs:list (string*normalized_attribute);
  ari_fadd_attrs:list (string*normalized_attribute);
  ari_fmul_attrs:list (string*normalized_attribute);
  ari_fma_attrs:list (string*normalized_attribute)
}.

Definition ari_tile_k_id (info:awq_rewrite_info) := ari_base info.
Definition ari_full_tiles_id (info:awq_rewrite_info) := ari_base info + 1.
Definition ari_lane_k_id (info:awq_rewrite_info) (l:nat) := ari_base info + 2 + 3*l.
Definition ari_lane_group_id (info:awq_rewrite_info) (l:nat) := ari_base info + 2 + 3*l + 1.
Definition ari_zero_shift_id (info:awq_rewrite_info) (l:nat) := ari_base info + 2 + 3*l + 2.
Definition ari_chunk_id (info:awq_rewrite_info) := ari_base info + 98.
Definition ari_carry_id (info:awq_rewrite_info) (l:nat) := ari_base info + 99 + l.
Definition ari_partial_id (info:awq_rewrite_info) (l:nat) := ari_base info + 131 + l.
Definition ari_lane_block (info:awq_rewrite_info) (slot:nat) := ari_base info + 164 + 128*slot.
Definition ari_tree_base (info:awq_rewrite_info) := ari_base info + 164 + 128*64.

Definition awq_type_f16 := NormalizedFloating Binary16.

Definition awq_load (id:nat) (view:nat) (view_ty:normalized_type) (idx:nat) (res_ty:normalized_type) : normalized_instruction :=
  NormalizedPrimitiveInstruction
    (fma_primitive "memref.load" [(view, view_ty); (idx, NormalizedIndex)] [(id, res_ty)] [] 0 (N.of_nat id)).

Definition awq_unary (name:string) (id src:nat) (src_ty dst_ty:normalized_type) : normalized_instruction :=
  NormalizedPrimitiveInstruction
    (fma_primitive name [(src, src_ty)] [(id, dst_ty)] [] 0 (N.of_nat id)).

Definition awq_fma_op (attrs:list (string*normalized_attribute)) (id a b c:nat) : normalized_instruction :=
  NormalizedPrimitiveInstruction
    (fma_primitive "math.fma" [(a, fma_type_f32); (b, fma_type_f32); (c, fma_type_f32)] [(id, fma_type_f32)] attrs 0 (N.of_nat id)).

Definition awq_root_constants (info:awq_rewrite_info) : list normalized_instruction :=
  let full := (ari_W info / 128)%Z in
  [fma_constant (ari_tile_k_id info) NormalizedIndex 1024%Z;
   fma_constant (ari_full_tiles_id info) NormalizedIndex full] ++
  flat_map (fun l =>
    [fma_constant (ari_lane_k_id info l) NormalizedIndex (32 * Z.of_nat l)%Z;
     fma_constant (ari_lane_group_id info l) NormalizedIndex (Z.of_nat (l / 4));
     fma_constant (ari_zero_shift_id info l) fma_type_i32 (Z.of_nat (4 * (l / 4)))])
    (seq 0 32).

(** Build one 32-element lane fold at [chunk_op] with initial carry [carry_in],
    allocating fresh IDs inside [b .. b + 127]. Returns (instructions, result_id). *)
Definition awq_build_lane_fold (info:awq_rewrite_info) (chunk_op carry_in lane slot:nat)
  : list normalized_instruction * nat :=
  let b := ari_lane_block info slot in
  let tile_k := b + 0 in
  let lane_k := b + 1 in
  let zero_idx := b + 2 in
  let zero_word := b + 3 in
  let zp_sh := b + 4 in
  let zp := b + 5 in
  let zp32 := b + 6 in
  let neg_zp := b + 7 in
  let grp_base := b + 8 in
  let grp := b + 9 in
  let scale_idx := b + 10 in
  let scale16 := b + 11 in
  let scale := b + 12 in
  let res := b + 13 in
  let word_ind := b + 14 in
  let acc_in := b + 15 in
  let word_k := b + 16 in
  let k_id := b + 17 in
  let packed_k := b + 18 in
  let weight_idx := b + 19 in
  let packed := b + 20 in
  (* 8 unpacks: shifted = b+21+2*j, nibble = b+22+2*j (j=0..7) -> b+21..b+36 *)
  let sh (j:nat) := b + 21 + 2*j in
  let nib (j:nat) := b + 22 + 2*j in
  (* 8 sitofp: q = b+37+j (j=0..7) -> b+37..b+44 *)
  let q (j:nat) := b + 37 + j in
  (* 8 FMAs: diff=b+45+j, dq=b+53+j, off=b+61+j, idx=b+69+j, x16=b+77+j, x=b+85+j, sum=b+93+j *)
  let diff (j:nat) := b + 45 + j in
  let dq (j:nat) := b + 53 + j in
  let off (j:nat) := b + 61 + j in
  let idx (j:nat) := b + 69 + j in
  let x16 (j:nat) := b + 77 + j in
  let x (j:nat) := b + 85 + j in
  let sm (j:nat) := b + 93 + j in
  let unpack := flat_map (fun j =>
    [fma_binary "arith.shrui" [] fma_type_i32 (sh j) packed (nth j (ari_shifts info) 0);
     fma_binary "arith.andi" [] fma_type_i32 (nib j) (sh j) (ari_mask info)]) (seq 0 8) in
  let sitofps := map (fun j => awq_unary "arith.sitofp" (q j) (nib j) fma_type_i32 fma_type_f32) [0;4;1;5;2;6;3;7] in
  let fmas := flat_map (fun j =>
    let acc := match j with O => acc_in | S p => sm p end in
    let addr := match j with
      | O => []
      | S _ =>
          [fma_constant (off j) NormalizedIndex (Z.of_nat j);
           fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex (idx j) k_id (off j)]
      end in
    let xi := match j with O => k_id | S _ => idx j end in
    [fma_binary "arith.addf" (ari_fadd_attrs info) fma_type_f32 (diff j) (q j) neg_zp;
     fma_binary "arith.mulf" (ari_fmul_attrs info) fma_type_f32 (dq j) scale (diff j)] ++
    addr ++
    [awq_load (x16 j) (ari_activation info) (ari_activation_ty info) xi awq_type_f16;
     awq_unary "arith.extf" (x j) (x16 j) awq_type_f16 fma_type_f32;
     awq_fma_op (ari_fma_attrs info) (sm j) (dq j) (x j) acc]) (seq 0 8) in
  let inner_insns := [
    fma_binary "arith.muli" (ari_mul_attrs info) NormalizedIndex word_k word_ind (ari_eight info);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex k_id lane_k word_k;
    fma_binary "arith.divui" [] NormalizedIndex packed_k k_id (ari_eight info);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex weight_idx (ari_weight_base info) packed_k;
    awq_load packed (ari_qweight info) (ari_qweight_ty info) weight_idx fma_type_i32
  ] ++ unpack ++ sitofps ++ fmas in
  let inner_loop := NormalizedForInstruction
    (fma_primitive "scf.for"
      [(ari_zero info, NormalizedIndex); (ari_four info, NormalizedIndex); (ari_one info, NormalizedIndex);
       (carry_in, fma_type_f32)]
      [(res, fma_type_f32)] [] 1 (N.of_nat res))
    (NormalizedRegion (fma_block [(word_ind, NormalizedIndex); (acc_in, fma_type_f32)])
      (fma_chain_body inner_insns (fma_yield [(sm 7, fma_type_f32)]))) in
  let insns := [
    fma_binary "arith.muli" (ari_mul_attrs info) NormalizedIndex tile_k chunk_op (ari_tile_k_id info);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex lane_k tile_k (ari_lane_k_id info lane);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex zero_idx (ari_zero_base info) chunk_op;
    awq_load zero_word (ari_qzeros info) (ari_qzeros_ty info) zero_idx fma_type_i32;
    fma_binary "arith.shrui" [] fma_type_i32 zp_sh zero_word (ari_zero_shift_id info lane);
    fma_binary "arith.andi" [] fma_type_i32 zp zp_sh (ari_mask info);
    awq_unary "arith.sitofp" zp32 zp fma_type_i32 fma_type_f32;
    fma_binary "arith.mulf" (ari_fmul_attrs info) fma_type_f32 neg_zp zp32 (ari_neg_one info);
    fma_binary "arith.muli" (ari_mul_attrs info) NormalizedIndex grp_base chunk_op (ari_eight info);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex grp grp_base (ari_lane_group_id info lane);
    fma_binary "arith.addi" (ari_add_attrs info) NormalizedIndex scale_idx (ari_scale_base info) grp;
    awq_load scale16 (ari_scales info) (ari_scales_ty info) scale_idx awq_type_f16;
    awq_unary "arith.extf" scale scale16 awq_type_f16 fma_type_f32;
    inner_loop
  ] in
  (insns, res).

(** Descending 16, 8, 4, 2, 1 XOR join tree binding [root]. *)
Fixpoint awq_tree_levels (attrs:list (string*normalized_attribute)) (root fuel mask:nat) (prev:list nat) (next:nat)
  : list normalized_instruction :=
  match fuel with O => [] | S r =>
    if Nat.eqb mask 0 then [] else
    let names := map (fun l => if Nat.eqb mask 1 then root else next + l) (seq 0 mask) in
    map (fun l => fma_binary "arith.addf" attrs fma_type_f32 (nth l names 0)
                    (nth l prev 0) (nth (l + mask) prev 0)) (seq 0 mask) ++
    awq_tree_levels attrs root r (Nat.div2 mask) names (next + mask)
  end.

Definition awq_reassociated_fold (info:awq_rewrite_info) : list normalized_instruction :=
  let lanes := seq 0 32 in
  let main_parts := map (fun l => awq_build_lane_fold info (ari_chunk_id info) (ari_carry_id info l) l l) lanes in
  let main_insns := flat_map fst main_parts in
  let main_sums := map snd main_parts in
  let carries := map (ari_carry_id info) lanes in
  let partials := map (ari_partial_id info) lanes in
  let tile_loop := NormalizedForInstruction
    (fma_primitive "scf.for"
      ([(ari_zero info, NormalizedIndex); (ari_full_tiles_id info, NormalizedIndex); (ari_one info, NormalizedIndex)] ++
       fma_floats (repeat (ari_initial info) 32))
      (fma_floats partials) [] 1 (ari_fold_site info))
    (NormalizedRegion (fma_block ((ari_chunk_id info, NormalizedIndex) :: fma_floats carries))
      (fma_chain_body main_insns (fma_yield (fma_floats main_sums)))) in
  let tail_count := Z.to_nat ((ari_W info mod 128) / 4)%Z in
  let tail_parts := map (fun l => awq_build_lane_fold info (ari_full_tiles_id info) (ari_partial_id info l) l (32 + l))
                      (seq 0 tail_count) in
  let tail_insns := flat_map fst tail_parts in
  let final_ids := map snd tail_parts ++ skipn tail_count partials in
  let tree_insns := awq_tree_levels (ari_fadd_attrs info) (ari_fold_result info) 32 16 final_ids (ari_tree_base info) in
  tile_loop :: tail_insns ++ tree_insns.

(** ** Extract rewrite info from the normalized serial AWQ fold *)
Fixpoint awq_body_insns (body:normalized_body) : list normalized_instruction :=
  match body with
  | NormalizedDo i rest => i :: awq_body_insns rest
  | _ => []
  end.

Definition awq_extract_info (base:nat) (root_before:list normalized_instruction) (fold:fma_fold_syntax)
  : option awq_rewrite_info :=
  let insns := awq_body_insns (fold_body fold) in
  match fma_root_constant root_before (fold_upper fold), insns with
  | Some W,
    NormalizedPrimitiveInstruction p_k ::
    _ :: _ ::
    NormalizedPrimitiveInstruction p_zi ::
    NormalizedPrimitiveInstruction p_zw ::
    _ ::
    NormalizedPrimitiveInstruction p_zsi ::
    _ :: _ ::
    NormalizedPrimitiveInstruction p_zp ::
    _ ::
    NormalizedPrimitiveInstruction p_neg_zp ::
    NormalizedPrimitiveInstruction p_si ::
    NormalizedPrimitiveInstruction p_s16 ::
    _ ::
    NormalizedPrimitiveInstruction p_wi ::
    NormalizedPrimitiveInstruction p_packed ::
    rest =>
    if ((0 <? W) && (W mod 16 =? 0))%Z then
      match primitive_operands p_k, primitive_operands p_zi, primitive_operands p_zw,
            primitive_operands p_zsi, primitive_operands p_zp, primitive_operands p_neg_zp,
            primitive_operands p_si, primitive_operands p_s16, primitive_operands p_wi,
            primitive_operands p_packed with
      | [_; (eight_id, _)], [(zbase, _); _], [(qz, qz_ty); _],
        [_; (four_id, _)], [_; (mask_id, _)], [_; (neg_one_id, _)],
        [(sbase, _); _], [(sc, sc_ty); _], [(wbase, _); _], [(qw, qw_ty); _] =>
        let fix extract_shifts (k:nat) (xs:list normalized_instruction) : option (list nat * list normalized_instruction) :=
          match k, xs with
          | O, _ => Some ([], xs)
          | S r, NormalizedPrimitiveInstruction p_sh :: _ :: t =>
            match primitive_operands p_sh, extract_shifts r t with
            | [_; (sh_id, _)], Some (shs, rem) => Some (sh_id :: shs, rem)
            | _, _ => None end
          | _, _ => None end in
        match extract_shifts 8 rest with
        | Some (shifts, after_unpack) =>
          match skipn 8 after_unpack with
          | NormalizedPrimitiveInstruction p_diff0 ::
            NormalizedPrimitiveInstruction p_dq0 ::
            NormalizedPrimitiveInstruction p_x16_0 ::
            _ ::
            NormalizedPrimitiveInstruction p_sum0 :: _ =>
            match primitive_operands p_x16_0 with
            | [(act, act_ty); _] =>
              Some {|
                ari_base:=base; ari_W:=W;
                ari_zero:=fold_lower fold; ari_one:=fold_step fold;
                ari_four:=four_id; ari_eight:=eight_id;
                ari_initial:=fold_initial fold; ari_neg_one:=neg_one_id; ari_mask:=mask_id;
                ari_shifts:=shifts;
                ari_qweight:=qw; ari_qweight_ty:=qw_ty;
                ari_qzeros:=qz; ari_qzeros_ty:=qz_ty;
                ari_scales:=sc; ari_scales_ty:=sc_ty;
                ari_activation:=act; ari_activation_ty:=act_ty;
                ari_weight_base:=wbase; ari_zero_base:=zbase; ari_scale_base:=sbase;
                ari_fold_result:=fold_result fold;
                ari_fold_site:=primitive_static_site (fold_operation fold);
                ari_mul_attrs:=primitive_attributes p_k;
                ari_add_attrs:=primitive_attributes p_zi;
                ari_fadd_attrs:=primitive_attributes p_diff0;
                ari_fmul_attrs:=primitive_attributes p_dq0;
                ari_fma_attrs:=primitive_attributes p_sum0
              |}
            | _ => None end
          | _ => None end
        | None => None end
      | _, _, _, _, _, _, _, _, _, _ => None end
    else None
  | _, _ => None
  end.

Definition awq_reassociated_body (base:nat) (sites:list nat) (body:normalized_body) : option normalized_body :=
  match sites, fma_locate_fold sites body with
  | [root_site; outer_site; row_site], Some (root_before, fold) =>
    match awq_extract_info base root_before fold, fma_body_split root_site body with
    | Some info, Some (before, outer, after) =>
      let replacement := awq_reassociated_fold info in
      let edit_row b_r _ a_r := Some (fma_body_join b_r (fma_chain_body replacement a_r)) in
      let edit_outer b_o sel_o a_o :=
        match fma_replace_in_loop sel_o row_site edit_row with
        | Some next => Some (fma_body_join b_o (NormalizedDo next a_o))
        | None => None end in
      match fma_replace_in_loop outer outer_site edit_outer with
      | Some next => Some (fma_body_join (before ++ awq_root_constants info) (NormalizedDo next after))
      | None => None end
    | _, _ => None end
  | _, _ => None
  end.

Definition awq_reassociated_function (sites:list nat) (function:normalized_function) : option normalized_function :=
  match function_body function with
  | NormalizedRegion header body =>
    match awq_reassociated_body (normalized_rewrite_fresh_base function) sites body with
    | Some next =>
      Some {| function_operation:=function_operation function; function_symbol:=function_symbol function;
              function_parameters:=function_parameters function; function_returns:=function_returns function;
              function_workgroup:=function_workgroup function; function_private:=function_private function;
              function_attributes:=function_attributes function; function_region_count:=function_region_count function;
              function_extra_fields:=function_extra_fields function; function_operands:=function_operands function;
              function_results:=function_results function; function_body:=NormalizedRegion header next |}
    | None => None end
  end.

Definition awq_reassociated_source (sites:list nat) (source:normalized_module) : option normalized_module :=
  match module_items source with
  | [GpuModuleItem gpu] =>
    match gpu_module_functions gpu with
    | [function] =>
      match awq_reassociated_function sites function with
      | Some next =>
        Some {| module_header:=module_header source; module_symbol:=module_symbol source;
                module_attributes:=module_attributes source;
                module_items:=[GpuModuleItem {| gpu_module_header:=gpu_module_header gpu;
                  gpu_module_symbol:=gpu_module_symbol gpu;
                  gpu_module_attributes:=gpu_module_attributes gpu;
                  gpu_module_functions:=[next] |}] |}
      | None => None end
    | _ => None end
  | _ => None
  end.

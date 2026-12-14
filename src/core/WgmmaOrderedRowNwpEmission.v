(** * Verified [NestedWarpProgram] emission of [ordered_row_reduce] (#1701 G1/G3)

    Migrates [orp_row_native] of [core/WgmmaOrderedRowPlan.v] onto the
    checked [nested_warp_program] IR and [emit/NestedWarpProgramPrinter.v]:
    - G1: full-warp [WpxFull] [WpxF32] butterfly shuffles inside [scf.if %r_live]
      (lane reduction `[16; 8; 4; 2; 1]`) and inside [scf.if %r_warp0]
      (final ordered tree `[2^(depth-1) .. 1]`).
    - G3: checked [single_dynamic_smem_arena] of [4 * orp_logical plan] bytes
      with Form (b) [kcert.dynamic_smem_bytes].
    - Checked 4-lane [NormalizedVectorDo] loads for the GEMM matrix and extra
      row-read buffers. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions FloatingMode
  FloatingUnary FloatingOps FloatingSoftware StructuredIR NormalizedTypes NormalizedPrimitive
  NormalizedStructured NormalizedDeclarations WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding Memref OrderedTileGemm I32Subgroup.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf OrderedRowReduction GemmEpilogueTemplate.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpexchange Require Import NestedWarpBuilder.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter WgmmaWideGemmPrinter NestedWarpProgramPrinter.
From Kcert.Core Require Import WgmmaTmaRnePointwise WgmmaWidePointwiseFusion WgmmaStridedReductionFusion
  WgmmaOrderedRowPlan CtaRowReduceNwpEmission.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Section Build.
Variable plan : orp_plan.

Let base := orp_base plan.
Let reads := gr_reads base.
Let matrix_ty := nwb_mem_f32 (wwp_c_extent (gr_gemm base)).
Let result_ty := nwb_mem_f32 (Z.of_nat (orp_rows_cap plan)).
Let shared_id := (3 + List.length reads)%nat.
Let first_id := S shared_id.
Let shared_ty := nwb_smem_f32 (Z.of_nat (orp_logical plan)).

Let orp_nwp_arena : dynamic_smem_arena :=
  single_dynamic_smem_arena shared_id Store32 (Some Binary32) (Z.of_nat (orp_logical plan)).

Definition orp_nwp_params : list (nat * normalized_type) :=
  app [(0, matrix_ty); (1, result_ty); (2, nwb_idx)]
      (map (fun '(view, arg) => (arg, nwb_mem_f32 (Z.of_nat (gfw_view_words view)))) (orp_row_reads plan)).

Definition orp_nwp_lits (root : list structured_instruction) (body : list structured_instruction)
    : NWB (option (list (nat * nat))) :=
  nwb_foldM (fun oacc id =>
    match oacc with
    | None => nwb_ret None
    | Some acc =>
        match ge_root_literal root id with
        | Some word => v <- nwb_const_f32 word ;; nwb_ret (Some ((id, v) :: acc))
        | None => nwb_ret None
        end
    end) (Some []) (ge_epilogue_literals_in root body).

Definition orp_find (k : nat) (xs : list (nat * nat)) : option nat :=
  option_map snd (find (fun p => Nat.eqb (fst p) k) xs).

Definition orp_nwp_scalar (lits : list (nat * nat)) (body : list structured_instruction)
    (input dot : nat) (loaded_views : list (nat * nat)) (result : nat)
    : NWB (option nat) :=
  oenv <- nwb_foldM (fun oenv instr =>
    match oenv with
    | None => nwb_ret None
    | Some env =>
        let resolve id :=
          if Nat.eqb id input then Some dot
          else match orp_find id env with
               | Some v => Some v
               | None => orp_find id lits
               end in
        match instr with
        | FloatingInstruction id op args =>
            match fold_right (fun a acc =>
                    match resolve a, acc with Some v, Some vs => Some (v :: vs) | _, _ => None end)
                    (Some []) args with
            | Some rargs =>
                match rr_nwp_apply_op op rargs with
                | Some m => v <- m ;; nwb_ret (Some ((id, v) :: env))
                | None => nwb_ret None
                end
            | None => nwb_ret None
            end
        | LoadInstruction id view _ =>
            match orp_find view loaded_views with
            | Some v => nwb_ret (Some ((id, v) :: env))
            | None => nwb_ret None
            end
        | _ => nwb_ret None
        end
    end) (Some []) body ;;
  match oenv with
  | None => nwb_ret None
  | Some env =>
      if Nat.eqb result input then nwb_ret (Some dot)
      else match orp_find result env with
           | Some v => nwb_ret (Some v)
           | None => nwb_ret (orp_find result lits)
           end
  end.

Definition orp_nwp_butterfly (sc : nwb_shfl_consts) (offsets : list nat) (val : nat) : NWB nat :=
  nwb_foldM (fun acc dist =>
    peer <- nwb_shfl_bfly sc WpxF32 acc dist ;;
    nwb_f32_bin "arith.addf" acc peer) val offsets.

Definition orp_nwp_trip (leaf_lits : list (nat * nat)) (rbase col : nat)
    (carries : list nat) (trip : nat) : NWB (option (list nat)) :=
  let leaf := gr_leaf base in
  let lbody := sr_instructions leaf in
  coff <- nwb_const_idx (Z.of_nat (gr_leaves base * trip)) ;;
  tcol <- nwb_idx_bin "arith.addi" col coff ;;
  tidx <- nwb_idx_bin "arith.addi" rbase tcol ;;
  mvs <- nwb_vec_load4 0 matrix_ty tidx ;;
  let '(m0, m1, m2, m3) := mvs in
  let mlist := [m0; m1; m2; m3] in
  rreads <- nwb_mapM (fun '(view, arg) =>
    let vty := nwb_mem_f32 (Z.of_nat (gfw_view_words view)) in
    vs <- nwb_vec_load4 arg vty tcol ;;
    let '(v0, v1, v2, v3) := vs in
    nwb_ret (gfw_view_id view, [v0; v1; v2; v3])) (orp_row_reads plan) ;;
  nwb_foldM (fun oacc e =>
    match oacc with
    | None => nwb_ret None
    | Some accs =>
        let dot := nth e mlist 0 in
        let carry := nth e carries 0 in
        let lviews := map (fun '(vid, vs) => (vid, nth e vs 0)) rreads in
        oval <- orp_nwp_scalar leaf_lits lbody (sr_dot leaf) dot lviews (sr_value leaf) ;;
        match oval with
        | Some v =>
            nxt <- nwb_f32_bin "arith.addf" carry v ;;
            nwb_ret (Some (app accs [nxt]))
        | None => nwb_ret None
        end
    end) (Some []) [0; 1; 2; 3].

Definition orp_nwp_lane_tile (sc : nwb_shfl_consts) (leaf_lits : list (nat * nat))
    (rbase r_warp r_lane4 r_lane0 r_c128 rz : nat) (batch : nat) : NWB bool :=
  boff <- nwb_const_idx (Z.of_nat (batch * orp_physical plan)) ;;
  warp <- nwb_idx_bin "arith.addi" r_warp boff ;;
  logical <- nwb_idx_bin "arith.muli" warp r_c128 ;;
  col <- nwb_idx_bin "arith.addi" logical r_lane4 ;;
  ocarries <- nwb_foldM (fun oc trip =>
    match oc with
    | None => nwb_ret None
    | Some cs => orp_nwp_trip leaf_lits rbase col cs trip
    end) (Some [rz; rz; rz; rz]) (seq 0 (gr_steps base)) ;;
  match ocarries with
  | None => nwb_ret false
  | Some cs =>
      s0 <- nwb_f32_bin "arith.addf" rz (nth 0 cs rz) ;;
      s1 <- nwb_f32_bin "arith.addf" s0 (nth 1 cs rz) ;;
      s2 <- nwb_f32_bin "arith.addf" s1 (nth 2 cs rz) ;;
      s3 <- nwb_f32_bin "arith.addf" s2 (nth 3 cs rz) ;;
      res <- orp_nwp_butterfly sc subgroup_offsets s3 ;;
      nwb_if_void r_lane0 (nwb_store res nwb_f32 shared_id shared_ty warp) (nwb_ret tt) ;;;
      nwb_ret true
  end.

Definition orp_nwp_build_body : NWB bool :=
  let leaf := gr_leaf base in
  let final := orp_final plan in
  let lroot := wf_root (sr_syntax leaf) in
  let froot := sl_prefix (orr_loop final) in
  let lbody := sr_instructions leaf in
  let fbody := orr_final_body final in
  sc <- nwb_init_shfl_consts WpxFull subgroup_offsets ;;
  oll <- orp_nwp_lits lroot lbody ;;
  ofl <- orp_nwp_lits froot fbody ;;
  match oll, ofl with
  | Some leaf_lits, Some final_lits =>
      r0 <- nwb_const_idx 0%Z ;;
      r4 <- nwb_const_idx 4%Z ;;
      r32 <- nwb_const_idx 32%Z ;;
      r_c128 <- nwb_const_idx 128%Z ;;
      r_cN <- nwb_const_idx (Z.of_nat (gt_columns (wwp_shape (gr_gemm base)))) ;;
      r_logical <- nwb_const_idx (Z.of_nat (orp_logical plan)) ;;
      rz <- nwb_const_f32 0%Z ;;
      r_row <- nwb_block_id ;;
      r_live <- nwb_cmpi ULt nwb_idx r_row 2 ;;
      p_live <- nwb_subregion (
        r_tid <- nwb_thread_id ;;
        rbase <- nwb_idx_bin "arith.muli" r_row r_cN ;;
        r_warp <- nwb_idx_bin "arith.divui" r_tid r32 ;;
        r_lane <- nwb_idx_bin "arith.remui" r_tid r32 ;;
        r_lane4 <- nwb_idx_bin "arith.muli" r_lane r4 ;;
        r_lane0 <- nwb_cmpi Eq nwb_idx r_lane r0 ;;
        ok_tiles <- nwb_foldM (fun ok b =>
          if negb ok then nwb_ret false
          else orp_nwp_lane_tile sc leaf_lits rbase r_warp r_lane4 r_lane0 r_c128 rz b)
          true (seq 0 (orp_logical plan / orp_physical plan)) ;;
        nwb_barrier ;;;
        r_warp0 <- nwb_cmpi Eq nwb_idx r_warp r0 ;;
        p_w0 <- nwb_subregion (
          r_warpidx <- nwb_idx_bin "arith.remui" r_lane r_logical ;;
          r_warpword <- nwb_load shared_id shared_ty nwb_f32 r_warpidx ;;
          total <- orp_nwp_butterfly sc (orr_tree_offsets (orp_depth plan)) r_warpword ;;
          p_l0 <- nwb_subregion (
            oval <- orp_nwp_scalar final_lits fbody (orr_final_root final) total [] (sl_value (orr_loop final)) ;;
            match oval with
            | Some v => nwb_store v nwb_f32 1 result_ty r_row ;;; nwb_ret true
            | None => nwb_ret false
            end) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
          p_l0_no <- nwb_subregion (nwb_ret tt) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
          nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(r_lane0, nwb_i1)] [] [] 2) (snd p_l0) (snd p_l0_no)) ;;;
          nwb_ret (fst p_l0)
        ) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
        p_w0_no <- nwb_subregion (nwb_ret tt) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
        nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(r_warp0, nwb_i1)] [] [] 2) (snd p_w0) (snd p_w0_no)) ;;;
        nwb_ret (ok_tiles && fst p_w0)
      ) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
      p_live_no <- nwb_subregion (nwb_ret tt) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
      nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(r_live, nwb_i1)] [] [] 2) (snd p_live) (snd p_live_no)) ;;;
      nwb_ret (fst p_live)
  | _, _ => nwb_ret false
  end.

Definition orp_nwp_program_opt : option nested_warp_program :=
  let '(ok, st) := orp_nwp_build_body (nwb_init first_id) in
  if ok then
    let body := nwb_finalize (nwb_rev_items st) (nwb_prim "gpu.return" [] [] [] 0) in
    let params := orp_nwp_params in
    let fn := {| function_operation := "gpu.func";
                 function_symbol := orp_row_entry;
                 function_parameters := params;
                 function_returns := [];
                 function_workgroup := [];
                 function_private := [];
                 function_attributes := [("gpu.kernel", UnitDeclaration);
                                         ("known_block_size", I32DimensionsDeclaration [Z.of_nat (32 * orp_physical plan); 1%Z; 1%Z]);
                                         ("known_grid_size", I32DimensionsDeclaration [Z.of_nat (orp_rows_cap plan); 1%Z; 1%Z])];
                 function_region_count := 1;
                 function_extra_fields := [];
                 function_operands := [];
                 function_results := [];
                 function_body := NormalizedRegion
                   {| normalized_block_count := 1;
                      normalized_block_arguments := params;
                      normalized_region_attributes := [] |} body |} in
    let modu := {| module_header := nwb_env_hdr "builtin.module";
                   module_symbol := None;
                   module_attributes := [("gpu.container_module", UnitDeclaration)];
                   module_items := [GpuModuleItem
                     {| gpu_module_header := nwb_env_hdr "gpu.module";
                        gpu_module_symbol := "device";
                        gpu_module_attributes := [];
                        gpu_module_functions := [fn] |}] |} in
    Some {| nwp_shell := modu;
            nwp_exchanges := rev (nwb_rev_exchanges st);
            nwp_dynamic_smem := orp_nwp_arena |}
  else None.

End Build.

Definition orp_row_nwp_flags (plan : orp_plan) : list bool :=
  app [false; true; false] (map (fun _ => false) (gr_reads (orp_base plan))).

Local Strategy opaque [orp_nwp_program_opt].

Definition orp_row_nwp_align_prefix (plan : orp_plan) : string :=
  let ps := orp_nwp_params plan in
  match native_alignment_plan 0 ps
          (map (fun p => match snd p with NormalizedFloatingMemref _ _ _ _ => Some 16%Z | _ => None end) ps) with
  | Some sites => native_alignment_plan_text sites
  | None => ""
  end.

Definition orp_row_nwp_emit_from (target : baseline_target) (plan : orp_plan)
    (oprog : option nested_warp_program) : option string :=
  match oprog with
  | Some prog =>
      nwp_print_module 64%Z
        (baseline_vector_transport (selected_contract target))
        true (orp_row_nwp_flags plan) (orp_row_nwp_align_prefix plan) prog
  | None => None
  end.

Definition orp_row_nwp_emit (target : baseline_target) (plan : orp_plan) : option string :=
  orp_row_nwp_emit_from target plan (orp_nwp_program_opt plan).

Lemma orp_row_nwp_emit_from_sound : forall target plan oprog text,
  orp_row_nwp_emit_from target plan oprog = Some text ->
  exists prog,
    oprog = Some prog /\
    nwp_checkb prog = true /\
    exists typed decoded,
      nwp_typing_module prog = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded /\
      NoDup (normalized_macro_module_bases typed) /\
      normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros target plan [prog|] text H; [|discriminate].
  exists prog; split; [reflexivity | eapply nwp_print_module_sound; exact H].
Qed.

Theorem orp_row_nwp_emit_sound : forall target plan text,
  orp_row_nwp_emit target plan = Some text ->
  exists prog,
    orp_nwp_program_opt plan = Some prog /\
    nwp_checkb prog = true /\
    exists typed decoded,
      nwp_typing_module prog = Some typed /\
      decode_normalized_module Index64 typed = Some decoded /\
      normalized_module_corresponds Index64 typed decoded /\
      NoDup (normalized_macro_module_bases typed) /\
      normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros target plan text H.
  exact (orp_row_nwp_emit_from_sound target plan (orp_nwp_program_opt plan) text H).
Qed.

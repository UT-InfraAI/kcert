(** * The 2-CTA Cluster Direct-RNE & Strided-Reduction [wgmma] Composite Printer (KCert #1702 / Wave 3 Slice 4)

    Gated composite printer wrapping [WgmmaClusterRneComposite.wcr_kernel] and
    [WgmmaClusterRneComposite.wcr_gate_sound] (which proves
    [cluster_wf /\ cluster_safe /\ cluster_phased_mc /\ phase-soundness] via
    [AsyncWgmmaClusterKernel.cldk_gate_sound] and [ClusterDirectKnowFinal.cld_program_sound]).

    Covers:
    - All 2-CTA clustered [WgmmaTmaRnePointwise] ([wide_tma_rne]) schedules (wide/narrow,
      row-cluster/column-cluster/half-rows, 3-/4-/6-stage rings, optional TMA bulk store,
      optional column-first raster, full scalar/hardware/software epilogues);
    - All [WgmmaStridedReductionFusion] ([fused_leaf]) schedules (multi-step strided reduction
      with vectorized [LDS.128]/[STS.128] consumer-private carry buffers).

    Also exports the shared [gf_tail]/[sr_leaf] -> [wcr_epilogue] translators and symmetric
    split-A/split-B cluster tensor-map builder [wcrc_tma_maps]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingBits FloatingCompute FloatingSoftware
  FloatingHardware NormalizedTypes NormalizedPrimitive StructuredIR.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm WgmmaTf32Contraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe GemmEpilogueTemplate GemmFlatTail StridedReductionLeaf.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt PhasedRingDef AsyncWgmmaPhasedKernel
  ClusterLower ClusterPhaseSoundMc ClusterDirectDef AsyncWgmmaClusterKernel
  WgmmaRnaDirectComposite WgmmaClusterRneComposite.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter WgmmaRnaDirectCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Symmetric 2-CTA cluster TMA tensor maps *)

Definition wcrc_set_box_depth (d : nat) (m : wg_tma_map) : wg_tma_map :=
  {| wgm_operand := wgm_operand m;
     wgm_view := wgm_view m;
     wgm_inner := wgm_inner m;
     wgm_outer := wgm_outer m;
     wgm_stride := wgm_stride m;
     wgm_box_inner := wgm_box_inner m;
     wgm_box_outer := wgm_box_outer m;
     wgm_stage_word := wgm_stage_word m;
     wgm_swizzle := wgm_swizzle m;
     wgm_plane_stride := wgm_plane_stride m;
     wgm_batches := wgm_batches m;
     wgm_batch_stride := wgm_batch_stride m;
     wgm_box_depth := d |}.

Definition wcrc_tma_maps (plan : ww_print_plan) (half_rows col_cluster store : bool) : list wg_tma_map :=
  let a_depth := if half_rows || col_cluster then 64%nat else 128%nat in
  let b_depth := if col_cluster then wd_width plan else (wd_width plan / 2)%nat in
  match wd_tma_maps_with plan false store true with
  | ma :: mb :: rest => wcrc_set_box_depth a_depth ma :: wcrc_set_box_depth b_depth mb :: rest
  | ms => ms
  end.

(** ** General epilogue translators ([gf_tail] / [sr_leaf] -> [wcr_epilogue]) *)

Definition wcrc_translate_instr (view_arg : nat -> option nat) (instr : structured_instruction)
    : option (list wcr_epi_op) :=
  match instr with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a; b] =>
      Some [WcrEpiBin id (wrdc_binary_name op) a b]
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c] =>
      Some [WcrEpiFma id a b c]
  | FloatingInstruction id (FloatCompare Binary32 pred) [a; b] =>
      Some [WcrEpiCmp id pred a b]
  | FloatingInstruction id (FloatSelect Binary32) [k; a; b] =>
      Some [WcrEpiSel id k a b]
  | FloatingInstruction id (FloatSoftwareUnary alg) [a] =>
      Some [WcrEpiSoft id alg a]
  | FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a] =>
      Some [WcrEpiHwExp id a]
  | FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary inst)) [a] =>
      Some [WcrEpiHwHopper id inst a]
  | FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a; b] =>
      Some [WcrEpiHwDiv id a b]
  | LoadInstruction id view [pos] =>
      match view_arg view with
      | Some arg_id => Some [WcrEpiLoad id arg_id pos]
      | None => None
      end
  | ScalarInstruction _ _ _ => Some []
  | _ => None
  end.

Definition wcrc_epi_of_tail (first_view : nat) (reads : list (nat * Z)) (tail : gf_tail)
    : option wcr_epilogue :=
  let lp := gf_loop tail in
  let root := sl_prefix lp in
  let ops := gf_instructions tail in
  let bound := combine reads (seq first_view (List.length reads)) in
  let view_arg (vid : nat) : option nat :=
    option_map snd (find (fun it => Nat.eqb (fst (fst it)) vid) bound) in
  let views := map (fun '((_, ext), arg_id) => (arg_id, (wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))) bound in
  let col_id := match gf_column tail with Some col => col | None => sl_lower lp end in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ge_root_literal root id))
                                (ge_epilogue_literals_in root ops)),
        normalized_options (map (wcrc_translate_instr view_arg) ops) with
  | Some lits, Some trans =>
      Some (mk_wcr_epilogue (gf_dot tail) (sl_lower lp) col_id [sl_induction lp] (sl_value lp)
              lits views (List.concat trans))
  | _, _ => None
  end.

Definition wcrc_epi_of_leaf (first_view : nat) (reads : list (nat * Z)) (leaf : sr_leaf)
    : option wcr_epilogue :=
  let root := wf_root (sr_syntax leaf) in
  let ops := sr_instructions leaf in
  let bound := combine reads (seq first_view (List.length reads)) in
  let view_arg (vid : nat) : option nat :=
    option_map snd (find (fun it => Nat.eqb (fst (fst it)) vid) bound) in
  let views := map (fun '((_, ext), arg_id) => (arg_id, (wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))) bound in
  let col_id := match sr_column leaf with Some col => col | None => sr_dot leaf end in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ge_root_literal root id))
                                (ge_epilogue_literals_in root ops)),
        normalized_options (map (wcrc_translate_instr view_arg) ops) with
  | Some lits, Some trans =>
      Some (mk_wcr_epilogue (sr_dot leaf) (sr_dot leaf) col_id [] (sr_value leaf)
              lits views (List.concat trans))
  | _, _ => None
  end.

(** ** Configuration builders *)

Definition wcrc_cfg_of_tma_rne (plan : ww_print_plan) (use_store col_first six_stage : bool)
    (reads : list (nat * Z)) (tail : gf_tail) : option wcrc :=
  let shape := wwp_shape plan in
  let narrow := wwp_narrow plan in
  let width := if narrow then 128%nat else 256%nat in
  let half_rows := wd_half_rows plan in
  let col_cluster := negb half_rows && wd_cluster_columns plan in
  let use_store := negb six_stage && negb half_rows && use_store in
  let mask_ok := match gt_mask shape with GtMaskNone => true | _ => false end in
  let col_div := if col_cluster then (2 * width)%nat else width in
  let chunks := (gt_pitch shape / 32)%nat in
  if mask_ok && negb (wd_ring64 plan) && negb (ww_n64 plan) &&
     (negb six_stage || (narrow && negb half_rows && negb use_store)) &&
     Nat.ltb 0 (gt_rows_cap shape) &&
     Nat.ltb 0 (gt_columns shape) && Nat.eqb (gt_columns shape mod col_div) 0 &&
     Nat.ltb 0 (gt_pitch shape) && Nat.eqb (gt_pitch shape mod 32) 0 &&
     Nat.ltb 0 chunks &&
     Nat.ltb 0 (wwp_grid plan) && Nat.eqb (wwp_grid plan mod 2) 0 &&
     (0 <? wwp_a_extent plan)%Z && (0 <? wwp_b_extent plan)%Z && (0 <? wwp_c_extent plan)%Z then
    let bound_reads :=
      map (fun '((_, ext), arg_id) => (arg_id, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
          (combine reads (seq 5%nat (List.length reads))) in
    match wcrc_epi_of_tail 5%nat reads tail with
    | Some epi =>
        Some (mk_wcrc narrow half_rows col_cluster six_stage use_store col_first None
                (gt_rows_cap shape) (gt_columns shape) (gt_pitch shape) (wwp_grid plan)
                (wrdc_f32_memref_ty (wwp_a_extent plan))
                (wrdc_f32_memref_ty (wwp_b_extent plan))
                (wrdc_f32_memref_ty (wwp_c_extent plan))
                (wrdc_f32_memref_text (wwp_a_extent plan))
                (wrdc_f32_memref_text (wwp_b_extent plan))
                (wrdc_f32_memref_text (wwp_c_extent plan))
                bound_reads (Some epi))
    | None => None
    end
  else None.

Definition wcrc_cfg_of_strided_red (wide : ww_print_plan) (leaves steps out_extent : nat)
    (reads : list (nat * Z)) (leaf : sr_leaf) : option wcrc :=
  let shape := wwp_shape wide in
  let chunks := (gt_pitch shape / 32)%nat in
  let mask_ok := match gt_mask shape with GtMaskNone => true | _ => false end in
  if mask_ok && wwp_narrow wide && negb (wd_cluster_columns wide) &&
     Nat.ltb 0 (gt_rows_cap shape) &&
     Nat.ltb 0 leaves && Nat.eqb (leaves mod 128) 0 &&
     Nat.ltb 0 steps && Nat.eqb (gt_columns shape) (leaves * steps)%nat &&
     Nat.ltb 0 (gt_pitch shape) && Nat.eqb (gt_pitch shape mod 32) 0 &&
     Nat.ltb 0 chunks &&
     Nat.ltb 0 (wwp_grid wide) && Nat.eqb (wwp_grid wide mod 2) 0 &&
     (0 <? wwp_a_extent wide)%Z && (0 <? wwp_b_extent wide)%Z && Nat.ltb 0 out_extent then
    let bound_reads :=
      map (fun '((_, ext), arg_id) => (arg_id, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
          (combine reads (seq 5%nat (List.length reads))) in
    match wcrc_epi_of_leaf 5%nat reads leaf with
    | Some epi =>
        Some (mk_wcrc true false false false false false (Some (leaves, steps))
                (gt_rows_cap shape) (gt_columns shape) (gt_pitch shape) (wwp_grid wide)
                (wrdc_f32_memref_ty (wwp_a_extent wide))
                (wrdc_f32_memref_ty (wwp_b_extent wide))
                (wrdc_f32_memref_ty (Z.of_nat out_extent))
                (wrdc_f32_memref_text (wwp_a_extent wide))
                (wrdc_f32_memref_text (wwp_b_extent wide))
                (wrdc_f32_memref_text (Z.of_nat out_extent))
                bound_reads (Some epi))
    | None => None
    end
  else None.

(** ** Gate, body, module, and soundness theorems *)

Definition wcrc_gateb (c : wcrc) (k : cldkernel) : bool :=
  let prog := wcr_prog c k in
  wcr_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcrc_gateb_sound : forall c k,
  wcrc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C k) /\
    cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) /\
    cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) /\
    exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) tr /\
      forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C k) t ->
        (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C k r) (tm_pc t r i) = Some a ->
        lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
        match a with
        | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
        | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
        end.
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcrc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcr_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcrc_body (c : wcrc) (k : cldkernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wcr_plan c))) ++
  wcr_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wcrc_module (entry : string) (c : wcrc) (body : string) : string :=
  let block := (128 * (S (wcr_n_cons c)))%nat in
  let args := map (fun nt => fst nt ++ ": " ++ snd nt) (wcr_sig c) in
  "module {" ++ normalized_newline ++
  "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ entry ++ "(" ++ normalized_join ", " args ++ ") kernel attributes {" ++
  "known_block_size = array<i32: " ++ nvvm_nat block ++ ", 1, 1>, known_grid_size = array<i32: " ++
  nvvm_nat (wcr_grid c) ++ ", 1, 1>, nvvm.cluster_dim = array<i32: 2, 1, 1>} {" ++ normalized_newline ++
  body ++
  "    }" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

Definition wcrc_emit_cfg (entry : string) (cfg_opt : option wcrc) : option string :=
  match cfg_opt with
  | Some c =>
      let k := wcr_kernel c in
      if wcrc_gateb c k then Some (wcrc_module entry c (wcrc_body c k))
      else None
  | None => None
  end.

Definition wcrc_emit_tma_rne (entry : string) (plan : ww_print_plan)
    (store col_first six_stage : bool) (reads : list (nat * Z)) (tail : gf_tail) : option string :=
  wcrc_emit_cfg entry (wcrc_cfg_of_tma_rne plan store col_first six_stage reads tail).

Definition wcrc_emit_strided_red (entry : string) (wide : ww_print_plan)
    (leaves steps out_extent : nat) (reads : list (nat * Z)) (leaf : sr_leaf) : option string :=
  wcrc_emit_cfg entry (wcrc_cfg_of_strided_red wide leaves steps out_extent reads leaf).

Theorem wcrc_emit_cfg_proved : forall entry cfg_opt out,
  wcrc_emit_cfg entry cfg_opt = Some out ->
  exists c,
    cfg_opt = Some c /\
    wcrc_gateb c (wcr_kernel c) = true /\
    out = wcrc_module entry c (wcrc_body c (wcr_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C (wcr_kernel c)) /\
      cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) tr /\
        forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C (wcr_kernel c)) t ->
          (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C (wcr_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros entry cfg_opt out H. unfold wcrc_emit_cfg in H.
  destruct cfg_opt as [c|]; [|discriminate].
  destruct (wcrc_gateb c (wcr_kernel c)) eqn:Gate; [|discriminate].
  injection H as <-.
  exists c; split; [reflexivity|]; split; [exact Gate|]; split; [reflexivity|].
  exact (wcrc_gateb_sound c (wcr_kernel c) Gate).
Qed.

Theorem wcrc_emit_tma_rne_proved : forall entry plan store col_first six_stage reads tail out,
  wcrc_emit_tma_rne entry plan store col_first six_stage reads tail = Some out ->
  exists c,
    wcrc_cfg_of_tma_rne plan store col_first six_stage reads tail = Some c /\
    wcrc_gateb c (wcr_kernel c) = true /\
    out = wcrc_module entry c (wcrc_body c (wcr_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C (wcr_kernel c)) /\
      cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) tr /\
        forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C (wcr_kernel c)) t ->
          (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C (wcr_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof. intros; exact (wcrc_emit_cfg_proved _ _ _ H). Qed.

Theorem wcrc_emit_strided_red_proved : forall entry wide leaves steps out_extent reads leaf out,
  wcrc_emit_strided_red entry wide leaves steps out_extent reads leaf = Some out ->
  exists c,
    wcrc_cfg_of_strided_red wide leaves steps out_extent reads leaf = Some c /\
    wcrc_gateb c (wcr_kernel c) = true /\
    out = wcrc_module entry c (wcrc_body c (wcr_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C (wcr_kernel c)) /\
      cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) /\
      exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C (wcr_kernel c)) tr /\
        forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C (wcr_kernel c)) t ->
          (i < cld_threads r)%nat -> nth_error (wcr_trace c bo tc T C (wcr_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof. intros; exact (wcrc_emit_cfg_proved _ _ _ H). Qed.

(** ** 1-CTA unclustered [wide_tma_rne] ([local_tma = true]) via [WgmmaRnaDirectComposite] *)

Definition wcrc_wrd_epi_of_tail (first_view : nat) (reads : list (nat * Z)) (tail : gf_tail)
    : option wrd_epilogue :=
  let lp := gf_loop tail in
  let root := sl_prefix lp in
  let ops := gf_instructions tail in
  let bound := combine reads (seq first_view (List.length reads)) in
  let view_arg (vid : nat) : option nat :=
    option_map snd (find (fun it => Nat.eqb (fst (fst it)) vid) bound) in
  let views := map (fun '((_, ext), arg_id) => (arg_id, (wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))) bound in
  let col_id := match gf_column tail with Some col => col | None => sl_lower lp end in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ge_root_literal root id))
                                (ge_epilogue_literals_in root ops)),
        normalized_options (map (wrdc_translate_instr view_arg) ops) with
  | Some lits, Some trans =>
      Some (mk_wrd_epilogue (gf_dot tail) (sl_lower lp) col_id [sl_induction lp] (sl_value lp)
              lits views (List.concat trans))
  | _, _ => None
  end.

Definition wcrc_cfg_of_tma_rne_local (plan : ww_print_plan) (reads : list (nat * Z)) (tail : gf_tail)
    : option wrdc :=
  let shape := wwp_shape plan in
  let narrow := wwp_narrow plan in
  let width := if narrow then 128%nat else 256%nat in
  let chunks := (gt_pitch shape / 32)%nat in
  let mask_ok := match gt_mask shape with GtMaskNone => true | _ => false end in
  if mask_ok && negb (wd_ring64 plan) && negb (ww_n64 plan) &&
     Nat.ltb 0 (gt_rows_cap shape) &&
     Nat.ltb 0 (gt_columns shape) && Nat.eqb (gt_columns shape mod width) 0 &&
     Nat.ltb 0 (gt_pitch shape) && Nat.eqb (gt_pitch shape mod 32) 0 &&
     Nat.ltb 0 chunks &&
     (0 <? wwp_a_extent plan)%Z && (0 <? wwp_b_extent plan)%Z && (0 <? wwp_c_extent plan)%Z then
    let bound_reads :=
      map (fun '((_, ext), arg_id) => (arg_id, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
          (combine reads (seq 5%nat (List.length reads))) in
    match wcrc_wrd_epi_of_tail 5%nat reads tail with
    | Some epi =>
        Some (mk_wrdc false narrow false (wd_half_rows plan) false (wd_rne_stores plan false) false false
                (gt_batch_rows (gt_operands shape)) 0%nat None
                (gt_rows_cap shape) (gt_columns shape) (gt_pitch shape) (wwp_grid plan)
                (wrdc_f32_memref_ty (wwp_a_extent plan))
                (wrdc_f32_memref_ty (wwp_b_extent plan))
                (wrdc_f32_memref_ty (wwp_c_extent plan))
                (wrdc_f32_memref_text (wwp_a_extent plan))
                (wrdc_f32_memref_text (wwp_b_extent plan))
                (wrdc_f32_memref_text (wwp_c_extent plan))
                bound_reads (Some epi))
    | None => None
    end
  else None.

Definition wcrc_emit_tma_rne_local (entry : string) (plan : ww_print_plan)
    (reads : list (nat * Z)) (tail : gf_tail) : option string :=
  match wcrc_cfg_of_tma_rne_local plan reads tail with
  | Some c =>
      let k := wrd_kernel c in
      if wrdc_gateb c k then
        let block := (128 * wrd_n_cons c + wrd_prod_threads)%nat in
        Some (wrdc_module entry (wrd_grid c) 1%nat block c (wrdc_body c k))
      else None
  | None => None
  end.

Theorem wcrc_emit_tma_rne_local_proved : forall entry plan reads tail out,
  wcrc_emit_tma_rne_local entry plan reads tail = Some out ->
  exists c,
    wcrc_cfg_of_tma_rne_local plan reads tail = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module entry (wrd_grid c) 1%nat (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros entry plan reads tail out H; unfold wcrc_emit_tma_rne_local in H.
  destruct (wcrc_cfg_of_tma_rne_local plan reads tail) as [c|]; [|discriminate].
  destruct (wrdc_gateb c (wrd_kernel c)) eqn:Gate; [|discriminate].
  injection H as <-; exists c; split; [reflexivity|]; split; [exact Gate|]; split; [reflexivity|].
  exact (wrdc_gateb_sound c (wrd_kernel c) Gate).
Qed.

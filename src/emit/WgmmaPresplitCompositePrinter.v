(** * Async-sync-proved Hopper S3 pre-split TF32 [wgmma] composite printers (KCert #1706 Wave 3 Slice 3b)

    Gated composite printers wrapping [WgmmaPresplitComposite.wpc_kernel] and
    [WgmmaPresplitComposite.wpic_kernel] with [AsyncWgmmaPhasedExt.pckx_gate_sound]
    (proving [bridge_safe /\ thread_phased] via [PhasedKnow.pc_program_sound]):
    - [wpc_function_text]: plain pre-split ([WgmmaPresplitGemmPrinter.wp_print_function]);
    - [wpe_composite_text]: pre-split with fused scalar epilogue ([WgmmaPresplitEpiloguePrinter.wpe_print_function]);
    - [wpic_function_text]: in-kernel pre-split 1c / 2c / 2c-r0 ([WgmmaPresplitGemmPrinter.wpi_print_function]).

    Legacy printers remain intact as fallback when any gate check refuses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingBits FloatingCompute FloatingSoftware
  FloatingHardware NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm PresplitTf32Gemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt PhasedRingDef AsyncWgmmaPhasedKernel
  AsyncWgmmaPhasedExt WgmmaConvComposite WgmmaPresplitComposite.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter TargetMacroPrinter Tf32ConvPlan WgmmaPresplitGemmPrinter WgmmaPresplitEpiloguePrinter WgmmaConvCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Presplit epilogue translation ([wpe_print_plan] -> [wcc_epilogue]) *)

Definition wpe_epi_of_plan (plan : wpe_print_plan) : option wcc_epilogue :=
  let ops := wpep_epilogue plan in
  let root := wpep_root plan in
  let views := wpep_views plan in
  let view_infos := map (fun '(vid, ext) => (vid, (wcc_f32_memref_ty ext, wcc_f32_memref_text ext))) views in
  let lit_ids := nodup Nat.eq_dec (filter (ep_literalb root)
    (flat_map (fun instr => match instr with FloatingInstruction _ _ operands => operands | _ => [] end) ops)) in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ep_root_literal root id)) lit_ids),
        normalized_options (map (wcc_translate_instr views) ops),
        ep_tail_value ops with
  | Some lits, Some trans, Some stored =>
      Some (mk_wcc_epilogue
              (wpep_dot plan) (wpep_row plan) (wpep_column plan) (wpep_column plan)
              (tqe_output_indices ops) stored lits view_infos (List.concat trans))
  | _, _, _ => None
  end.

(** ** 1. Plain pre-split and fused-epilogue pre-split composite ([wpc_kernel]) *)

Definition wpc_cfg_of (plan : wp_print_plan) (pairs : bool) (epi : option wcc_epilogue)
    (header : normalized_block_header) : option wpc_cfg :=
  let gs := wpp_shape plan in
  let n := gps_columns gs in
  let kp := gps_pitch gs in
  let grid := wpp_grid plan in
  if (0 <? n)%nat && (0 <? kp)%nat && (0 <? grid)%nat &&
     (0 <? wpp_a_extent plan)%Z && (0 <? wpp_b_extent plan)%Z && (0 <? wpp_c_extent plan)%Z then
    match wcc_header_sig header with
    | Some (max_id, base_sig) =>
        let tma := S max_id in
        let tmb := S tma in
        let grp := S tmb in
        let full_sig := (base_sig ++ [(vreg tma, "memref<32xi32>"); (vreg tmb, "memref<32xi32>")])%list in
        Some (mk_wpc_cfg
                n kp (gps_a_lo gs) (gps_b_lo gs) (gps_batch_rows gs) (gps_batch_stride gs)
                grid pairs
                (wpp_a plan) (wpp_b plan) (wpp_c plan) (wpp_rows plan) (wpp_count plan)
                tma tmb grp
                (wcc_f32_memref_ty (wpp_a_extent plan))
                (wcc_f32_memref_ty (wpp_b_extent plan))
                (wcc_f32_memref_ty (wpp_c_extent plan))
                (wcc_f32_memref_text (wpp_c_extent plan))
                full_sig epi)
    | None => None
    end
  else None.

Definition wpc_gateb (c : wpc_cfg) (k : pckx_kernel) : bool :=
  let prog := wpc_prog k in
  wpc_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wpc_gateb_sound : forall c k,
  wpc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wpc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wpc_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wpc_body (k : pckx_kernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes wpc_plan)) ++
  wpc_print_body async_prim_render normalized_print_type "      " k ++
  normalized_vector_line "gpu.return".

Definition wpc_function_text_with (epi : option wcc_epilogue) (flags : list bool) (prefix : string)
    (plan : wp_print_plan) (pairs : bool) (source : normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with
    | NormalizedRegion header _ =>
        match wpc_cfg_of plan pairs epi header with
        | Some c =>
            let k := wpc_kernel c in
            if wpc_gateb c k then
              match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
                    normalized_print_types (function_parameters source),
                    normalized_options (map normalized_print_declaration (function_attributes source)) with
              | Some arguments, Some parameters, Some declarations =>
                  let tma_args := [vreg (wpc_tma c) ++ ": " ++ wp_tm_type;
                                   vreg (wpc_tmb c) ++ ": " ++ wp_tm_type] in
                  Some (tc_native_function_text_with_workgroup false (flags ++ [false; false]) source
                          (arguments ++ tma_args) (parameters ++ [wp_tm_type; wp_tm_type])
                          (normalized_function_software_prefix source ++ prefix ++ wpc_body k) declarations)
              | _, _, _ => None
              end
            else None
        | None => None
        end
    end
  else None else None.

Theorem wpc_function_text_with_proved : forall epi flags prefix plan pairs source text,
  wpc_function_text_with epi flags prefix plan pairs source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wpc_cfg_of plan pairs epi header = Some c /\
    wpc_gateb c (wpc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C (wpc_kernel c)) /\
      thread_phased (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C (wpc_kernel c))).
Proof.
  intros epi flags prefix plan pairs source text H.
  unfold wpc_function_text_with in H.
  destruct (normalized_native_argument_mask_valid _ _); [|discriminate].
  destruct (_ && _ && _ && _); [|discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wpc_cfg_of plan pairs epi header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wpc_gateb c (wpc_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wpc_gateb_sound c (wpc_kernel c) Gate).
Qed.

Definition wpc_function_text (flags : list bool) (prefix : string) (plan : wp_print_plan) (pairs : bool)
    (source : normalized_function) : option string :=
  wpc_function_text_with None flags prefix plan pairs source.

Definition wpe_composite_text (flags : list bool) (prefix : string) (plan : wpe_print_plan) (pairs : bool)
    (source : normalized_function) : option string :=
  if wpe_printableb plan then
    match wpe_epi_of_plan plan with
    | Some epi => wpc_function_text_with (Some epi) flags prefix (wpep_gemm plan) pairs source
    | None => None
    end
  else None.

(** ** 2. In-kernel pre-split composite ([wpic_kernel], 1c / 2c / 2c-r0) *)

Definition wpic_cfg_of (plan : wpi_print_plan) (pairs : bool)
    (header : normalized_block_header) : option wpic_cfg :=
  let gc := wpip_shape plan in
  let o := gt_operands gc in
  let n := gt_columns gc in
  let p := gt_pitch gc in
  let bq := gt_b_pitch o in
  let rb := gt_batch_rows o in
  let sb := gt_batch_stride o in
  let sa := gt_a_batch_stride o in
  let grid := wpip_grid plan in
  let bs := wpi_bsliceb gc (wpip_count plan) in
  let c2 := Nat.eqb (wpip_converters plan) 2 in
  if (0 <? n)%nat && (0 <? p)%nat && (0 <? grid)%nat &&
     (Nat.eqb (wpip_converters plan) 1 || Nat.eqb (wpip_converters plan) 2) &&
     (0 <? wpip_a_extent plan)%Z && (0 <? wpip_b_extent plan)%Z && (0 <? wpip_c_extent plan)%Z then
    match wcc_header_sig header with
    | Some (max_id, base_sig) =>
        let tma := S max_id in
        let tmb := S tma in
        let grp := S tmb in
        let full_sig := (base_sig ++ [(vreg tma, "memref<32xi32>"); (vreg tmb, "memref<32xi32>")])%list in
        Some (mk_wpic_cfg
                n p bq rb sb sa (gt_rows_cap gc) grid
                (gt_a_transposed o) (gt_a_batched o) (gt_b_transposed o) bs c2 pairs
                (wpip_a plan) (wpip_b plan) (wpip_c plan) (wpip_rows plan) (wpip_kact plan)
                tma tmb grp
                (wcc_f32_memref_ty (wpip_a_extent plan))
                (wcc_f32_memref_ty (wpip_b_extent plan))
                (wcc_f32_memref_ty (wpip_c_extent plan))
                (wcc_f32_memref_text (wpip_c_extent plan))
                full_sig)
    | None => None
    end
  else None.

Definition wpic_gateb (c : wpic_cfg) (k : pckx_kernel) : bool :=
  let prog := wpic_prog c k in
  wpic_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wpic_gateb_sound : forall c k,
  wpic_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wpic_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wpic_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wpic_body (c : wpic_cfg) (k : pckx_kernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes wpic_plan)) ++
  wpic_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wpic_function_text (flags : list bool) (prefix : string) (plan : wpi_print_plan) (pairs : bool)
    (source : normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with
    | NormalizedRegion header _ =>
        match wpic_cfg_of plan pairs header with
        | Some c =>
            let k := wpic_kernel c in
            if wpic_gateb c k then
              match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
                    normalized_print_types (function_parameters source),
                    normalized_options (map normalized_print_declaration (function_attributes source)) with
              | Some arguments, Some parameters, Some declarations =>
                  let tma_args := [vreg (wpic_tma c) ++ ": " ++ wp_tm_type;
                                   vreg (wpic_tmb c) ++ ": " ++ wp_tm_type] in
                  Some (tc_native_function_text_with_workgroup false (flags ++ [false; false]) source
                          (arguments ++ tma_args) (parameters ++ [wp_tm_type; wp_tm_type])
                          (normalized_function_software_prefix source ++ prefix ++ wpic_body c k) declarations)
              | _, _, _ => None
              end
            else None
        | None => None
        end
    end
  else None else None.

Theorem wpic_function_text_proved : forall flags prefix plan pairs source text,
  wpic_function_text flags prefix plan pairs source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wpic_cfg_of plan pairs header = Some c /\
    wpic_gateb c (wpic_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C (wpic_kernel c)) /\
      thread_phased (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C (wpic_kernel c))).
Proof.
  intros flags prefix plan pairs source text H.
  unfold wpic_function_text in H.
  destruct (normalized_native_argument_mask_valid _ _); [|discriminate].
  destruct (_ && _ && _ && _); [|discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wpic_cfg_of plan pairs header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wpic_gateb c (wpic_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wpic_gateb_sound c (wpic_kernel c) Gate).
Qed.

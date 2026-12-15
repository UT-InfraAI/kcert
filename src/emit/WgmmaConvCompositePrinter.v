(** * The async-sync-proved Hopper S3 im2col [wgmma] convolution composite printer (KCert #1706 Wave 3 Slice 3)

    Gated composite printer wrapping [WgmmaConvComposite.wcc_kernel] and
    [AsyncWgmmaPhasedKernel.pck_gate_sound] (which proves [bridge_safe /\ thread_phased]
    via [PhasedKnow.pc_program_sound]).

    Covers all guard-free im2col [WgmmaConvPrinter] routes and wrappers on [h100@v0]:
    - Plain 2D im2col and 3D volumetric im2col ([WgmmaConvPrinter], including [conv-pingpong]);
    - Fused scalar epilogue ([WgmmaConvEpiloguePrinter]);
    - Channel-min fold (1-group, 2-group) and channel sum-of-exp ([WgmmaConvFoldPrinter]);
    - NHWC and 2D interleaved/folded phase store ([WgmmaPhaseStorePrinter]);
    - Volumetric owned phase slice ([WgmmaVolumePhaseSlicePrinter]);
    - Compact NDHWC volumetric store ([WgmmaCompactVolumePrinter]).

    Legacy printers remain intact as fallback when any gate check refuses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingBits FloatingCompute FloatingSoftware
  FloatingHardware NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import Memref Tf32ConvContraction WgmmaConvContraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvPhaseLayout.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe WgmmaVolumePhaseSlice.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt PhasedRingDef AsyncWgmmaPhasedKernel
  AsyncWgmmaPhasedExt WgmmaConvComposite WgmmaConvGuardedComposite WgmmaConvSplitKComposite.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaConvFoldPrinter WgmmaPhaseStorePrinter WgmmaFoldedTmaPrinter WgmmaVolumePhaseSlicePrinter WgmmaCompactVolumePrinter WgmmaConvMomentsPlan.
Import ListNotations.
Open Scope string_scope.

Definition wcc_f32_memref_ty (extent : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some extent] NormalizedIdentity.

Definition wcc_f32_memref_text (extent : Z) : string :=
  "memref<" ++ normalized_decimal extent ++ "xf32>".

Definition wcc_binary_name (op : floating_compute_binary_operation) : string :=
  match op with
  | ComputeAdd => "arith.addf"
  | ComputeSubtract => "arith.subf"
  | ComputeMultiply => "arith.mulf"
  | ComputeDivide => "arith.divf"
  end.

(** ** General convolution epilogue translation ([tre_print_plan] -> [wcc_epilogue]) *)

Definition wcc_translate_instr (views : list (nat * Z)) (instr : structured_instruction)
    : option (list wcc_epi_op) :=
  match instr with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a; b] =>
      Some [WccEpiBin id (wcc_binary_name op) a b]
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c] =>
      Some [WccEpiFma id a b c]
  | FloatingInstruction id (FloatCompare Binary32 pred) [a; b] =>
      Some [WccEpiCmp id pred a b]
  | FloatingInstruction id (FloatSelect Binary32) [k; a; b] =>
      Some [WccEpiSel id k a b]
  | FloatingInstruction id (FloatSoftwareUnary alg) [a] =>
      Some [WccEpiSoft id alg a]
  | FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a] =>
      Some [WccEpiHwExp id a]
  | FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Tanh)) [a] =>
      Some [WccEpiHwTanh id a]
  | FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Rsqrt)) [a] =>
      Some [WccEpiHwRsqrt id a]
  | FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a; b] =>
      Some [WccEpiHwDiv id a b]
  | LoadInstruction id view [pos] =>
      match find (fun entry => Nat.eqb (fst entry) view) views with
      | Some _ => Some [WccEpiLoad id view pos]
      | None => None
      end
  | ScalarInstruction _ _ _ => Some []
  | _ => None
  end.

Definition wcc_epi_of_tre (ep : tre_print_plan) : option wcc_epilogue :=
  let ops := trep_epilogue ep in
  let root := trep_root ep in
  let views := trep_views ep in
  let view_infos := map (fun '(vid, ext) => (vid, (wcc_f32_memref_ty ext, wcc_f32_memref_text ext))) views in
  let lit_ids := nodup Nat.eq_dec (filter (ep_literalb root)
    (flat_map (fun instr => match instr with FloatingInstruction _ _ operands => operands | _ => [] end) ops)) in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ep_root_literal root id)) lit_ids),
        normalized_options (map (wcc_translate_instr views) ops),
        ep_tail_value ops with
  | Some lits, Some trans, Some stored =>
      Some (mk_wcc_epilogue
              (trep_dot ep) (trep_row ep) (trep_column ep) (trep_channel ep)
              (tqe_output_indices ops) stored lits view_infos (List.concat trans))
  | _, _, _ => None
  end.

(** ** Header signature helper *)

Definition wcc_header_sig (header : normalized_block_header) : option (nat * list (string * string)) :=
  let args := normalized_block_arguments header in
  let max_id := fold_right (fun b acc => Nat.max (fst b) acc) 0%nat args in
  match normalized_options (map (fun b => option_map (fun t => (vreg (fst b), t)) (normalized_print_type (snd b))) args) with
  | Some sig => Some (max_id, sig)
  | None => None
  end.

(** ** Configuration builder *)

Definition wcc_cfg_of (plan : wc_print_plan) (store : wcc_store_mode) (origin_plane : nat)
    (header : normalized_block_header) : option wcc_cfg :=
  let s := wcp_shape plan in
  let oc := tg_out_channels s in
  let ns := wc_stages s in
  let ic := wc_ic s in
  let cpt := (ic / 32)%nat in
  let kh := tg_kernel_h s in
  let kw := (tg_kernel_w s / ic)%nat in
  let kd := tg_kernel_d s in
  let nch := (kd * kh * kw * cpt)%nat in
  let grid := (wcp_grid plan / 2)%nat in
  let v3 := negb (Nat.eqb (tg_depth s) 1) in
  let oh := tg_out_h s in
  let ow := tg_out_w s in
  let pw := (tg_pad_w s / ic)%nat in
  let ph := tg_pad_h s in
  let pd := tg_pad_d s in
  if wc_im2colb s && wcp_guard_free plan && Nat.eqb (wcp_block plan) wc_gf_threads &&
     Nat.eqb (wc_chunk s) 32 &&
     (Nat.eqb oc 32 || Nat.eqb oc 64 || Nat.eqb oc 128) &&
     (2 <=? ns)%nat && (0 <? nch)%nat && (0 <? grid)%nat && (0 <? origin_plane)%nat &&
     (0 <? cpt)%nat && (0 <? kw)%nat && (0 <? kh)%nat && (0 <? ow)%nat && (0 <? oh)%nat &&
     (0 <? wcp_output_extent plan)%Z then
    match wcc_header_sig header with
    | Some (max_id, base_sig) =>
        let tma := S max_id in
        let tmb := S tma in
        let grp0 := S tmb in
        let grp1 := S grp0 in
        let full_sig := (base_sig ++ [(vreg tma, "memref<32xi32>"); (vreg tmb, "memref<32xi32>")])%list in
        Some (mk_wcc_cfg
                oc ns grid v3 origin_plane (oh * ow)%nat oh ow kw kh kd cpt
                (tg_dilation_h s) (tg_dilation_d s) pw ph pd nch
                (wcp_input plan) (wcp_weight plan) (wcp_output plan) (wcp_rows plan)
                tma tmb grp0 grp1
                (wcc_f32_memref_ty (wcp_output_extent plan))
                (wcc_f32_memref_text (wcp_output_extent plan))
                full_sig store)
    | None => None
    end
  else None.

(** ** Gate, body, function text, and soundness theorem *)

Definition wcc_gateb (c : wcc_cfg) (k : pckernel) : bool :=
  let prog := wcc_prog c k in
  wcc_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcc_gateb_sound : forall c k,
  wcc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcc_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcc_body (c : wcc_cfg) (k : pckernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wcc_plan c))) ++
  wcc_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wcc_function_text (flags : list bool) (prefix : string)
    (plan : wc_print_plan) (store : wcc_store_mode) (origin_plane : nat)
    (source : normalized_function) : option string :=
  match function_body source with
  | NormalizedRegion header _ =>
      match wcc_cfg_of plan store origin_plane header with
      | Some c =>
          let k := wcc_kernel c in
          if wcc_gateb c k then
            let maps := [vreg (wcc_tma c) ++ ": " ++ wc_tm_type; vreg (wcc_tmb c) ++ ": " ++ wc_tm_type] in
            wc_print_function_by_maps maps [] (wcc_body c k) flags prefix plan source
          else None
      | None => None
      end
  end.

Theorem wcc_function_text_proved : forall flags prefix plan store origin_plane source text,
  wcc_function_text flags prefix plan store origin_plane source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wcc_cfg_of plan store origin_plane header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros flags prefix plan store origin_plane source text H.
  unfold wcc_function_text in H.
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wcc_cfg_of plan store origin_plane header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wcc_gateb c (wcc_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wcc_gateb_sound c (wcc_kernel c) Gate).
Qed.

(** ** Specialized route builders for all 6 guard-free im2col conv families *)

Definition wcc_plain_text (flags : list bool) (prefix : string) (plan : wc_print_plan)
    (source : normalized_function) : option string :=
  wcc_function_text flags prefix plan WccStorePlain (tg_out_plane (wcp_shape plan)) source.

Definition wcc_epilogue_text (flags : list bool) (prefix : string) (plan : wce_print_plan)
    (source : normalized_function) : option string :=
  if wce_printableb plan then
    match wcc_epi_of_tre (wcep_epilogue plan) with
    | Some epi =>
        let conv := wcep_conv plan in
        wcc_function_text flags prefix conv (WccStoreEpilogue epi) (tg_out_plane (wcp_shape conv)) source
    | None => None
    end
  else None.

Definition wcc_fold_text (flags : list bool) (prefix : string) (plan : wcm_print_plan)
    (source : normalized_function) : option string :=
  if wcm_printableb plan then
    let conv := wcmp_conv plan in
    let store := WccStoreFold (wcmp_bias plan) (wcc_f32_memref_ty (wcmp_bias_extent plan))
                   (wcmp_scale plan) (wcmp_groups plan) (wcmp_sum plan) in
    wcc_function_text flags prefix conv store (tg_out_plane (wcp_shape conv)) source
  else None.

Definition wcc_phase_store_mode (ep : wce_print_plan) (ir : wci_recipe) : option wcc_store_mode :=
  let m := wcir_map ir in
  match wcc_epi_of_tre (wcep_epilogue ep) with
  | None => None
  | Some epi =>
      match wci_nhwc m with
      | Some channels => Some (WccStoreNhwc (Z.to_nat (wci_width m)) (Z.to_nat channels) (Some epi))
      | None =>
          let l := wci_layout m in
          let fold := wci_fold m in
          let lazy_epi := fold && existsb wci_hopper_tanhb (trep_epilogue (wcep_epilogue ep)) in
          Some (WccStorePhase
                  (Z.to_nat (wc_phase_pitch l)) (Z.to_nat (wc_phase_top l)) (Z.to_nat (wc_phase_left l))
                  (Z.to_nat (wc_phase_y l)) (Z.to_nat (wc_phase_x l))
                  (Z.to_nat (wci_height m)) (Z.to_nat (wci_width m))
                  fold lazy_epi (Some epi))
      end
  end.

Definition wcc_phase_text (flags : list bool) (prefix : string) (plan : wci_print_plan) (ir : wci_recipe)
    (source : normalized_function) : option string :=
  if wci_bulk_storeb plan ir then None
  else
    let ep := wcip_ep plan in
    let conv := wcep_conv ep in
    match wcc_phase_store_mode ep ir with
    | Some store => wcc_function_text flags prefix conv store (tg_out_plane (wcp_shape conv)) source
    | None => None
    end.

Definition wcc_vol_slice_text (flags : list bool) (prefix : string) (plan : wce_print_plan) (slice : vps_recipe)
    (source : normalized_function) : option string :=
  match wcc_epi_of_tre (wcep_epilogue plan) with
  | Some epi =>
      let conv := wcep_conv plan in
      let store := WccStoreVolSlice (Z.to_nat (vps_phase slice * vps_slice_words)%Z) (Z.to_nat vps_plane) (Some epi) in
      wcc_function_text flags prefix conv store (tg_out_plane (wcp_shape conv)) source
  | None => None
  end.

Definition wcc_compact_vol_text (flags : list bool) (prefix : string) (plan : wc_print_plan)
    (source : normalized_function) : option string :=
  wcc_function_text flags prefix plan WccStoreCompactVol wcvc_origin_plane source.

(** ** Guarded 288-thread [WgmmaConv] composite ([WgmmaConvGuardedComposite.wcg_kernel]) *)

Definition wcg_cfg_of (plan : wc_print_plan) (epi : option wcc_epilogue)
    (header : normalized_block_header) : option wcg_cfg :=
  let s := wcp_shape plan in
  let g := wcp_geometry plan in
  let ch := wc_chunk s in
  let oc := tg_out_channels s in
  let grid := wcp_grid plan in
  let rect := negb (wc_pixel_alignedb s) in
  let ic := wc_ic s in
  let h := tg_height s in
  let wf := tg_width s in
  let oh := tg_out_h s in
  let ow := tg_out_w s in
  let op := tg_out_plane s in
  let th := wc_th g in
  let tw := wc_tw g in
  let ct := wc_col_tiles s g in
  let tpb := wc_tiles_per_batch s g in
  let kh := tg_kernel_h s in
  let kwf := tg_kernel_w s in
  let kw := (kwf / ic)%nat in
  let dh := tg_dilation_h s in
  let sh := tg_stride_h s in
  let ph := tg_pad_h s in
  let pwf := tg_pad_w s in
  let pw := (pwf / ic)%nat in
  let k := tg_terms s in
  let cpt := (ic / ch)%nat in
  let rowch := (kwf / ch)%nat in
  let nch := if rect then (kh * rowch)%nat else (kh * kw * cpt)%nat in
  if negb (wc_im2colb s) && negb (wc_tapreuseb s) && negb (wc_storesb s) &&
     negb (wcp_guard_free plan) && Nat.eqb (tg_depth s) 1 &&
     Nat.eqb (wcp_block plan) wc_threads &&
     (Nat.eqb ch 16 || Nat.eqb ch 32) &&
     (Nat.eqb oc 32 || Nat.eqb oc 64 || Nat.eqb oc 128 || Nat.eqb oc 256) &&
     (0 <? grid)%nat && (0 <? nch)%nat && (0 <? tw)%nat && (0 <? th)%nat &&
     (0 <? ct)%nat && (0 <? tpb)%nat && (0 <? ic)%nat && (0 <? oh)%nat && (0 <? ow)%nat &&
     (0 <? op)%nat && (0 <? k)%nat &&
     (if rect then (0 <? rowch)%nat else (0 <? cpt)%nat && (0 <? kw)%nat) &&
     (0 <? wcp_input_extent plan)%Z && (0 <? wcp_weight_extent plan)%Z &&
     (0 <? wcp_output_extent plan)%Z then
    match wcc_header_sig header with
    | Some (max_id, base_sig) =>
        let tma := S max_id in
        let tmb := S tma in
        let grp0 := S tmb in
        let full_sig := (base_sig ++ [(vreg tma, "memref<32xi32>"); (vreg tmb, "memref<32xi32>")])%list in
        Some (mk_wcg_cfg
                ch oc grid rect ic h wf oh ow op th tw ct tpb
                kh kw kwf dh sh ph pw pwf k cpt rowch nch
                (wc_box_shift s) (wc_box_left s)
                (wcp_input plan) (wcp_weight plan) (wcp_output plan) (wcp_rows plan)
                tma tmb grp0
                (wcc_f32_memref_ty (wcp_input_extent plan))
                (wcc_f32_memref_ty (wcp_weight_extent plan))
                (wcc_f32_memref_ty (wcp_output_extent plan))
                (wcc_f32_memref_text (wcp_output_extent plan))
                full_sig epi)
    | None => None
    end
  else None.

Definition wcg_gateb (c : wcg_cfg) (k : pckx_kernel) : bool :=
  let prog := wcg_prog k in
  wcg_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcg_gateb_sound : forall c k,
  wcg_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcg_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcg_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcg_body (c : wcg_cfg) (k : pckx_kernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wcg_plan c))) ++
  wcg_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wcg_function_text (flags : list bool) (prefix : string)
    (plan : wc_print_plan) (epi : option wcc_epilogue)
    (source : normalized_function) : option string :=
  match function_body source with
  | NormalizedRegion header _ =>
      match wcg_cfg_of plan epi header with
      | Some c =>
          let k := wcg_kernel c in
          if wcg_gateb c k then
            let maps := [vreg (wcg_tma c) ++ ": " ++ wc_tm_type; vreg (wcg_tmb c) ++ ": " ++ wc_tm_type] in
            wc_print_function_by_maps maps [] (wcg_body c k) flags prefix plan source
          else None
      | None => None
      end
  end.

Theorem wcg_function_text_proved : forall flags prefix plan epi source text,
  wcg_function_text flags prefix plan epi source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wcg_cfg_of plan epi header = Some c /\
    wcg_gateb c (wcg_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C (wcg_kernel c)) /\
      thread_phased (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C (wcg_kernel c))).
Proof.
  intros flags prefix plan epi source text H.
  unfold wcg_function_text in H.
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wcg_cfg_of plan epi header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wcg_gateb c (wcg_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wcg_gateb_sound c (wcg_kernel c) Gate).
Qed.

Definition wcg_plain_text (flags : list bool) (prefix : string) (plan : wc_print_plan)
    (source : normalized_function) : option string :=
  wcg_function_text flags prefix plan None source.

Definition wcg_epilogue_text (flags : list bool) (prefix : string) (plan : wce_print_plan)
    (source : normalized_function) : option string :=
  if wce_printableb plan then
    match wcc_epi_of_tre (wcep_epilogue plan) with
    | Some epi => wcg_function_text flags prefix (wcep_conv plan) (Some epi) source
    | None => None
    end
  else None.

(** ** Folded TMA bulk-store epilogue composite ([WgmmaConvGuardedComposite.wcf_kernel]) *)

Definition wcf_cfg_of (plan : wci_print_plan) (ir : wci_recipe)
    (header : normalized_block_header) : option wcf_cfg :=
  let ep := wcip_ep plan in
  let conv := wcep_conv ep in
  let s := wcp_shape conv in
  let m := wcir_map ir in
  let phase := Z.to_nat (wc_phase_y (wci_layout m)) in
  let nch := (4 * (1 + phase))%nat in
  let grid := (wcp_grid conv / 2)%nat in
  if wci_bulk_storeb plan ir && (0 <? grid)%nat && (0 <? wcp_output_extent conv)%Z then
    match wcc_epi_of_tre (wcep_epilogue ep), wcc_header_sig header with
    | Some epi, Some (max_id, base_sig) =>
        let tma := S max_id in
        let tmb := S tma in
        let tmo := S tmb in
        let grp0 := S tmo in
        let grp1 := S grp0 in
        let full_sig := (base_sig ++ [(vreg tma, "memref<32xi32>");
                                      (vreg tmb, "memref<32xi32>");
                                      (vreg tmo, "memref<32xi32>")])%list in
        Some (mk_wcf_cfg
                phase nch (tg_out_plane s) grid
                (wcp_input conv) (wcp_weight conv) (wcp_output conv) (wcp_rows conv)
                tma tmb tmo grp0 grp1
                (wcc_f32_memref_ty (wcp_output_extent conv))
                (wcc_f32_memref_text (wcp_output_extent conv))
                full_sig (Some epi))
    | _, _ => None
    end
  else None.

Definition wcf_gateb (c : wcf_cfg) (k : pckx_kernel) : bool :=
  let prog := wcf_prog k in
  wcf_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcf_gateb_sound : forall c k,
  wcf_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcf_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcf_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcf_body (k : pckx_kernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes wcf_plan)) ++
  wcf_print_body async_prim_render normalized_print_type "      " k ++
  normalized_vector_line "gpu.return".

Definition wcf_function_text (flags : list bool) (prefix : string)
    (plan : wci_print_plan) (ir : wci_recipe)
    (source : normalized_function) : option string :=
  match function_body source with
  | NormalizedRegion header _ =>
      match wcf_cfg_of plan ir header with
      | Some c =>
          let k := wcf_kernel c in
          if wcf_gateb c k then
            let maps := [vreg (wcf_tma c) ++ ": " ++ wc_tm_type;
                         vreg (wcf_tmb c) ++ ": " ++ wc_tm_type;
                         vreg (wcf_tmo c) ++ ": " ++ wc_tm_type] in
            wc_print_function_by_maps maps [] (wcf_body k) flags prefix (wcep_conv (wcip_ep plan)) source
          else None
      | None => None
      end
  end.

Theorem wcf_function_text_proved : forall flags prefix plan ir source text,
  wcf_function_text flags prefix plan ir source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wcf_cfg_of plan ir header = Some c /\
    wcf_gateb c (wcf_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c)) /\
      thread_phased (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c))).
Proof.
  intros flags prefix plan ir source text H.
  unfold wcf_function_text in H.
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wcf_cfg_of plan ir header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wcf_gateb c (wcf_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wcf_gateb_sound c (wcf_kernel c) Gate).
Qed.

(** ** Im2col [wgmma] conv with half-tile fragment moments ([WgmmaConvGuardedComposite.wcm_kernel]) *)

Definition wcmm_cfg_of (plan : wcmm_print_plan) (header : normalized_block_header) : option wcm_cfg :=
  let conv := wcmmp_conv plan in
  let s := wcp_shape conv in
  if wcmm_printableb plan && (0 <? wcmmp_slots plan)%nat && (0 <? wcmmp_anchor_extent plan)%Z then
    match wcc_cfg_of conv WccStorePlain (tg_out_plane s) header with
    | Some c =>
        Some (mk_wcm_cfg c (wcmmp_anchor plan) (wcc_f32_memref_ty (wcmmp_anchor_extent plan))
                (wcmmp_slots plan) (wcmmp_ybase plan) (wcmmp_pingpong plan))
    | None => None
    end
  else None.

Definition wcmm_gateb (c : wcm_cfg) (k : pckx_kernel) : bool :=
  let prog := wcm_prog c k in
  wcm_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcmm_gateb_sound : forall c k,
  wcmm_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcmm_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcm_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcmm_composite_body (c : wcm_cfg) (k : pckx_kernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wcm_plan c))) ++
  wcm_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wcmm_function_text (flags : list bool) (prefix : string)
    (plan : wcmm_print_plan) (source : normalized_function) : option string :=
  match function_body source with
  | NormalizedRegion header _ =>
      match wcmm_cfg_of plan header with
      | Some c =>
          let k := wcm_kernel c in
          if wcmm_gateb c k then
            let conv := wcm_conv c in
            let maps := [vreg (wcc_tma conv) ++ ": " ++ wc_tm_type;
                         vreg (wcc_tmb conv) ++ ": " ++ wc_tm_type] in
            wc_print_function_by_maps maps [] (wcmm_composite_body c k) flags prefix (wcmmp_conv plan) source
          else None
      | None => None
      end
  end.

Theorem wcmm_function_text_proved : forall flags prefix plan source text,
  wcmm_function_text flags prefix plan source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    wcmm_cfg_of plan header = Some c /\
    wcmm_gateb c (wcm_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c)) /\
      thread_phased (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c))).
Proof.
  intros flags prefix plan source text H.
  unfold wcmm_function_text in H.
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wcmm_cfg_of plan header) as [c|] eqn:Cfg; [|discriminate].
  destruct (wcmm_gateb c (wcm_kernel c)) eqn:Gate; [|discriminate].
  exists header, body, c. split; [reflexivity|]. split; [exact Cfg|]. split; [exact Gate|].
  exact (wcmm_gateb_sound c (wcm_kernel c) Gate).
Qed.

(** ** Split-K NHWC im2col [wgmma] convolution ([WgmmaConvSplitKComposite.wcsk_kernel]) *)

Definition wcsk_cfg_of (plan : wc_print_plan) (grid splits total_oc tile_m ic sw : nat)
    (slab_words : Z) : option wcsk_cfg :=
  let s := wcp_shape plan in
  let oc := tg_out_channels s in
  let sh := tg_stride_h s in
  let strided := negb (Nat.eqb sw 1 && Nat.eqb sh 1) in
  let is64 := Nat.eqb tile_m 64 in
  let ic_eff := if strided then ic else wc_ic s in
  let ch := if Nat.eqb (ic_eff mod 32) 0 then 32%nat else 16%nat in
  let ns := if is64 then 4%nat
            else if Nat.eqb ch 16 then (if Nat.eqb oc 128 then 4%nat else 5%nat)
            else wc_stages s in
  let cpt := (ic_eff / ch)%nat in
  let kh := tg_kernel_h s in
  let kw := (tg_kernel_w s / ic_eff)%nat in
  let kd := tg_kernel_d s in
  let v3 := negb strided && negb (Nat.eqb (tg_depth s) 1) in
  let nst := if is64 then (kh * (tg_kernel_w s / ch))%nat else (kd * kh * kw * cpt)%nat in
  let nst_s := (nst / splits)%nat in
  let oh := tg_out_h s in
  let ow := tg_out_w s in
  let op := tg_out_plane s in
  let pw := (tg_pad_w s / ic_eff)%nat in
  let ph := tg_pad_h s in
  let pd := tg_pad_d s in
  let ie := wcp_input_extent plan in
  let we := wcp_weight_extent plan in
  let oe := wcp_output_extent plan in
  if (Nat.eqb tile_m 64 || Nat.eqb tile_m 256) &&
     (Nat.eqb oc 32 || Nat.eqb oc 64 || Nat.eqb oc 128) &&
     (0 <? total_oc)%nat && Nat.eqb (total_oc mod oc) 0 &&
     (2 <=? ns)%nat && (0 <? grid)%nat && (1 <=? splits)%nat &&
     (0 <? nst_s)%nat && (0 <? slab_words)%Z &&
     (0 <? ic_eff)%nat && Nat.eqb (ic_eff mod 16) 0 &&
     (0 <? cpt)%nat && (0 <? kw)%nat && (0 <? kh)%nat &&
     (0 <? ow)%nat && (0 <? oh)%nat && (0 <? op)%nat &&
     (1 <=? sw)%nat && (1 <=? sh)%nat &&
     (0 <? ie)%Z && (0 <? we)%Z && (0 <? oe)%Z &&
     (if strided then is64
      else if Nat.eqb ch 16 then negb v3
      else wc_im2colb s && Nat.eqb (wc_chunk s) 32) then
    Some (mk_wcsk_cfg
            tile_m ch oc total_oc ns grid splits nst_s slab_words
            v3 strided sw sh op (oh * ow)%nat oh ow kw kh cpt
            (tg_dilation_h s) (tg_dilation_d s) pw ph pd
            (wcc_f32_memref_ty oe)
            (wcc_f32_memref_text ie)
            (wcc_f32_memref_text we)
            (wcc_f32_memref_text oe))
  else None.

Definition wcsk_gateb (c : wcsk_cfg) (k : pckernel) : bool :=
  let prog := wcsk_prog c k in
  wcsk_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wcsk_gateb_sound : forall c k,
  wcsk_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wcsk_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wcsk_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wcsk_body (c : wcsk_cfg) (k : pckernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wcsk_plan c))) ++
  wcsk_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wcsk_module (entry : string) (c : wcsk_cfg) (body : string) : string :=
  let args := map (fun nt => fst nt ++ ": " ++ snd nt) (wcsk_sig c) in
  "module {" ++ normalized_newline ++
  "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ entry ++ "(" ++ normalized_join ", " args ++ ") kernel attributes {" ++
  "known_block_size = array<i32: " ++ nvvm_nat (wcsk_threads c) ++ ", 1, 1>, known_grid_size = array<i32: " ++
  nvvm_nat (wcsk_grid c) ++ ", 1, " ++ nvvm_nat (wcsk_splits c) ++
  ">, nvvm.minctasm = " ++ nvvm_nat (wcsk_minctasm c) ++ " : i32} {" ++ normalized_newline ++
  body ++
  "    }" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

Definition wcsk_emit_module (entry : string) (plan : wc_print_plan)
    (grid splits total_oc tile_m ic sw : nat) (slab_words : Z) : option string :=
  match wcsk_cfg_of plan grid splits total_oc tile_m ic sw slab_words with
  | Some c =>
      let k := wcsk_kernel c in
      if wcsk_gateb c k then Some (wcsk_module entry c (wcsk_body c k))
      else None
  | None => None
  end.

Theorem wcsk_emit_module_proved : forall entry plan grid splits total_oc tile_m ic sw slab_words out,
  wcsk_emit_module entry plan grid splits total_oc tile_m ic sw slab_words = Some out ->
  exists c,
    wcsk_cfg_of plan grid splits total_oc tile_m ic sw slab_words = Some c /\
    wcsk_gateb c (wcsk_kernel c) = true /\
    out = wcsk_module entry c (wcsk_body c (wcsk_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C (wcsk_kernel c)) /\
      thread_phased (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C (wcsk_kernel c))).
Proof.
  intros entry plan grid splits total_oc tile_m ic sw slab_words out H.
  unfold wcsk_emit_module in H.
  destruct (wcsk_cfg_of plan grid splits total_oc tile_m ic sw slab_words) as [c|] eqn:Cfg; [|discriminate].
  destruct (wcsk_gateb c (wcsk_kernel c)) eqn:Gate; [|discriminate].
  injection H as <-.
  exists c. split; [reflexivity|]. split; [exact Gate|]. split; [reflexivity|].
  exact (wcsk_gateb_sound c (wcsk_kernel c) Gate).
Qed.

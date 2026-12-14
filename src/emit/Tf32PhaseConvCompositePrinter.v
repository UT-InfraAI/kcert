(** * The async-sync-proved phase-decomposed TF32 convolution & epilogue composite printer
      (#1697, #1706 Wave 2 Slice 3)

    Prints the composite term of analyses/staged/Tf32PhaseConvComposite.v in place of:
    1. [Tf32PhaseConvFreePrinter] (guard-free phase conv under value premises),
    2. [Tf32PhaseConvPrinter] (guarded phase conv, with and without value premises),
    3. [Tf32PhaseEpilogueFreePrinter] (guard-free [contraction.tf32_phase_epilogue]), and
    4. [Tf32PhaseEpiloguePrinter] (guarded [contraction.tf32_phase_epilogue]).

    Legacy printers remain in place as fallback; every stage emitted with
    [TqcAsyncSyncProved] passed [tqc_gateb] ([tqc_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32RowConvComposite Tf32PhaseConvComposite.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter AsyncKernelExtPrinter Tf32ConvPlan Tf32Dispatch WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaConvFoldPrinter WgmmaPresplitEpiloguePrinter WgmmaTf32CompositePrinter Tf32RowConvCompositePrinter Tf32ConvCompositePrinter Tf32PhaseConvText.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration construction *)
Definition tqc_coveredb (plan : tq_print_plan) : bool :=
  let s := tqp_shape plan in
  let gm := tqp_geometry plan in
  let sb := tq_sb s gm in
  tq_shape_validb s && tq_geometry_validb s gm &&
  Nat.eqb (tg_mblock gm) (tq_out_channels s) &&
  Nat.ltb 0 (tq_mt gm) && Nat.ltb 0 (tq_nts s gm) &&
  Nat.eqb (sb mod 32) 0 && Nat.leb sb 128 && Nat.eqb (128 mod sb) 0 && Nat.ltb 0 (tqp_grid plan) &&
  Nat.ltb 0 (tq_tiles_per_batch s gm) &&
  Nat.ltb 0 (tq_col_tiles s gm) && Nat.ltb 0 (tq_row_tiles s gm) &&
  Nat.ltb 0 (tq_dh_phases s).

Definition tqc_cfg_of_with (plan : tq_print_plan) (guarded : bool)
    (epi : option Tf32RowConvComposite.trc_epilogue) (header : list (nat * normalized_type))
    : option Tf32PhaseConvComposite.tqc :=
  if tqc_coveredb plan then
    let s := tqp_shape plan in
    let gm := tqp_geometry plan in
    match trc_binding header (tqp_input plan), trc_binding header (tqp_weight plan),
          trc_binding header (tqp_output plan), trc_binding header (tqp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let m := trc_max_id header in
          Some (Tf32PhaseConvComposite.mk_tqc
            (tqp_input plan) (tqp_weight plan) (tqp_output plan) (tqp_rows plan)
            xty wty oty xtext wtext otext
            (m + 1) (m + 2) (m + 3) (m + 4)
            (tq_out_channels s) (tq_in_channels s)
            (tq_depth s) (tq_height s) (tq_width s)
            (tq_kernel_d s) (tq_kernel_h s) (tq_kernel_w s)
            (tq_step_d s) (tq_step_h s) (tq_step_w s)
            (tq_dilation_d s) (tq_dilation_h s) (tq_dilation_w s)
            (tq_pad_d s) (tq_pad_h s) (tq_pad_w s)
            (tq_out_d s) (tq_out_h s) (tq_out_w s)
            (tg_mblock gm) (tg_slots gm) (tg_cols gm) (tg_trows gm)
            (tqp_grid plan) guarded epi)
        else None
    | _, _, _, _ => None
    end
  else None.

Definition tqce_epilogue_of (plan : tqe_print_plan) (header : list (nat * normalized_type))
    : option Tf32RowConvComposite.trc_epilogue :=
  if tqe_printableb plan then
    match trce_ops (tqep_epilogue plan),
          trce_options (map (fun id => match ep_root_literal (tqep_root plan) id with
                                       | Some word => Some (id, word) | None => None end)
                            (tqe_literals plan)),
          trce_options (map (fun view =>
            match trc_binding header (fst view), tqe_view_type plan (fst view) with
            | Some (ty, text), Some legacy => if String.eqb text legacy then Some (fst view, (ty, text)) else None
            | _, _ => None end) (tqep_views plan)),
          ep_tail_value (tqep_epilogue plan) with
    | Some ops, Some lits, Some views, Some stored =>
        Some (Tf32RowConvComposite.mk_trc_epilogue ops lits (tqep_dot plan) (tqep_row plan) (tqep_column plan)
                (tqep_channel plan) (tqe_output_indices (tqep_epilogue plan)) views stored)
    | _, _, _, _ => None
    end
  else None.

(** ** Gate, body, and one-role soundness *)
Definition tqc_gateb (c : Tf32PhaseConvComposite.tqc) (k : vkernel_m) : bool :=
  let prog := vkm_prog Tf32PhaseConvComposite.tqc_ns k in
  Tf32PhaseConvComposite.tqc_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition tqc_one_role (c : Tf32PhaseConvComposite.tqc) (k : vkernel_m) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * Tf32PhaseConvComposite.tqc_ns)) Tf32PhaseConvComposite.tqc_nt)
      (solo (vkm_trace Tf32PhaseConvComposite.tqc_ns Tf32PhaseConvComposite.tqc_nt bo tc k)) /\
    thread_settled (vkm_trace Tf32PhaseConvComposite.tqc_ns Tf32PhaseConvComposite.tqc_nt bo tc k).

Lemma tqc_gateb_one_role : forall c k, tqc_gateb c k = true -> tqc_one_role c k.
Proof.
  intros c k Gate. unfold tqc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32PhaseConvComposite.tqc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition tqc_body (c : Tf32PhaseConvComposite.tqc) (k : vkernel_m) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32PhaseConvComposite.tqc_plan c))) ++
  trc_prelude_line (Tf32PhaseConvComposite.qc_px c) (Tf32PhaseConvComposite.qc_x c) (Tf32PhaseConvComposite.qc_xtext c) ++
  trc_prelude_line (Tf32PhaseConvComposite.qc_pw c) (Tf32PhaseConvComposite.qc_w c) (Tf32PhaseConvComposite.qc_wtext c) ++
  trc_prelude_line (Tf32PhaseConvComposite.qc_po c) (Tf32PhaseConvComposite.qc_o c) (Tf32PhaseConvComposite.qc_otext c) ++
  Tf32PhaseConvComposite.tqc_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition tqc_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : Tf32PhaseConvComposite.tqc) (k : vkernel_m) : option string :=
  if tqc_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ tqc_body c k) declarations)
    | _, _, _ => None
    end
  else None.

Lemma tqc_emit_with_gate : forall flags prefix source header c k text,
  tqc_emit_with flags prefix source header c k = Some text -> tqc_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold tqc_emit_with in Emitted. destruct (tqc_gateb c k); [reflexivity | discriminate].
Qed.

(** ** Reached-plan classification *)
Inductive tqc_reached_plan :=
| TqrFree (plan : tq_print_plan)
| TqrGuarded (plan : tq_print_plan)
| TqrEpiFree (plan : tqe_print_plan)
| TqrEpiGuarded (plan : tqe_print_plan).

Definition tqc_reached_cfg (rp : tqc_reached_plan) (header : list (nat * normalized_type))
    : option Tf32PhaseConvComposite.tqc :=
  match rp with
  | TqrFree plan => tqc_cfg_of_with plan false None header
  | TqrGuarded plan => tqc_cfg_of_with plan true None header
  | TqrEpiFree plan =>
      match tqce_epilogue_of plan header with
      | Some e => tqc_cfg_of_with (tqep_phase plan) false (Some e) header
      | None => None
      end
  | TqrEpiGuarded plan =>
      match tqce_epilogue_of plan header with
      | Some e => tqc_cfg_of_with (tqep_phase plan) true (Some e) header
      | None => None
      end
  end.

Inductive tqc_label := TqcAsyncSyncProved | TqcLegacy.

Definition tqc_emit_reached origin flags prefix (rp : tqc_reached_plan) (source : normalized_function)
    : tqc_label * option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match tqc_reached_cfg rp (normalized_block_arguments header) with
      | Some c =>
          if tgc_optinb origin (sp_smem_bytes (Tf32PhaseConvComposite.tqc_plan c)) then
            match tqc_emit_with flags prefix source (normalized_block_arguments header) c
                    (Tf32PhaseConvComposite.tqc_kernel c) with
            | Some text => (TqcAsyncSyncProved, Some text)
            | None => (TqcLegacy, None)
            end
          else (TqcLegacy, None)
      | None => (TqcLegacy, None)
      end
    end
  else (TqcLegacy, None) else (TqcLegacy, None).

Lemma tqc_emit_reached_legacy : forall origin flags prefix rp source out,
  tqc_emit_reached origin flags prefix rp source = (TqcLegacy, out) -> out = None.
Proof.
  intros origin flags prefix rp source out H. unfold tqc_emit_reached in H.
  destruct (normalized_native_argument_mask_valid _ _); [| injection H as <-; reflexivity].
  destruct (_ && _ && _ && _); [| injection H as <-; reflexivity].
  destruct (function_body source) as [header body].
  destruct (tqc_reached_cfg rp (normalized_block_arguments header)) as [c|]; [| injection H as <-; reflexivity].
  destruct (tgc_optinb _ _); [| injection H as <-; reflexivity].
  destruct (tqc_emit_with _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma tqc_emit_reached_proved : forall origin flags prefix rp source out,
  tqc_emit_reached origin flags prefix rp source = (TqcAsyncSyncProved, out) ->
  exists header body c text,
    function_body source = NormalizedRegion header body /\
    tqc_reached_cfg rp (normalized_block_arguments header) = Some c /\
    tqc_gateb c (Tf32PhaseConvComposite.tqc_kernel c) = true /\
    out = Some text /\
    tqc_one_role c (Tf32PhaseConvComposite.tqc_kernel c).
Proof.
  intros origin flags prefix rp source out H. unfold tqc_emit_reached in H.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (tqc_reached_cfg rp (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (tgc_optinb _ _); [| discriminate].
  destruct (tqc_emit_with _ _ _ _ _ _) as [text|] eqn:Em; [| discriminate].
  injection H as <-.
  pose proof (tqc_emit_with_gate _ _ _ _ _ _ _ Em) as Gate.
  exists header, body, c, text.
  split; [reflexivity |]. split; [exact Cfg |]. split; [exact Gate |]. split; [reflexivity |].
  exact (tqc_gateb_one_role c _ Gate).
Qed.

(** ** Route 1: Input-range TF32 route ([tb_function_selected]) *)
Definition tqc_input_range_plan_of premises origin bits flags sites function : option tqc_reached_plan :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _ => None
  | None =>
      if t3_requestedb function then None
      else
        match tmf_native_plan_of premises origin bits flags sites function with
        | Some _ => None
        | None =>
            match tqf_native_plan_of premises origin bits flags sites function with
            | Some plan => Some (TqrFree plan)
            | None =>
                match tq_native_plan_of origin bits flags sites function with
                | Some plan => Some (TqrGuarded plan)
                | None => None
                end
            end
        end
  end.

Theorem tqc_input_range_plan_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function rp,
  tqc_input_range_plan_of premises origin bits flags sites function = Some rp ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function rp Reach.
  unfold tqc_input_range_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tb; [discriminate |].
  unfold tb_function_selected; rewrite Tb.
  unfold tir_function_selected.
  destruct (t3_requestedb function) eqn:T3; [discriminate |].
  destruct (tmf_native_plan_of _ _ _ _ _ _) eqn:Tmf; [discriminate |].
  unfold tqf_premised_function_selected.
  destruct (tqf_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Tqf; [reflexivity |].
  destruct (tq_native_plan_of _ _ _ _ _) as [plan|] eqn:Tq; [| discriminate].
  unfold tq_premised_function_selected, tq_premised_function_selected_base, tq_print_function_selected.
  rewrite Tq; reflexivity.
Qed.

Definition print_contract_bounds_module_checked_with_tf32_phase_input_range premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tqc_label * option string :=
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source with
    | Some sites, Some aligned =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        if normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
           normalized_int4_module_checkedb Index64 source then
          match trc_one_function source with
          | Some function =>
              match tqc_input_range_plan_of premises origin bits flags sites function with
              | Some rp =>
                  match tqc_emit_reached origin flags prefix rp function with
                  | (TqcAsyncSyncProved, Some text) =>
                      (TqcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (TqcLegacy, None)
                  end
              | None => (TqcLegacy, None)
              end
          | None => (TqcLegacy, None)
          end
        else (TqcLegacy, None)
    | _, _ => (TqcLegacy, None)
    end
  else (TqcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_phase_input_range_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_input_range premises origin bits iw include_noalias parameters schema source = (TqcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_input_range in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tqc_input_range_plan_of _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tqc_emit_reached _ _ _ _ _) as [[|] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_phase_input_range_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_input_range premises origin bits iw include_noalias parameters schema source = (TqcAsyncSyncProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tqc_reached_cfg rp (normalized_block_arguments header) = Some c /\
      tqc_gateb c (Tf32PhaseConvComposite.tqc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tqc_one_role c (Tf32PhaseConvComposite.tqc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_input_range in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tqc_input_range_plan_of _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tqc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate].
  injection H as <-.
  destruct (tqc_emit_reached_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

(** ** Route 2: Non-premised TF32 route ([wpe_print_function_selected]) *)
Definition tqc_tf32_plan_of (wgmma tma : bool) origin bits flags sites function : option tqc_reached_plan :=
  if tgc_wgmma_freeb wgmma tma origin bits flags sites function then
    match tq_native_plan_of origin bits flags sites function with
    | Some plan => Some (TqrGuarded plan)
    | None => None
    end
  else None.

Theorem tqc_tf32_plan_wpe : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function rp,
  tqc_tf32_plan_of wgmma tma origin bits flags sites function = Some rp ->
  ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function = None.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function rp Reach.
  unfold tqc_tf32_plan_of in Reach.
  destruct (tgc_wgmma_freeb wgmma tma origin bits flags sites function) eqn:Wfree; [| discriminate].
  assert (Wstep : ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function =
                  tq_print_function_selected origin bits capabilities enabled flags sites prefix function).
  { unfold ww_print_function_selected.
    unfold tgc_wgmma_freeb in Wfree.
    destruct wgmma; [| destruct tma; reflexivity].
    rewrite !Bool.andb_true_iff in Wfree. destruct Wfree as [[Outer _] _].
    unfold wgc_outer_freeb in Outer.
    destruct tma; [| reflexivity].
    rewrite !Bool.andb_true_iff in Outer. destruct Outer as [_ F7].
    destruct (ww_native_plan_of _ _ _ _ _); [discriminate |].
    reflexivity. }
  rewrite Wstep. unfold tq_print_function_selected.
  destruct (tq_native_plan_of _ _ _ _ _) as [plan|] eqn:Tq; [reflexivity | discriminate].
Qed.

Definition print_contract_bounds_module_checked_with_tf32_phase_composite (wgmma tma : bool) origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tqc_label * option string :=
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source with
    | Some sites, Some aligned =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        if normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
           normalized_int4_module_checkedb Index64 source then
          match trc_one_function source with
          | Some function =>
              match tqc_tf32_plan_of wgmma tma origin bits flags sites function with
              | Some rp =>
                  match tqc_emit_reached origin flags prefix rp function with
                  | (TqcAsyncSyncProved, Some text) =>
                      (TqcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (TqcLegacy, None)
                  end
              | None => (TqcLegacy, None)
              end
          | None => (TqcLegacy, None)
          end
        else (TqcLegacy, None)
    | _, _ => (TqcLegacy, None)
    end
  else (TqcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_phase_composite_legacy :
  forall wgmma tma origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_composite wgmma tma origin bits iw include_noalias parameters schema source = (TqcLegacy, out) ->
    out = None.
Proof.
  intros wgmma tma origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tqc_tf32_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tqc_emit_reached _ _ _ _ _) as [[|] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_phase_composite_proved :
  forall wgmma tma origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_composite wgmma tma origin bits iw include_noalias parameters schema source = (TqcAsyncSyncProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tqc_reached_cfg rp (normalized_block_arguments header) = Some c /\
      tqc_gateb c (Tf32PhaseConvComposite.tqc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tqc_one_role c (Tf32PhaseConvComposite.tqc_kernel c).
Proof.
  intros wgmma tma origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tqc_tf32_plan_of _ _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tqc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate].
  injection H as <-.
  destruct (tqc_emit_reached_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

(** ** Route 3: [contraction.tf32_phase_epilogue] (guard-free and guarded) *)
Definition tqc_epilogue_plan_of premises origin bits flags sites function : option tqc_reached_plan :=
  match tqef_native_plan_of premises origin bits flags sites function with
  | Some plan => Some (TqrEpiFree plan)
  | None =>
      match tqe_native_plan_of origin bits flags sites function with
      | Some plan => Some (TqrEpiGuarded plan)
      | None => None
      end
  end.

Definition print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tqc_label * option string :=
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source with
    | Some sites, Some aligned =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        if normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
           normalized_int4_module_checkedb Index64 source then
          match trc_one_function source with
          | Some function =>
              match tqc_epilogue_plan_of premises origin bits flags sites function with
              | Some rp =>
                  match tqc_emit_reached origin flags prefix rp function with
                  | (TqcAsyncSyncProved, Some text) =>
                      (TqcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (TqcLegacy, None)
                  end
              | None => (TqcLegacy, None)
              end
          | None => (TqcLegacy, None)
          end
        else (TqcLegacy, None)
    | _, _ => (TqcLegacy, None)
    end
  else (TqcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TqcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tqc_epilogue_plan_of _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tqc_emit_reached _ _ _ _ _) as [[|] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TqcAsyncSyncProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tqc_reached_cfg rp (normalized_block_arguments header) = Some c /\
      tqc_gateb c (Tf32PhaseConvComposite.tqc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tqc_one_role c (Tf32PhaseConvComposite.tqc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_phase_epilogue_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tqc_epilogue_plan_of _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tqc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate].
  injection H as <-.
  destruct (tqc_emit_reached_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

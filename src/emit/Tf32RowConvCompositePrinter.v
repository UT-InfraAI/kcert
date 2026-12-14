(** * The async-sync-proved row-run TF32 convolution composite printer (KCert #1697, #1706 Wave 2 Slice 1)

    Prints the composite term of analyses/staged/Tf32RowConvComposite.v in place of:
    1. [Tf32RowConvPrinter.tr_print_function] (plain 2D rectangle and packed 2D/3D volume stages
       reached by [tr_native_plan_of] in the input-range TF32 route), and
    2. [Tf32RowConvEpiloguePrinter.tre_print_function] (stages in [tr_legacy_classb] whose
       scalar epilogue uses allowlisted [AsyncPrim] operations).

    Legacy printers remain in place as fallback (and for timing parity); every stage emitted with
    [TrcAsyncSyncProved] passed [trc_gateb], so its one-role trace over the 3-stage cp.async ring
    is bridge-safe and settled ([trc_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR FloatingOps FloatingCompute FloatingMode FloatingConversions FloatingSoftware FloatingHardware.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveTemplate Tf32ConvInterleaveCrop.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32RowConvComposite.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter AsyncKernelExtPrinter Tf32ConvPlan Tf32Dispatch Tf32RowConvText.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration construction *)
Definition trc_binding (header : list (nat * normalized_type)) (v : nat) : option (normalized_type * string) :=
  match find (fun b => Nat.eqb (fst b) v) header with
  | Some (_, ty) => match normalized_print_type ty with Some text => Some (ty, text) | None => None end
  | None => None end.

Definition trc_max_id (header : list (nat * normalized_type)) : nat :=
  fold_left (fun m b => Nat.max m (fst b)) header 0%nat.

Definition trc_coveredb (plan : tg_print_plan) (packed : bool) : bool :=
  let s := tgp_shape plan in
  let gm := tgp_geometry plan in
  (if packed then tr_classb s else tr_legacy_classb s) &&
  (Nat.eqb (tg_out_channels s) 64 || Nat.eqb (tg_out_channels s) 128) &&
  (Nat.eqb (tg_slots gm) 64 || Nat.eqb (tg_slots gm) 128) &&
  Nat.ltb 0 (tg_terms s / 16) &&
  Nat.ltb 0 (tg_kernel_w s / 16) &&
  Nat.ltb 0 (tg_cols gm) && Nat.ltb 0 (tg_trows gm) &&
  Nat.ltb 0 (tg_out_w s) && Nat.ltb 0 (tg_out_h s) && Nat.ltb 0 (tg_out_plane s) &&
  Nat.ltb 0 (tg_kernel_h s).

Definition trc_cfg_of_with (plan : tg_print_plan) (packed : bool)
    (epi : option Tf32RowConvComposite.trc_epilogue) (il : option Tf32RowConvComposite.trc_interleave)
    (header : list (nat * normalized_type)) : option Tf32RowConvComposite.trc :=
  if trc_coveredb plan packed then
    let s := tgp_shape plan in
    let gm := tgp_geometry plan in
    match trc_binding header (tgp_input plan), trc_binding header (tgp_weight plan),
          trc_binding header (tgp_output plan), trc_binding header (tgp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let m := trc_max_id header in
          Some (Tf32RowConvComposite.mk_trc
            (tgp_input plan) (tgp_weight plan) (tgp_output plan) (tgp_rows plan)
            xty wty oty xtext wtext otext
            (m + 1) (m + 2) (m + 3) (m + 4)
            (tg_out_channels s) (tg_slots gm) (tg_cols gm) (tg_trows gm)
            (tg_height s) (tg_width s) (tg_depth s)
            (tg_out_h s) (tg_out_w s) (tg_out_d s) (tg_out_plane s)
            (tg_kernel_h s) (tg_kernel_w s) (tg_kernel_d s)
            (tg_stride_h s) (tg_stride_w s) (tg_stride_d s)
            (tg_pad_h s) (tg_pad_w s)
            (tg_dilation_h s) (tg_dilation_d s)
            (tg_terms s) (tgp_grid plan) packed epi il)
        else None
    | _, _, _, _ => None end
  else None.

Definition trc_cfg_of (plan : tg_print_plan) (packed : bool) (header : list (nat * normalized_type))
    : option Tf32RowConvComposite.trc :=
  trc_cfg_of_with plan packed None None header.

(** ** Scalar epilogue translation (allowlisted [AsyncPrim], flat software unary, and hw exp/div) *)
Definition trce_binary_name (operation : floating_compute_binary_operation) : string :=
  match operation with
  | ComputeAdd => "arith.addf" | ComputeSubtract => "arith.subf"
  | ComputeMultiply => "arith.mulf" | ComputeDivide => "arith.divf" end.

Definition trce_op (instruction : structured_instruction) : option (option Tf32RowConvComposite.trce_op) :=
  match instruction with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [a; b] =>
      Some (Some (Tf32RowConvComposite.TrceBin id (trce_binary_name operation) a b))
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c] =>
      Some (Some (Tf32RowConvComposite.TrceFma id a b c))
  | FloatingInstruction id (FloatCompare Binary32 predicate) [a; b] =>
      Some (Some (Tf32RowConvComposite.TrceCmp id predicate a b))
  | FloatingInstruction id (FloatSelect Binary32) [k; a; b] =>
      Some (Some (Tf32RowConvComposite.TrceSel id k a b))
  | FloatingInstruction id (FloatSoftwareUnary alg) [a] =>
      match alg with
      | SoftwareFP32ExpV2 | SoftwareFP32ExpApproxV1
      | SoftwareFP32LogApproxV1 | SoftwareFP32Log1pApproxV1 =>
          Some (Some (Tf32RowConvComposite.TrceSwUnary id alg a))
      | SoftwareFP32ErfApproxV1 => None
      end
  | FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a] =>
      Some (Some (Tf32RowConvComposite.TrceHwExp id a))
  | FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a; b] =>
      Some (Some (Tf32RowConvComposite.TrceHwDiv id a b))
  | LoadInstruction id view [position] =>
      Some (Some (Tf32RowConvComposite.TrceLoad id view position))
  | ScalarInstruction _ _ _ => Some None
  | _ => None end.

Fixpoint trce_ops (instructions : list structured_instruction) : option (list Tf32RowConvComposite.trce_op) :=
  match instructions with
  | [] => Some []
  | instruction :: rest =>
      match trce_op instruction, trce_ops rest with
      | Some (Some o), Some os => Some (o :: os)
      | Some None, Some os => Some os
      | _, _ => None end end.

Fixpoint trce_options {A : Type} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: r => match trce_options r with Some xs => Some (x :: xs) | None => None end
  | None :: _ => None end.

Definition trce_epilogue_of (plan : tre_print_plan) (header : list (nat * normalized_type))
    : option Tf32RowConvComposite.trc_epilogue :=
  match trce_ops (trep_epilogue plan),
        trce_options (map (fun id => match ep_root_literal (trep_root plan) id with
                                     | Some word => Some (id, word) | None => None end)
                          (tre_literals plan)),
        trce_options (map (fun view =>
          match trc_binding header (fst view), tre_view_type plan (fst view) with
          | Some (ty, text), Some legacy => if String.eqb text legacy then Some (fst view, (ty, text)) else None
          | _, _ => None end) (trep_views plan)),
        ep_tail_value (trep_epilogue plan) with
  | Some ops, Some lits, Some views, Some stored =>
      Some (Tf32RowConvComposite.mk_trc_epilogue ops lits (trep_dot plan) (trep_row plan) (trep_column plan)
              (trep_channel plan) (tqe_output_indices (trep_epilogue plan)) views stored)
  | _, _, _, _ => None end.

Definition trce_cfg_of (plan : tre_print_plan) (header : list (nat * normalized_type))
    : option Tf32RowConvComposite.trc :=
  match trce_epilogue_of plan header with
  | Some e => trc_cfg_of_with (trep_conv plan) false (Some e) None header
  | None => None end.

Definition trci_interleave_of (plan : tri_print_plan) : option Tf32RowConvComposite.trc_interleave :=
  let l := trip_layout plan in
  if (0 <? tgl_oct l)%Z && (0 <? tgl_wq l)%Z && (0 <? tgl_hq l)%Z &&
     (0 <? tgl_sh l)%Z && (0 <=? tgl_hp l)%Z && (0 <? tgl_sw l)%Z then
    match trip_crop plan with
    | None =>
        Some (Tf32RowConvComposite.mk_trc_interleave
          (Z.to_nat (tgl_oct l)) (Z.to_nat (tgl_wq l)) (Z.to_nat (tgl_hq l))
          (Z.to_nat (tgl_sh l)) (Z.to_nat (tgl_hp l)) (Z.to_nat (tgl_sw l)) None)
    | Some cr =>
        if Z.eqb (tgl_sh l) 2 && Z.eqb (tgl_sw l) 2 && (0 <? crop_h cr)%Z && (0 <? crop_w cr)%Z then
          Some (Tf32RowConvComposite.mk_trc_interleave
            (Z.to_nat (tgl_oct l)) (Z.to_nat (tgl_wq l)) (Z.to_nat (tgl_hq l))
            (Z.to_nat (tgl_sh l)) (Z.to_nat (tgl_hp l)) (Z.to_nat (tgl_sw l))
            (Some (Z.to_nat (crop_h cr), Z.to_nat (crop_w cr))))
        else None
    end
  else None.

Definition trci_cfg_of (plan : tri_print_plan) (header : list (nat * normalized_type))
    : option Tf32RowConvComposite.trc :=
  let packed := match trip_crop plan with Some _ => true | None => false end in
  match trce_epilogue_of (trip_epilogue plan) header, trci_interleave_of plan with
  | Some e, Some il => trc_cfg_of_with (trep_conv (trip_epilogue plan)) packed (Some e) (Some il) header
  | _, _ => None end.

(** ** Gate, body, and one-role soundness *)
Definition trc_gateb (c : Tf32RowConvComposite.trc) (k : vkernel) : bool :=
  let prog := vk_prog Tf32RowConvComposite.trc_ns k in
  Tf32RowConvComposite.trc_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Lemma trc_gateb_one_role : forall c k, trc_gateb c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * Tf32RowConvComposite.trc_ns)) Tf32RowConvComposite.trc_nt)
      (solo (vk_trace Tf32RowConvComposite.trc_ns Tf32RowConvComposite.trc_nt bo tc k)) /\
    thread_settled (vk_trace Tf32RowConvComposite.trc_ns Tf32RowConvComposite.trc_nt bo tc k).
Proof.
  intros c k Gate. unfold trc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32RowConvComposite.trc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition trc_line (text : string) : string := "      " ++ text ++ normalized_newline.
Definition trc_prelude_line (p v : nat) (text : string) : string :=
  trc_line (vreg p ++ " = memref.extract_aligned_pointer_as_index " ++ vreg v ++ " : " ++ text ++ " -> index").

Definition trc_body (c : Tf32RowConvComposite.trc) (k : vkernel) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32RowConvComposite.trc_plan c))) ++
  trc_prelude_line (Tf32RowConvComposite.tr_px c) (Tf32RowConvComposite.tr_x c) (Tf32RowConvComposite.tr_xtext c) ++
  trc_prelude_line (Tf32RowConvComposite.tr_pw c) (Tf32RowConvComposite.tr_w c) (Tf32RowConvComposite.tr_wtext c) ++
  trc_prelude_line (Tf32RowConvComposite.tr_po c) (Tf32RowConvComposite.tr_o c) (Tf32RowConvComposite.tr_otext c) ++
  Tf32RowConvComposite.trc_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition trc_optinb (origin : option subgroup_native_origin) (c : Tf32RowConvComposite.trc) : bool :=
  match origin with
  | Some original =>
      Nat.leb (sp_smem_bytes (Tf32RowConvComposite.trc_plan c)) (subgroup_origin_optin_workgroup_bytes original)
  | None => false end.

Definition trc_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : Tf32RowConvComposite.trc) (k : vkernel) : option string :=
  if trc_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ trc_body c k)
          (declarations ++ ["nvvm.minctasm = 2 : i32"]))
    | _, _, _ => None end
  else None.

Lemma trc_emit_with_gate : forall flags prefix source header c k text,
  trc_emit_with flags prefix source header c k = Some text -> trc_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold trc_emit_with in Emitted. destruct (trc_gateb c k); [reflexivity | discriminate].
Qed.

Definition trc_function_text origin flags prefix (plan : tg_print_plan) (source : normalized_function)
    : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match trc_cfg_of plan (tr_packed_requestedb source) (normalized_block_arguments header) with
      | Some c =>
          if trc_optinb origin c then
            trc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32RowConvComposite.trc_kernel c)
          else None
      | None => None end end
  else None else None.

Definition trce_function_text origin flags prefix (plan : tre_print_plan) (source : normalized_function)
    : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match trce_cfg_of plan (normalized_block_arguments header) with
      | Some c =>
          if trc_optinb origin c then
            trc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32RowConvComposite.trc_kernel c)
          else None
      | None => None end end
  else None else None.

Definition trci_function_text origin flags prefix (plan : tri_print_plan) (source : normalized_function)
    : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match trci_cfg_of plan (normalized_block_arguments header) with
      | Some c =>
          if trc_optinb origin c then
            trc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32RowConvComposite.trc_kernel c)
          else None
      | None => None end end
  else None else None.

(** ** Reachability of [tr_native_plan_of] in the TF32 input-range route *)
Definition trc_reached_plan_of premises origin bits flags sites function : option tg_print_plan :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _ => None
  | None =>
      if t3_requestedb function then None else
      match tmf_native_plan_of premises origin bits flags sites function with
      | Some _ => None
      | None =>
          match tqf_native_plan_of premises origin bits flags sites function,
                tq_native_plan_of origin bits flags sites function,
                sg_native_plan_of origin bits flags sites function,
                tc_native_plan_of origin bits flags sites function with
          | None, None, None, None => tr_native_plan_of premises origin bits flags sites function
          | _, _, _, _ => None end end end.

Theorem trc_reached_plan_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  trc_reached_plan_of premises origin bits flags sites function = Some plan ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan Reach.
  unfold trc_reached_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tb; [discriminate |].
  destruct (t3_requestedb function) eqn:T3; [discriminate |].
  destruct (tmf_native_plan_of _ _ _ _ _ _) eqn:Tmf; [discriminate |].
  destruct (tqf_native_plan_of _ _ _ _ _ _) eqn:Tqf; [discriminate |].
  destruct (tq_native_plan_of _ _ _ _ _) eqn:Tq; [discriminate |].
  destruct (sg_native_plan_of _ _ _ _ _) eqn:Sg; [discriminate |].
  destruct (tc_native_plan_of _ _ _ _ _) eqn:Tc; [discriminate |].
  unfold tb_function_selected; rewrite Tb.
  unfold tir_function_selected; rewrite T3, Tmf.
  unfold tqf_premised_function_selected; rewrite Tqf.
  unfold tq_premised_function_selected; rewrite Tq, Sg, Tc, Reach.
  reflexivity.
Qed.

(** ** Labelled single-function and module-level emission *)
Inductive trc_label := TrcAsyncSyncProved | TrcLegacy.

Definition trc_one_function (source : normalized_module) : option normalized_function :=
  match module_items source with
  | [GpuModuleItem gpu] => match gpu_module_functions gpu with [function] => Some function | _ => None end
  | _ => None end.

Definition trc_one_role (k : vkernel) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * Tf32RowConvComposite.trc_ns)) Tf32RowConvComposite.trc_nt)
      (solo (vk_trace Tf32RowConvComposite.trc_ns Tf32RowConvComposite.trc_nt bo tc k)) /\
    thread_settled (vk_trace Tf32RowConvComposite.trc_ns Tf32RowConvComposite.trc_nt bo tc k).

(** Route 1: plain and packed [Tf32RowConv] stages reached in the TF32 input-range route.
    Returns [(TrcAsyncSyncProved, Some text)] when the stage is a reached row-run plan whose
    composite passes its gate, and [(TrcLegacy, None)] otherwise so the caller keeps the
    existing input-range text unchanged. *)
Definition print_contract_bounds_module_checked_with_tf32_row_composite premises origin bits (iw : index_width)
    (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source : trc_label * option string :=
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
              match trc_reached_plan_of premises origin bits flags sites function with
              | Some plan =>
                  match trc_function_text origin flags prefix plan function with
                  | Some text =>
                      (TrcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | None => (TrcLegacy, None) end
              | None => (TrcLegacy, None) end
          | None => (TrcLegacy, None) end
        else (TrcLegacy, None)
    | _, _ => (TrcLegacy, None) end
  else (TrcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_row_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_row_composite premises origin bits iw include_noalias parameters schema source = (TrcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_composite in H.
  destruct (cache_module_contract_checkedb schema source); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan iw parameters schema source) as [sites|]; [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan parameters schema source) as [aligned|]; [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function source); [| injection H as <-; reflexivity].
  destruct (trc_reached_plan_of _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (trc_function_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_row_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_row_composite premises origin bits iw include_noalias parameters schema source = (TrcAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      trc_cfg_of plan (tr_packed_requestedb function) (normalized_block_arguments header) = Some c /\
      trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (trc_reached_plan_of _ _ _ _ _ _) as [plan|] eqn:Plan; [| discriminate].
  destruct (trc_function_text _ _ _ _ _) as [text|] eqn:Text; [| discriminate].
  injection H as <-.
  unfold trc_function_text in Text.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (trc_cfg_of plan (tr_packed_requestedb function) (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (trc_optinb origin c); [| discriminate].
  pose proof (trc_emit_with_gate _ _ _ _ _ _ _ Text) as Gate.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |].
  exact (trc_gateb_one_role c _ Gate).
Qed.

(** Route 2: [contraction.tf32_row_conv_epilogue] stages whose epilogue uses allowlisted ops.
    Refuses ([None]) under [TrcLegacy] (legacy printer retired, #1706 Wave 2). *)
Definition print_contract_bounds_module_checked_with_tf32_row_epilogue_composite premises origin bits (iw : index_width)
    (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source : trc_label * option string :=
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
              match tre_native_plan_of premises origin bits flags sites aligned function with
              | Some plan =>
                  match trce_function_text origin flags prefix plan function with
                  | Some text =>
                      (TrcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | None => (TrcLegacy, None) end
              | None => (TrcLegacy, None) end
          | None => (TrcLegacy, None) end
        else (TrcLegacy, None)
    | _, _ => (TrcLegacy, None) end
  else (TrcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_row_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TrcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_epilogue_composite in H.
  destruct (cache_module_contract_checkedb schema source); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan iw parameters schema source) as [sites|]; [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan parameters schema source) as [aligned|]; [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function source); [| injection H as <-; reflexivity].
  destruct (tre_native_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (trce_function_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_row_epilogue_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_row_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TrcAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      trce_cfg_of plan (normalized_block_arguments header) = Some c /\
      trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_epilogue_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tre_native_plan_of _ _ _ _ _ _ _) as [plan|] eqn:Plan; [| discriminate].
  destruct (trce_function_text _ _ _ _ _) as [text|] eqn:Text; [| discriminate].
  injection H as <-.
  unfold trce_function_text in Text.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (trce_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (trc_optinb origin c); [| discriminate].
  pose proof (trc_emit_with_gate _ _ _ _ _ _ _ Text) as Gate.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |].
  exact (trc_gateb_one_role c _ Gate).
Qed.

(** Route 3: [contraction.tf32_row_conv_interleave] stages whose epilogue and layout are covered.
    Refuses ([None]) under [TrcLegacy] (legacy printer retired, #1706 Wave 2). *)
Definition print_contract_bounds_module_checked_with_tf32_row_interleave_composite premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema grid source
    : trc_label * option string :=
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
              match tri_native_plan_of premises origin bits flags sites grid function with
              | Some plan =>
                  match trci_function_text origin flags prefix plan function with
                  | Some text =>
                      (TrcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | None => (TrcLegacy, None) end
              | None => (TrcLegacy, None) end
          | None => (TrcLegacy, None) end
        else (TrcLegacy, None)
    | _, _ => (TrcLegacy, None) end
  else (TrcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_row_interleave_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema grid source out,
    print_contract_bounds_module_checked_with_tf32_row_interleave_composite premises origin bits iw include_noalias
      parameters schema grid source = (TrcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema grid source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_interleave_composite in H.
  destruct (cache_module_contract_checkedb schema source); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan iw parameters schema source) as [sites|]; [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan parameters schema source) as [aligned|]; [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function source); [| injection H as <-; reflexivity].
  destruct (tri_native_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (trci_function_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_row_interleave_composite_proved :
  forall premises origin bits iw include_noalias parameters schema grid source out,
    print_contract_bounds_module_checked_with_tf32_row_interleave_composite premises origin bits iw include_noalias
      parameters schema grid source = (TrcAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      trci_cfg_of plan (normalized_block_arguments header) = Some c /\
      trc_gateb c (Tf32RowConvComposite.trc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      trc_one_role (Tf32RowConvComposite.trc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema grid source out H.
  unfold print_contract_bounds_module_checked_with_tf32_row_interleave_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tri_native_plan_of _ _ _ _ _ _ _) as [plan|] eqn:Plan; [| discriminate].
  destruct (trci_function_text _ _ _ _ _) as [text|] eqn:Text; [| discriminate].
  injection H as <-.
  unfold trci_function_text in Text.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (trci_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (trc_optinb origin c); [| discriminate].
  pose proof (trc_emit_with_gate _ _ _ _ _ _ _ Text) as Gate.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |].
  exact (trc_gateb_one_role c _ Gate).
Qed.

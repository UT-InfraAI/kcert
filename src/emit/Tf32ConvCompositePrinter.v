(** * The async-sync-proved generalized TF32 convolution & Conv1d composite printer
      (#1697, #1706 Wave 2 Slice 2)

    Prints the composite terms of analyses/staged/Tf32ConvComposite.v in place of:
    1. [Tf32ConvPrinter] (guard-free, guarded, narrow, prerounded, periodic, flipped,
       partial, multiblock, bias, 3-stage and 4-stage [tg_pipeb]),
    2. [Tf32MmaPrinter] (guarded Conv1d),
    3. [SplitTf32ConvPrinter] (3-component [contraction.split_tf32_conv]), and
    4. [Tf32RowConvEpiloguePrinter] direct-class stages ([tre_direct_classb]).

    Legacy printers remain in place as fallback; every stage emitted with
    [TgcAsyncSyncProved] passed [tgc_gateb] ([tgc_gateb_one_role]), and every stage
    emitted with [TgcConv1dProved] passed [tcc1d_gateb] ([tcc1d_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncRingTrail AsyncVxKernel AsyncTrailKernel.
From Kcert.Analyses.staged Require Tf32RowConvComposite Tf32ConvComposite.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter AsyncKernelExtPrinter Tf32ConvPlan Tf32Dispatch WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaConvFoldPrinter WgmmaPresplitEpiloguePrinter WgmmaTf32CompositePrinter Tf32RowConvCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration construction for [tgc] and [tcc1d] *)
Definition tgc_coveredb (plan : tg_print_plan) : bool :=
  let s := tgp_shape plan in
  let gm := tgp_geometry plan in
  let mblock := tg_mblock gm in
  let wn : nat := if Nat.leb mblock 64 then 4%nat else 2%nat in
  let wm : nat := (mblock / (4 / wn))%nat in
  let wns : nat := (tg_slots gm / wn)%nat in
  Nat.ltb 0 (tg_out_channels s) && Nat.ltb 0 (tg_in_channels s) &&
  Nat.ltb 0 (tg_depth s) && Nat.ltb 0 (tg_height s) && Nat.ltb 0 (tg_width s) &&
  Nat.ltb 0 (tg_kernel_d s) && Nat.ltb 0 (tg_kernel_h s) && Nat.ltb 0 (tg_kernel_w s) &&
  Nat.ltb 0 (tg_out_d s) && Nat.ltb 0 (tg_out_h s) && Nat.ltb 0 (tg_out_w s) &&
  Nat.ltb 0 mblock && Nat.ltb 0 (tg_mblocks s gm) &&
  Nat.ltb 0 (tg_slots gm) && Nat.ltb 0 (tg_cols gm) && Nat.ltb 0 (tg_trows gm) &&
  Nat.ltb 0 (wm / 16)%nat && Nat.ltb 0 (wns / 8)%nat &&
  Nat.ltb 0 (tg_chunks s) && Nat.ltb 0 (tg_avp gm) && Nat.ltb 0 (tg_bvp s gm) &&
  (negb (tg_weight_flipped s) || Nat.ltb 0 (mblock / 8)%nat).

Definition tgc_cfg_of_with (plan : tg_print_plan) (guarded : bool) (flagged : option (nat * nat))
    (three : bool) (epi : option Tf32RowConvComposite.trc_epilogue) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tgc :=
  if tgc_coveredb plan then
    let s := tgp_shape plan in
    let gm := tgp_geometry plan in
    match trc_binding header (tgp_input plan), trc_binding header (tgp_weight plan),
          trc_binding header (tgp_output plan), trc_binding header (tgp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let bias_opt :=
            if tg_bias s then
              match trc_binding header (tgp_bias plan) with
              | Some (bty, btext) => Some (Some (tgp_bias plan, bty, btext))
              | None => None
              end
            else Some None in
          match bias_opt with
          | Some bias =>
              let m := trc_max_id header in
              Some (Tf32ConvComposite.mk_tgc
                (tgp_input plan) (tgp_weight plan) (tgp_output plan) (tgp_rows plan)
                xty wty oty xtext wtext otext bias
                (m + 1) (m + 2) (m + 3) (m + 4)
                (tg_out_channels s) (tg_in_channels s)
                (tg_depth s) (tg_height s) (tg_width s)
                (tg_kernel_d s) (tg_kernel_h s) (tg_kernel_w s)
                (tg_stride_d s) (tg_stride_h s) (tg_stride_w s)
                (tg_dilation_d s) (tg_dilation_h s) (tg_dilation_w s)
                (tg_pad_d s) (tg_pad_h s) (tg_pad_w s)
                (tg_out_d s) (tg_out_h s) (tg_out_w s)
                (tg_mblock gm) (tg_mblocks s gm)
                (tg_slots gm) (tg_cols gm) (tg_trows gm)
                (tgp_grid plan) (tg_weight_flipped s) guarded flagged three epi)
          | None => None
          end
        else None
    | _, _, _, _ => None
    end
  else None.

Definition tgc_cfg_of_conv (plan : tg_print_plan) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tgc :=
  tgc_cfg_of_with plan (negb (tgp_guard_free plan)) None false None header.

Definition tgc_cfg_of_flagged (plan : tg_print_plan) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tgc :=
  tgc_cfg_of_with plan true (Some (tp_flag_x plan, tp_flag_w plan)) false None header.

Definition tgc_cfg_of_split3 (plan : tg_print_plan) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tgc :=
  tgc_cfg_of_with plan false None true None header.

Definition tgc_cfg_of_epilogue (plan : tre_print_plan) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tgc :=
  let conv := trep_conv plan in
  if negb (tr_legacy_classb (tgp_shape conv)) then
    match trce_epilogue_of plan header with
    | Some e => tgc_cfg_of_with conv false None false (Some e) header
    | None => None
    end
  else None.

Definition tcc1d_coveredb (plan : tc_print_plan) : bool :=
  let s := tcp_shape plan in
  tc_shape_validb s &&
  Nat.ltb 0 (tc_warps s) && Nat.ltb 0 (tc_steps s) &&
  Nat.ltb 0 (tc_tiles_per_row s) && Nat.ltb 0 (tc_out_length s) &&
  Nat.ltb 0 (tc_tile s / 8)%nat.

Definition tcc1d_cfg_of (plan : tc_print_plan) (header : list (nat * normalized_type))
    : option Tf32ConvComposite.tcc1d :=
  if tcc1d_coveredb plan then
    let s := tcp_shape plan in
    match trc_binding header (tcp_input plan), trc_binding header (tcp_weight plan),
          trc_binding header (tcp_output plan), trc_binding header (tcp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let m := trc_max_id header in
          Some (Tf32ConvComposite.mk_tcc1d
            (tcp_input plan) (tcp_weight plan) (tcp_output plan) (tcp_rows plan)
            xty wty oty xtext wtext otext
            (m + 1) (m + 2) (m + 3) (m + 4)
            (tc_out_channels s) (tc_in_channels s) (tc_kernel s) (tc_length s) (tc_tile s)
            (tcp_grid plan))
        else None
    | _, _, _, _ => None
    end
  else None.

(** ** Gates, bodies, and one-role soundness *)
Definition tgc_gateb (c : Tf32ConvComposite.tgc) (k : vkernel) : bool :=
  let prog := vk_prog (Tf32ConvComposite.tgc_ns c) k in
  Tf32ConvComposite.tgc_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition tgc_one_role (c : Tf32ConvComposite.tgc) (k : vkernel) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * Tf32ConvComposite.tgc_ns c)) Tf32ConvComposite.tgc_nt)
      (solo (vk_trace (Tf32ConvComposite.tgc_ns c) Tf32ConvComposite.tgc_nt bo tc k)) /\
    thread_settled (vk_trace (Tf32ConvComposite.tgc_ns c) Tf32ConvComposite.tgc_nt bo tc k).

Lemma tgc_gateb_one_role : forall c k, tgc_gateb c k = true -> tgc_one_role c k.
Proof.
  intros c k Gate. unfold tgc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32ConvComposite.tgc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition tcc1d_gateb (c : Tf32ConvComposite.tcc1d) (k : tkernel) : bool :=
  let prog := tk_prog Tf32ConvComposite.c1_ns k in
  Tf32ConvComposite.tcc1d_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition tcc1d_one_role (c : Tf32ConvComposite.tcc1d) (k : tkernel) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * Tf32ConvComposite.c1_ns)) (Tf32ConvComposite.c1_nt c))
      (solo (tk_trace Tf32ConvComposite.c1_ns (Tf32ConvComposite.c1_nt c) bo tc k)) /\
    thread_settled (tk_trace Tf32ConvComposite.c1_ns (Tf32ConvComposite.c1_nt c) bo tc k).

Lemma tcc1d_gateb_one_role : forall c k, tcc1d_gateb c k = true -> tcc1d_one_role c k.
Proof.
  intros c k Gate. unfold tcc1d_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32ConvComposite.tcc1d_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition tgc_body (c : Tf32ConvComposite.tgc) (k : vkernel) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32ConvComposite.tgc_plan c))) ++
  trc_prelude_line (Tf32ConvComposite.gc_px c) (Tf32ConvComposite.gc_x c) (Tf32ConvComposite.gc_xtext c) ++
  trc_prelude_line (Tf32ConvComposite.gc_pw c) (Tf32ConvComposite.gc_w c) (Tf32ConvComposite.gc_wtext c) ++
  trc_prelude_line (Tf32ConvComposite.gc_po c) (Tf32ConvComposite.gc_o c) (Tf32ConvComposite.gc_otext c) ++
  Tf32ConvComposite.tgc_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition tcc1d_body (c : Tf32ConvComposite.tcc1d) (k : tkernel) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32ConvComposite.tcc1d_plan c))) ++
  trc_prelude_line (Tf32ConvComposite.c1_px c) (Tf32ConvComposite.c1_x c) (Tf32ConvComposite.c1_xtext c) ++
  trc_prelude_line (Tf32ConvComposite.c1_pw c) (Tf32ConvComposite.c1_w c) (Tf32ConvComposite.c1_wtext c) ++
  trc_prelude_line (Tf32ConvComposite.c1_po c) (Tf32ConvComposite.c1_o c) (Tf32ConvComposite.c1_otext c) ++
  Tf32ConvComposite.tcc1d_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition tgc_optinb (origin : option subgroup_native_origin) (bytes : nat) : bool :=
  match origin with
  | Some original => Nat.leb bytes (subgroup_origin_optin_workgroup_bytes original)
  | None => false
  end.

Definition tgc_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : Tf32ConvComposite.tgc) (k : vkernel) : option string :=
  if tgc_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ tgc_body c k) declarations)
    | _, _, _ => None
    end
  else None.

Lemma tgc_emit_with_gate : forall flags prefix source header c k text,
  tgc_emit_with flags prefix source header c k = Some text -> tgc_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold tgc_emit_with in Emitted. destruct (tgc_gateb c k); [reflexivity | discriminate].
Qed.

Definition tcc1d_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : Tf32ConvComposite.tcc1d) (k : tkernel) : option string :=
  if tcc1d_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ tcc1d_body c k) declarations)
    | _, _, _ => None
    end
  else None.

Lemma tcc1d_emit_with_gate : forall flags prefix source header c k text,
  tcc1d_emit_with flags prefix source header c k = Some text -> tcc1d_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold tcc1d_emit_with in Emitted. destruct (tcc1d_gateb c k); [reflexivity | discriminate].
Qed.

(** ** Reached-plan classification across both TF32 routes *)
Inductive tgc_reached_plan :=
| TgrConv (plan : tg_print_plan)
| TgrFlagged (plan : tg_print_plan)
| TgrSplit3 (plan : tg_print_plan)
| TgrConv1d (plan : tc_print_plan).

Definition tgc_reached_cfg (rp : tgc_reached_plan) (header : list (nat * normalized_type))
    : option (Tf32ConvComposite.tgc + Tf32ConvComposite.tcc1d) :=
  match rp with
  | TgrConv plan => match tgc_cfg_of_conv plan header with Some c => Some (inl c) | None => None end
  | TgrFlagged plan => match tgc_cfg_of_flagged plan header with Some c => Some (inl c) | None => None end
  | TgrSplit3 plan => match tgc_cfg_of_split3 plan header with Some c => Some (inl c) | None => None end
  | TgrConv1d plan => match tcc1d_cfg_of plan header with Some c => Some (inr c) | None => None end
  end.

Inductive tgc_label := TgcAsyncSyncProved | TgcConv1dProved | TgcLegacy.

Definition tgc_emit_reached origin flags prefix (rp : tgc_reached_plan) (source : normalized_function)
    : tgc_label * option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match tgc_reached_cfg rp (normalized_block_arguments header) with
      | Some (inl c) =>
          if tgc_optinb origin (sp_smem_bytes (Tf32ConvComposite.tgc_plan c)) then
            match tgc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32ConvComposite.tgc_kernel c) with
            | Some text => (TgcAsyncSyncProved, Some text)
            | None => (TgcLegacy, None)
            end
          else (TgcLegacy, None)
      | Some (inr c) =>
          if tgc_optinb origin (sp_smem_bytes (Tf32ConvComposite.tcc1d_plan c)) then
            match tcc1d_emit_with flags prefix source (normalized_block_arguments header) c (Tf32ConvComposite.tcc1d_kernel c) with
            | Some text => (TgcConv1dProved, Some text)
            | None => (TgcLegacy, None)
            end
          else (TgcLegacy, None)
      | None => (TgcLegacy, None)
      end
    end
  else (TgcLegacy, None) else (TgcLegacy, None).

Lemma tgc_emit_reached_legacy : forall origin flags prefix rp source out,
  tgc_emit_reached origin flags prefix rp source = (TgcLegacy, out) -> out = None.
Proof.
  intros origin flags prefix rp source out H. unfold tgc_emit_reached in H.
  destruct (normalized_native_argument_mask_valid _ _); [| injection H as <-; reflexivity].
  destruct (_ && _ && _ && _); [| injection H as <-; reflexivity].
  destruct (function_body source) as [header body].
  destruct (tgc_reached_cfg rp (normalized_block_arguments header)) as [[c|c]|];
    [| | injection H as <-; reflexivity].
  - destruct (tgc_optinb _ _); [| injection H as <-; reflexivity].
    destruct (tgc_emit_with _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
  - destruct (tgc_optinb _ _); [| injection H as <-; reflexivity].
    destruct (tcc1d_emit_with _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma tgc_emit_reached_proved : forall origin flags prefix rp source out,
  tgc_emit_reached origin flags prefix rp source = (TgcAsyncSyncProved, out) ->
  exists header body c text,
    function_body source = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
    tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
    out = Some text /\
    tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros origin flags prefix rp source out H. unfold tgc_emit_reached in H.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (tgc_reached_cfg rp (normalized_block_arguments header)) as [[c|c]|] eqn:Cfg; [| | discriminate].
  - destruct (tgc_optinb _ _); [| discriminate].
    destruct (tgc_emit_with _ _ _ _ _ _) as [text|] eqn:Em; [| discriminate].
    injection H as <-.
    pose proof (tgc_emit_with_gate _ _ _ _ _ _ _ Em) as Gate.
    exists header, body, c, text.
    split; [reflexivity |]. split; [exact Cfg |]. split; [exact Gate |]. split; [reflexivity |].
    exact (tgc_gateb_one_role c _ Gate).
  - destruct (tgc_optinb _ _); [| discriminate].
    destruct (tcc1d_emit_with _ _ _ _ _ _); discriminate.
Qed.

Lemma tgc_emit_reached_conv1d : forall origin flags prefix rp source out,
  tgc_emit_reached origin flags prefix rp source = (TgcConv1dProved, out) ->
  exists header body c text,
    function_body source = NormalizedRegion header body /\
    tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
    tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
    out = Some text /\
    tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros origin flags prefix rp source out H. unfold tgc_emit_reached in H.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (tgc_reached_cfg rp (normalized_block_arguments header)) as [[c|c]|] eqn:Cfg; [| | discriminate].
  - destruct (tgc_optinb _ _); [| discriminate].
    destruct (tgc_emit_with _ _ _ _ _ _); discriminate.
  - destruct (tgc_optinb _ _); [| discriminate].
    destruct (tcc1d_emit_with _ _ _ _ _ _) as [text|] eqn:Em; [| discriminate].
    injection H as <-.
    pose proof (tcc1d_emit_with_gate _ _ _ _ _ _ _ Em) as Gate.
    exists header, body, c, text.
    split; [reflexivity |]. split; [exact Cfg |]. split; [exact Gate |]. split; [reflexivity |].
    exact (tcc1d_gateb_one_role c _ Gate).
Qed.

(** ** Route 1: Input-range TF32 route ([tb_function_selected]) *)
Definition tgc_input_range_plan_of (allowed : bool) premises origin bits flags sites function
    : option tgc_reached_plan :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _ => None
  | None =>
      if t3_requestedb function then
        if allowed then
          match t3_native_plan_of premises origin bits flags sites function with
          | Some plan => Some (TgrSplit3 plan)
          | None => None
          end
        else None
      else
        match tmf_native_plan_of premises origin bits flags sites function with
        | Some _ => None
        | None =>
            match tqf_native_plan_of premises origin bits flags sites function with
            | Some _ => None
            | None =>
                match tq_native_plan_of origin bits flags sites function,
                      sg_native_plan_of origin bits flags sites function,
                      tm_native_plan_of origin bits flags sites function with
                | None, None, None =>
                    match tc_native_plan_of origin bits flags sites function with
                    | Some plan => Some (TgrConv1d plan)
                    | None =>
                        match tr_native_plan_of premises origin bits flags sites function with
                        | Some _ => None
                        | None =>
                            match tg_premised_plan_of premises origin bits flags sites function with
                            | Some plan => Some (TgrConv plan)
                            | None =>
                                match tg_native_plan_of origin bits flags sites function with
                                | Some plan => Some (TgrConv plan)
                                | None =>
                                    match tp_native_plan_of origin bits flags sites function with
                                    | Some plan => Some (TgrFlagged plan)
                                    | None => None
                                    end
                                end
                            end
                        end
                    end
                | _, _, _ => None
                end
            end
        end
  end.

Theorem tgc_input_range_plan_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function rp,
  tgc_input_range_plan_of allowed premises origin bits flags sites function = Some rp ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function rp Reach.
  unfold tgc_input_range_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tb; [discriminate |].
  unfold tb_function_selected; rewrite Tb.
  unfold tir_function_selected.
  destruct (t3_requestedb function) eqn:T3; [reflexivity |].
  destruct (tmf_native_plan_of _ _ _ _ _ _) eqn:Tmf; [discriminate |].
  unfold tqf_premised_function_selected.
  destruct (tqf_native_plan_of _ _ _ _ _ _) eqn:Tqf; [discriminate |].
  unfold tq_premised_function_selected, tq_premised_function_selected_base.
  destruct (tq_native_plan_of _ _ _ _ _) eqn:Tq; [discriminate |].
  destruct (sg_native_plan_of _ _ _ _ _) eqn:Sg; [discriminate |].
  destruct (tm_native_plan_of _ _ _ _ _) eqn:Tm; [discriminate |].
  destruct (tc_native_plan_of _ _ _ _ _) as [c1plan|] eqn:Tc.
  - unfold tq_print_function_selected, tq_gemm_selected, tg_print_function_selected.
    destruct (tr_native_plan_of premises origin bits flags sites function);
      destruct (tg_premised_plan_of premises origin bits flags sites function);
      rewrite Tq, Tm, Sg, Tc; reflexivity.
  - destruct (tr_native_plan_of _ _ _ _ _ _) eqn:Tr; [discriminate |].
    destruct (tg_premised_plan_of _ _ _ _ _ _) as [gplan|] eqn:Tgp; [reflexivity |].
    unfold tq_print_function_selected, tq_gemm_selected, tg_print_function_selected.
    rewrite Tq, Tm, Sg, Tc.
    destruct (tg_native_plan_of _ _ _ _ _) as [gplan|] eqn:Tg; [reflexivity |].
    destruct (tp_native_plan_of _ _ _ _ _) as [pplan|] eqn:Tp; [reflexivity | discriminate].
Qed.

Definition print_contract_bounds_module_checked_with_tf32_conv_input_range (allowed : bool) premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tgc_label * option string :=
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
              match tgc_input_range_plan_of allowed premises origin bits flags sites function with
              | Some rp =>
                  match tgc_emit_reached origin flags prefix rp function with
                  | (TgcAsyncSyncProved, Some text) =>
                      (TgcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | (TgcConv1dProved, Some text) =>
                      (TgcConv1dProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (TgcLegacy, None)
                  end
              | None => (TgcLegacy, None)
              end
          | None => (TgcLegacy, None)
          end
        else (TgcLegacy, None)
    | _, _ => (TgcLegacy, None)
    end
  else (TgcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_conv_input_range_legacy :
  forall allowed premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_input_range allowed premises origin bits iw include_noalias parameters schema source = (TgcLegacy, out) ->
    out = None.
Proof.
  intros allowed premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_input_range in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tgc_input_range_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tgc_emit_reached _ _ _ _ _) as [[| |] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_conv_input_range_proved :
  forall allowed premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_input_range allowed premises origin bits iw include_noalias parameters schema source = (TgcAsyncSyncProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
      tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros allowed premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_input_range in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tgc_input_range_plan_of _ _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tgc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate | discriminate].
  injection H as <-.
  destruct (tgc_emit_reached_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_conv_input_range_conv1d :
  forall allowed premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_input_range allowed premises origin bits iw include_noalias parameters schema source = (TgcConv1dProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
      tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros allowed premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_input_range in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tgc_input_range_plan_of _ _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tgc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [discriminate | | discriminate].
  injection H as <-.
  destruct (tgc_emit_reached_conv1d _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

(** ** Route 2: Non-premised TF32 route ([wpe_print_function_selected]) *)
Definition tgc_wgmma_freeb (wgmma tma : bool) origin bits flags sites function : bool :=
  if wgmma then
    wgc_outer_freeb tma origin bits flags sites function &&
    wgc_isnone (wg_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wgs_native_plan_of origin bits flags sites function)
  else true.

Definition tgc_tf32_plan_of (wgmma tma : bool) origin bits flags sites function
    : option tgc_reached_plan :=
  if tgc_wgmma_freeb wgmma tma origin bits flags sites function then
    match tq_native_plan_of origin bits flags sites function,
          tm_native_plan_of origin bits flags sites function,
          sg_native_plan_of origin bits flags sites function with
    | None, None, None =>
        match tc_native_plan_of origin bits flags sites function with
        | Some plan => Some (TgrConv1d plan)
        | None =>
            match tg_native_plan_of origin bits flags sites function with
            | Some plan => Some (TgrConv plan)
            | None =>
                match tp_native_plan_of origin bits flags sites function with
                | Some plan => Some (TgrFlagged plan)
                | None => None
                end
            end
        end
    | _, _, _ => None
    end
  else None.

Theorem tgc_tf32_plan_wpe : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function rp,
  tgc_tf32_plan_of wgmma tma origin bits flags sites function = Some rp ->
  ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function = None.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function rp Reach.
  unfold tgc_tf32_plan_of in Reach.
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
  rewrite Wstep. unfold tq_print_function_selected, tq_gemm_selected, tg_print_function_selected.
  destruct (tq_native_plan_of _ _ _ _ _) eqn:Tq; [discriminate |].
  destruct (tm_native_plan_of _ _ _ _ _) eqn:Tm; [discriminate |].
  destruct (sg_native_plan_of _ _ _ _ _) eqn:Sg; [discriminate |].
  destruct (tc_native_plan_of _ _ _ _ _) as [c1plan|] eqn:Tc; [reflexivity |].
  destruct (tg_native_plan_of _ _ _ _ _) as [gplan|] eqn:Tg; [reflexivity |].
  destruct (tp_native_plan_of _ _ _ _ _) as [pplan|] eqn:Tp; [reflexivity | discriminate].
Qed.

Definition print_contract_bounds_module_checked_with_tf32_conv_composite (wgmma tma : bool) origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tgc_label * option string :=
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
              match tgc_tf32_plan_of wgmma tma origin bits flags sites function with
              | Some rp =>
                  match tgc_emit_reached origin flags prefix rp function with
                  | (TgcAsyncSyncProved, Some text) =>
                      (TgcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | (TgcConv1dProved, Some text) =>
                      (TgcConv1dProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (TgcLegacy, None)
                  end
              | None => (TgcLegacy, None)
              end
          | None => (TgcLegacy, None)
          end
        else (TgcLegacy, None)
    | _, _ => (TgcLegacy, None)
    end
  else (TgcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_conv_composite_legacy :
  forall wgmma tma origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_composite wgmma tma origin bits iw include_noalias parameters schema source = (TgcLegacy, out) ->
    out = None.
Proof.
  intros wgmma tma origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tgc_tf32_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tgc_emit_reached _ _ _ _ _) as [[| |] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_conv_composite_proved :
  forall wgmma tma origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_composite wgmma tma origin bits iw include_noalias parameters schema source = (TgcAsyncSyncProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tgc_reached_cfg rp (normalized_block_arguments header) = Some (inl c) /\
      tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros wgmma tma origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tgc_tf32_plan_of _ _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tgc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate | discriminate].
  injection H as <-.
  destruct (tgc_emit_reached_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_conv_composite_conv1d :
  forall wgmma tma origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_conv_composite wgmma tma origin bits iw include_noalias parameters schema source = (TgcConv1dProved, out) ->
    exists function rp header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tgc_reached_cfg rp (normalized_block_arguments header) = Some (inr c) /\
      tcc1d_gateb c (Tf32ConvComposite.tcc1d_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tcc1d_one_role c (Tf32ConvComposite.tcc1d_kernel c).
Proof.
  intros wgmma tma origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_conv_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tgc_tf32_plan_of _ _ _ _ _ _ _) as [rp|] eqn:Rp; [| discriminate].
  destruct (tgc_emit_reached _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [discriminate | | discriminate].
  injection H as <-.
  destruct (tgc_emit_reached_conv1d _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, rp, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

(** ** Route 3: Direct-class [contraction.tf32_row_conv_epilogue] stages ([tre_direct_classb]) *)
Definition tgce_function_text origin flags prefix (plan : tre_print_plan) (source : normalized_function)
    : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match tgc_cfg_of_epilogue plan (normalized_block_arguments header) with
      | Some c =>
          if tgc_optinb origin (sp_smem_bytes (Tf32ConvComposite.tgc_plan c)) then
            tgc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32ConvComposite.tgc_kernel c)
          else None
      | None => None
      end
    end
  else None else None.

Definition print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tgc_label * option string :=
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
                  match tgce_function_text origin flags prefix plan function with
                  | Some text =>
                      (TgcAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | None => (TgcLegacy, None)
                  end
              | None => (TgcLegacy, None)
              end
          | None => (TgcLegacy, None)
          end
        else (TgcLegacy, None)
    | _, _ => (TgcLegacy, None)
    end
  else (TgcLegacy, None).

Theorem print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TgcLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tre_native_plan_of _ _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tgce_function_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite premises origin bits iw include_noalias parameters schema source = (TgcAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tgc_cfg_of_epilogue plan (normalized_block_arguments header) = Some c /\
      tgc_gateb c (Tf32ConvComposite.tgc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tgc_one_role c (Tf32ConvComposite.tgc_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_direct_epilogue_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tre_native_plan_of _ _ _ _ _ _ _) as [plan|] eqn:Plan; [| discriminate].
  destruct (tgce_function_text _ _ _ _ _) as [text|] eqn:Text; [| discriminate].
  injection H as <-.
  unfold tgce_function_text in Text.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (tgc_cfg_of_epilogue plan (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (tgc_optinb origin _); [| discriminate].
  pose proof (tgc_emit_with_gate _ _ _ _ _ _ _ Text) as Gate.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |].
  exact (tgc_gateb_one_role c _ Gate).
Qed.

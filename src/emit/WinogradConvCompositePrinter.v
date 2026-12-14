(** * The async-sync-proved fused FP32 Winograd F(2x2, 3x3) composite printer
      (#1697, #1706 Wave 2 Slice 5)

    Prints the composite term of analyses/staged/WinogradConvComposite.v in place of
    [WinogradConvPrinter.wq_print_function] (the 3-integer Winograd launch form of
    [contraction.ordered_fp32_conv]).

    The legacy printer remains in place as fallback; every stage emitted with
    [WgConvAsyncSyncProved] passed [wgc_gateb] ([wgc_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import WinogradConv EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole.
From Kcert.Analyses.staged Require WinogradConvComposite.
From Kcert.Analyses.transpose Require Import TransposeRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan OrderedPhaseConvPlan WinogradConvPlan TransposeTilesPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter AsyncKernelExtPrinter Tf32ConvPlan Tf32RowConvCompositePrinter Tf32ConvCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration construction *)
Definition wgc_coveredb (plan : wq_print_plan) : bool :=
  let s := wqp_shape plan in
  let l := wqp_launch plan in
  wq_launch_printb l &&
  wq_shape_printb s &&
  Nat.ltb 0 (wl_grid l) &&
  Nat.ltb 0 (wg_ic s / 8) &&
  Nat.ltb 0 (wg_height s) &&
  Nat.ltb 0 (wg_width s) &&
  Nat.ltb 2 (wg_height s + 2 * wg_pad_h s) &&
  Nat.ltb 2 (wg_width s + 2 * wg_pad_w s).

Definition wgc_cfg_of (plan : wq_print_plan) (header : list (nat * normalized_type))
    : option WinogradConvComposite.wgc :=
  if wgc_coveredb plan then
    let s := wqp_shape plan in
    let l := wqp_launch plan in
    match trc_binding header (wqp_input plan), trc_binding header (wqp_weight plan),
          trc_binding header (wqp_output plan), trc_binding header (wqp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let m := trc_max_id header in
          Some (WinogradConvComposite.mk_wgc
            (wqp_input plan) (wqp_weight plan) (wqp_output plan) (wqp_rows plan)
            xty wty oty xtext wtext otext
            (m + 1) (m + 2) (m + 3) (m + 4)
            (wg_ic s) (wg_oc s) (wg_height s) (wg_width s)
            (wg_pad_h s) (wg_pad_w s)
            (wl_trows l) (wl_grid l))
        else None
    | _, _, _, _ => None
    end
  else None.

(** ** Gate, body, and one-role soundness *)
Definition wgc_gateb (c : WinogradConvComposite.wgc) (k : WinogradConvComposite.wg_kernel) : bool :=
  let prog := WinogradConvComposite.wg_prog k in
  WinogradConvComposite.wgc_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wgc_one_role (k : WinogradConvComposite.wg_kernel) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g WinogradConvComposite.wg_nslot WinogradConvComposite.wg_nt)
      (solo (WinogradConvComposite.wg_trace bo tc k)) /\
    thread_settled (WinogradConvComposite.wg_trace bo tc k).

Lemma wgc_gateb_one_role : forall c k, wgc_gateb c k = true -> wgc_one_role k.
Proof.
  intros c k Gate. unfold wgc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (WinogradConvComposite.wgc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition wgc_body (c : WinogradConvComposite.wgc) (k : WinogradConvComposite.wg_kernel) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (WinogradConvComposite.wgc_plan c))) ++
  trc_prelude_line (WinogradConvComposite.wg_px c) (WinogradConvComposite.wg_x c) (WinogradConvComposite.wg_xtext c) ++
  trc_prelude_line (WinogradConvComposite.wg_pw c) (WinogradConvComposite.wg_w c) (WinogradConvComposite.wg_wtext c) ++
  trc_prelude_line (WinogradConvComposite.wg_po c) (WinogradConvComposite.wg_o c) (WinogradConvComposite.wg_otext c) ++
  WinogradConvComposite.wgc_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition wgc_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : WinogradConvComposite.wgc) (k : WinogradConvComposite.wg_kernel) : option string :=
  if wgc_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ wgc_body c k)
          (declarations ++ ["nvvm.minctasm = 2 : i32"]))
    | _, _, _ => None
    end
  else None.

Lemma wgc_emit_with_gate : forall flags prefix source header c k text,
  wgc_emit_with flags prefix source header c k = Some text -> wgc_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold wgc_emit_with in Emitted. destruct (wgc_gateb c k); [reflexivity | discriminate].
Qed.

Inductive wg_conv_label := WgConvAsyncSyncProved | WgConvLegacy.

Definition wgc_emit_plan origin flags prefix (plan : wq_print_plan) (source : normalized_function)
    : wg_conv_label * option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match wgc_cfg_of plan (normalized_block_arguments header) with
      | Some c =>
          if tgc_optinb origin (sp_smem_bytes (WinogradConvComposite.wgc_plan c)) then
            match wgc_emit_with flags prefix source (normalized_block_arguments header) c
                    (WinogradConvComposite.wgc_kernel c) with
            | Some text => (WgConvAsyncSyncProved, Some text)
            | None => (WgConvLegacy, None)
            end
          else (WgConvLegacy, None)
      | None => (WgConvLegacy, None)
      end
    end
  else (WgConvLegacy, None) else (WgConvLegacy, None).

Lemma wgc_emit_plan_legacy : forall origin flags prefix plan source out,
  wgc_emit_plan origin flags prefix plan source = (WgConvLegacy, out) -> out = None.
Proof.
  intros origin flags prefix plan source out H. unfold wgc_emit_plan in H.
  destruct (normalized_native_argument_mask_valid _ _); [| injection H as <-; reflexivity].
  destruct (_ && _ && _ && _); [| injection H as <-; reflexivity].
  destruct (function_body source) as [header body].
  destruct (wgc_cfg_of plan (normalized_block_arguments header)) as [c|]; [| injection H as <-; reflexivity].
  destruct (tgc_optinb _ _); [| injection H as <-; reflexivity].
  destruct (wgc_emit_with _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma wgc_emit_plan_proved : forall origin flags prefix plan source out,
  wgc_emit_plan origin flags prefix plan source = (WgConvAsyncSyncProved, out) ->
  exists header body c text,
    function_body source = NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header) = Some c /\
    wgc_gateb c (WinogradConvComposite.wgc_kernel c) = true /\
    out = Some text /\
    wgc_one_role (WinogradConvComposite.wgc_kernel c).
Proof.
  intros origin flags prefix plan source out H. unfold wgc_emit_plan in H.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (wgc_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (tgc_optinb _ _); [| discriminate].
  destruct (wgc_emit_with _ _ _ _ _ _) as [text|] eqn:Em; [| discriminate].
  injection H as <-.
  pose proof (wgc_emit_with_gate _ _ _ _ _ _ _ Em) as Gate.
  exists header, body, c, text.
  split; [reflexivity |]. split; [exact Cfg |]. split; [exact Gate |]. split; [reflexivity |].
  exact (wgc_gateb_one_role c _ Gate).
Qed.

(** Precedence check: whenever [wq_native_plan_of] selects a Winograd plan (3-integer launch),
    neither the 2-integer activated transpose ([tt_requested]) nor the 2-integer plain transpose
    ([tt_native_plan_of]) matches. *)
Theorem wgc_plan_matches_activated_transpose :
  forall origin bits integers flags sites function plan,
    wq_native_plan_of origin bits integers flags sites function = Some plan ->
    tt_requested integers = None /\
    tt_native_plan_of origin bits integers flags sites function = None.
Proof.
  intros origin bits integers flags sites function plan Wq.
  destruct (wq_native_plan_requires_recipe _ _ _ _ _ _ _ Wq) as (original & recipe & _ & _ & _ & Req & _).
  pose proof (wq_requested_length _ _ Req) as Hlen.
  assert (Htt : tt_requested integers = None).
  { destruct (tt_requested integers) as [tl|] eqn:E; [|reflexivity].
    pose proof (tt_requested_length _ _ E) as H2. rewrite Hlen in H2. discriminate. }
  split; [exact Htt|].
  unfold tt_native_plan_of. destruct origin; [|reflexivity].
  destruct (Z.eqb bits 64); [|reflexivity].
  destruct (tt_check_recipe function); [|reflexivity].
  rewrite Htt; reflexivity.
Qed.

Definition print_contract_bounds_module_checked_with_winograd_composite origin bits (integers : list Z)
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : wg_conv_label * option string :=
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
              match wq_native_plan_of origin bits integers flags sites function with
              | Some plan =>
                  match wgc_emit_plan origin flags prefix plan function with
                  | (WgConvAsyncSyncProved, Some text) =>
                      (WgConvAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                  | _ => (WgConvLegacy, None)
                  end
              | None => (WgConvLegacy, None)
              end
          | None => (WgConvLegacy, None)
          end
        else (WgConvLegacy, None)
    | _, _ => (WgConvLegacy, None)
    end
  else (WgConvLegacy, None).

Theorem print_contract_bounds_module_checked_with_winograd_composite_legacy :
  forall origin bits integers iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_winograd_composite origin bits integers iw include_noalias parameters schema source = (WgConvLegacy, out) ->
    out = None.
Proof.
  intros origin bits integers iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_winograd_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (wq_native_plan_of _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (wgc_emit_plan _ _ _ _ _) as [[|] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_winograd_composite_proved :
  forall origin bits integers iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_winograd_composite origin bits integers iw include_noalias parameters schema source = (WgConvAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      wgc_cfg_of plan (normalized_block_arguments header) = Some c /\
      wgc_gateb c (WinogradConvComposite.wgc_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      wgc_one_role (WinogradConvComposite.wgc_kernel c).
Proof.
  intros origin bits integers iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_winograd_composite in H.
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (wq_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Pl; [| discriminate].
  destruct (wgc_emit_plan _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate].
  injection H as <-.
  destruct (wgc_emit_plan_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

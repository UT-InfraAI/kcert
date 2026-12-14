(** * The async-sync-proved block-tap TF32 phase-convolution composite printer
      (#1697, #1706 Wave 2 Slice 4)

    Prints the composite term of analyses/staged/Tf32PhaseBlockTapComposite.v in place of
    [Tf32PhaseBlockTapPrinter.tb_print_function] (the [contraction.tf32_phase_blocktap]
    stages at the front of [tb_function_selected]).

    The legacy printer remains in place as fallback; every stage emitted with
    [TbtAsyncSyncProved] passed [tbt_gateb] ([tbt_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole.
From Kcert.Analyses.staged Require Tf32PhaseBlockTapComposite.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter AsyncKernelExtPrinter Tf32ConvPlan Tf32Dispatch Tf32RowConvCompositePrinter Tf32ConvCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration construction *)
Definition tbt_coveredb (plan : tb_print_plan) : bool :=
  let s := tbp_shape plan in
  let gm := tbp_geometry plan in
  tb_printableb s gm &&
  Nat.ltb 0 (tbp_grid plan) &&
  Nat.ltb 0 (tb_nit s gm) &&
  Nat.ltb 0 (tb_kc s) &&
  Nat.ltb 0 (tb_cnt s / tb_threads) &&
  Nat.eqb ((tb_noff s * tq_in_channels s) mod 32) 0 &&
  Nat.ltb 0 ((tb_noff s * tq_in_channels s) / 32).

Definition tbt_cfg_of (plan : tb_print_plan) (header : list (nat * normalized_type))
    : option Tf32PhaseBlockTapComposite.tbt :=
  if tbt_coveredb plan then
    let s := tbp_shape plan in
    let gm := tbp_geometry plan in
    match trc_binding header (tbp_input plan), trc_binding header (tbp_weight plan),
          trc_binding header (tbp_output plan), trc_binding header (tbp_rows plan) with
    | Some (xty, xtext), Some (wty, wtext), Some (oty, otext), Some (_, rtext) =>
        if String.eqb rtext "index" then
          let m := trc_max_id header in
          Some (Tf32PhaseBlockTapComposite.mk_tbt
            (tbp_input plan) (tbp_weight plan) (tbp_output plan) (tbp_rows plan)
            xty wty oty xtext wtext otext
            (m + 1) (m + 2) (m + 3) (m + 4)
            (tq_out_channels s) (tq_in_channels s)
            (tq_depth s) (tq_height s) (tq_width s)
            (tb_k s) (tb_p s)
            (tq_out_d s) (tq_out_h s) (tq_out_w s)
            (tb_band gm) (tbp_grid plan))
        else None
    | _, _, _, _ => None
    end
  else None.

(** ** Gate, body, and one-role soundness *)
Definition tbt_gateb (c : Tf32PhaseBlockTapComposite.tbt) (k : Tf32PhaseBlockTapComposite.bt_kernel) : bool :=
  let prog := Tf32PhaseBlockTapComposite.bt_prog k in
  Tf32PhaseBlockTapComposite.tbt_gate c k &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition tbt_one_role (c : Tf32PhaseBlockTapComposite.tbt) (k : Tf32PhaseBlockTapComposite.bt_kernel) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (Tf32PhaseBlockTapComposite.tbt_nslot c) Tf32PhaseBlockTapComposite.tbt_nt)
      (solo (Tf32PhaseBlockTapComposite.bt_trace (Tf32PhaseBlockTapComposite.tbt_mrows c)
               (Tf32PhaseBlockTapComposite.tbt_win c) Tf32PhaseBlockTapComposite.tbt_nt bo tc k)) /\
    thread_settled (Tf32PhaseBlockTapComposite.bt_trace (Tf32PhaseBlockTapComposite.tbt_mrows c)
                      (Tf32PhaseBlockTapComposite.tbt_win c) Tf32PhaseBlockTapComposite.tbt_nt bo tc k).

Lemma tbt_gateb_one_role : forall c k, tbt_gateb c k = true -> tbt_one_role c k.
Proof.
  intros c k Gate. unfold tbt_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32PhaseBlockTapComposite.tbt_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition tbt_body (c : Tf32PhaseBlockTapComposite.tbt) (k : Tf32PhaseBlockTapComposite.bt_kernel) : string :=
  trc_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32PhaseBlockTapComposite.tbt_plan c))) ++
  trc_prelude_line (Tf32PhaseBlockTapComposite.bt_px c) (Tf32PhaseBlockTapComposite.bt_x c) (Tf32PhaseBlockTapComposite.bt_xtext c) ++
  trc_prelude_line (Tf32PhaseBlockTapComposite.bt_pw c) (Tf32PhaseBlockTapComposite.bt_w c) (Tf32PhaseBlockTapComposite.bt_wtext c) ++
  trc_prelude_line (Tf32PhaseBlockTapComposite.bt_po c) (Tf32PhaseBlockTapComposite.bt_o c) (Tf32PhaseBlockTapComposite.bt_otext c) ++
  Tf32PhaseBlockTapComposite.tbt_print_body c async_prim_render normalized_print_type "      " k ++
  trc_line "gpu.return".

Definition tbt_emit_with flags prefix (source : normalized_function) (header : list (nat * normalized_type))
    (c : Tf32PhaseBlockTapComposite.tbt) (k : Tf32PhaseBlockTapComposite.bt_kernel) : option string :=
  if tbt_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        Some (tc_native_function_text_with_workgroup false flags source arguments parameters
          (normalized_function_software_prefix source ++ prefix ++ tbt_body c k)
          (declarations ++ ["nvvm.minctasm = 2 : i32"]))
    | _, _, _ => None
    end
  else None.

Lemma tbt_emit_with_gate : forall flags prefix source header c k text,
  tbt_emit_with flags prefix source header c k = Some text -> tbt_gateb c k = true.
Proof.
  intros flags prefix source header c k text Emitted.
  unfold tbt_emit_with in Emitted. destruct (tbt_gateb c k); [reflexivity | discriminate].
Qed.

Inductive tbt_label := TbtAsyncSyncProved | TbtLegacy.

Definition tbt_emit_plan origin flags prefix (plan : tb_print_plan) (source : normalized_function)
    : tbt_label * option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _ =>
      match tbt_cfg_of plan (normalized_block_arguments header) with
      | Some c =>
          if tgc_optinb origin (sp_smem_bytes (Tf32PhaseBlockTapComposite.tbt_plan c)) then
            match tbt_emit_with flags prefix source (normalized_block_arguments header) c
                    (Tf32PhaseBlockTapComposite.tbt_kernel c) with
            | Some text => (TbtAsyncSyncProved, Some text)
            | None => (TbtLegacy, None)
            end
          else (TbtLegacy, None)
      | None => (TbtLegacy, None)
      end
    end
  else (TbtLegacy, None) else (TbtLegacy, None).

Lemma tbt_emit_plan_legacy : forall origin flags prefix plan source out,
  tbt_emit_plan origin flags prefix plan source = (TbtLegacy, out) -> out = None.
Proof.
  intros origin flags prefix plan source out H. unfold tbt_emit_plan in H.
  destruct (normalized_native_argument_mask_valid _ _); [| injection H as <-; reflexivity].
  destruct (_ && _ && _ && _); [| injection H as <-; reflexivity].
  destruct (function_body source) as [header body].
  destruct (tbt_cfg_of plan (normalized_block_arguments header)) as [c|]; [| injection H as <-; reflexivity].
  destruct (tgc_optinb _ _); [| injection H as <-; reflexivity].
  destruct (tbt_emit_with _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma tbt_emit_plan_proved : forall origin flags prefix plan source out,
  tbt_emit_plan origin flags prefix plan source = (TbtAsyncSyncProved, out) ->
  exists header body c text,
    function_body source = NormalizedRegion header body /\
    tbt_cfg_of plan (normalized_block_arguments header) = Some c /\
    tbt_gateb c (Tf32PhaseBlockTapComposite.tbt_kernel c) = true /\
    out = Some text /\
    tbt_one_role c (Tf32PhaseBlockTapComposite.tbt_kernel c).
Proof.
  intros origin flags prefix plan source out H. unfold tbt_emit_plan in H.
  destruct (normalized_native_argument_mask_valid _ _); [| discriminate].
  destruct (_ && _ && _ && _); [| discriminate].
  destruct (function_body source) as [header body] eqn:Fb.
  destruct (tbt_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Cfg; [| discriminate].
  destruct (tgc_optinb _ _); [| discriminate].
  destruct (tbt_emit_with _ _ _ _ _ _) as [text|] eqn:Em; [| discriminate].
  injection H as <-.
  pose proof (tbt_emit_with_gate _ _ _ _ _ _ _ Em) as Gate.
  exists header, body, c, text.
  split; [reflexivity |]. split; [exact Cfg |]. split; [exact Gate |]. split; [reflexivity |].
  exact (tbt_gateb_one_role c _ Gate).
Qed.

(** Precedence check: [tb_native_plan_of] is the first branch of [tb_function_selected] (now refused). *)
Theorem tbt_plan_matches_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tb_native_plan_of premises origin bits flags sites function = Some plan ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan H.
  unfold tb_function_selected. rewrite H. reflexivity.
Qed.

Definition print_contract_bounds_module_checked_with_tf32_blocktap_composite premises origin bits
    (iw : index_width) (include_noalias : bool) (parameters : list (nat * runtime_type)) schema source
    : tbt_label * option string :=
  match premises with
  | [] => (TbtLegacy, None)
  | _ =>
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
                  match tb_native_plan_of premises origin bits flags sites function with
                  | Some plan =>
                      match tbt_emit_plan origin flags prefix plan function with
                      | (TbtAsyncSyncProved, Some text) =>
                          (TbtAsyncSyncProved, print_normalized_module_scoped_packets_using_function (fun _ => Some text) source)
                      | _ => (TbtLegacy, None)
                      end
                  | None => (TbtLegacy, None)
                  end
              | None => (TbtLegacy, None)
              end
            else (TbtLegacy, None)
        | _, _ => (TbtLegacy, None)
        end
      else (TbtLegacy, None)
  end.

Theorem print_contract_bounds_module_checked_with_tf32_blocktap_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_blocktap_composite premises origin bits iw include_noalias parameters schema source = (TbtLegacy, out) ->
    out = None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_blocktap_composite in H.
  destruct premises; [injection H as <-; reflexivity |].
  destruct (cache_module_contract_checkedb _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_bound_plan _ _ _ _); [| injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _); [| injection H as <-; reflexivity].
  destruct (_ && _); [| injection H as <-; reflexivity].
  destruct (trc_one_function _); [| injection H as <-; reflexivity].
  destruct (tb_native_plan_of _ _ _ _ _ _); [| injection H as <-; reflexivity].
  destruct (tbt_emit_plan _ _ _ _ _) as [[|] [text|]]; try discriminate; injection H as <-; reflexivity.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_blocktap_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
    print_contract_bounds_module_checked_with_tf32_blocktap_composite premises origin bits iw include_noalias parameters schema source = (TbtAsyncSyncProved, out) ->
    exists function plan header body c text,
      trc_one_function source = Some function /\
      function_body function = NormalizedRegion header body /\
      tbt_cfg_of plan (normalized_block_arguments header) = Some c /\
      tbt_gateb c (Tf32PhaseBlockTapComposite.tbt_kernel c) = true /\
      out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) source /\
      tbt_one_role c (Tf32PhaseBlockTapComposite.tbt_kernel c).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out H.
  unfold print_contract_bounds_module_checked_with_tf32_blocktap_composite in H.
  destruct premises; [discriminate |].
  destruct (cache_module_contract_checkedb _ _); [| discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [| discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [| discriminate].
  destruct (_ && _); [| discriminate].
  destruct (trc_one_function source) as [function|] eqn:One; [| discriminate].
  destruct (tb_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Pl; [| discriminate].
  destruct (tbt_emit_plan _ _ _ _ _) as [lbl [text|]] eqn:Em; [| destruct lbl; discriminate].
  destruct lbl; [| discriminate].
  injection H as <-.
  destruct (tbt_emit_plan_proved _ _ _ _ _ _ Em) as (header & body & c & text' & Fb & Cfg & Gate & Eq & OneRole).
  injection Eq as <-.
  exists function, plan, header, body, c, text.
  split; [reflexivity |]. split; [exact Fb |]. split; [exact Cfg |].
  split; [exact Gate |]. split; [reflexivity |]. exact OneRole.
Qed.

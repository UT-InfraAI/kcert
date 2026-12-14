(** * Proved sync-SMEM composite emission for all 8 OTG & Transpose legacy files (KCert #1706 Wave 4)

    Covers every remaining Sub-wave 4a legacy file:
    1. [emit/TransposeTilesPrinter.v] ([OtscTransposeProved])
    2. [emit/ActivatedTransposePrinter.v] ([OtscActivatedTransposeProved])
    3. [emit/OrderedPhaseConvPrinter.v] ([OtscPhaseConvProved])
    4. [emit/OrderedConvTailPrinter.v] ([OtscConvTailProved])
    5. [emit/OrderedGemmEpiloguePrinter.v] ([OtscGemmEpilogueProved])
    6. [emit/OrderedTileGemmBalancedPrinter.v] ([OtscBalancedProved])
    7. [emit/OrderedTileGemmPrinter.v] ([OtscGemmProved], fallback after OTS)
    8. [emit/OrderedTileConvPrinter.v] ([OtscConvProved], fallback after OCS)

    Every proved label implies [bridge_safe /\ thread_settled] for every branch and
    trip-count oracle via [AsyncBarrierKernel.bk_gate_one_role]. All 8 legacy printers
    remain intact as fallback pending Wave 4 parity measurements. *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline PtxEpochSched PtxEpochBridge.
From Kcert.Spec.machine Require Import ByteMemory Memref OrderedTileGemm OrderedTileConv EpochState EpochStep.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks integer.SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncBarrierKernel
  AsyncBarrierRingKernel TransposeTilesComposite ActivatedTransposeComposite OrderedPhaseConvComposite OrderedTileSmemComposite.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan OrderedTileGemmBalancedPlan OrderedTileConvPlan OrderedConvTailPlan OrderedPhaseConvPlan WinogradConvPlan TransposeTilesPlan ActivatedTransposePlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter AsyncKernelExtPrinter TransposeTilesCompositePrinter ActivatedTransposeCompositePrinter OrderedPhaseConvCompositePrinter OrderedTileSmemCompositePrinter OrderedConvTailText.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi
  SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata
  OrderedTileGemmEmission OrderedTileGemmBalancedEmission OrderedTileConvEmission.
Import ListNotations.
Open Scope string_scope.

Inductive otsc_label : Type :=
| OtscGemmProved
| OtscGemmEpilogueProved
| OtscBalancedProved
| OtscConvProved
| OtscConvTailProved
| OtscPhaseConvProved
| OtscTransposeProved
| OtscActivatedTransposeProved
| OtscLegacy.

(** Concatenate a small list of text chunks using [String.append] (extracted as
    tail-recursive in [extract/Extraction.v], O(1) stack even for multi-MB bodies). *)
Fixpoint otsc_concat (xs : list string) : string :=
  match xs with
  | [] => ""
  | s :: rest => s ++ otsc_concat rest
  end.

Definition otsc_print_module (render : normalized_function -> option gt_text) (source : normalized_module)
    : option string :=
  match decode_normalized_module Index64 source with
  | None => None
  | Some _ =>
      if normalized_distinct_naturalsb (normalized_vector_module_bases source) &&
         distinct_symbolsb (normalized_vector_module_names source) then
        if normalized_packet_scopes_check (normalized_packet_module_scopes source) then
          match module_symbol source, module_attributes source, module_items source with
          | None, [(key, UnitDeclaration)], [GpuModuleItem gpu] =>
              if String.eqb key "gpu.container_module" && normalized_symbol (gpu_module_symbol gpu) &&
                 Nat.eqb (List.length (gpu_module_attributes gpu)) 0 then
                match gpu_module_functions gpu with
                | [fn] =>
                    match render fn with
                    | Some text =>
                        Some (otsc_concat
                          (["""builtin.module""() ({" ++ normalized_newline;
                            "  ""gpu.module""() <{sym_name = """ ++ gpu_module_symbol gpu ++ """}> ({" ++ normalized_newline]
                           ++ text ++
                           ["  }) : () -> ()" ++ normalized_newline ++ "}) {gpu.container_module} : () -> ()" ++ normalized_newline]))
                    | None => None
                    end
                | _ => None
                end
              else None
          | _, _, _ => None
          end
        else None
      else None
  end.

Definition otsc_module_emit (render : normalized_function -> option gt_text) (source : normalized_module)
    : option string :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) &&
     normalized_int4_module_checkedb Index64 source then
    otsc_print_module render source
  else None.

Lemma otsc_module_emit_some : forall render source out,
  otsc_module_emit render source = Some out ->
  exists fn text,
    gt_module_function source = Some fn /\
    render fn = Some text.
Proof.
  intros render source out H.
  unfold otsc_module_emit in H.
  destruct (normalized_distinct_naturalsb _ && _); [|discriminate].
  unfold otsc_print_module in H.
  destruct (decode_normalized_module Index64 source); [|discriminate].
  destruct (normalized_distinct_naturalsb _ && _); [|discriminate].
  destruct (normalized_packet_scopes_check _); [|discriminate].
  destruct (module_symbol source) eqn:Esym,
           (module_attributes source) as [|[k attr] [|]] eqn:Eattr,
           (module_items source) as [|[r|gpu|u] [|]] eqn:Eitems;
  try discriminate; destruct attr; try discriminate.
  match type of H with (if ?g then _ else _) = _ => destruct g; [|discriminate] end.
  destruct (gpu_module_functions gpu) as [|fn [|]] eqn:Efns; try discriminate.
  destruct (render fn) as [text|] eqn:Eren; [|discriminate].
  exists fn, text. split.
  - unfold gt_module_function. rewrite Eitems, Efns. reflexivity.
  - exact Eren.
Qed.

(** ** Generic module-level composite selectors *)

Definition otsc_select_gemm origin bits integers iw (include_noalias : bool) parameters schema source
    : otsc_label * option string :=
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source,
          gt_module_function source with
    | Some sites, Some aligned, Some fn =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        match gt_native_plan_of origin bits integers flags sites fn with
        | Some plan =>
            match otsc_module_emit (otsc_try_gemm_function flags prefix plan) source with
            | Some out => (OtscGemmProved, Some out)
            | None => (OtscLegacy, None)
            end
        | None => (OtscLegacy, None)
        end
    | _, _, _ => (OtscLegacy, None)
    end
  else (OtscLegacy, None).

Definition otsc_select_gemm_epilogue origin bits integers iw (include_noalias : bool) parameters schema source
    : otsc_label * option string :=
  let fallback : option string := None in
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source,
          gt_module_function source with
    | Some sites, Some aligned, Some fn =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        match ge_native_plan_of origin bits integers flags sites fn with
        | Some plan =>
            match otsc_module_emit (otsc_try_gemm_epilogue_function flags prefix plan) source with
            | Some out => (OtscGemmEpilogueProved, Some out)
            | None => (OtscLegacy, fallback)
            end
        | None => (OtscLegacy, fallback)
        end
    | _, _, _ => (OtscLegacy, fallback)
    end
  else (OtscLegacy, fallback).

Definition otsc_select_balanced origin bits integers iw (include_noalias : bool) parameters schema source
    : otsc_label * option string :=
  let fallback : option string := None in
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source,
          gt_module_function source with
    | Some sites, Some aligned, Some fn =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        match gb_native_plan_of origin bits integers flags sites fn with
        | Some plan =>
            match otsc_module_emit (otsc_try_balanced_function flags prefix plan) source with
            | Some out => (OtscBalancedProved, Some out)
            | None => (OtscLegacy, fallback)
            end
        | None => (OtscLegacy, fallback)
        end
    | _, _, _ => (OtscLegacy, fallback)
    end
  else (OtscLegacy, fallback).

Definition otsc_select_conv_tail origin bits integers iw (include_noalias : bool) parameters schema source
    : otsc_label * option string :=
  let fallback : option string := None in
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source,
          gt_module_function source with
    | Some sites, Some aligned, Some fn =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        match oct_native_plan_of origin bits integers flags sites fn with
        | Some plan =>
            match otsc_module_emit (otsc_try_conv_tail_function flags prefix plan) source with
            | Some out => (OtscConvTailProved, Some out)
            | None => (OtscLegacy, fallback)
            end
        | None => (OtscLegacy, fallback)
        end
    | _, _, _ => (OtscLegacy, fallback)
    end
  else (OtscLegacy, fallback).

Definition otsc_select_conv_chain origin bits integers iw (include_noalias : bool) parameters schema source
    : otsc_label * option string :=
  if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,
          contract_native_alignment_plan parameters schema source,
          gt_module_function source with
    | Some sites, Some aligned, Some fn =>
        let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                     else map (fun _ => false) parameters in
        let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
        (* 1. Activated transpose (2-int request with TP = 128) *)
        match match tt_requested integers with
              | Some launch =>
                  if Nat.eqb (tl_tile launch) ta_tile_pixels then
                    ta_plan_of origin bits (tl_grid launch) flags sites aligned fn
                  else None
              | None => None
              end with
        | Some tplan =>
            match otsc_module_emit (tac_try_function flags prefix tplan) source with
            | Some out => (OtscActivatedTransposeProved, Some out)
            | None => (OtscLegacy, None)
            end
        | None =>
            (* 2. Plain / rounded transpose (2-int request) *)
            match tt_native_plan_of origin bits integers flags sites fn with
            | Some ttplan =>
                match otsc_module_emit (ttc_try_function flags prefix ttplan) source with
                | Some out => (OtscTransposeProved, Some out)
                | None => (OtscLegacy, None)
                end
            | None =>
                (* 3. Winograd stays untouched *)
                match wq_native_plan_of origin bits integers flags sites fn with
                | Some _ => (OtscLegacy, None)
                | None =>
                    (* 4. Ordered phase conv (5-int request) *)
                    match xq_native_plan_of origin bits integers flags sites fn with
                    | Some xplan =>
                        match otsc_module_emit (xqc_try_function flags prefix xplan) source with
                        | Some out => (OtscPhaseConvProved, Some out)
                        | None => (OtscLegacy, None)
                        end
                    | None =>
                        (* 5. Ordered tile conv (7-int request, remaining legacy-falling shapes) *)
                        match oc_native_plan_of origin bits integers flags sites fn with
                        | Some cplan =>
                            match otsc_module_emit (otsc_try_conv_function flags prefix cplan) source with
                            | Some out => (OtscConvProved, Some out)
                            | None => (OtscLegacy, None)
                            end
                        | None =>
                            (* 6. Ordered tile GEMM fallback (matches print_normalized_module_with_conv_tiles) *)
                            match gt_native_plan_of origin bits integers flags sites fn with
                            | Some gplan =>
                                match otsc_module_emit (otsc_try_gemm_function flags prefix gplan) source with
                                | Some out => (OtscGemmProved, Some out)
                                | None => (OtscLegacy, None)
                                end
                            | None => (OtscLegacy, None)
                            end
                        end
                    end
                end
            end
        end
    | _, _, _ => (OtscLegacy, None)
    end
  else (OtscLegacy, None).

(** ** Soundness of every composite selector *)

Definition otsc_one_role_prop (c : otsc_cfg) (prog : async_mlir_stmt) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g (otsc_slots c) (gt_threads (otsc_tile c)))
                (solo (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog)) /\
    thread_settled (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog).

Definition ttc_one_role_prop (prog : async_mlir_stmt) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g ttc_slots ttc_threads) (solo (bk_trace ttc_threads bo tc prog)) /\
    thread_settled (bk_trace ttc_threads bo tc prog).

Definition tac_one_role_prop (prog : async_mlir_stmt) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g tac_slots tac_threads) (solo (bk_trace tac_threads bo tc prog)) /\
    thread_settled (bk_trace tac_threads bo tc prog).

Definition xqc_one_role_prop (c : xqc_cfg) (prog : async_mlir_stmt) : Prop :=
  forall bo tc,
    bridge_safe (ring_st0g xqc_slots (xqc_threads c)) (solo (bk_trace (xqc_threads c) bo tc prog)) /\
    thread_settled (bk_trace (xqc_threads c) bo tc prog).

Lemma otsc_select_gemm_proved : forall origin bits integers iw inc params schema source out,
  otsc_select_gemm origin bits integers iw inc params schema source = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_gemm in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (gt_native_plan_of _ _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
  destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
  destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
  exists fn, header, body, plan, c, uc, prog.
  split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
Qed.

Lemma otsc_select_gemm_epilogue_proved : forall origin bits integers iw inc params schema source out,
  otsc_select_gemm_epilogue origin bits integers iw inc params schema source = (OtscGemmEpilogueProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm_epilogue plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_gemm_epilogue in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (ge_native_plan_of _ _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
  destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
  destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
  exists fn, header, body, plan, c, uc, prog.
  split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
Qed.

Lemma otsc_select_balanced_proved : forall origin bits integers iw inc params schema source out,
  otsc_select_balanced origin bits integers iw inc params schema source = (OtscBalancedProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_balanced plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_balanced in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (gb_native_plan_of _ _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
  destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
  destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
  exists fn, header, body, plan, c, uc, prog.
  split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
Qed.

Lemma otsc_select_conv_tail_proved : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_tail origin bits integers iw inc params schema source = (OtscConvTailProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv_tail plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_tail in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (oct_native_plan_of _ _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
  destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
  destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
  exists fn, header, body, plan, c, uc, prog.
  split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
Qed.

Lemma otsc_select_conv_chain_activated_transpose : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_chain origin bits integers iw inc params schema source = (OtscActivatedTransposeProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    tac_cfg_of plan (normalized_block_arguments header) = Some c /\
    tac_build c = Some (uc, prog) /\
    tac_gateb c uc prog = true /\
    tac_one_role_prop prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_chain in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (match tt_requested integers with Some l => if Nat.eqb (tl_tile l) ta_tile_pixels then ta_plan_of origin bits (tl_grid l) (if inc then native_noalias_mask (map snd params) schema else map (fun _ => false) params) sites aligned fn0 else None | None => None end)
    as [tplan|].
  - destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
    destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
    destruct (tac_try_function_proved _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
    exists fn, header, body, tplan, c, uc, prog.
    split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
  - destruct (tt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (wq_native_plan_of _ _ _ _ _ _); [discriminate|].
    destruct (xq_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (oc_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (gt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|discriminate].
Qed.

Lemma otsc_select_conv_chain_transpose : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_chain origin bits integers iw inc params schema source = (OtscTransposeProved, out) ->
  exists fn header body plan c,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    ttc_cfg_of plan (normalized_block_arguments header) = Some c /\
    ttc_gateb c (ttc_prog c) = true /\
    ttc_one_role_prop (ttc_prog c).
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_chain in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (match tt_requested integers with Some l => if Nat.eqb (tl_tile l) ta_tile_pixels then ta_plan_of origin bits (tl_grid l) (if inc then native_noalias_mask (map snd params) schema else map (fun _ => false) params) sites aligned fn0 else None | None => None end).
  - destruct (otsc_module_emit _ source); discriminate.
  - destruct (tt_native_plan_of _ _ _ _ _ _) as [ttplan|].
    + destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
      destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
      destruct (ttc_try_function_proved _ _ _ _ _ Hren) as (header & body & c & Hfb & Hcfg & Hg & Hsync).
      exists fn, header, body, ttplan, c.
      split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hg | exact Hsync]]]].
    + destruct (wq_native_plan_of _ _ _ _ _ _); [discriminate|].
      destruct (xq_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
      destruct (oc_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
      destruct (gt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|discriminate].
Qed.

Lemma otsc_select_conv_chain_phase : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_chain origin bits integers iw inc params schema source = (OtscPhaseConvProved, out) ->
  exists fn header body plan c,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    xqc_cfg_of plan (normalized_block_arguments header) = Some c /\
    xqc_gateb c (xqc_prog c) = true /\
    xqc_one_role_prop c (xqc_prog c).
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_chain in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (match tt_requested integers with Some l => if Nat.eqb (tl_tile l) ta_tile_pixels then ta_plan_of origin bits (tl_grid l) (if inc then native_noalias_mask (map snd params) schema else map (fun _ => false) params) sites aligned fn0 else None | None => None end).
  - destruct (otsc_module_emit _ source); discriminate.
  - destruct (tt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (wq_native_plan_of _ _ _ _ _ _); [discriminate|].
    destruct (xq_native_plan_of _ _ _ _ _ _) as [xplan|].
    + destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
      destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
      destruct (xqc_try_function_proved _ _ _ _ _ Hren) as (header & body & c & Hfb & Hcfg & Hg & Hsync).
      exists fn, header, body, xplan, c.
      split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hg | exact Hsync]]]].
    + destruct (oc_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
      destruct (gt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|discriminate].
Qed.

Lemma otsc_select_conv_chain_conv : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_chain origin bits integers iw inc params schema source = (OtscConvProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_chain in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (match tt_requested integers with Some l => if Nat.eqb (tl_tile l) ta_tile_pixels then ta_plan_of origin bits (tl_grid l) (if inc then native_noalias_mask (map snd params) schema else map (fun _ => false) params) sites aligned fn0 else None | None => None end).
  - destruct (otsc_module_emit _ source); discriminate.
  - destruct (tt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (wq_native_plan_of _ _ _ _ _ _); [discriminate|].
    destruct (xq_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (oc_native_plan_of _ _ _ _ _ _) as [cplan|].
    + destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
      destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
      destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
      exists fn, header, body, cplan, c, uc, prog.
      split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
    + destruct (gt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|discriminate].
Qed.

Lemma otsc_select_conv_chain_gemm : forall origin bits integers iw inc params schema source out,
  otsc_select_conv_chain origin bits integers iw inc params schema source = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function source = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    otsc_one_role_prop c prog.
Proof.
  intros origin bits integers iw inc params schema source out H.
  unfold otsc_select_conv_chain in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|]; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (gt_module_function source) as [fn0|] eqn:Efn0; [|discriminate].
  destruct (match tt_requested integers with Some l => if Nat.eqb (tl_tile l) ta_tile_pixels then ta_plan_of origin bits (tl_grid l) (if inc then native_noalias_mask (map snd params) schema else map (fun _ => false) params) sites aligned fn0 else None | None => None end).
  - destruct (otsc_module_emit _ source); discriminate.
  - destruct (tt_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (wq_native_plan_of _ _ _ _ _ _); [discriminate|].
    destruct (xq_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (oc_native_plan_of _ _ _ _ _ _); [destruct (otsc_module_emit _ source); discriminate|].
    destruct (gt_native_plan_of _ _ _ _ _ _) as [gplan|]; [|discriminate].
    destruct (otsc_module_emit _ source) as [s|] eqn:Em; [|discriminate].
    destruct (otsc_module_emit_some _ _ _ Em) as [fn [text [Hfn Hren]]].
  rewrite Efn0 in Hfn; injection Hfn as ->.
    destruct (otsc_try_function_with_proved _ _ _ _ _ _ Hren) as (header & body & c & uc & prog & Hfb & Hcfg & Hb & Hg & Hsync).
    exists fn, header, body, gplan, c, uc, prog.
    split; [reflexivity | split; [exact Hfb | split; [exact Hcfg | split; [exact Hb | split; [exact Hg | exact Hsync]]]]].
Qed.

(** ** Tracked & Exact Source API entrypoints and theorems *)

Definition otsc_bits (target : baseline_target) : Z :=
  match config_address_width (source_contract_memory target) GlobalDomain with
  | Index32 => 32%Z | Index64 => 64%Z
  end.

Section Tracked.
Context {target : baseline_target} {session : source_session target}
  {policy : bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
              (session_schema _ session) (session_admission _ session)}
  {relations : source_numerical_context_relations}
  (context : source_numerical_context target session policy relations).

Definition tracked_emit_native_bounds_tiles_smem (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  otsc_select_gemm (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Definition tracked_emit_native_bounds_gemm_epilogue_smem (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  otsc_select_gemm_epilogue (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Definition tracked_emit_native_bounds_balanced_smem (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  otsc_select_balanced (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Definition tracked_emit_native_bounds_conv_tail_smem (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  otsc_select_conv_tail (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Definition tracked_emit_native_bounds_conv_smem (handle : tracked_execution_handle context)
    include_noalias (integers : list Z) :=
  otsc_select_conv_chain (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) (tracked_execution_source context handle).

Theorem tracked_otsc_gemm_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_tiles_smem handle inc ints = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_gemm_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_gemm_epilogue_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_gemm_epilogue_smem handle inc ints = (OtscGemmEpilogueProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm_epilogue plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_gemm_epilogue_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_balanced_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_balanced_smem handle inc ints = (OtscBalancedProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_balanced plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_balanced_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_conv_tail_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_tail_smem handle inc ints = (OtscConvTailProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv_tail plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_conv_tail_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_activated_transpose_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_smem handle inc ints = (OtscActivatedTransposeProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    tac_cfg_of plan (normalized_block_arguments header) = Some c /\
    tac_build c = Some (uc, prog) /\ tac_gateb c uc prog = true /\ tac_one_role_prop prog.
Proof. intros handle inc ints out H. exact (otsc_select_conv_chain_activated_transpose _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_transpose_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_smem handle inc ints = (OtscTransposeProved, out) ->
  exists fn header body plan c,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    ttc_cfg_of plan (normalized_block_arguments header) = Some c /\
    ttc_gateb c (ttc_prog c) = true /\ ttc_one_role_prop (ttc_prog c).
Proof. intros handle inc ints out H. exact (otsc_select_conv_chain_transpose _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_phase_conv_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_smem handle inc ints = (OtscPhaseConvProved, out) ->
  exists fn header body plan c,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    xqc_cfg_of plan (normalized_block_arguments header) = Some c /\
    xqc_gateb c (xqc_prog c) = true /\ xqc_one_role_prop c (xqc_prog c).
Proof. intros handle inc ints out H. exact (otsc_select_conv_chain_phase _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_conv_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_smem handle inc ints = (OtscConvProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_conv_chain_conv _ _ _ _ _ _ _ _ _ H). Qed.

Theorem tracked_otsc_conv_gemm_emit_proved : forall handle inc ints out,
  tracked_emit_native_bounds_conv_smem handle inc ints = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (tracked_execution_source context handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros handle inc ints out H. exact (otsc_select_conv_chain_gemm _ _ _ _ _ _ _ _ _ H). Qed.
End Tracked.

Definition source_api_emit_native_bounds_tiles_smem target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  otsc_select_gemm (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) (stage_source _ _ _ _ _ handle).

Definition source_api_emit_native_bounds_gemm_epilogue_smem target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  otsc_select_gemm_epilogue (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) (stage_source _ _ _ _ _ handle).

Definition source_api_emit_native_bounds_balanced_smem target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  otsc_select_balanced (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) (stage_source _ _ _ _ _ handle).

Definition source_api_emit_native_bounds_conv_tail_smem target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  otsc_select_conv_tail (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) (stage_source _ _ _ _ _ handle).

Definition source_api_emit_native_bounds_conv_smem target session (handle : source_handle target session)
    include_noalias (integers : list Z) :=
  otsc_select_conv_chain (Some (source_api_native_origin target session)) (otsc_bits target) integers
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) (stage_source _ _ _ _ _ handle).

Theorem otsc_gemm_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_tiles_smem target session handle inc ints = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_gemm_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_gemm_epilogue_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_gemm_epilogue_smem target session handle inc ints = (OtscGemmEpilogueProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm_epilogue plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_gemm_epilogue_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_balanced_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_balanced_smem target session handle inc ints = (OtscBalancedProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_balanced plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_balanced_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_conv_tail_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_tail_smem target session handle inc ints = (OtscConvTailProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv_tail plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_tail_proved _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_activated_transpose_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_smem target session handle inc ints = (OtscActivatedTransposeProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    tac_cfg_of plan (normalized_block_arguments header) = Some c /\
    tac_build c = Some (uc, prog) /\ tac_gateb c uc prog = true /\ tac_one_role_prop prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_chain_activated_transpose _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_transpose_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_smem target session handle inc ints = (OtscTransposeProved, out) ->
  exists fn header body plan c,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    ttc_cfg_of plan (normalized_block_arguments header) = Some c /\
    ttc_gateb c (ttc_prog c) = true /\ ttc_one_role_prop (ttc_prog c).
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_chain_transpose _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_phase_conv_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_smem target session handle inc ints = (OtscPhaseConvProved, out) ->
  exists fn header body plan c,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    xqc_cfg_of plan (normalized_block_arguments header) = Some c /\
    xqc_gateb c (xqc_prog c) = true /\ xqc_one_role_prop c (xqc_prog c).
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_chain_phase _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_conv_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_smem target session handle inc ints = (OtscConvProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_conv plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_chain_conv _ _ _ _ _ _ _ _ _ H). Qed.

Theorem otsc_conv_gemm_emit_proved : forall target session (handle : source_handle target session) inc ints out,
  source_api_emit_native_bounds_conv_smem target session handle inc ints = (OtscGemmProved, out) ->
  exists fn header body plan c uc prog,
    gt_module_function (stage_source _ _ _ _ _ handle) = Some fn /\
    function_body fn = NormalizedRegion header body /\
    otsc_cfg_of_gemm plan (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\ otsc_gateb c uc prog = true /\ otsc_one_role_prop c prog.
Proof. intros target session handle inc ints out H. exact (otsc_select_conv_chain_gemm _ _ _ _ _ _ _ _ _ H). Qed.

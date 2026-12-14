(** * The Unified Wide Two-Ring [wgmma] Composite Printer (KCert #1706 Wave 3 Slice 4)

    Gated composite printer wrapping [WgmmaWideComposite.wwc_kernel] and
    [WgmmaWideComposite.wwc_gate_sound_one_cta] / [WgmmaWideComposite.wwc_gate_sound_cluster].

    Covers ALL 7 modes of [emit/WgmmaWideGemmPrinter.v] AND [core/WgmmaWidePointwiseFusion.v]:
    - 1-CTA single-TF32: [wide] (mode 1), [wide-pair] (mode 2), [wide-n128] (mode 6),
      [wide-n128-store] (mode 4), NN and TN, plus [wide_pointwise];
    - 1-CTA split-TF32: [wide-split] (mode 0, [SR = 4, OP = 3]), NN and TN;
    - 2-CTA cluster single-TF32: [wide-n128-multicast] (mode 3) and
      [wide-n128-multicast-store] (mode 5), proved against [cluster_wf /\ cluster_safe /\
      cluster_phased_mc /\ phase-soundness]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps NormalizedTypes NormalizedPrimitive
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm WgmmaTf32Contraction EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge
  PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt ClusterLower ClusterPhaseSoundMc
  TwoRingDef AsyncWgmmaTwoRingKernel WgmmaClusterRneComposite WgmmaWideComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter ContractBoundsPrinter Tf32ConvPlan
  Tf32MmaCompositePrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter
  WgmmaRnaDirectCompositePrinter WgmmaClusterRneCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Configuration builders *)

Definition wwc_shape_okb (plan : ww_print_plan) : bool :=
  let s := wwp_shape plan in
  let o := gt_operands s in
  let mc := wwp_multicast plan in
  let st := wwp_bulk_store plan in
  let sp := wwp_split plan in
  let nr := wwp_narrow plan in
  match gt_mask s with GtMaskNone => true | _ => false end &&
  negb (gt_a_transposed o) && negb (gt_a_batched o) && negb (gt_batch_shift o) &&
  Nat.eqb (gt_batch_rows o) 0 &&
  Nat.ltb 0 (gt_rows_cap s) && Nat.ltb 0 (gt_columns s) &&
  Nat.ltb 0 (gt_pitch s) && Nat.ltb 0 (wwp_grid plan) &&
  (negb mc || (negb sp && nr && gt_b_transposed o &&
               Nat.eqb (wwp_grid plan mod 2) 0 &&
               Nat.eqb (gt_columns s mod 128) 0 &&
               Nat.eqb (gt_pitch s mod 32) 0 &&
               Nat.eqb (gt_b_pitch o) (gt_pitch s))) &&
  (negb st || (negb sp && nr && gt_b_transposed o && Nat.eqb (gt_columns s mod 128) 0)).

Definition wwc_cfg_of_function (plan : ww_print_plan) (pairs : bool)
    (header : list (nat * normalized_type)) : option wwc :=
  if wwc_shape_okb plan then
    let s := wwp_shape plan in
    let o := gt_operands s in
    match tmc_binding header (wwp_a plan),
          tmc_binding header (wwp_b plan),
          tmc_binding header (wwp_c plan),
          tmc_binding header (wwp_rows plan),
          tmc_binding header (wwp_count plan) with
    | Some (aty, atext), Some (bty, btext), Some (cty, ctext), Some (_, rtext), Some (_, ktext) =>
        if String.eqb rtext "index" && String.eqb ktext "index" then
          Some (mk_wwc
                  (wwp_split plan) (wwp_narrow plan) (gt_b_transposed o)
                  (wwp_multicast plan) (wwp_bulk_store plan) pairs
                  (wwp_pair plan && negb (wwp_split plan) && Nat.even (gt_columns s))
                  (wwp_a plan) (wwp_b plan) (wwp_c plan) (wwp_rows plan) (wwp_count plan)
                  (tmc_max_id header + 1)%nat
                  (gt_rows_cap s) (gt_columns s) (gt_pitch s) (gt_b_pitch o) (wwp_grid plan)
                  aty bty cty atext btext ctext [] None)
        else None
    | _, _, _, _, _ => None
    end
  else None.

Definition wwc_cfg_of_pointwise (plan : ww_print_plan) (reads : list (nat * Z))
    (tail : gf_tail) : option wwc :=
  let s := wwp_shape plan in
  let o := gt_operands s in
  let sp := wwp_split plan in
  let nr := wwp_narrow plan in
  let paired := negb sp && Nat.eqb (gt_columns s mod ww_bn sp nr) 0 in
  if wwc_shape_okb plan && negb (wwp_multicast plan) && negb (wwp_bulk_store plan) &&
     (0 <? wwp_a_extent plan)%Z && (0 <? wwp_b_extent plan)%Z && (0 <? wwp_c_extent plan)%Z then
    let bound_reads :=
      map (fun '((_, ext), arg_id) => (arg_id, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
          (combine reads (seq 5%nat (List.length reads))) in
    match wcrc_epi_of_tail 5%nat reads tail with
    | Some epi =>
        Some (mk_wwc
                sp nr (gt_b_transposed o) false false paired false
                0%nat 1%nat 2%nat 3%nat 4%nat (5 + List.length reads)%nat
                (gt_rows_cap s) (gt_columns s) (gt_pitch s) (gt_b_pitch o) (wwp_grid plan)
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

(** ** Gate, body, function/module emitters, and soundness theorems *)

Definition wwc_gateb (c : wwc) (k : trkernel) : bool :=
  let prog := wwc_prog c k in
  wwc_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wwc_gateb_sound_one_cta : forall c k,
  wwc_clustered c = false ->
  wwc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    thread_phased (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k).
Proof.
  intros c k Hcl Gate bo tc T C HC.
  unfold wwc_gateb in Gate; rewrite !Bool.andb_true_iff in Gate.
  exact (wwc_gate_sound_one_cta c k Hcl (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Lemma wwc_gateb_sound_cluster : forall c k,
  wwc_clustered c = true ->
  wwc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    cluster_wf (tr_layout (wwc_tp c)) (wwc_role_lists c bo tc T C k) /\
    cluster_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    cluster_phased_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    exists tr, cluster_phased_run_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) tr /\
      forall t r i a m, ctreach tr_threads (wwc_trace c bo tc T C k) t ->
        (i < tr_threads r)%nat -> nth_error (wwc_trace c bo tc T C k r) (tm_pc t r i) = Some a ->
        lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
        match a with
        | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
        | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
        end.
Proof.
  intros c k Hcl Gate bo tc T C HC.
  unfold wwc_gateb in Gate; rewrite !Bool.andb_true_iff in Gate.
  exact (wwc_gate_sound_cluster c k Hcl (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wwc_body (c : wwc) (k : trkernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wwc_plan c))) ++
  wwc_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wwc_optinb (origin : option subgroup_native_origin) (c : wwc) : bool :=
  match origin with
  | Some original => Nat.leb (sp_smem_bytes (wwc_plan c)) (subgroup_origin_optin_workgroup_bytes original)
  | None => false
  end.

Definition wwc_emit_function_with (flags : list bool) (prefix : string)
    (source : normalized_function) (header : list (nat * normalized_type))
    (c : wwc) (k : trkernel) : option string :=
  if wwc_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source),
          normalized_options (map normalized_print_declaration (function_attributes source)) with
    | Some arguments, Some parameters, Some declarations =>
        let tma_args :=
          List.app [vreg (wwc_tma c) ++ ": " ++ ww_tm_type;
                    vreg (wwc_tmb c) ++ ": " ++ ww_tm_type]
                   (if wwc_store c then [vreg (wwc_tmo c) ++ ": " ++ ww_tm_type] else []) in
        let extra_decls :=
          if wwc_clustered c then ["nvvm.cluster_dim = array<i32: 2, 1, 1>"] else [] in
        Some (tc_native_function_text_with_workgroup false
                (flags ++ repeat false (List.length tma_args))%list source
                (arguments ++ tma_args)%list
                (parameters ++ repeat ww_tm_type (List.length tma_args))%list
                (normalized_function_software_prefix source ++ prefix ++ wwc_body c k)
                (declarations ++ extra_decls)%list)
    | _, _, _ => None
    end
  else None.

Definition wwc_emit_function (origin : option subgroup_native_origin) (flags : list bool)
    (prefix : string) (plan : ww_print_plan) (aligned : list native_alignment_site)
    (source : normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0 &&
     Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with
    | NormalizedRegion header _ =>
        match wwc_cfg_of_function plan (ww_pair_storesb plan aligned) (normalized_block_arguments header) with
        | Some c =>
            if wwc_optinb origin c then
              wwc_emit_function_with flags prefix source (normalized_block_arguments header) c (wwc_kernel c)
            else None
        | None => None
        end
    end
  else None else None.

Definition wwc_module (entry : string) (c : wwc) (body : string) : string :=
  let args := map (fun nt => fst nt ++ ": " ++ snd nt) (wwc_sig c) in
  let cl_attr := if wwc_clustered c then ", nvvm.cluster_dim = array<i32: 2, 1, 1>" else "" in
  "module {" ++ normalized_newline ++
  "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ entry ++ "(" ++ normalized_join ", " args ++ ") kernel attributes {" ++
  "known_block_size = array<i32: 384, 1, 1>, known_grid_size = array<i32: " ++
  nvvm_nat (wwc_grid c) ++ ", 1, 1>" ++ cl_attr ++ "} {" ++ normalized_newline ++
  body ++
  "    }" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

Definition wwc_emit_pointwise (entry : string) (plan : ww_print_plan)
    (reads : list (nat * Z)) (tail : gf_tail) : option string :=
  match wwc_cfg_of_pointwise plan reads tail with
  | Some c =>
      let k := wwc_kernel c in
      if wwc_gateb c k then Some (wwc_module entry c (wwc_body c k))
      else None
  | None => None
  end.

Lemma wwc_cfg_of_function_clustered : forall plan pairs header c,
  wwc_cfg_of_function plan pairs header = Some c ->
  wwc_clustered c = wwp_multicast plan.
Proof.
  intros plan pairs header c H; unfold wwc_cfg_of_function in H.
  destruct (wwc_shape_okb plan); [|discriminate].
  destruct (tmc_binding header (wwp_a plan)) as [[? ?]|]; [|discriminate].
  destruct (tmc_binding header (wwp_b plan)) as [[? ?]|]; [|discriminate].
  destruct (tmc_binding header (wwp_c plan)) as [[? ?]|]; [|discriminate].
  destruct (tmc_binding header (wwp_rows plan)) as [[? ?]|]; [|discriminate].
  destruct (tmc_binding header (wwp_count plan)) as [[? ?]|]; [|discriminate].
  destruct (String.eqb _ "index" && String.eqb _ "index"); [|discriminate].
  injection H as <-; reflexivity.
Qed.

Theorem wwc_emit_function_proved_one_cta : forall origin flags prefix plan aligned source text,
  wwp_multicast plan = false ->
  wwc_emit_function origin flags prefix plan aligned source = Some text ->
  exists c,
    wwc_clustered c = false /\
    wwc_gateb c (wwc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) /\
      thread_phased (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c))).
Proof.
  intros origin flags prefix plan aligned source text Hmc H.
  unfold wwc_emit_function in H.
  destruct (normalized_native_argument_mask_valid flags (function_parameters source)); [|discriminate].
  destruct (_ && _ && _ && _); [|discriminate].
  destruct (function_body source) as [header _].
  destruct (wwc_cfg_of_function plan (ww_pair_storesb plan aligned) (normalized_block_arguments header)) as [c|] eqn:Hc; [|discriminate].
  destruct (wwc_optinb origin c); [|discriminate].
  unfold wwc_emit_function_with in H.
  destruct (wwc_gateb c (wwc_kernel c)) eqn:Hg; [|discriminate].
  pose proof (wwc_cfg_of_function_clustered _ _ _ _ Hc) as Hcl; rewrite Hmc in Hcl.
  exists c; split; [exact Hcl | split; [exact Hg | exact (wwc_gateb_sound_one_cta c (wwc_kernel c) Hcl Hg)]].
Qed.

Theorem wwc_emit_function_proved_cluster : forall origin flags prefix plan aligned source text,
  wwp_multicast plan = true ->
  wwc_emit_function origin flags prefix plan aligned source = Some text ->
  exists c,
    wwc_clustered c = true /\
    wwc_gateb c (wwc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (wwc_tp c)) (wwc_role_lists c bo tc T C (wwc_kernel c)) /\
      cluster_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (wwc_trace c bo tc T C (wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (wwc_trace c bo tc T C (wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros origin flags prefix plan aligned source text Hmc H.
  unfold wwc_emit_function in H.
  destruct (normalized_native_argument_mask_valid flags (function_parameters source)); [|discriminate].
  destruct (_ && _ && _ && _); [|discriminate].
  destruct (function_body source) as [header _].
  destruct (wwc_cfg_of_function plan (ww_pair_storesb plan aligned) (normalized_block_arguments header)) as [c|] eqn:Hc; [|discriminate].
  destruct (wwc_optinb origin c); [|discriminate].
  unfold wwc_emit_function_with in H.
  destruct (wwc_gateb c (wwc_kernel c)) eqn:Hg; [|discriminate].
  pose proof (wwc_cfg_of_function_clustered _ _ _ _ Hc) as Hcl; rewrite Hmc in Hcl.
  exists c; split; [exact Hcl | split; [exact Hg | exact (wwc_gateb_sound_cluster c (wwc_kernel c) Hcl Hg)]].
Qed.

Theorem wwc_emit_pointwise_proved : forall entry plan reads tail text,
  wwc_emit_pointwise entry plan reads tail = Some text ->
  exists c,
    wwc_clustered c = false /\
    wwc_gateb c (wwc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) /\
      thread_phased (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c))).
Proof.
  intros entry plan reads tail text H; unfold wwc_emit_pointwise in H.
  destruct (wwc_cfg_of_pointwise plan reads tail) as [c|] eqn:Hc; [|discriminate].
  destruct (wwc_gateb c (wwc_kernel c)) eqn:Hg; [|discriminate].
  assert (Hcl : wwc_clustered c = false).
  { unfold wwc_cfg_of_pointwise in Hc.
    destruct (_ && _); [|discriminate].
    destruct (wcrc_epi_of_tail 5 reads tail); [|discriminate].
    injection Hc as <-; reflexivity. }
  exists c; split; [exact Hcl | split; [exact Hg | exact (wwc_gateb_sound_one_cta c (wwc_kernel c) Hcl Hg)]].
Qed.

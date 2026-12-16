(** * The async-sync-proved blockwise-scaled FP8 (E4M3FN/E5M2) [wgmma] GEMM printer (KCert #1706 Wave 3)

    Replaces the inline-PTX output of emit/Fp8BlockPrinter.v with the typed MLIR composite of
    analyses/staged/Fp8BlockComposite.v whenever its gate ([fb_gateb]) accepts it, returning
    [FbAsyncSyncProved] with [fb_gate_one_role]; otherwise falls back identically to
    [fp8_block_print_module] ([FbLegacy]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar StaticTypes.
From Kcert.Spec.target Require Import Baseline PtxEpochSched PtxEpochBridge.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe Fp8BlockRecipe.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncWgmmaOneRole AsyncWgmmaKernel.
From Kcert.Analyses.staged Require Fp8BlockComposite.
From Kcert.Analyses.plans Require Import BFloatDotPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter Tf32MmaCompositePrinter.
Import ListNotations.
Open Scope string_scope.

Inductive fb_label := FbAsyncSyncProved | FbLegacy.

Definition fb_cfg_of (blocks : nat) (header : list (nat * normalized_type)) : option Fp8BlockComposite.fbc :=
  if Nat.leb 1 blocks then
    match header with
    | [(a_id, aty); (b_id, bty); (s_id, sty); (c_id, cty); (rows_id, rty)] =>
        match normalized_print_type aty, normalized_print_type bty, normalized_print_type sty,
              normalized_print_type cty, normalized_print_type rty with
        | Some atext, Some btext, Some stext, Some ctext, Some rtext =>
            if String.eqb rtext "index" then
              Some (Fp8BlockComposite.mk_fbc a_id b_id s_id c_id rows_id aty bty sty cty
                      atext btext stext ctext blocks (tmc_max_id header + 1))
            else None
        | _, _, _, _, _ => None
        end
    | _ => None
    end
  else None.

Definition fb_gateb (c : Fp8BlockComposite.fbc) (k : Fp8BlockComposite.fbkernel) : bool :=
  let prog := Fp8BlockComposite.fb_prog k in
  Fp8BlockComposite.fb_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma fb_gateb_one_role : forall c k, fb_gateb c k = true ->
  forall bo tc,
    bridge_safe (wst0 3) (solo (Fp8BlockComposite.fb_trace bo tc k)) /\
    thread_settled (Fp8BlockComposite.fb_trace bo tc k).
Proof.
  intros c k Gate; unfold fb_gateb in Gate; rewrite !Bool.andb_true_iff in Gate.
  exact (Fp8BlockComposite.fb_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition fb_body (k : Fp8BlockComposite.fbkernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes Fp8BlockComposite.fb_plan)) ++
  Fp8BlockComposite.fb_print_body async_prim_render normalized_print_type "      " k ++
  normalized_vector_line "gpu.return".

Definition fb_optinb (origin : subgroup_native_origin) : bool :=
  Nat.leb (sp_smem_bytes Fp8BlockComposite.fb_plan) (subgroup_origin_optin_workgroup_bytes origin).

Definition fb_emit_with (flags : list bool) (source : normalized_function) (header : list (nat * normalized_type))
    (c : Fp8BlockComposite.fbc) (k : Fp8BlockComposite.fbkernel) : option string :=
  if fb_gateb c k then
    match normalized_options (map normalized_print_binding header),
          normalized_print_types (function_parameters source) with
    | Some arguments, Some parameters =>
        Some ("    ""gpu.func""() <{" ++ normalized_native_argument_attributes flags ++
              "function_type = (" ++ normalized_join ", " parameters ++ ") -> ()}> ({" ++ normalized_newline ++
              "    ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++
              fb_body k ++
              "    }) {sym_name = """ ++ function_symbol source ++ """, gpu.kernel, known_grid_size = array<i32: 1, 1, 1>, " ++
              "known_block_size = array<i32: " ++ normalized_decimal fp8_block_threads ++ ", 1, 1>} : () -> ()" ++
              normalized_newline)
    | _, _ => None
    end
  else None.

Lemma fb_emit_with_gate : forall flags source header c k text,
  fb_emit_with flags source header c k = Some text -> fb_gateb c k = true.
Proof.
  intros flags source header c k text Emitted; unfold fb_emit_with in Emitted.
  destruct (fb_gateb c k); [reflexivity | discriminate].
Qed.

Definition fb_function_text (origin : subgroup_native_origin) (flags : list bool) (blocks : nat)
    (source : normalized_function) : option string :=
  if fb_optinb origin then
  if normalized_native_argument_mask_valid flags (function_parameters source) &&
     normalized_symbol (function_symbol source) then
    match function_body source with
    | NormalizedRegion header _ =>
        match fb_cfg_of blocks (normalized_block_arguments header) with
        | Some c => fb_emit_with flags source (normalized_block_arguments header) c (Fp8BlockComposite.fb_kernel c)
        | None => None
        end
    end
  else None else None.

Definition fb_print_module_labelled (target : baseline_target) (origin : subgroup_native_origin)
    (flags : list bool) (source : normalized_module) : fb_label * option string :=
  match fp8_block_target target with
  | Some rows =>
      match fp8_block_shape rows origin with
      | Some blocks =>
          match tmc_one_function source with
          | Some function =>
              if bfloat_dot_origin_matchesb origin function then
                match fb_function_text origin flags blocks function with
                | Some text =>
                    (FbAsyncSyncProved,
                     print_normalized_module_checked_using_function (fun _ => Some text) source)
                | None => (FbLegacy, None)
                end
              else (FbLegacy, None)
          | None => (FbLegacy, None)
          end
      | None => (FbLegacy, None)
      end
  | None => (FbLegacy, None)
  end.

Theorem fb_print_module_labelled_legacy : forall target origin flags source out,
  fb_print_module_labelled target origin flags source = (FbLegacy, out) ->
  out = None.
Proof.
  intros target origin flags source out Labelled.
  unfold fb_print_module_labelled in Labelled.
  destruct (fp8_block_target target) as [rows|]; [|injection Labelled as <-; reflexivity].
  destruct (fp8_block_shape rows origin) as [blocks|]; [|injection Labelled as <-; reflexivity].
  destruct (tmc_one_function source) as [function|]; [|injection Labelled as <-; reflexivity].
  destruct (bfloat_dot_origin_matchesb origin function);
    [destruct (fb_function_text origin flags blocks function);
     [discriminate | injection Labelled as <-; reflexivity]
    |injection Labelled as <-; reflexivity].
Qed.

Theorem fb_print_module_labelled_proved : forall target origin flags source out,
  fb_print_module_labelled target origin flags source = (FbAsyncSyncProved, out) ->
  exists rows blocks function header body c text,
    fp8_block_target target = Some rows /\
    fp8_block_shape rows origin = Some blocks /\
    tmc_one_function source = Some function /\
    bfloat_dot_origin_matchesb origin function = true /\
    function_body function = NormalizedRegion header body /\
    fb_cfg_of blocks (normalized_block_arguments header) = Some c /\
    fb_gateb c (Fp8BlockComposite.fb_kernel c) = true /\
    out = print_normalized_module_checked_using_function (fun _ => Some text) source /\
    (forall bo tc,
      bridge_safe (wst0 3) (solo (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))) /\
      thread_settled (Fp8BlockComposite.fb_trace bo tc (Fp8BlockComposite.fb_kernel c))).
Proof.
  intros target origin flags source out Labelled.
  unfold fb_print_module_labelled in Labelled.
  destruct (fp8_block_target target) as [rows|] eqn:Tgt; [|discriminate].
  destruct (fp8_block_shape rows origin) as [blocks|] eqn:Shp; [|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One; [|discriminate].
  destruct (bfloat_dot_origin_matchesb origin function) eqn:Orig; [|discriminate].
  destruct (fb_function_text origin flags blocks function) as [text|] eqn:Text; [|discriminate].
  injection Labelled as <-.
  pose proof Text as Body; unfold fb_function_text in Body.
  destruct (fb_optinb origin); [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (fb_cfg_of blocks _) as [c|] eqn:Cfg; [|discriminate].
  pose proof (fb_emit_with_gate _ _ _ _ _ _ Body) as Gate.
  pose proof (fb_gateb_one_role c (Fp8BlockComposite.fb_kernel c) Gate) as Role.
  exists rows, blocks, function, header, body, c, text.
  split; [try reflexivity; assumption|]. split; [try reflexivity; assumption|].
  split; [try reflexivity; assumption|]. split; [try reflexivity; assumption|].
  split; [try reflexivity; assumption|]. split; [try reflexivity; assumption|].
  split; [try reflexivity; assumption|]. split; [try reflexivity; assumption|]. exact Role.
Qed.

(** * Verified sync-SMEM composite printer for activated NHWC -> NCHW transpose (KCert #1706 Wave 4)

    Covers [emit/ActivatedTransposePrinter.v]. Converts a [ta_print_plan] and function header
    into a [tac_cfg], checks [tac_gateb], and emits the [gpu.func] body via [bk_print_body]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedDeclarations NormalizedStructured StructuredIR.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.transpose Require Import ActivatedTransposeRecipe.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel ActivatedTransposeComposite.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan ActivatedTransposePlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter TransposeTilesCompositePrinter.
Import ListNotations.
Open Scope string_scope.

Definition tac_extract_literals (root : list structured_instruction) (ep : list structured_instruction)
    : option (list (nat * Z)) :=
  let ids := nodup Nat.eq_dec (filter (ep_literalb root)
               (flat_map (fun instr => match instr with FloatingInstruction _ _ ops => ops | _ => [] end) ep)) in
  normalized_options
    (map (fun id =>
      match ep_root_literal root id with
      | Some w => Some (id, w)
      | None => None
      end) ids).

Definition tac_cfg_of (plan : ta_print_plan) (header : list (nat * normalized_type)) : option tac_cfg :=
  let r := tap_recipe plan in
  let p := tar_projection r in
  let s := tar_syntax r in
  match ttc_header_sig header,
        tac_extract_literals (wf_root s) (ta_epilogue p),
        ep_tail_value (ta_epilogue p) with
  | Some sig, Some lits, Some res_id =>
      Some (mk_tac_cfg (ta_plane p) (ta_read_layout (ta_read_spec p)) (tap_grid plan)
              (tap_inputs plan) (wf_view s) (tap_output_extent plan) (wf_rows s)
              (tap_views plan) (ta_epilogue p) lits
              (ta_value p) (ta_channel p) res_id
              (S (ttc_max_id header)) sig)
  | _, _, _ => None
  end.

Definition tac_gateb (c : tac_cfg) (uc : list string) (prog : async_mlir_stmt) : bool :=
  tac_gate c uc prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition tac_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body tac_slots tac_threads tac_plan async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition tac_try_function (flags : list bool) (prefix : string) (plan : ta_print_plan)
    (source : normalized_function) : option gt_text :=
  if normalized_native_argument_mask_valid flags (function_parameters source) &&
     String.eqb (function_operation source) "gpu.func" &&
     normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0%nat &&
     Nat.eqb (List.length (function_returns source)) 0%nat then
    match function_body source with
    | NormalizedRegion header _ =>
        match tac_cfg_of plan (normalized_block_arguments header),
              normalized_options (map normalized_print_binding (normalized_block_arguments header)),
              normalized_print_types (function_parameters source),
              normalized_options (map normalized_print_declaration (function_attributes source)) with
        | Some c, Some arguments, Some parameters, Some declarations =>
            match tac_build c with
            | Some (uc, prog) =>
                if tac_gateb c uc prog then
                  Some (ttc_native_function_text flags source arguments parameters
                          (normalized_function_software_prefix source ++ prefix ++ tac_print_body prog)
                          declarations)
                else None
            | None => None
            end
        | _, _, _, _ => None
        end
    end
  else None.

Theorem tac_try_function_proved : forall flags prefix plan source text,
  tac_try_function flags prefix plan source = Some text ->
  exists header body c uc prog,
    function_body source = NormalizedRegion header body /\
    tac_cfg_of plan (normalized_block_arguments header) = Some c /\
    tac_build c = Some (uc, prog) /\
    tac_gateb c uc prog = true /\
    forall bo tc,
      bridge_safe (ring_st0g tac_slots tac_threads) (solo (bk_trace tac_threads bo tc prog)) /\
      thread_settled (bk_trace tac_threads bo tc prog).
Proof.
  intros flags prefix plan source text H.
  unfold tac_try_function in H.
  match type of H with (if ?g then _ else _) = _ => destruct g; [|discriminate] end.
  destruct (function_body source) as [header body] eqn:Efb.
  destruct (tac_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Ecfg; [|discriminate].
  destruct (normalized_options (map normalized_print_binding _)); [|discriminate].
  destruct (normalized_print_types _); [|discriminate].
  destruct (normalized_options (map normalized_print_declaration _)); [|discriminate].
  destruct (tac_build c) as [[uc prog]|] eqn:Eb; [|discriminate].
  destruct (tac_gateb c uc prog) eqn:Eg; [|discriminate].
  exists header, body, c, uc, prog.
  split; [reflexivity | split; [exact Ecfg | split; [exact Eb | split; [exact Eg | ]]]].
  unfold tac_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (tac_gate_one_role c uc prog Eg).
Qed.

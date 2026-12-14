(** * Verified sync-SMEM composite printer for ordered phase convolution (KCert #1706 Wave 4)

    Covers [emit/OrderedPhaseConvPrinter.v]. Converts an [xq_print_plan] and function header
    into an [xqc_cfg], checks [xqc_gateb], and emits the [gpu.func] body via [bk_print_body]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import OrderedPhaseConv EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel OrderedPhaseConvComposite.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedPhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter TransposeTilesCompositePrinter.
Import ListNotations.
Open Scope string_scope.

Definition xqc_cfg_of (plan : xq_print_plan) (header : list (nat * normalized_type)) : option xqc_cfg :=
  match ttc_header_sig header with
  | Some sig =>
      let l := xqp_launch plan in
      Some (mk_xqc_cfg (xqp_shape plan) (xl_geometry l) (xl_threads l) (xl_grid l)
              (xqp_input plan) (xqp_weight plan) (xqp_output plan) (xqp_rows plan)
              (xqp_input_extent plan) (xqp_weight_extent plan) (xqp_output_extent plan)
              (S (ttc_max_id header)) sig)
  | None => None
  end.

Definition xqc_gateb (c : xqc_cfg) (prog : async_mlir_stmt) : bool :=
  xqc_gate c prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition xqc_print_body (c : xqc_cfg) (prog : async_mlir_stmt) : string :=
  bk_print_body xqc_slots (xqc_threads c) (xqc_plan c) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition xqc_try_function (flags : list bool) (prefix : string) (plan : xq_print_plan)
    (source : normalized_function) : option gt_text :=
  if normalized_native_argument_mask_valid flags (function_parameters source) &&
     String.eqb (function_operation source) "gpu.func" &&
     normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0%nat &&
     Nat.eqb (List.length (function_returns source)) 0%nat then
    match function_body source with
    | NormalizedRegion header _ =>
        match xqc_cfg_of plan (normalized_block_arguments header),
              normalized_options (map normalized_print_binding (normalized_block_arguments header)),
              normalized_print_types (function_parameters source),
              normalized_options (map normalized_print_declaration (function_attributes source)) with
        | Some c, Some arguments, Some parameters, Some declarations =>
            let prog := xqc_prog c in
            if xqc_gateb c prog then
              Some (ttc_native_function_text flags source arguments parameters
                      (normalized_function_software_prefix source ++ prefix ++ xqc_print_body c prog)
                      declarations)
            else None
        | _, _, _, _ => None
        end
    end
  else None.

Theorem xqc_try_function_proved : forall flags prefix plan source text,
  xqc_try_function flags prefix plan source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    xqc_cfg_of plan (normalized_block_arguments header) = Some c /\
    xqc_gateb c (xqc_prog c) = true /\
    forall bo tc,
      bridge_safe (ring_st0g xqc_slots (xqc_threads c)) (solo (bk_trace (xqc_threads c) bo tc (xqc_prog c))) /\
      thread_settled (bk_trace (xqc_threads c) bo tc (xqc_prog c)).
Proof.
  intros flags prefix plan source text H.
  unfold xqc_try_function in H.
  match type of H with (if ?g then _ else _) = _ => destruct g; [|discriminate] end.
  destruct (function_body source) as [header body] eqn:Efb.
  destruct (xqc_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Ecfg; [|discriminate].
  destruct (normalized_options (map normalized_print_binding _)); [|discriminate].
  destruct (normalized_print_types _); [|discriminate].
  destruct (normalized_options (map normalized_print_declaration _)); [|discriminate].
  exists header, body, c. split; [reflexivity | split; [exact Ecfg | ]].
  generalize dependent H. generalize (xqc_prog c). intros prog H.
  destruct (xqc_gateb c prog) eqn:Eg; [|discriminate].
  split; [reflexivity | ].
  unfold xqc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (xqc_gate_one_role c prog Eg).
Qed.

(** * Verified sync-SMEM composite printer for NCHW -> NHWC transpose (KCert #1706 Wave 4)

    Covers [emit/TransposeTilesPrinter.v]. Converts a [tt_print_plan] and function header
    into a [ttc_cfg], checks [ttc_gateb], and emits the [gpu.func] body via [bk_print_body]
    with zero static workgroup attributions (dynamic SMEM via [kcert.dynamic_smem_bytes]). *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import TransposeTiles EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel TransposeTilesComposite.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan TransposeTilesPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Definition ttc_header_sig (header : list (nat * normalized_type)) : option (list (string * string)) :=
  normalized_options
    (map (fun '(id, ty) =>
      match normalized_print_type ty with
      | Some t => Some (async_ssa id, t)
      | None => None
      end) header).

Definition ttc_max_id (header : list (nat * normalized_type)) : nat :=
  fold_left (fun m b => Nat.max m (fst b)) header 0%nat.

Definition ttc_cfg_of (plan : tt_print_plan) (header : list (nat * normalized_type)) : option ttc_cfg :=
  match ttc_header_sig header with
  | Some sig =>
      let s := ttp_shape plan in
      let l := ttp_launch plan in
      Some (mk_ttc_cfg (tt_channels s) (tt_pixels s) (tt_rounded s)
              (tl_tile l) (tl_grid l)
              (ttp_input plan) (ttp_output plan) (ttp_rows plan)
              (ttp_input_extent plan) (ttp_output_extent plan)
              (S (ttc_max_id header)) sig)
  | None => None
  end.

Definition ttc_gateb (c : ttc_cfg) (prog : async_mlir_stmt) : bool :=
  ttc_gate c prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition ttc_print_body (c : ttc_cfg) (prog : async_mlir_stmt) : string :=
  bk_print_body ttc_slots ttc_threads (ttc_plan c) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition ttc_native_function_text (flags : list bool) (source : normalized_function)
    (arguments parameters : list string) (body : string) (declarations : list string) : gt_text :=
  ["    ""gpu.func""() <{" ++ normalized_native_argument_attributes flags ++ "function_type = (" ++
    normalized_join ", " parameters ++ ") -> ()}> ({" ++ normalized_newline;
   "    ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline;
   body;
   "    }) {sym_name = """ ++ function_symbol source ++ """, " ++
   normalized_join ", " declarations ++ "} : () -> ()" ++ normalized_newline].

Definition ttc_try_function (flags : list bool) (prefix : string) (plan : tt_print_plan)
    (source : normalized_function) : option gt_text :=
  if normalized_native_argument_mask_valid flags (function_parameters source) &&
     String.eqb (function_operation source) "gpu.func" &&
     normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0%nat &&
     Nat.eqb (List.length (function_returns source)) 0%nat then
    match function_body source with
    | NormalizedRegion header _ =>
        match ttc_cfg_of plan (normalized_block_arguments header),
              normalized_options (map normalized_print_binding (normalized_block_arguments header)),
              normalized_print_types (function_parameters source),
              normalized_options (map normalized_print_declaration (function_attributes source)) with
        | Some c, Some arguments, Some parameters, Some declarations =>
            let prog := ttc_prog c in
            if ttc_gateb c prog then
              Some (ttc_native_function_text flags source arguments parameters
                      (normalized_function_software_prefix source ++ prefix ++ ttc_print_body c prog)
                      declarations)
            else None
        | _, _, _, _ => None
        end
    end
  else None.

Theorem ttc_try_function_proved : forall flags prefix plan source text,
  ttc_try_function flags prefix plan source = Some text ->
  exists header body c,
    function_body source = NormalizedRegion header body /\
    ttc_cfg_of plan (normalized_block_arguments header) = Some c /\
    ttc_gateb c (ttc_prog c) = true /\
    forall bo tc,
      bridge_safe (ring_st0g ttc_slots ttc_threads) (solo (bk_trace ttc_threads bo tc (ttc_prog c))) /\
      thread_settled (bk_trace ttc_threads bo tc (ttc_prog c)).
Proof.
  intros flags prefix plan source text H.
  unfold ttc_try_function in H.
  match type of H with (if ?g then _ else _) = _ => destruct g; [|discriminate] end.
  destruct (function_body source) as [header body] eqn:Efb.
  destruct (ttc_cfg_of plan (normalized_block_arguments header)) as [c|] eqn:Ecfg; [|discriminate].
  destruct (normalized_options (map normalized_print_binding _)); [|discriminate].
  destruct (normalized_print_types _); [|discriminate].
  destruct (normalized_options (map normalized_print_declaration _)); [|discriminate].
  exists header, body, c. split; [reflexivity | split; [exact Ecfg | ]].
  generalize dependent H. generalize (ttc_prog c). intros prog H.
  destruct (ttc_gateb c prog) eqn:Eg; [|discriminate].
  split; [reflexivity | ].
  unfold ttc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (ttc_gate_one_role c prog Eg).
Qed.

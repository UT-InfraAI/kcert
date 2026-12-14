(** * Verified sync-SMEM composite printer for all five OTG/OTC families (KCert #1706 Wave 4)

    Covers:
    - [emit/OrderedTileGemmPrinter.v] ([gt_print_plan])
    - [emit/OrderedGemmEpiloguePrinter.v] ([ge_print_plan])
    - [emit/OrderedTileGemmBalancedPrinter.v] ([gb_print_plan])
    - [emit/OrderedTileConvPrinter.v] ([oc_print_plan])
    - [emit/OrderedConvTailPrinter.v] ([oct_print_plan])

    Converts each plan + function header into an [otsc_cfg], gates with [otsc_gateb],
    and emits the [gpu.func] body via [bk_print_body] with the plan's [nvvm.minctasm]
    attribute and dynamic SMEM ([kcert.dynamic_smem_bytes]). *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedDeclarations NormalizedStructured StructuredIR.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileGemmBalanced OrderedTileConv EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel AsyncBarrierRingKernel OrderedTileSmemComposite.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan OrderedTileGemmBalancedPlan OrderedTileConvPlan OrderedConvTailPlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter TransposeTilesCompositePrinter OrderedTileText.
Import ListNotations.
Open Scope string_scope.

(** ** Plan -> [otsc_cfg] conversions *)

Definition otsc_cfg_of_gemm (plan : gt_print_plan) (header : list (nat * normalized_type)) : option otsc_cfg :=
  match ttc_header_sig header with
  | Some sig =>
      Some (mk_otsc_cfg (gtp_shape plan) (gtp_tile plan) None
              (gtp_register_vector_store plan) (gtp_group_m plan) (gtp_stagger_k8 plan)
              (gtp_a plan) (gtp_b plan) (gtp_c plan) (gtp_rows plan) (gtp_count plan)
              (gtp_a_extent plan) (gtp_b_extent plan) (gtp_c_extent plan)
              OtscEpPlain None (S (ttc_max_id header)) sig)
  | None => None
  end.

Definition otsc_extract_ge_literals (root ep : list structured_instruction) : option (list (nat * Z)) :=
  normalized_options
    (map (fun id =>
      match ge_root_literal root id with
      | Some w => Some (id, w)
      | None => None
      end) (ge_epilogue_literals_in root ep)).

Definition otsc_cfg_of_gemm_epilogue (plan : ge_print_plan) (header : list (nat * normalized_type))
    : option otsc_cfg :=
  let g := gep_gemm plan in
  match ttc_header_sig header,
        otsc_extract_ge_literals (gep_root plan) (gep_epilogue plan),
        ge_tail_value (gep_epilogue plan) with
  | Some sig, Some lits, Some res_id =>
      let ep := OtscEpGemm (gep_epilogue plan) lits (gep_views plan)
                  (gep_dot plan) (gep_row plan) (gep_column plan)
                  (ge_output_indices (gep_epilogue plan)) res_id in
      Some (mk_otsc_cfg (gtp_shape g) (gtp_tile g) None
              (gtp_register_vector_store g) false false
              (gtp_a g) (gtp_b g) (gtp_c g) (gtp_rows g) (gtp_count g)
              (gtp_a_extent g) (gtp_b_extent g) (gtp_c_extent g)
              ep None (S (ttc_max_id header)) sig)
  | _, _, _ => None
  end.

Definition otsc_cfg_of_balanced (plan : gb_print_plan) (header : list (nat * normalized_type))
    : option otsc_cfg :=
  let g := gbp_gemm plan in
  match ttc_header_sig header with
  | Some sig =>
      let G1 := gt_grid (gb_top (gtp_shape g) (gtp_tile g) (gbp_rows1 plan)) (gtp_tile g) in
      let R1 := gb_split (gtp_tile g) (gbp_rows1 plan) in
      Some (mk_otsc_cfg (gtp_shape g) (gtp_tile g) None
              false false false
              (gtp_a g) (gtp_b g) (gtp_c g) (gtp_rows g) (gtp_count g)
              (gtp_a_extent g) (gtp_b_extent g) (gtp_c_extent g)
              OtscEpPlain (Some (G1, R1, gbp_tile2 plan)) (S (ttc_max_id header)) sig)
  | None => None
  end.

Definition otsc_cfg_of_conv (plan : oc_print_plan) (header : list (nat * normalized_type))
    : option otsc_cfg :=
  let g := ocp_gemm plan in
  match ttc_header_sig header with
  | Some sig =>
      Some (mk_otsc_cfg (gtp_shape g) (gtp_tile g) (Some (ocp_conv plan))
              false false false
              (gtp_a g) (gtp_b g) (gtp_c g) (gtp_rows g) (gtp_count g)
              (gtp_a_extent g) (gtp_b_extent g) (gtp_c_extent g)
              OtscEpPlain None (S (ttc_max_id header)) sig)
  | None => None
  end.

Definition otsc_instr_ops (instr : structured_instruction) : list nat :=
  match instr with
  | ScalarInstruction _ _ ops => ops
  | LoadInstruction _ _ idxs => idxs
  | FloatingInstruction _ _ ops => ops
  | _ => []
  end.

Definition otsc_instr_res (instr : structured_instruction) : option nat :=
  match instr with
  | ScalarInstruction id _ _ => Some id
  | LoadInstruction id _ _ => Some id
  | FloatingInstruction id _ _ => Some id
  | _ => None
  end.

Definition otsc_inb (id : nat) (ids : list nat) : bool := existsb (Nat.eqb id) ids.

Definition otsc_cfg_of_conv_tail (plan : oct_print_plan) (header : list (nat * normalized_type))
    : option otsc_cfg :=
  let cplan := octp_conv plan in
  let g := ocp_gemm cplan in
  let cls := oct_classify plan in
  let all_ops := flat_map otsc_instr_ops (octp_epilogue plan) in
  let flit_ids := nodup Nat.eq_dec (filter (ep_literalb (octp_root plan)) all_ops) in
  let icst_ids := nodup Nat.eq_dec (filter (ep_index_constb (octp_root plan)) all_ops) in
  let mflits := normalized_options
                  (map (fun id => match ep_root_literal (octp_root plan) id with
                                  | Some w => Some (id, w) | None => None end) flit_ids) in
  let micsts := normalized_options
                  (map (fun id => match ep_root_index_constant (octp_root plan) id with
                                  | Some z => Some (id, z) | None => None end) icst_ids) in
  let is_alias id := otsc_inb id (octc_out_aliases cls) || otsc_inb id (octc_row_aliases cls) ||
                     otsc_inb id (octc_col_aliases cls) || otsc_inb id (octc_ch_aliases cls) in
  let hoisted := filter (fun instr => match otsc_instr_res instr with
                                      | Some id => otsc_inb id (octc_hoisted cls) | None => false end)
                        (octp_epilogue plan) in
  let pub := filter (fun instr => match otsc_instr_res instr with
                                  | Some id => negb (otsc_inb id (octc_hoisted cls)) && negb (is_alias id)
                                  | None => false end)
                    (octp_epilogue plan) in
  match ttc_header_sig header, mflits, micsts with
  | Some sig, Some flits, Some icsts =>
      let ep := OtscEpConvTail hoisted pub flits icsts (octp_views plan)
                  (octp_dot plan) (octc_row_aliases cls) (octc_col_aliases cls)
                  (octc_ch_aliases cls) (octc_out_aliases cls) (octp_result plan) in
      Some (mk_otsc_cfg (gtp_shape g) (gtp_tile g) (Some (ocp_conv cplan))
              false false false
              (gtp_a g) (gtp_b g) (gtp_c g) (gtp_rows g) (gtp_count g)
              (gtp_a_extent g) (gtp_b_extent g) (gtp_c_extent g)
              ep None (S (ttc_max_id header)) sig)
  | _, _, _ => None
  end.

(** ** Gate & verified function printer *)

Definition otsc_gateb (c : otsc_cfg) (uc : list string) (prog : async_mlir_stmt) : bool :=
  otsc_gate c uc prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition otsc_print_body (c : otsc_cfg) (ring_ivs : list string) (prog : async_mlir_stmt) : string :=
  bk2_print_body (otsc_n_ring c) (otsc_n_static c) (gt_threads (otsc_tile c)) ring_ivs (otsc_plan c)
    async_prim_render normalized_print_type "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition otsc_native_function_text (flags : list bool) (source : normalized_function)
    (arguments parameters : list string) (body : string) (declarations : list string) (blocks : nat)
    : gt_text :=
  ["    ""gpu.func""() <{" ++ normalized_native_argument_attributes flags ++ "function_type = (" ++
    normalized_join ", " parameters ++ ") -> ()}> ({" ++ normalized_newline;
   "    ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline;
   body;
   "    }) {sym_name = """ ++ function_symbol source ++ """, " ++
   normalized_join ", " (declarations ++ ["nvvm.minctasm = " ++ gt_dec blocks ++ " : i32"]) ++
   "} : () -> ()" ++ normalized_newline].

Definition otsc_try_function_with (mk_cfg : list (nat * normalized_type) -> option otsc_cfg)
    (blocks : nat) (flags : list bool) (prefix : string) (source : normalized_function)
    : option gt_text :=
  if normalized_native_argument_mask_valid flags (function_parameters source) &&
     String.eqb (function_operation source) "gpu.func" &&
     normalized_symbol (function_symbol source) &&
     Nat.eqb (List.length (function_private source)) 0%nat &&
     Nat.eqb (List.length (function_returns source)) 0%nat then
    match function_body source with
    | NormalizedRegion header _ =>
        match mk_cfg (normalized_block_arguments header),
              normalized_options (map normalized_print_binding (normalized_block_arguments header)),
              normalized_print_types (function_parameters source),
              normalized_options (map normalized_print_declaration (function_attributes source)) with
        | Some c, Some arguments, Some parameters, Some declarations =>
            match otsc_build c with
            | Some (rivs, uc, prog) =>
                if otsc_gateb c uc prog then
                  Some (otsc_native_function_text flags source arguments parameters
                          (normalized_function_software_prefix source ++ prefix ++ otsc_print_body c rivs prog)
                          declarations blocks)
                else None
            | None => None
            end
        | _, _, _, _ => None
        end
    end
  else None.

Theorem otsc_try_function_with_proved : forall mk_cfg blocks flags prefix source text,
  otsc_try_function_with mk_cfg blocks flags prefix source = Some text ->
  exists header body c uc prog,
    function_body source = NormalizedRegion header body /\
    mk_cfg (normalized_block_arguments header) = Some c /\
    (exists rivs, otsc_build c = Some (rivs, uc, prog)) /\
    otsc_gateb c uc prog = true /\
    forall bo tc,
      bridge_safe (ring_st0g (otsc_slots c) (gt_threads (otsc_tile c)))
                  (solo (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog)) /\
      thread_settled (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog).
Proof.
  intros mk_cfg blocks flags prefix source text H.
  unfold otsc_try_function_with in H.
  match type of H with (if ?g then _ else _) = _ => destruct g; [|discriminate] end.
  destruct (function_body source) as [header body] eqn:Efb.
  destruct (mk_cfg (normalized_block_arguments header)) as [c|] eqn:Ecfg; [|discriminate].
  destruct (normalized_options (map normalized_print_binding _)); [|discriminate].
  destruct (normalized_print_types _); [|discriminate].
  destruct (normalized_options (map normalized_print_declaration _)); [|discriminate].
  destruct (otsc_build c) as [[[rivs uc] prog]|] eqn:Eb; [|discriminate].
  destruct (otsc_gateb c uc prog) eqn:Eg; [|discriminate].
  exists header, body, c, uc, prog.
  split; [reflexivity | split; [exact Ecfg | split; [exists rivs; exact Eb | split; [exact Eg | ]]]].
  unfold otsc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (otsc_gate_one_role c uc prog Eg).
Qed.

Definition otsc_try_gemm_function flags prefix (plan : gt_print_plan) source :=
  otsc_try_function_with (otsc_cfg_of_gemm plan) (gtp_blocks plan) flags prefix source.

Definition otsc_try_gemm_epilogue_function flags prefix (plan : ge_print_plan) source :=
  otsc_try_function_with (otsc_cfg_of_gemm_epilogue plan) (gtp_blocks (gep_gemm plan)) flags prefix source.

Definition otsc_try_balanced_function flags prefix (plan : gb_print_plan) source :=
  otsc_try_function_with (otsc_cfg_of_balanced plan) (gtp_blocks (gbp_gemm plan)) flags prefix source.

Definition otsc_try_conv_function flags prefix (plan : oc_print_plan) source :=
  otsc_try_function_with (otsc_cfg_of_conv plan) (gtp_blocks (ocp_gemm plan)) flags prefix source.

Definition otsc_try_conv_tail_function flags prefix (plan : oct_print_plan) source :=
  otsc_try_function_with (otsc_cfg_of_conv_tail plan) (gtp_blocks (ocp_gemm (octp_conv plan))) flags prefix source.

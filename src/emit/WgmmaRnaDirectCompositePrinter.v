(** * The async-sync-proved Hopper S3 direct-RNE [wgmma] composite printer (KCert #1706 Wave 3 Slice 2)

    Gated composite printer wrapping [WgmmaRnaDirectComposite.wrd_kernel] and
    [AsyncWgmmaPhasedKernel.pck_gate_sound] (which proves [bridge_safe /\ thread_phased]
    via [PhasedKnow.pc_program_sound]).

    Covers all [WgmmaRnaDirectPrinter] routes on [h100@v0]:
    - SS direct RNE ([direct_rne] wide + narrow, [direct_rne_epilogue] SS, [split_k] partials);
    - RS register-A direct RNE ([direct_rne_epilogue] RS, [weight_stream_rne]).

    Legacy [emit/WgmmaRnaDirectPrinter.v] remains intact as fallback when any gate check refuses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingBits FloatingCompute FloatingSoftware
  NormalizedTypes NormalizedPrimitive StructuredIR.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt PhasedRingDef AsyncWgmmaPhasedKernel
  WgmmaRnaDirectComposite.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** General epilogue translation ([ge_recipe] -> [wrd_epilogue]) *)

Definition wrdc_f32_memref_ty (extent : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some extent] NormalizedIdentity.

Definition wrdc_f32_memref_text (extent : Z) : string :=
  "memref<" ++ normalized_decimal extent ++ "xf32>".

Definition wrdc_binary_name (op : floating_compute_binary_operation) : string :=
  match op with
  | ComputeAdd => "arith.addf"
  | ComputeSubtract => "arith.subf"
  | ComputeMultiply => "arith.mulf"
  | ComputeDivide => "arith.divf"
  end.

Definition wrdc_translate_instr (view_arg : nat -> option nat) (instr : structured_instruction)
    : option (list wrd_epi_op) :=
  match instr with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a; b] =>
      Some [WrdEpiBin id (wrdc_binary_name op) a b]
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c] =>
      Some [WrdEpiFma id a b c]
  | FloatingInstruction id (FloatCompare Binary32 pred) [a; b] =>
      Some [WrdEpiCmp id pred a b]
  | FloatingInstruction id (FloatSelect Binary32) [k; a; b] =>
      Some [WrdEpiSel id k a b]
  | FloatingInstruction id (FloatSoftwareUnary alg) [a] =>
      Some [WrdEpiSoft id alg a]
  | LoadInstruction id view [pos] =>
      match view_arg view with
      | Some arg_id => Some [WrdEpiLoad id arg_id pos]
      | None => None
      end
  | ScalarInstruction _ _ _ => Some []
  | _ => None
  end.

Definition wrdc_epi_of_recipe (first_view : nat) (reads : list (nat * Z)) (recipe : ge_recipe)
    : option wrd_epilogue :=
  let syntax := gmr_syntax (ger_gemm recipe) in
  let root := wf_root syntax in
  let ops := ger_epilogue recipe in
  let bound := combine reads (seq first_view (List.length reads)) in
  let view_arg (vid : nat) : option nat :=
    option_map snd (find (fun it => Nat.eqb (fst (fst it)) vid) bound) in
  let views := map (fun '((_, ext), arg_id) => (arg_id, (wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))) bound in
  match normalized_options (map (fun id => option_map (fun w => (id, w)) (ge_root_literal root id))
                                (ge_epilogue_literals_in root ops)),
        normalized_options (map (wrdc_translate_instr view_arg) ops),
        ge_tail_value ops with
  | Some lits, Some trans, Some stored =>
      Some (mk_wrd_epilogue
              (nth 0 (wf_results syntax) 0%nat)
              (wf_row syntax)
              (wf_column syntax)
              (ge_output_indices ops)
              stored lits views (List.concat trans))
  | _, _, _ => None
  end.

(** ** Configuration builder *)

Definition wrdc_cfg_of (rs : bool) (plan : ww_print_plan) (store col_first swap : bool)
    (splits : nat) (stream : option (nat * nat))
    (reads : list (nat * Z)) (recipe_opt : option ge_recipe) : option wrdc :=
  let shape := wwp_shape plan in
  let narrow := wwp_narrow plan in
  let n64 := negb rs && ww_n64 plan in
  let a64 := negb rs && wd_ring64 plan in
  let width := if n64 then 64%nat else if narrow then 128%nat else 256%nat in
  let half_rows := negb rs && (wd_half_rows plan || wd_ring64 plan) in
  let tr := if half_rows then 64%nat else 128%nat in
  let rb := gt_batch_rows (gt_operands shape) in
  let chunks0 := (gt_pitch shape / 32)%nat in
  let chunks_ok :=
    if Nat.eqb splits 0 then Nat.ltb 0 chunks0
    else Nat.eqb (chunks0 mod splits) 0 && Nat.ltb 0 (chunks0 / splits) in
  let mask_ok := match gt_mask shape with GtMaskNone => true | _ => false end in
  let is_small := wd_ring64 plan || ww_n64 plan in
  let rs_ok := if rs then negb narrow && negb (wd_half_rows plan) && negb is_small else true in
  let small_ok :=
    if is_small then negb rs && Nat.eqb splits 0 && negb store else true in
  let batch_ok :=
    if rs || Nat.eqb rb 0 then true else Nat.eqb (rb mod tr) 0 in
  if mask_ok && rs_ok && small_ok && batch_ok &&
     Nat.ltb 0 (gt_rows_cap shape) &&
     Nat.ltb 0 (gt_columns shape) && Nat.eqb (gt_columns shape mod width) 0 &&
     Nat.ltb 0 (gt_pitch shape) && Nat.eqb (gt_pitch shape mod 32) 0 &&
     chunks_ok &&
     (0 <? wwp_a_extent plan)%Z && (0 <? wwp_b_extent plan)%Z && (0 <? wwp_c_extent plan)%Z then
    let bound_reads :=
      map (fun '((_, ext), arg_id) => (arg_id, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
          (combine reads (seq 5%nat (List.length reads))) in
    let has_tmo := negb rs && negb is_small && Nat.eqb splits 0 && wd_rne_stores plan store in
    match recipe_opt with
    | None =>
        Some (mk_wrdc rs narrow n64 half_rows a64 has_tmo col_first swap
                rb splits stream
                (gt_rows_cap shape) (gt_columns shape) (gt_pitch shape) (wwp_grid plan)
                (wrdc_f32_memref_ty (wwp_a_extent plan))
                (wrdc_f32_memref_ty (wwp_b_extent plan))
                (wrdc_f32_memref_ty (wwp_c_extent plan))
                (wrdc_f32_memref_text (wwp_a_extent plan))
                (wrdc_f32_memref_text (wwp_b_extent plan))
                (wrdc_f32_memref_text (wwp_c_extent plan))
                bound_reads None)
    | Some recipe =>
        match wrdc_epi_of_recipe 5%nat reads recipe with
        | Some epi =>
            Some (mk_wrdc rs narrow n64 half_rows a64 has_tmo col_first swap
                    rb splits stream
                    (gt_rows_cap shape) (gt_columns shape) (gt_pitch shape) (wwp_grid plan)
                    (wrdc_f32_memref_ty (wwp_a_extent plan))
                    (wrdc_f32_memref_ty (wwp_b_extent plan))
                    (wrdc_f32_memref_ty (wwp_c_extent plan))
                    (wrdc_f32_memref_text (wwp_a_extent plan))
                    (wrdc_f32_memref_text (wwp_b_extent plan))
                    (wrdc_f32_memref_text (wwp_c_extent plan))
                    bound_reads (Some epi))
        | None => None
        end
    end
  else None.

(** ** Gate, body, module, and soundness theorem *)

Definition wrdc_gateb (c : wrdc) (k : pckernel) : bool :=
  let prog := wrd_prog c k in
  wrd_gate c k && async_prims_renderb prog &&
  async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wrdc_gateb_sound : forall c k,
  wrdc_gateb c k = true ->
  forall bo tc T C, (1 <= C)%nat ->
    bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C k).
Proof.
  intros c k Gate bo tc T C HC.
  unfold wrdc_gateb in Gate. rewrite !Bool.andb_true_iff in Gate.
  exact (wrd_gate_sound c k (proj1 (proj1 (proj1 Gate))) bo tc T C HC).
Qed.

Definition wrdc_body (c : wrdc) (k : pckernel) : string :=
  normalized_vector_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (wrd_plan c))) ++
  wrd_print_body async_prim_render normalized_print_type c "      " k ++
  normalized_vector_line "gpu.return".

Definition wrdc_module (entry : string) (grid grid_z block : nat) (c : wrdc) (body : string) : string :=
  let args := map (fun nt => fst nt ++ ": " ++ snd nt) (wrd_sig c) in
  "module {" ++ normalized_newline ++
  "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ entry ++ "(" ++ normalized_join ", " args ++ ") kernel attributes {" ++
  "known_block_size = array<i32: " ++ nvvm_nat block ++ ", 1, 1>, known_grid_size = array<i32: " ++
  nvvm_nat grid ++ ", 1, " ++ nvvm_nat grid_z ++ ">} {" ++ normalized_newline ++
  body ++
  "    }" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

Definition wrdc_emit_module (entry : string) (rs : bool) (plan : ww_print_plan)
    (store col_first swap : bool) (splits : nat) (stream : option (nat * nat))
    (reads : list (nat * Z)) (recipe_opt : option ge_recipe) : option string :=
  match wrdc_cfg_of rs plan store col_first swap splits stream reads recipe_opt with
  | Some c =>
      let k := wrd_kernel c in
      if wrdc_gateb c k then
        let grid_z := if Nat.eqb splits 0 then 1%nat else splits in
        let block := (128 * wrd_n_cons c + wrd_prod_threads)%nat in
        Some (wrdc_module entry (wrd_grid c) grid_z block c (wrdc_body c k))
      else None
  | None => None
  end.

Theorem wrdc_emit_module_proved : forall entry rs plan store col_first swap splits stream reads recipe_opt out,
  wrdc_emit_module entry rs plan store col_first swap splits stream reads recipe_opt = Some out ->
  exists c,
    wrdc_cfg_of rs plan store col_first swap splits stream reads recipe_opt = Some c /\
    wrdc_gateb c (wrd_kernel c) = true /\
    out = wrdc_module entry (wrd_grid c) (if Nat.eqb splits 0 then 1%nat else splits)
            (128 * wrd_n_cons c + wrd_prod_threads)%nat c (wrdc_body c (wrd_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c)) /\
      thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C (wrd_kernel c))).
Proof.
  intros entry rs plan store col_first swap splits stream reads recipe_opt out H.
  unfold wrdc_emit_module in H.
  destruct (wrdc_cfg_of rs plan store col_first swap splits stream reads recipe_opt) as [c|] eqn:Cfg; [|discriminate].
  destruct (wrdc_gateb c (wrd_kernel c)) eqn:Gate; [|discriminate].
  injection H as <-.
  exists c. split; [reflexivity|]. split; [exact Gate|]. split; [reflexivity|].
  exact (wrdc_gateb_sound c (wrd_kernel c) Gate).
Qed.

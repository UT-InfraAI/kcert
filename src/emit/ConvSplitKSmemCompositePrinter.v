(** * Verified composite printer for [core/WgmmaConvSplitK.v] sync-SMEM kernels (KCert #1706 Wave 4) *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedTypes.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel WgmmaRnaDirectComposite ConvSplitKSmemComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter WgmmaRnaDirectCompositePrinter.
Import ListNotations.
Open Scope string_scope.

Inductive wcsc_label : Type :=
| WcscAsyncSyncProved
| WcscLegacy.

Definition wbnc_gateb (d c : Z) (blk : nat) (prog : async_mlir_stmt) : bool :=
  wbnc_gate d c blk prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wbnc_print_body (blk : nat) (prog : async_mlir_stmt) : string :=
  bk_print_body wbnc_slots blk (wbnc_plan blk) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition wbnc_try_body (d c : Z) (blk : nat)
    (inv_d_hex eps_hex mom_hex omm_hex bessel_hex : string) : option string :=
  let prog := wbnc_prog d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex in
  if wbnc_gateb d c blk prog then Some (wbnc_print_body blk prog) else None.

Theorem wbnc_try_body_proved :
  forall d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex text,
  wbnc_try_body d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex = Some text ->
  let prog := wbnc_prog d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex in
  text = wbnc_print_body blk prog /\
  forall bo tc,
    bridge_safe (ring_st0g wbnc_slots blk) (solo (bk_trace blk bo tc prog)) /\
    thread_settled (bk_trace blk bo tc prog).
Proof.
  intros d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex text H prog.
  unfold wbnc_try_body in H. fold prog in H.
  destruct (wbnc_gateb d c blk prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold wbnc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (wbnc_gate_one_role d c blk prog Eg).
Qed.

Definition wkrscc_gateb (oc ic taps : nat) (prog : async_mlir_stmt) : bool :=
  wkrscc_gate oc ic taps prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wkrscc_print_body (taps : nat) (prog : async_mlir_stmt) : string :=
  bk_print_body wkrscc_slots wkrscc_workers (wkrscc_plan taps) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition wkrscc_try_body (oc ic taps : nat) : option string :=
  let prog := wkrscc_prog oc ic taps in
  if wkrscc_gateb oc ic taps prog then Some (wkrscc_print_body taps prog) else None.

Theorem wkrscc_try_body_proved : forall oc ic taps text,
  wkrscc_try_body oc ic taps = Some text ->
  let prog := wkrscc_prog oc ic taps in
  text = wkrscc_print_body taps prog /\
  forall bo tc,
    bridge_safe (ring_st0g wkrscc_slots wkrscc_workers) (solo (bk_trace wkrscc_workers bo tc prog)) /\
    thread_settled (bk_trace wkrscc_workers bo tc prog).
Proof.
  intros oc ic taps text H prog.
  unfold wkrscc_try_body in H. fold prog in H.
  destruct (wkrscc_gateb oc ic taps prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold wkrscc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (wkrscc_gate_one_role oc ic taps prog Eg).
Qed.

(** ** 3. Zero-SMEM split-K ordered FP32 4-wide reduction printer *)

Definition wcsrc_bound_reads (reads : list (nat * Z)) : list (nat * normalized_type * string) :=
  map (fun '((_, ext), aid) => (aid, wrdc_f32_memref_ty ext, wrdc_f32_memref_text ext))
      (combine reads (seq 3%nat (List.length reads))).

Definition wcsrc_gateb (mn : Z) (splits cols : nat) (reads : list (nat * normalized_type * string))
    (epi : option wrd_epilogue) (prog : async_mlir_stmt) : bool :=
  wcsrc_gate mn splits cols reads epi prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wcsrc_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body_nosmem async_prim_render normalized_print_type "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition wcsrc_try_body (mn : Z) (splits cols : nat) (reads : list (nat * Z))
    (recipe_opt : option ge_recipe) : option string :=
  let breads := wcsrc_bound_reads reads in
  match recipe_opt with
  | None =>
      let prog := wcsrc_prog mn splits cols [] None in
      if wcsrc_gateb mn splits cols [] None prog then Some (wcsrc_print_body prog) else None
  | Some recipe =>
      match wrdc_epi_of_recipe 3%nat reads recipe with
      | Some epi =>
          let prog := wcsrc_prog mn splits cols breads (Some epi) in
          if wcsrc_gateb mn splits cols breads (Some epi) prog then Some (wcsrc_print_body prog) else None
      | None => None
      end
  end.

Theorem wcsrc_try_body_proved : forall mn splits cols reads recipe_opt text,
  wcsrc_try_body mn splits cols reads recipe_opt = Some text ->
  exists breads epi,
    let prog := wcsrc_prog mn splits cols breads epi in
    text = wcsrc_print_body prog /\
    forall bo tc,
      bridge_safe (ring_st0g wcsrc_slots wcsrc_workers) (solo (bk_trace wcsrc_workers bo tc prog)) /\
      thread_settled (bk_trace wcsrc_workers bo tc prog).
Proof.
  intros mn splits cols reads recipe_opt text H.
  unfold wcsrc_try_body in H.
  destruct recipe_opt as [recipe|].
  - destruct (wrdc_epi_of_recipe 3%nat reads recipe) as [epi|] eqn:Ee; [|discriminate].
    exists (wcsrc_bound_reads reads), (Some epi).
    generalize (wcsrc_gate_one_role mn splits cols (wcsrc_bound_reads reads) (Some epi)).
    set (breads := wcsrc_bound_reads reads) in *.
    revert H. generalize (wcsrc_prog mn splits cols breads (Some epi)) as prog.
    intros prog H Hrole.
    destruct (wcsrc_gateb mn splits cols breads (Some epi) prog) eqn:Eg; [|discriminate].
    injection H as <-. split; [reflexivity|].
    unfold wcsrc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
    exact (Hrole prog Eg).
  - exists [], None.
    generalize (wcsrc_gate_one_role mn splits cols [] None).
    revert H. generalize (wcsrc_prog mn splits cols [] None) as prog.
    intros prog H Hrole.
    destruct (wcsrc_gateb mn splits cols [] None prog) eqn:Eg; [|discriminate].
    injection H as <-. split; [reflexivity|].
    unfold wcsrc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
    exact (Hrole prog Eg).
Qed.

(** ** 4. Zero-SMEM stem NCHW -> [B*OH*OW, k_pad] im2col printer *)

Definition wstemc_gateb (b ic h w oh ow kh kw sh sw ph pw kpad : nat) (prog : async_mlir_stmt) : bool :=
  wstemc_gate b ic h w oh ow kh kw sh sw ph pw kpad prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wstemc_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body_nosmem async_prim_render normalized_print_type "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition wstemc_try_body (b ic h w oh ow kh kw sh sw ph pw kpad : nat) : option string :=
  let prog := wstemc_prog b ic h w oh ow kh kw sh sw ph pw kpad in
  if wstemc_gateb b ic h w oh ow kh kw sh sw ph pw kpad prog then Some (wstemc_print_body prog) else None.

Theorem wstemc_try_body_proved : forall b ic h w oh ow kh kw sh sw ph pw kpad text,
  wstemc_try_body b ic h w oh ow kh kw sh sw ph pw kpad = Some text ->
  let prog := wstemc_prog b ic h w oh ow kh kw sh sw ph pw kpad in
  text = wstemc_print_body prog /\
  forall bo tc,
    bridge_safe (ring_st0g wstemc_slots kpad) (solo (bk_trace kpad bo tc prog)) /\
    thread_settled (bk_trace kpad bo tc prog).
Proof.
  intros b ic h w oh ow kh kw sh sw ph pw kpad text H.
  unfold wstemc_try_body in H.
  generalize (wstemc_gate_one_role b ic h w oh ow kh kw sh sw ph pw kpad).
  revert H. generalize (wstemc_prog b ic h w oh ow kh kw sh sw ph pw kpad) as prog.
  intros prog H Hrole.
  destruct (wstemc_gateb b ic h w oh ow kh kw sh sw ph pw kpad prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold wstemc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (Hrole prog Eg).
Qed.

(** ** 5. Zero-SMEM streaming 1x1 weight pad printer *)

Definition wspadc_gateb (oc k qb kp : nat) (prog : async_mlir_stmt) : bool :=
  wspadc_gate oc k qb kp prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition wspadc_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body_nosmem async_prim_render normalized_print_type "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition wspadc_try_body (oc k qb kp : nat) : option string :=
  let prog := wspadc_prog oc k qb kp in
  if wspadc_gateb oc k qb kp prog then Some (wspadc_print_body prog) else None.

Theorem wspadc_try_body_proved : forall oc k qb kp text,
  wspadc_try_body oc k qb kp = Some text ->
  let prog := wspadc_prog oc k qb kp in
  text = wspadc_print_body prog /\
  forall bo tc,
    bridge_safe (ring_st0g wspadc_slots wspadc_workers) (solo (bk_trace wspadc_workers bo tc prog)) /\
    thread_settled (bk_trace wspadc_workers bo tc prog).
Proof.
  intros oc k qb kp text H.
  unfold wspadc_try_body in H.
  generalize (wspadc_gate_one_role oc k qb kp).
  revert H. generalize (wspadc_prog oc k qb kp) as prog.
  intros prog H Hrole.
  destruct (wspadc_gateb oc k qb kp prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold wspadc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (Hrole prog Eg).
Qed.

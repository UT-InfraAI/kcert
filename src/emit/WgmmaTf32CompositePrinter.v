(** * The async-sync-proved TF32 [wgmma] GEMM composites in the [wgmma] route (KCert #1697, #1706 Wave 3)

    For every stage the [wgmma] selection chain prints with emit/WgmmaTf32GemmPrinter.v:
    - plain-load TF32 [wgmma] ([wgc_plain_plan], NN and TN): prints analyses/staged/WgmmaTf32Composite.v
      ([WgcAsyncSyncProved], [wc_gate_one_role]);
    - TMA-staged TF32 [wgmma] ([wgc_tma_plan], NN and TN, Review 046 Option S): prints
      analyses/staged/WgmmaTf32TmaComposite.v ([WgcTmaAsyncSyncProved], [wtc_gate_one_role]);
    - split-TF32 [wgmma] ([wgc_split_wgmma_plan], NN and TN): prints
      analyses/staged/WgmmaTf32SplitComposite.v ([WgcSplitWgmmaAsyncSyncProved], [wspc_gate_one_role]).

    Every other stage, and every stage whose term fails its gate, keeps the legacy text
    ([wgc_function_selected_legacy]), or the split-trail / guarded Ampere composite label when matched. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import OrderedTileGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncWgmmaOneRole AsyncWgmmaKernel
  AsyncWgmmaTmaOneRole AsyncWgmmaTmaKernel AsyncWgmmaSplitKernel PhasedRingDef
  AsyncWgmmaPhasedKernel AsyncWgmmaPhasedExt ClusterLower ClusterPhaseSoundMc
  TwoRingDef AsyncWgmmaTwoRingKernel.
From Kcert.Analyses.staged Require WgmmaTf32Composite WgmmaTf32TmaComposite WgmmaTf32SplitComposite
  WgmmaConvComposite WgmmaConvGuardedComposite WgmmaPresplitComposite WgmmaWideComposite
  SplitTf32Composite Tf32MmaLayout Tf32MmaComposite.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaConvFoldPrinter WgmmaPresplitEpiloguePrinter AsyncKernelExtPrinter TargetMacroPrinter ContractBoundsPrinter Tf32MmaCompositePrinter WgmmaConvCompositePrinter WgmmaPresplitCompositePrinter WgmmaWideCompositePrinter.
Import ListNotations.
Open Scope string_scope.


(** ** The plans of the chain printed by emit/WgmmaTf32GemmPrinter.v *)
Definition wgc_isnone {A:Type} (o:option A) : bool := match o with None=>true | Some _=>false end.
(** With TMA, no outer layer of the chain has a plan ([ww_print_function_selected] down to [ww_print_function_selected]). *)
Definition wgc_outer_freeb (tma:bool) origin bits flags sites function : bool :=
  if tma then
    wgc_isnone (wpe_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wc_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wce_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wcm_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wp_native_plan_of origin bits flags sites function) &&
    wgc_isnone (wpi_native_plan_of origin bits flags sites function) &&
    wgc_isnone (ww_native_plan_of origin bits flags sites function)
  else true.

Definition wgc_plain_plan (wgmma tma:bool) origin bits flags sites function : option wg_print_plan :=
  if wgmma && wgc_outer_freeb tma origin bits flags sites function then
    match wg_native_plan_of origin bits flags sites function with
    | Some plan=>let staged:=wg_plan_staging tma plan in
      if wgp_tma staged || wgp_split staged then None else Some staged
    | None=>None end
  else None.

Definition wgc_tma_plan (wgmma tma:bool) origin bits flags sites function : option wg_print_plan :=
  if wgmma && wgc_outer_freeb tma origin bits flags sites function then
    match wg_native_plan_of origin bits flags sites function with
    | Some plan=>let staged:=wg_plan_staging tma plan in
      if wgp_tma staged && negb (wgp_split staged) then Some staged else None
    | None=>None end
  else None.

Definition wgc_split_wgmma_plan (wgmma tma:bool) origin bits flags sites function : option wg_print_plan :=
  if wgmma && wgc_outer_freeb tma origin bits flags sites function then
    match wg_native_plan_of origin bits flags sites function with
    | Some _=>None
    | None=>match wgs_native_plan_of origin bits flags sites function with
      | Some plan=>if wgp_split plan && negb (wgp_tma plan) then Some plan else None
      | None=>None end end
  else None.

(** The plain-load plan has [wgp_tma=false] and [wgp_split=false]. *)
Theorem wgc_plain_plan_legacy : forall wgmma tma origin bits flags sites function plan,
  wgc_plain_plan wgmma tma origin bits flags sites function=Some plan ->
  wgp_tma plan=false /\ wgp_split plan=false.
Proof.
  intros wgmma tma origin bits flags sites function plan Plain.
  unfold wgc_plain_plan in Plain.
  destruct wgmma;[|discriminate]. cbn [andb] in Plain.
  destruct (wgc_outer_freeb tma origin bits flags sites function);[|discriminate].
  destruct (wg_native_plan_of origin bits flags sites function) as [p|];[|discriminate].
  destruct (wgp_tma (wg_plan_staging tma p)) eqn:T;[discriminate|].
  destruct (wgp_split (wg_plan_staging tma p)) eqn:S;[discriminate|].
  injection Plain as <-;split;assumption.
Qed.

(** The TMA-staged plan has [wgp_tma=true] and [wgp_split=false]. *)
Theorem wgc_tma_plan_legacy : forall wgmma tma origin bits flags sites function plan,
  wgc_tma_plan wgmma tma origin bits flags sites function=Some plan ->
  wgp_tma plan=true /\ wgp_split plan=false.
Proof.
  intros wgmma tma origin bits flags sites function plan Tma.
  unfold wgc_tma_plan in Tma.
  destruct wgmma;[|discriminate]. cbn [andb] in Tma.
  destruct (wgc_outer_freeb tma origin bits flags sites function);[|discriminate].
  destruct (wg_native_plan_of origin bits flags sites function) as [p|];[|discriminate].
  destruct (wgp_tma (wg_plan_staging tma p)) eqn:T;[|discriminate].
  destruct (wgp_split (wg_plan_staging tma p)) eqn:S;[discriminate|].
  injection Tma as <-;split;assumption.
Qed.

(** The Split-TF32 [wgmma] plan has [wgp_tma=false] and [wgp_split=true]. *)
Theorem wgc_split_wgmma_plan_legacy : forall wgmma tma origin bits flags sites function plan,
  wgc_split_wgmma_plan wgmma tma origin bits flags sites function=Some plan ->
  wgp_tma plan=false /\ wgp_split plan=true.
Proof.
  intros wgmma tma origin bits flags sites function plan Sp.
  unfold wgc_split_wgmma_plan in Sp.
  destruct wgmma;[|discriminate]. cbn [andb] in Sp.
  destruct (wgc_outer_freeb tma origin bits flags sites function);[|discriminate].
  destruct (wg_native_plan_of origin bits flags sites function);[discriminate|].
  destruct (wgs_native_plan_of origin bits flags sites function) as [p|];[|discriminate].
  destruct (wgp_split p) eqn:S;[|discriminate].
  destruct (wgp_tma p) eqn:T;[discriminate|].
  injection Sp as <-;split;assumption.
Qed.

(** ** 1. Plain-load TF32 [wgmma] composite (NN and TN) *)
Definition wgc_coveredb (plan:wg_print_plan) :=
  let s:=wgp_shape plan in let o:=gt_operands s in
  negb (wgp_tma plan) && negb (wgp_split plan) &&
  match gt_arith s with GtTf32=>true | _=>false end &&
  match gt_mask s with GtMaskNone=>true | _=>false end &&
  negb (gt_a_transposed o) && negb (gt_a_batched o) && negb (gt_batch_shift o) &&
  Nat.eqb (gt_batch_rows o) 0 && Nat.leb 1 (gt_columns s) && Nat.leb 1 (gt_rows_cap s).

Definition wgc_cfg_of (plan:wg_print_plan) (header:list (nat*normalized_type)) : option WgmmaTf32Composite.wcc :=
  if wgc_coveredb plan then
  let s:=wgp_shape plan in let o:=gt_operands s in
  match tmc_binding header (wgp_a plan),tmc_binding header (wgp_b plan),tmc_binding header (wgp_c plan),
    tmc_binding header (wgp_rows plan),tmc_binding header (wgp_count plan) with
  | Some (aty,atext),Some (bty,btext),Some (cty,ctext),Some (_,rtext),Some (_,ktext)=>
    if String.eqb rtext "index" && String.eqb ktext "index" then
    Some (WgmmaTf32Composite.mk_wcc (wgp_a plan) (wgp_b plan) (wgp_c plan) (wgp_rows plan) (wgp_count plan) aty bty cty atext btext ctext
      (gt_columns s) (gt_pitch s) (gt_b_pitch o) (gt_b_transposed o) (wgp_grid plan) (tmc_max_id header+1))
    else None
  | _,_,_,_,_=>None end
  else None.

Definition wgc_gateb (c:WgmmaTf32Composite.wcc) (k:wkernel) :=
  let prog:=wk_prog WgmmaTf32Composite.wc_vb k in
  WgmmaTf32Composite.wc_gate c k && async_prims_renderb prog && async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wgc_gateb_one_role : forall c k, wgc_gateb c k=true ->
  forall bo tc, bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb)) (solo (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc k)) /\
    thread_settled (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc k).
Proof.
  intros c k Gate;unfold wgc_gateb in Gate;rewrite !Bool.andb_true_iff in Gate.
  exact (WgmmaTf32Composite.wc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition wgc_body (k:wkernel) :=
  wg_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes WgmmaTf32Composite.wc_plan)) ++
  WgmmaTf32Composite.wc_print_body async_prim_render normalized_print_type "      " k ++ wg_line "gpu.return".

Definition wgc_optinb (origin:option subgroup_native_origin) :=
  match origin with
  | Some original=>Nat.leb (sp_smem_bytes WgmmaTf32Composite.wc_plan) (subgroup_origin_optin_workgroup_bytes original)
  | None=>false end.

Definition wgc_emit_with flags prefix (source:normalized_function) (header:list (nat*normalized_type)) (c:WgmmaTf32Composite.wcc) (k:wkernel)
  : option string :=
  if wgc_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (function_attributes source)) with
  | Some arguments,Some parameters,Some declarations=>
    Some (tc_native_function_text_with_workgroup false flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ wgc_body k) declarations)
  | _,_,_=>None end
  else None.

Lemma wgc_emit_with_gate : forall flags prefix source header c k text,
  wgc_emit_with flags prefix source header c k=Some text -> wgc_gateb c k=true.
Proof. intros flags prefix source header c k text Emitted;unfold wgc_emit_with in Emitted;destruct (wgc_gateb c k);[reflexivity|discriminate]. Qed.

Definition wgc_function_text origin flags prefix (plan:wg_print_plan) (source:normalized_function) : option string :=
  if wgc_optinb origin then
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match wgc_cfg_of plan (normalized_block_arguments header) with
      | Some c=>wgc_emit_with flags prefix source (normalized_block_arguments header) c (WgmmaTf32Composite.wc_kernel c)
      | None=>None end end
  else None else None else None.

(** ** 2. TMA-staged TF32 [wgmma] composite (NN and TN, Review 046 Option S) *)
Definition wgc_tma_coveredb (plan:wg_print_plan) :=
  let s:=wgp_shape plan in let o:=gt_operands s in
  wgp_tma plan && negb (wgp_split plan) &&
  match gt_arith s with GtTf32=>true | _=>false end &&
  match gt_mask s with GtMaskNone=>true | _=>false end &&
  negb (gt_a_transposed o) && negb (gt_a_batched o) && negb (gt_batch_shift o) &&
  Nat.eqb (gt_batch_rows o) 0 && Nat.leb 1 (gt_columns s) && Nat.leb 1 (gt_rows_cap s).

Definition wgc_tma_cfg_of (plan:wg_print_plan) (header:list (nat*normalized_type)) : option WgmmaTf32TmaComposite.wtcc :=
  if wgc_tma_coveredb plan then
  let s:=wgp_shape plan in let o:=gt_operands s in
  match tmc_binding header (wgp_a plan),tmc_binding header (wgp_b plan),tmc_binding header (wgp_c plan),
    tmc_binding header (wgp_rows plan),tmc_binding header (wgp_count plan) with
  | Some (aty,atext),Some (bty,btext),Some (cty,ctext),Some (_,rtext),Some (_,ktext)=>
    if String.eqb rtext "index" && String.eqb ktext "index" then
    let m:=tmc_max_id header in
    Some (WgmmaTf32TmaComposite.mk_wtcc (wgp_a plan) (wgp_b plan) (wgp_c plan) (wgp_rows plan) (wgp_count plan)
      (m+1) (m+2) aty bty cty atext btext ctext
      (gt_columns s) (gt_pitch s) (gt_b_pitch o) (gt_b_transposed o) (wgp_grid plan) (m+3))
    else None
  | _,_,_,_,_=>None end
  else None.

Definition wgc_tma_gateb (c:WgmmaTf32TmaComposite.wtcc) (k:wtmkernel) :=
  let prog:=wtm_prog WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb k in
  WgmmaTf32TmaComposite.wtc_gate c k && async_prims_renderb prog && async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wgc_tma_gateb_one_role : forall c k, wgc_tma_gateb c k=true ->
  forall bo tc,
    bridge_safe (wst0 (wtm_n WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_ob0 WgmmaTf32TmaComposite.wtc_ob1
                             WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb))
      (solo (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc k)) /\
    thread_settled (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc k).
Proof.
  intros c k Gate;unfold wgc_tma_gateb in Gate;rewrite !Bool.andb_true_iff in Gate.
  exact (WgmmaTf32TmaComposite.wtc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition wgc_tma_body (bt:bool) (k:wtmkernel) :=
  wg_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (WgmmaTf32TmaComposite.wtc_plan bt))) ++
  WgmmaTf32TmaComposite.wtc_print_body async_prim_render normalized_print_type bt "      " k ++ wg_line "gpu.return".

Definition wgc_tma_optinb (origin:option subgroup_native_origin) (bt:bool) :=
  match origin with
  | Some original=>Nat.leb (sp_smem_bytes (WgmmaTf32TmaComposite.wtc_plan bt)) (subgroup_origin_optin_workgroup_bytes original)
  | None=>false end.

Definition wgc_tma_emit_with flags prefix (source:normalized_function) (header:list (nat*normalized_type))
    (c:WgmmaTf32TmaComposite.wtcc) (k:wtmkernel) : option string :=
  if wgc_tma_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (function_attributes source)) with
  | Some arguments,Some parameters,Some declarations=>
    let tma_args := [vreg (WgmmaTf32TmaComposite.wtc_tma c) ++ ": " ++ wg_tm_type;
                     vreg (WgmmaTf32TmaComposite.wtc_tmb c) ++ ": " ++ wg_tm_type] in
    Some (tc_native_function_text_with_workgroup false (flags ++ [false;false]) source
      (arguments ++ tma_args) (parameters ++ [wg_tm_type;wg_tm_type])
      (normalized_function_software_prefix source ++ prefix ++ wgc_tma_body (WgmmaTf32TmaComposite.wtc_bt c) k) declarations)
  | _,_,_=>None end
  else None.

Lemma wgc_tma_emit_with_gate : forall flags prefix source header c k text,
  wgc_tma_emit_with flags prefix source header c k=Some text -> wgc_tma_gateb c k=true.
Proof. intros flags prefix source header c k text Emitted;unfold wgc_tma_emit_with in Emitted;destruct (wgc_tma_gateb c k);[reflexivity|discriminate]. Qed.

Definition wgc_tma_function_text origin flags prefix (plan:wg_print_plan) (source:normalized_function) : option string :=
  if wgc_tma_optinb origin (gt_b_transposed (gt_operands (wgp_shape plan))) then
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match wgc_tma_cfg_of plan (normalized_block_arguments header) with
      | Some c=>wgc_tma_emit_with flags prefix source (normalized_block_arguments header) c (WgmmaTf32TmaComposite.wtc_kernel c)
      | None=>None end end
  else None else None else None.

(** ** 3. Split-TF32 [wgmma] composite (NN and TN) *)
Definition wgc_split_wgmma_coveredb (plan:wg_print_plan) :=
  let s:=wgp_shape plan in let o:=gt_operands s in
  negb (wgp_tma plan) && wgp_split plan &&
  match gt_arith s with GtSplitTf32=>true | _=>false end &&
  match gt_mask s with GtMaskNone=>true | _=>false end &&
  negb (gt_a_transposed o) && negb (gt_a_batched o) && negb (gt_batch_shift o) &&
  Nat.eqb (gt_batch_rows o) 0 && Nat.leb 1 (gt_columns s) && Nat.leb 1 (gt_rows_cap s).

Definition wgc_split_wgmma_cfg_of (plan:wg_print_plan) (header:list (nat*normalized_type)) : option WgmmaTf32Composite.wcc :=
  if wgc_split_wgmma_coveredb plan then
  let s:=wgp_shape plan in let o:=gt_operands s in
  match tmc_binding header (wgp_a plan),tmc_binding header (wgp_b plan),tmc_binding header (wgp_c plan),
    tmc_binding header (wgp_rows plan),tmc_binding header (wgp_count plan) with
  | Some (aty,atext),Some (bty,btext),Some (cty,ctext),Some (_,rtext),Some (_,ktext)=>
    if String.eqb rtext "index" && String.eqb ktext "index" then
    Some (WgmmaTf32Composite.mk_wcc (wgp_a plan) (wgp_b plan) (wgp_c plan) (wgp_rows plan) (wgp_count plan) aty bty cty atext btext ctext
      (gt_columns s) (gt_pitch s) (gt_b_pitch o) (gt_b_transposed o) (wgp_grid plan) (tmc_max_id header+1))
    else None
  | _,_,_,_,_=>None end
  else None.

Definition wgc_split_wgmma_gateb (c:WgmmaTf32Composite.wcc) (k:wspkernel) :=
  let prog:=wsp_prog_stmt WgmmaTf32Composite.wc_vb k in
  WgmmaTf32SplitComposite.wspc_gate c k && async_prims_renderb prog && async_acc_types_renderb prog && async_memref_texts_okb prog.

Lemma wgc_split_wgmma_gateb_one_role : forall c k, wgc_split_wgmma_gateb c k=true ->
  forall bo tc,
    bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
      (solo (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc k)) /\
    thread_settled (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc k).
Proof.
  intros c k Gate;unfold wgc_split_wgmma_gateb in Gate;rewrite !Bool.andb_true_iff in Gate.
  exact (WgmmaTf32SplitComposite.wspc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.

Definition wgc_split_wgmma_body (k:wspkernel) :=
  wg_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes WgmmaTf32Composite.wc_plan)) ++
  WgmmaTf32SplitComposite.wspc_print_body async_prim_render normalized_print_type "      " k ++ wg_line "gpu.return".

Definition wgc_split_wgmma_emit_with flags prefix (source:normalized_function) (header:list (nat*normalized_type))
    (c:WgmmaTf32Composite.wcc) (k:wspkernel) : option string :=
  if wgc_split_wgmma_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (function_attributes source)) with
  | Some arguments,Some parameters,Some declarations=>
    Some (tc_native_function_text_with_workgroup false flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ wgc_split_wgmma_body k) declarations)
  | _,_,_=>None end
  else None.

Lemma wgc_split_wgmma_emit_with_gate : forall flags prefix source header c k text,
  wgc_split_wgmma_emit_with flags prefix source header c k=Some text -> wgc_split_wgmma_gateb c k=true.
Proof. intros flags prefix source header c k text Emitted;unfold wgc_split_wgmma_emit_with in Emitted;destruct (wgc_split_wgmma_gateb c k);[reflexivity|discriminate]. Qed.

Definition wgc_split_wgmma_function_text origin flags prefix (plan:wg_print_plan) (source:normalized_function) : option string :=
  if wgc_optinb origin then
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match wgc_split_wgmma_cfg_of plan (normalized_block_arguments header) with
      | Some c=>wgc_split_wgmma_emit_with flags prefix source (normalized_block_arguments header) c (WgmmaTf32SplitComposite.wspc_kernel c)
      | None=>None end end
  else None else None else None.

(** ** The selection: composites in place of plain/TMA/split [wgmma] text, everything else unchanged *)
Inductive wgc_label :=
  | WgcAsyncSyncProved
  | WgcTmaAsyncSyncProved
  | WgcSplitWgmmaAsyncSyncProved
  | WgcConvAsyncSyncProved
  | WgcConvGuardedAsyncSyncProved
  | WgcPresplitAsyncSyncProved
  | WgcPresplitInkernelAsyncSyncProved
  | WgcWideAsyncSyncProved
  | WgcWideClusterAsyncSyncProved
  | WgcSplitTrailProved
  | WgcGuardedProved
  | WgcLegacy.

Definition wgc_guarded_choice origin bits flags sites prefix function (legacy:option string) : wgc_label * option string :=
  match Tf32MmaPlan.tm_native_plan_of origin bits flags sites function with
  | Some plan=>match tmc_guarded_function_text origin flags prefix plan function,legacy with
    | Some text,Some l=>if String.eqb l text then (WgcGuardedProved,Some text) else (WgcLegacy,legacy)
    | _,_=>(WgcLegacy,legacy) end
  | None=>(WgcLegacy,legacy) end.

Definition wgc_guarded_facts origin bits flags sites prefix function (legacy out:option string) :=
  exists plan header body c text,
    Tf32MmaPlan.tm_native_plan_of origin bits flags sites function=Some plan /\ legacy=Some text /\
    function_body function=NormalizedRegion header body /\
    tmc_guarded_cfg plan (normalized_block_arguments header)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\ out=Some text /\
    tmc_guarded_function_text origin flags prefix plan function=Some text /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).

Lemma wgc_guarded_choice_legacy : forall origin bits flags sites prefix function legacy out,
  wgc_guarded_choice origin bits flags sites prefix function legacy=(WgcLegacy,out) -> out=legacy.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold wgc_guarded_choice in Chosen.
  destruct (Tf32MmaPlan.tm_native_plan_of _ _ _ _ _);[|injection Chosen as <-;reflexivity].
  destruct (tmc_guarded_function_text _ _ _ _ _) as [text|];[|injection Chosen as <-;reflexivity].
  destruct legacy as [l|];[|injection Chosen as <-;reflexivity].
  destruct (String.eqb l text);[discriminate|injection Chosen as <-;reflexivity].
Qed.

Lemma wgc_guarded_choice_only : forall origin bits flags sites prefix function legacy label out,
  wgc_guarded_choice origin bits flags sites prefix function legacy=(label,out) -> label=WgcGuardedProved \/ label=WgcLegacy.
Proof.
  intros origin bits flags sites prefix function legacy label out Chosen;unfold wgc_guarded_choice in Chosen.
  destruct (Tf32MmaPlan.tm_native_plan_of _ _ _ _ _);[|injection Chosen as <- _;right;reflexivity].
  destruct (tmc_guarded_function_text _ _ _ _ _) as [text|];[|injection Chosen as <- _;right;reflexivity].
  destruct legacy as [l|];[|injection Chosen as <- _;right;reflexivity].
  destruct (String.eqb l text);injection Chosen as <- _;[left|right];reflexivity.
Qed.

Lemma wgc_guarded_choice_proved : forall origin bits flags sites prefix function legacy out,
  wgc_guarded_choice origin bits flags sites prefix function legacy=(WgcGuardedProved,out) ->
  wgc_guarded_facts origin bits flags sites prefix function legacy out.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold wgc_guarded_choice in Chosen.
  destruct (Tf32MmaPlan.tm_native_plan_of _ _ _ _ _) as [plan|] eqn:Plan;[|discriminate].
  destruct (tmc_guarded_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
  destruct legacy as [l|];[|discriminate].
  destruct (String.eqb l text) eqn:Same;[|discriminate].
  apply String.eqb_eq in Same;subst l.
  injection Chosen as <-.
  destruct (tmc_text_proved (tmc_guarded_cfg plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
  exists plan,header,body,c,text.
  split;[exact Plan|]. split;[reflexivity|]. split;[exact Fb|]. split;[exact Cfg|].
  split;[exact Gate|]. split;[reflexivity|]. split;[exact Text|]. exact Role.
Qed.

Definition wgc_split_choice origin bits flags sites prefix function (legacy:option string) : wgc_label * option string :=
  match tmc_split_choice origin bits flags sites prefix function legacy with
  | (TmcSplitTrailProved,out)=>(WgcSplitTrailProved,out)
  | _=>wgc_guarded_choice origin bits flags sites prefix function legacy end.

(** ** 4. Hopper S3 [WgmmaConv] and [WgmmaPresplit] composites *)
Definition wgc_conv_choice (wgmma tma:bool) origin bits flags sites aligned prefix function (legacy:option string)
    : wgc_label * option string :=
  if wgmma && tma then
    match wpe_native_plan_of origin bits flags sites function with
    | Some plan=>
        match wpe_composite_text flags prefix plan (wp_c_pairsb (wpep_gemm plan) aligned) function with
        | Some text=>(WgcPresplitAsyncSyncProved,Some text)
        | None=>(WgcLegacy,legacy) end
    | None=>
        match wc_native_plan_of origin bits flags sites function with
        | Some plan=>
            match wcc_plain_text flags prefix plan function with
            | Some text=>(WgcConvAsyncSyncProved,Some text)
            | None=>
                match wcg_plain_text flags prefix plan function with
                | Some text=>(WgcConvGuardedAsyncSyncProved,Some text)
                | None=>(WgcLegacy,legacy) end end
        | None=>
            match wce_native_plan_of origin bits flags sites function with
            | Some plan=>
                match wcc_epilogue_text flags prefix plan function with
                | Some text=>(WgcConvAsyncSyncProved,Some text)
                | None=>
                    match wcg_epilogue_text flags prefix plan function with
                    | Some text=>(WgcConvGuardedAsyncSyncProved,Some text)
                    | None=>(WgcLegacy,legacy) end end
            | None=>
                match wcm_native_plan_of origin bits flags sites function with
                | Some (plan,_)=>
                    match wcc_fold_text flags prefix plan function with
                    | Some text=>(WgcConvAsyncSyncProved,Some text)
                    | None=>(WgcLegacy,legacy) end
                | None=>
                    match wp_native_plan_of origin bits flags sites function with
                    | Some plan=>
                        match wpc_function_text flags prefix plan (wp_c_pairsb plan aligned) function with
                        | Some text=>(WgcPresplitAsyncSyncProved,Some text)
                        | None=>(WgcLegacy,legacy) end
                    | None=>
                        match wpi_native_plan_of origin bits flags sites function with
                        | Some plan=>
                            match wpic_function_text flags prefix plan (wp_c_pairsb (wpi_wp_plan plan) aligned) function with
                            | Some text=>(WgcPresplitInkernelAsyncSyncProved,Some text)
                            | None=>(WgcLegacy,legacy) end
                        | None=>
                            match ww_native_plan_of origin bits flags sites function with
                            | Some plan=>
                                match wwc_emit_function origin flags prefix plan aligned function with
                                | Some text=>((if wwp_multicast plan then WgcWideClusterAsyncSyncProved else WgcWideAsyncSyncProved),Some text)
                                | None=>(WgcLegacy,legacy) end
                            | None=>(WgcLegacy,legacy) end end end end end end end
  else (WgcLegacy,legacy).

Definition wgc_conv_or_split_choice (wgmma tma:bool) origin bits flags sites aligned prefix function (legacy:option string)
    : wgc_label * option string :=
  match wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy with
  | (WgcConvAsyncSyncProved,out)=>(WgcConvAsyncSyncProved,out)
  | (WgcConvGuardedAsyncSyncProved,out)=>(WgcConvGuardedAsyncSyncProved,out)
  | (WgcPresplitAsyncSyncProved,out)=>(WgcPresplitAsyncSyncProved,out)
  | (WgcPresplitInkernelAsyncSyncProved,out)=>(WgcPresplitInkernelAsyncSyncProved,out)
  | (WgcWideAsyncSyncProved,out)=>(WgcWideAsyncSyncProved,out)
  | (WgcWideClusterAsyncSyncProved,out)=>(WgcWideClusterAsyncSyncProved,out)
  | _=>wgc_split_choice origin bits flags sites prefix function legacy end.

Definition wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function
  : wgc_label * option string :=
  match wgc_plain_plan wgmma tma origin bits flags sites function with
  | Some plan=>match wgc_function_text origin flags prefix plan function with
    | Some text=>(WgcAsyncSyncProved,Some text)
    | None=>(WgcLegacy,ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) end
  | None=>match wgc_tma_plan wgmma tma origin bits flags sites function with
    | Some plan=>match wgc_tma_function_text origin flags prefix plan function with
      | Some text=>(WgcTmaAsyncSyncProved,Some text)
      | None=>(WgcLegacy,ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) end
    | None=>match wgc_split_wgmma_plan wgmma tma origin bits flags sites function with
      | Some plan=>match wgc_split_wgmma_function_text origin flags prefix plan function with
        | Some text=>(WgcSplitWgmmaAsyncSyncProved,Some text)
        | None=>(WgcLegacy,ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) end
      | None=>wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function
          (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) end end end.

Lemma wgc_conv_choice_only : forall wgmma tma origin bits flags sites aligned prefix function legacy label out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(label,out) ->
  label=WgcConvAsyncSyncProved \/ label=WgcConvGuardedAsyncSyncProved \/
  label=WgcPresplitAsyncSyncProved \/ label=WgcPresplitInkernelAsyncSyncProved \/
  label=WgcWideAsyncSyncProved \/ label=WgcWideClusterAsyncSyncProved \/ label=WgcLegacy.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy label out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|injection H as <- _; auto 10].
  destruct (wpe_native_plan_of _ _ _ _ _).
  - destruct (wpe_composite_text _ _ _ _ _); injection H as <- _; auto 10.
  - destruct (wc_native_plan_of _ _ _ _ _).
    + destruct (wcc_plain_text _ _ _ _); [injection H as <- _; auto 10|].
      destruct (wcg_plain_text _ _ _ _); injection H as <- _; auto 10.
    + destruct (wce_native_plan_of _ _ _ _ _).
      * destruct (wcc_epilogue_text _ _ _ _); [injection H as <- _; auto 10|].
        destruct (wcg_epilogue_text _ _ _ _); injection H as <- _; auto 10.
      * destruct (wcm_native_plan_of _ _ _ _ _) as [[? ?]|].
        -- destruct (wcc_fold_text _ _ _ _); injection H as <- _; auto 10.
        -- destruct (wp_native_plan_of _ _ _ _ _).
           ++ destruct (wpc_function_text _ _ _ _ _); injection H as <- _; auto 10.
           ++ destruct (wpi_native_plan_of _ _ _ _ _).
              ** destruct (wpic_function_text _ _ _ _ _); injection H as <- _; auto 10.
              ** destruct (ww_native_plan_of _ _ _ _ _) as [wp|]; [|injection H as <- _; auto 10].
                 destruct (wwc_emit_function _ _ _ _ _ _); [destruct (wwp_multicast wp); injection H as <- _; auto 10 | injection H as <- _; auto 10].
Qed.

Definition wgc_conv_facts (function:normalized_function) (out:option string) :=
  exists header body c text,
    function_body function=NormalizedRegion header body /\
    wcc_gateb c (WgmmaConvComposite.wcc_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c))).

Definition wgc_conv_guarded_facts (function:normalized_function) (out:option string) :=
  exists header body c text,
    function_body function=NormalizedRegion header body /\
    wcg_gateb c (WgmmaConvGuardedComposite.wcg_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c))).

Definition wgc_presplit_facts (function:normalized_function) (out:option string) :=
  exists header body c text,
    function_body function=NormalizedRegion header body /\
    wpc_gateb c (WgmmaPresplitComposite.wpc_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c))).

Definition wgc_presplit_inkernel_facts (function:normalized_function) (out:option string) :=
  exists header body c text,
    function_body function=NormalizedRegion header body /\
    wpic_gateb c (WgmmaPresplitComposite.wpic_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c))).

Definition wgc_wide_facts (out:option string) :=
  exists c text,
    WgmmaWideComposite.wwc_clustered c=false /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      thread_phased (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c))).

Definition wgc_wide_cluster_facts (out:option string) :=
  exists c text,
    WgmmaWideComposite.wwc_clustered c=true /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\ out=Some text /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_role_lists c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).

Lemma wgc_conv_choice_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcConvAsyncSyncProved,out) ->
  wgc_conv_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _); [destruct (wpe_composite_text _ _ _ _ _); discriminate|].
  destruct (wc_native_plan_of _ _ _ _ _) as [plan|].
  - destruct (wcc_plain_text flags prefix plan function) as [text|] eqn:T.
    + injection H as <-. unfold wcc_plain_text in T.
      destruct (wcc_function_text_proved _ _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
      exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
    + destruct (wcg_plain_text _ _ _ _); discriminate.
  - destruct (wce_native_plan_of _ _ _ _ _) as [plan|].
    + destruct (wcc_epilogue_text flags prefix plan function) as [text|] eqn:T.
      * injection H as <-. unfold wcc_epilogue_text in T.
        destruct (wce_printableb plan); [|discriminate].
        destruct (wcc_epi_of_tre _); [|discriminate].
        destruct (wcc_function_text_proved _ _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
        exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
      * destruct (wcg_epilogue_text _ _ _ _); discriminate.
    + destruct (wcm_native_plan_of _ _ _ _ _) as [[plan ?]|].
      * destruct (wcc_fold_text flags prefix plan function) as [text|] eqn:T; [|discriminate].
        injection H as <-. unfold wcc_fold_text in T.
        destruct (wcm_printableb plan); [|discriminate].
        destruct (wcc_function_text_proved _ _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
        exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
      * destruct (wp_native_plan_of _ _ _ _ _); [destruct (wpc_function_text _ _ _ _ _); discriminate|].
        destruct (wpi_native_plan_of _ _ _ _ _); [destruct (wpic_function_text _ _ _ _ _); discriminate|].
        destruct (ww_native_plan_of _ _ _ _ _) as [wp|]; [destruct (wwc_emit_function _ _ _ _ _ _); [destruct (wwp_multicast wp); discriminate | discriminate] | discriminate].
Qed.

Lemma wgc_conv_choice_guarded_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcConvGuardedAsyncSyncProved,out) ->
  wgc_conv_guarded_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _); [destruct (wpe_composite_text _ _ _ _ _); discriminate|].
  destruct (wc_native_plan_of _ _ _ _ _) as [plan|].
  - destruct (wcc_plain_text _ _ _ _); [discriminate|].
    destruct (wcg_plain_text flags prefix plan function) as [text|] eqn:T; [|discriminate].
    injection H as <-. unfold wcg_plain_text in T.
    destruct (wcg_function_text_proved _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
    exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
  - destruct (wce_native_plan_of _ _ _ _ _) as [plan|].
    + destruct (wcc_epilogue_text _ _ _ _); [discriminate|].
      destruct (wcg_epilogue_text flags prefix plan function) as [text|] eqn:T; [|discriminate].
      injection H as <-. unfold wcg_epilogue_text in T.
      destruct (wce_printableb plan); [|discriminate].
      destruct (wcc_epi_of_tre _); [|discriminate].
      destruct (wcg_function_text_proved _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
      exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
    + destruct (wcm_native_plan_of _ _ _ _ _) as [[plan ?]|]; [destruct (wcc_fold_text _ _ _ _); discriminate|].
      destruct (wp_native_plan_of _ _ _ _ _); [destruct (wpc_function_text _ _ _ _ _); discriminate|].
      destruct (wpi_native_plan_of _ _ _ _ _); [destruct (wpic_function_text _ _ _ _ _); discriminate|].
      destruct (ww_native_plan_of _ _ _ _ _) as [wp|]; [destruct (wwc_emit_function _ _ _ _ _ _); [destruct (wwp_multicast wp); discriminate | discriminate] | discriminate].
Qed.

Lemma wgc_conv_choice_presplit_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcPresplitAsyncSyncProved,out) ->
  wgc_presplit_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _) as [plan|].
  - destruct (wpe_composite_text flags prefix plan (wp_c_pairsb (wpep_gemm plan) aligned) function) as [text|] eqn:T; [|discriminate].
    injection H as <-. unfold wpe_composite_text in T.
    destruct (wpe_printableb plan); [|discriminate].
    destruct (wpe_epi_of_plan plan) as [epi|]; [|discriminate].
    destruct (wpc_function_text_with_proved _ _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
    exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
  - destruct (wc_native_plan_of _ _ _ _ _); [destruct (wcc_plain_text _ _ _ _); [discriminate|]; destruct (wcg_plain_text _ _ _ _); discriminate|].
    destruct (wce_native_plan_of _ _ _ _ _); [destruct (wcc_epilogue_text _ _ _ _); [discriminate|]; destruct (wcg_epilogue_text _ _ _ _); discriminate|].
    destruct (wcm_native_plan_of _ _ _ _ _) as [[? ?]|]; [destruct (wcc_fold_text _ _ _ _); discriminate|].
    destruct (wp_native_plan_of _ _ _ _ _) as [plan|].
    + destruct (wpc_function_text flags prefix plan (wp_c_pairsb plan aligned) function) as [text|] eqn:T; [|discriminate].
      injection H as <-. unfold wpc_function_text in T.
      destruct (wpc_function_text_with_proved _ _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
      exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
    + destruct (wpi_native_plan_of _ _ _ _ _); [destruct (wpic_function_text _ _ _ _ _); discriminate|].
      destruct (ww_native_plan_of _ _ _ _ _) as [wp|]; [destruct (wwc_emit_function _ _ _ _ _ _); [destruct (wwp_multicast wp); discriminate | discriminate] | discriminate].
Qed.

Lemma wgc_conv_choice_presplit_inkernel_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcPresplitInkernelAsyncSyncProved,out) ->
  wgc_presplit_inkernel_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _); [destruct (wpe_composite_text _ _ _ _ _); discriminate|].
  destruct (wc_native_plan_of _ _ _ _ _); [destruct (wcc_plain_text _ _ _ _); [discriminate|]; destruct (wcg_plain_text _ _ _ _); discriminate|].
  destruct (wce_native_plan_of _ _ _ _ _); [destruct (wcc_epilogue_text _ _ _ _); [discriminate|]; destruct (wcg_epilogue_text _ _ _ _); discriminate|].
  destruct (wcm_native_plan_of _ _ _ _ _) as [[? ?]|]; [destruct (wcc_fold_text _ _ _ _); discriminate|].
  destruct (wp_native_plan_of _ _ _ _ _); [destruct (wpc_function_text _ _ _ _ _); discriminate|].
  destruct (wpi_native_plan_of _ _ _ _ _) as [plan|]; [|
    destruct (ww_native_plan_of _ _ _ _ _) as [wp|]; [destruct (wwc_emit_function _ _ _ _ _ _); [destruct (wwp_multicast wp); discriminate | discriminate] | discriminate]].
  destruct (wpic_function_text flags prefix plan (wp_c_pairsb (wpi_wp_plan plan) aligned) function) as [text|] eqn:T; [|discriminate].
  injection H as <-.
  destruct (wpic_function_text_proved _ _ _ _ _ _ T) as [header [body [c [Fb [_ [Gate Sound]]]]]].
  exists header, body, c, text; split; [exact Fb|split; [exact Gate|split; [reflexivity|exact Sound]]].
Qed.

Lemma wgc_conv_choice_wide_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcWideAsyncSyncProved,out) ->
  wgc_wide_facts out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _); [destruct (wpe_composite_text _ _ _ _ _); discriminate|].
  destruct (wc_native_plan_of _ _ _ _ _); [destruct (wcc_plain_text _ _ _ _); [discriminate|]; destruct (wcg_plain_text _ _ _ _); discriminate|].
  destruct (wce_native_plan_of _ _ _ _ _); [destruct (wcc_epilogue_text _ _ _ _); [discriminate|]; destruct (wcg_epilogue_text _ _ _ _); discriminate|].
  destruct (wcm_native_plan_of _ _ _ _ _) as [[? ?]|]; [destruct (wcc_fold_text _ _ _ _); discriminate|].
  destruct (wp_native_plan_of _ _ _ _ _); [destruct (wpc_function_text _ _ _ _ _); discriminate|].
  destruct (wpi_native_plan_of _ _ _ _ _); [destruct (wpic_function_text _ _ _ _ _); discriminate|].
  destruct (ww_native_plan_of _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (wwc_emit_function origin flags prefix plan aligned function) as [text|] eqn:T; [|discriminate].
  destruct (wwp_multicast plan) eqn:Hmc; [discriminate|].
  injection H as <-.
  destruct (wwc_emit_function_proved_one_cta _ _ _ _ _ _ _ Hmc T) as [c [Hcl [Gate Sound]]].
  exists c, text; split; [exact Hcl | split; [exact Gate | split; [reflexivity | exact Sound]]].
Qed.

Lemma wgc_conv_choice_wide_cluster_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcWideClusterAsyncSyncProved,out) ->
  wgc_wide_cluster_facts out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_choice in H.
  destruct (wgmma && tma); [|discriminate].
  destruct (wpe_native_plan_of _ _ _ _ _); [destruct (wpe_composite_text _ _ _ _ _); discriminate|].
  destruct (wc_native_plan_of _ _ _ _ _); [destruct (wcc_plain_text _ _ _ _); [discriminate|]; destruct (wcg_plain_text _ _ _ _); discriminate|].
  destruct (wce_native_plan_of _ _ _ _ _); [destruct (wcc_epilogue_text _ _ _ _); [discriminate|]; destruct (wcg_epilogue_text _ _ _ _); discriminate|].
  destruct (wcm_native_plan_of _ _ _ _ _) as [[? ?]|]; [destruct (wcc_fold_text _ _ _ _); discriminate|].
  destruct (wp_native_plan_of _ _ _ _ _); [destruct (wpc_function_text _ _ _ _ _); discriminate|].
  destruct (wpi_native_plan_of _ _ _ _ _); [destruct (wpic_function_text _ _ _ _ _); discriminate|].
  destruct (ww_native_plan_of _ _ _ _ _) as [plan|]; [|discriminate].
  destruct (wwc_emit_function origin flags prefix plan aligned function) as [text|] eqn:T; [|discriminate].
  destruct (wwp_multicast plan) eqn:Hmc; [|discriminate].
  injection H as <-.
  destruct (wwc_emit_function_proved_cluster _ _ _ _ _ _ _ Hmc T) as [c [Hcl [Gate Sound]]].
  exists c, text; split; [exact Hcl | split; [exact Gate | split; [reflexivity | exact Sound]]].
Qed.

Lemma wgc_split_choice_legacy : forall origin bits flags sites prefix function legacy out,
  wgc_split_choice origin bits flags sites prefix function legacy=(WgcLegacy,out) -> out=legacy.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold wgc_split_choice in Chosen.
  destruct (tmc_split_choice _ _ _ _ _ _ _) as [[| |] r];try discriminate;exact (wgc_guarded_choice_legacy _ _ _ _ _ _ _ _ Chosen).
Qed.

Lemma wgc_split_choice_only : forall origin bits flags sites prefix function legacy label out,
  wgc_split_choice origin bits flags sites prefix function legacy=(label,out) ->
  label=WgcSplitTrailProved \/ label=WgcGuardedProved \/ label=WgcLegacy.
Proof.
  intros origin bits flags sites prefix function legacy label out Chosen;unfold wgc_split_choice in Chosen.
  destruct (tmc_split_choice _ _ _ _ _ _ _) as [[| |] r];
    try (injection Chosen as <- _;left;reflexivity);
    (destruct (wgc_guarded_choice_only _ _ _ _ _ _ _ _ _ Chosen);[right;left|right;right];assumption).
Qed.

Lemma wgc_split_choice_proved : forall origin bits flags sites prefix function legacy out,
  wgc_split_choice origin bits flags sites prefix function legacy=(WgcSplitTrailProved,out) ->
  tmc_split_facts origin bits flags sites prefix function legacy out.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold wgc_split_choice in Chosen.
  destruct (tmc_split_choice _ _ _ _ _ _ _) as [[| |] r] eqn:Choice;
  try (destruct (wgc_guarded_choice_only _ _ _ _ _ _ _ _ _ Chosen);discriminate).
  injection Chosen as <-;exact (tmc_split_choice_proved _ _ _ _ _ _ _ _ Choice).
Qed.

Lemma wgc_split_choice_guarded : forall origin bits flags sites prefix function legacy out,
  wgc_split_choice origin bits flags sites prefix function legacy=(WgcGuardedProved,out) ->
  wgc_guarded_facts origin bits flags sites prefix function legacy out.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold wgc_split_choice in Chosen.
  destruct (tmc_split_choice _ _ _ _ _ _ _) as [[| |] r];try discriminate;
  exact (wgc_guarded_choice_proved _ _ _ _ _ _ _ _ Chosen).
Qed.

Lemma wgc_conv_or_split_choice_legacy : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcLegacy,out) -> out=legacy.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r]; try discriminate;
    exact (wgc_split_choice_legacy _ _ _ _ _ _ _ _ H).
Qed.

Lemma wgc_conv_or_split_choice_only : forall wgmma tma origin bits flags sites aligned prefix function legacy label out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(label,out) ->
  label=WgcConvAsyncSyncProved \/ label=WgcConvGuardedAsyncSyncProved \/
  label=WgcPresplitAsyncSyncProved \/ label=WgcPresplitInkernelAsyncSyncProved \/
  label=WgcWideAsyncSyncProved \/ label=WgcWideClusterAsyncSyncProved \/
  label=WgcSplitTrailProved \/ label=WgcGuardedProved \/ label=WgcLegacy.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy label out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r];
    try (injection H as <- _; auto 12);
    destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; auto 12.
Qed.

Lemma wgc_conv_or_split_choice_split : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcSplitTrailProved,out) ->
  tmc_split_facts origin bits flags sites prefix function legacy out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r]; try discriminate;
    exact (wgc_split_choice_proved _ _ _ _ _ _ _ _ H).
Qed.

Lemma wgc_conv_or_split_choice_guarded : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcGuardedProved,out) ->
  wgc_guarded_facts origin bits flags sites prefix function legacy out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r]; try discriminate;
    exact (wgc_split_choice_guarded _ _ _ _ _ _ _ _ H).
Qed.

Lemma wgc_conv_or_split_choice_conv_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcConvAsyncSyncProved,out) ->
  wgc_conv_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma wgc_conv_or_split_choice_conv_guarded_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcConvGuardedAsyncSyncProved,out) ->
  wgc_conv_guarded_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_guarded_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma wgc_conv_or_split_choice_presplit_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcPresplitAsyncSyncProved,out) ->
  wgc_presplit_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_presplit_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma wgc_conv_or_split_choice_presplit_inkernel_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcPresplitInkernelAsyncSyncProved,out) ->
  wgc_presplit_inkernel_facts function out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma wgc_conv_or_split_choice_wide_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcWideAsyncSyncProved,out) ->
  wgc_wide_facts out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_wide_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma wgc_conv_or_split_choice_wide_cluster_proved : forall wgmma tma origin bits flags sites aligned prefix function legacy out,
  wgc_conv_or_split_choice wgmma tma origin bits flags sites aligned prefix function legacy=(WgcWideClusterAsyncSyncProved,out) ->
  wgc_wide_cluster_facts out.
Proof.
  intros wgmma tma origin bits flags sites aligned prefix function legacy out H.
  unfold wgc_conv_or_split_choice in H.
  destruct (wgc_conv_choice _ _ _ _ _ _ _ _ _ _) as [[| | | | | | | | | | |] r] eqn:C;
    try discriminate;
    try (destruct (wgc_split_choice_only _ _ _ _ _ _ _ _ _ H) as [A|[A|A]]; discriminate).
  injection H as <-. exact (wgc_conv_choice_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Theorem wgc_function_selected_legacy : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcLegacy,out) ->
  out=ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _) as [plan|];
    [destruct (wgc_function_text _ _ _ _ _);[discriminate|injection Selected as <-;reflexivity]|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _) as [plan|];
    [destruct (wgc_tma_function_text _ _ _ _ _);[discriminate|injection Selected as <-;reflexivity]|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _) as [plan|];
    [destruct (wgc_split_wgmma_function_text _ _ _ _ _);[discriminate|injection Selected as <-;reflexivity]|].
  exact (wgc_conv_or_split_choice_legacy _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcAsyncSyncProved,out) ->
  exists plan header body c text,
    wgc_plain_plan wgmma tma origin bits flags sites function=Some plan /\
    wgp_tma plan=false /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_gateb c (WgmmaTf32Composite.wc_kernel c)=true /\ out=Some text /\
    wgc_function_text origin flags prefix plan function=Some text /\
    (forall bo tc, bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb)) (solo (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))) /\
      thread_settled (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan wgmma tma origin bits flags sites function) as [plan|] eqn:Plain;
    [|destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|];
      destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|];
      destruct (wgc_conv_or_split_choice_only _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];discriminate].
  destruct (wgc_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-.
  pose proof Text as Body;unfold wgc_function_text in Body.
  destruct (wgc_optinb origin);[|discriminate].
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (_ && _ && _ && _);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (wgc_cfg_of plan _) as [c|] eqn:Cfg;[|discriminate].
  pose proof (wgc_emit_with_gate _ _ _ _ _ _ _ Body) as Gate.
  pose proof (wgc_gateb_one_role c (WgmmaTf32Composite.wc_kernel c) Gate) as Role.
  destruct (wgc_plain_plan_legacy wgmma tma origin bits flags sites function plan Plain)
    as [Tma Split].
  exists plan,header,body,c,text.
  split;[reflexivity|]. split;[exact Tma|]. split;[exact Split|]. split;[reflexivity|].
  split;[exact Cfg|]. split;[exact Gate|]. split;[reflexivity|]. split;[exact Text|]. exact Role.
Qed.

Theorem wgc_function_selected_tma_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcTmaAsyncSyncProved,out) ->
  exists plan header body c text,
    wgc_tma_plan wgmma tma origin bits flags sites function=Some plan /\
    wgp_tma plan=true /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_tma_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_tma_gateb c (WgmmaTf32TmaComposite.wtc_kernel c)=true /\ out=Some text /\
    wgc_tma_function_text origin flags prefix plan function=Some text /\
    (forall bo tc,
      bridge_safe (wst0 (wtm_n WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_ob0 WgmmaTf32TmaComposite.wtc_ob1
                               WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb))
        (solo (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))) /\
      thread_settled (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan wgmma tma origin bits flags sites function) as [plan|] eqn:Tma;
    [|destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|];
      destruct (wgc_conv_or_split_choice_only _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];discriminate].
  destruct (wgc_tma_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-.
  pose proof Text as Body;unfold wgc_tma_function_text in Body.
  destruct (wgc_tma_optinb origin _);[|discriminate].
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (_ && _ && _ && _);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (wgc_tma_cfg_of plan _) as [c|] eqn:Cfg;[|discriminate].
  pose proof (wgc_tma_emit_with_gate _ _ _ _ _ _ _ Body) as Gate.
  pose proof (wgc_tma_gateb_one_role c (WgmmaTf32TmaComposite.wtc_kernel c) Gate) as Role.
  destruct (wgc_tma_plan_legacy wgmma tma origin bits flags sites function plan Tma)
    as [TmaF Split].
  exists plan,header,body,c,text.
  split;[reflexivity|]. split;[exact TmaF|]. split;[exact Split|]. split;[reflexivity|].
  split;[exact Cfg|]. split;[exact Gate|]. split;[reflexivity|]. split;[exact Text|]. exact Role.
Qed.

Theorem wgc_function_selected_split_wgmma_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcSplitWgmmaAsyncSyncProved,out) ->
  exists plan header body c text,
    wgc_split_wgmma_plan wgmma tma origin bits flags sites function=Some plan /\
    wgp_tma plan=false /\ wgp_split plan=true /\
    function_body function=NormalizedRegion header body /\
    wgc_split_wgmma_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_split_wgmma_gateb c (WgmmaTf32SplitComposite.wspc_kernel c)=true /\ out=Some text /\
    wgc_split_wgmma_function_text origin flags prefix plan function=Some text /\
    (forall bo tc,
      bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))) /\
      thread_settled (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan wgmma tma origin bits flags sites function) as [plan|] eqn:Sp;
    [|destruct (wgc_conv_or_split_choice_only _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];discriminate].
  destruct (wgc_split_wgmma_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-.
  pose proof Text as Body;unfold wgc_split_wgmma_function_text in Body.
  destruct (wgc_optinb origin);[|discriminate].
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (_ && _ && _ && _);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (wgc_split_wgmma_cfg_of plan _) as [c|] eqn:Cfg;[|discriminate].
  pose proof (wgc_split_wgmma_emit_with_gate _ _ _ _ _ _ _ Body) as Gate.
  pose proof (wgc_split_wgmma_gateb_one_role c (WgmmaTf32SplitComposite.wspc_kernel c) Gate) as Role.
  destruct (wgc_split_wgmma_plan_legacy wgmma tma origin bits flags sites function plan Sp)
    as [Tma Split].
  exists plan,header,body,c,text.
  split;[reflexivity|]. split;[exact Tma|]. split;[exact Split|]. split;[reflexivity|].
  split;[exact Cfg|]. split;[exact Gate|]. split;[reflexivity|]. split;[exact Text|]. exact Role.
Qed.

Theorem wgc_function_selected_conv_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcConvAsyncSyncProved,out) ->
  wgc_conv_facts function out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_conv_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_conv_guarded_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcConvGuardedAsyncSyncProved,out) ->
  wgc_conv_guarded_facts function out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_conv_guarded_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_presplit_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcPresplitAsyncSyncProved,out) ->
  wgc_presplit_facts function out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_presplit_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_presplit_inkernel_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcPresplitInkernelAsyncSyncProved,out) ->
  wgc_presplit_inkernel_facts function out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_wide_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcWideAsyncSyncProved,out) ->
  wgc_wide_facts out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_wide_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_wide_cluster_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcWideClusterAsyncSyncProved,out) ->
  wgc_wide_cluster_facts out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_split : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcSplitTrailProved,out) ->
  tmc_split_facts origin bits flags sites prefix function
    (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_split _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_function_selected_guarded : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function out,
  wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcGuardedProved,out) ->
  wgc_guarded_facts origin bits flags sites prefix function
    (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) out.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix function out Selected.
  unfold wgc_function_selected in Selected.
  destruct (wgc_plain_plan _ _ _ _ _ _ _);[destruct (wgc_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_tma_plan _ _ _ _ _ _ _);[destruct (wgc_tma_function_text _ _ _ _ _);discriminate|].
  destruct (wgc_split_wgmma_plan _ _ _ _ _ _ _);[destruct (wgc_split_wgmma_function_text _ _ _ _ _);discriminate|].
  exact (wgc_conv_or_split_choice_guarded _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

(** ** The module: one selection for its one function *)
Definition wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source
  : wgc_label * option string :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  match tmc_one_function source with
  | Some function=>let r:=wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function in
    (fst r,print_normalized_module_scoped_packets_using_function (fun _=>snd r) source)
  | None=>(WgcLegacy,print_normalized_module_scoped_packets_using_function
      (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix) source) end
  else (WgcLegacy,None) else (WgcLegacy,None).

Theorem wgc_module_labelled_legacy : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcLegacy,out) ->
  out=print_normalized_module_with_tf32_wgmma_wide wgmma tma origin bits capabilities enabled flags sites aligned prefix source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled;unfold print_normalized_module_with_tf32_wgmma_wide.
  destruct (normalized_distinct_naturalsb _);[|injection Labelled as <-;reflexivity].
  destruct (normalized_int4_module_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (tmc_one_function source) as [function|] eqn:One;[|injection Labelled as <-;reflexivity].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  apply tmc_module_render_one with (function:=function);[exact One|].
  symmetry;exact (wgc_function_selected_legacy _ _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

Theorem wgc_module_labelled_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcAsyncSyncProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcAsyncSyncProved,Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [plan [header [body [c [text [_ [_ [_ [_ [_ [_ [Out _]]]]]]]]]]]].
  subst r;exists function,text;repeat split;assumption.
Qed.

Theorem wgc_module_labelled_tma_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcTmaAsyncSyncProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcTmaAsyncSyncProved,Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_tma_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [plan [header [body [c [text [_ [_ [_ [_ [_ [_ [Out _]]]]]]]]]]]].
  subst r;exists function,text;repeat split;assumption.
Qed.

Theorem wgc_module_labelled_split_wgmma_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcSplitWgmmaAsyncSyncProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=(WgcSplitWgmmaAsyncSyncProved,Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_split_wgmma_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [plan [header [body [c [text [_ [_ [_ [_ [_ [_ [Out _]]]]]]]]]]]].
  subst r;exists function,text;repeat split;assumption.
Qed.

Theorem wgc_module_labelled_split : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcSplitTrailProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    tmc_split_facts origin bits flags sites prefix function
      (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) (Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  pose proof (wgc_function_selected_split _ _ _ _ _ _ _ _ _ _ _ _ Selected) as Facts.
  destruct Facts as [plan [header [body [c [text Rest]]]]].
  pose proof Rest as [_ [_ [_ [_ [_ [Out _]]]]]]. subst r.
  exists function,text;split;[reflexivity|split;[|reflexivity]].
  exists plan,header,body,c,text;exact Rest.
Qed.

Theorem wgc_module_labelled_guarded : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcGuardedProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    wgc_guarded_facts origin bits flags sites prefix function
      (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) (Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  pose proof (wgc_function_selected_guarded _ _ _ _ _ _ _ _ _ _ _ _ Selected) as Facts.
  destruct Facts as [plan [header [body [c [text Rest]]]]].
  pose proof Rest as [_ [_ [_ [_ [_ [Out _]]]]]]. subst r.
  exists function,text;split;[reflexivity|split;[|reflexivity]].
  exists plan,header,body,c,text;exact Rest.
Qed.

Theorem wgc_module_labelled_conv_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcConvAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wcc_gateb c (WgmmaConvComposite.wcc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_conv_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [header [body [c [text [Fb [Gate [Out Sound]]]]]]].
  subst r. exists function,header,body,c,text; split;[reflexivity|split;[exact Fb|split;[exact Gate|split;[reflexivity|exact Sound]]]].
Qed.

Theorem wgc_module_labelled_conv_guarded_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcConvGuardedAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wcg_gateb c (WgmmaConvGuardedComposite.wcg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_conv_guarded_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [header [body [c [text [Fb [Gate [Out Sound]]]]]]].
  subst r. exists function,header,body,c,text; split;[reflexivity|split;[exact Fb|split;[exact Gate|split;[reflexivity|exact Sound]]]].
Qed.

Theorem wgc_module_labelled_presplit_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcPresplitAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wpc_gateb c (WgmmaPresplitComposite.wpc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_presplit_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [header [body [c [text [Fb [Gate [Out Sound]]]]]]].
  subst r. exists function,header,body,c,text; split;[reflexivity|split;[exact Fb|split;[exact Gate|split;[reflexivity|exact Sound]]]].
Qed.

Theorem wgc_module_labelled_presplit_inkernel_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcPresplitInkernelAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wpic_gateb c (WgmmaPresplitComposite.wpic_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [header [body [c [text [Fb [Gate [Out Sound]]]]]]].
  subst r. exists function,header,body,c,text; split;[reflexivity|split;[exact Fb|split;[exact Gate|split;[reflexivity|exact Sound]]]].
Qed.

Theorem wgc_module_labelled_wide_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcWideAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function source=Some function /\
    WgmmaWideComposite.wwc_clustered c=false /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      thread_phased (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_wide_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [c [text [Hcl [Gate [Out Sound]]]]].
  subst r. exists function,c,text; split; [reflexivity | split; [exact Hcl | split; [exact Gate | split; [reflexivity | exact Sound]]]].
Qed.

Theorem wgc_module_labelled_wide_cluster_proved : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix source out,
  wgc_module_labelled wgmma tma origin bits capabilities enabled flags sites aligned prefix source=(WgcWideClusterAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function source=Some function /\
    WgmmaWideComposite.wwc_clustered c=true /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_role_lists c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros wgmma tma origin bits capabilities enabled flags sites aligned prefix source out Labelled.
  unfold wgc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (wgc_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (wgc_function_selected_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected) as [c [text [Hcl [Gate [Out Sound]]]]].
  subst r. exists function,c,text; split; [reflexivity | split; [exact Hcl | split; [exact Gate | split; [reflexivity | exact Sound]]]].
Qed.

(** ** The contract route *)
Definition print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source : wgc_label * option string :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>wgc_module_labelled wgmma tma origin bits capabilities (selected_macro_arithmetic floating)
    (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
    sites aligned (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>(WgcLegacy,None) end else (WgcLegacy,None).

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_legacy :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcLegacy,out) ->
  out=print_contract_bounds_module_checked_with_tf32_wgmma_wide wgmma tma origin bits capabilities floating iw
    include_noalias parameters schema source.
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled;
    unfold print_contract_bounds_module_checked_with_tf32_wgmma_wide.
  destruct (cache_module_contract_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|injection Labelled as <-;reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|injection Labelled as <-;reflexivity].
  exact (wgc_module_labelled_legacy _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ wgp_tma plan=false /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_gateb c (WgmmaTf32Composite.wc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb)) (solo (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))) /\
      thread_settled (wk_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32Composite.wc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (wgc_module_labelled_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled) as [function [text [One [Selected Out]]]].
  destruct (wgc_function_selected_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected)
    as [plan [header [body [c [text' [_ [Tma [Split [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]]].
  injection Same as <-.
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Tma|]. split;[exact Split|]. split;[exact Fb|]. split;[exact Cfg|].
  split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_tma_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcTmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ wgp_tma plan=true /\ wgp_split plan=false /\
    function_body function=NormalizedRegion header body /\
    wgc_tma_cfg_of plan (normalized_block_arguments header)=Some c /\ wgc_tma_gateb c (WgmmaTf32TmaComposite.wtc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc,
      bridge_safe (wst0 (wtm_n WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_ob0 WgmmaTf32TmaComposite.wtc_ob1
                               WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb))
        (solo (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))) /\
      thread_settled (wtm_trace WgmmaTf32TmaComposite.wtc_rs WgmmaTf32TmaComposite.wtc_sa WgmmaTf32TmaComposite.wtc_sb WgmmaTf32TmaComposite.wtc_vb bo tc (WgmmaTf32TmaComposite.wtc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (wgc_module_labelled_tma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled) as [function [text [One [Selected Out]]]].
  destruct (wgc_function_selected_tma_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected)
    as [plan [header [body [c [text' [_ [Tma [Split [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]]].
  injection Same as <-.
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Tma|]. split;[exact Split|]. split;[exact Fb|]. split;[exact Cfg|].
  split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_split_wgmma_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcSplitWgmmaAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ wgp_tma plan=false /\ wgp_split plan=true /\
    function_body function=NormalizedRegion header body /\
    wgc_split_wgmma_cfg_of plan (normalized_block_arguments header)=Some c /\
    wgc_split_wgmma_gateb c (WgmmaTf32SplitComposite.wspc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc,
      bridge_safe (wst0 (wn WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_ob WgmmaTf32Composite.wc_vb))
        (solo (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))) /\
      thread_settled (wsp_trace WgmmaTf32Composite.wc_rs WgmmaTf32Composite.wc_vb bo tc (WgmmaTf32SplitComposite.wspc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (wgc_module_labelled_split_wgmma_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled) as [function [text [One [Selected Out]]]].
  destruct (wgc_function_selected_split_wgmma_proved _ _ _ _ _ _ _ _ _ _ _ _ Selected)
    as [plan [header [body [c [text' [_ [Tma [Split [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]]].
  injection Same as <-.
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Tma|]. split;[exact Split|]. split;[exact Fb|]. split;[exact Cfg|].
  split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_split :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\
    tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (wgc_module_labelled_split _ _ _ _ _ _ _ _ _ _ _ _ Labelled)
    as [function [text [One [[plan [header [body [c [text' [_ [_ [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]] Out]]]].
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_guarded :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcGuardedProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_guarded_cfg plan (normalized_block_arguments header)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (wgc_module_labelled_guarded _ _ _ _ _ _ _ _ _ _ _ _ Labelled)
    as [function [text [One [[plan [header [body [c [text' [_ [_ [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]] Out]]]].
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcConvAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wcc_gateb c (WgmmaConvComposite.wcc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvComposite.wcc_rp c)) (WgmmaConvComposite.wcc_trace c bo tc T C (WgmmaConvComposite.wcc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_conv_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_conv_guarded_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcConvGuardedAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wcg_gateb c (WgmmaConvGuardedComposite.wcg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c)) /\
      thread_phased (pc_st0 (WgmmaConvGuardedComposite.wcg_rp c)) (WgmmaConvGuardedComposite.wcg_trace c bo tc T C (WgmmaConvGuardedComposite.wcg_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_conv_guarded_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcPresplitAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wpc_gateb c (WgmmaPresplitComposite.wpc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpc_rp c)) (WgmmaPresplitComposite.wpc_trace c bo tc T C (WgmmaPresplitComposite.wpc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_presplit_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_presplit_inkernel_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcPresplitInkernelAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\
    function_body function=NormalizedRegion header body /\
    wpic_gateb c (WgmmaPresplitComposite.wpic_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c)) /\
      thread_phased (pc_st0 (WgmmaPresplitComposite.wpic_rp c)) (WgmmaPresplitComposite.wpic_trace c bo tc T C (WgmmaPresplitComposite.wpic_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_presplit_inkernel_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcWideAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function source=Some function /\
    WgmmaWideComposite.wwc_clustered c=false /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      thread_phased (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c))).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_wide_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

Theorem print_contract_bounds_module_checked_with_tf32_wgmma_composite_wide_cluster_proved :
  forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_wgmma_composite wgmma tma origin bits capabilities floating iw include_noalias
    parameters schema source=(WgcWideClusterAsyncSyncProved,out) ->
  exists function c text,
    tmc_one_function source=Some function /\
    WgmmaWideComposite.wwc_clustered c=true /\
    wwc_gateb c (WgmmaWideComposite.wwc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc T C, (1 <= C)%nat ->
      cluster_wf (tr_layout (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_role_lists c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_safe (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      cluster_phased_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) /\
      exists tr, cluster_phased_run_mc (tr_st0 (WgmmaWideComposite.wwc_tp c)) (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) tr /\
        forall t r i a m, ctreach tr_threads (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c)) t ->
          (i < tr_threads r)%nat -> nth_error (WgmmaWideComposite.wwc_trace c bo tc T C (WgmmaWideComposite.wwc_kernel c) r) (tm_pc t r i) = Some a ->
          lead_only a = false \/ i = 0%nat -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
          match a with
          | ActMbarTryWait _ _ _ _ => (run_phase tr r (tm_pc t r i) <= tm_phase t m)%nat
          | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
          end).
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  exact (wgc_module_labelled_wide_cluster_proved _ _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

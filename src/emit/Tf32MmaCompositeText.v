(** * The text of the async-sync-proved TF32 GEMM composite, per plan (KCert #1697, #1706 Wave 1)

    Moved from emit/Tf32MmaCompositePrinter.v (#1706 Wave 1 PR F) so that the selections below the composite
    printer (emit/Tf32PhaseConvPrinter.v, emit/Tf32InputRangePrinter.v, emit/Tf32MmaScheduleCompositePrinter.v)
    can print the composite, or refuse, where they printed the legacy single-pass kernel.

    For a plan the composite covers ([tmc_cfg_of], [tmc_guarded_cfg], [tmc_bmm_cfg]) the text is the print of the
    composite term of analyses/staged/Tf32MmaComposite.v when the term passes its gate ([tmc_gateb]: [tc_gate],
    the extension's checks, plus the render checks of emit/AsyncKernelExtPrinter.v); otherwise there is no text
    ([None]). Every text here is the print of a gated term ([tmc_emit_with_gate], [tmc_bmm_body_proved]), so its
    one-role trace is bridge-safe and settled ([tmc_gateb_one_role]). The split-TF32 composite
    (analyses/staged/SplitTf32Composite.v, #1706 Wave 1 PR E) has its text here too ([tmc_split_function_text]:
    [tmc_split_gateb], [tmc_split_gateb_one_role]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding FloatingBits.
From Kcert.Spec.machine Require Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm Tf32MmaGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32MmaLayout Tf32MmaComposite SplitTf32Composite.
From Kcert.Analyses.staged Require Import AsyncTrailKernel.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Definition tm_line text := "      " ++ text ++ normalized_newline.

(** ** The covered plans *)
Definition tmc_schedule_defaultb (schedule:tm_schedule) := match schedule with TmDefault=>true | _=>false end.
(** The tiles the composite prints: [128 x 128] (four 64 x 64 warps) or [128 x 64] (four 64 x 32 warps) of the
    default and tile-setup schedules, 128 threads; [128 x 256] (eight 64 x 64 warps, two by four, three stages) of
    wide-128x256, 256 threads; [64 x 64] (two 64 x 32 warps side by side) of small-64x64w2, 64 threads. *)
Definition tmc_tileb (schedule:tm_schedule) (t:gt_tile) :=
  Nat.eqb (gt_wm t) 64 &&
  match schedule with
  | TmDefault | TmTileSetup=>Nat.eqb (gt_bm t) 128 && Nat.eqb (gt_threads t) 128 &&
      ((Nat.eqb (gt_bn t) 128 && Nat.eqb (gt_wn t) 64) || (Nat.eqb (gt_bn t) 64 && Nat.eqb (gt_wn t) 32))
  | TmWide256=>Nat.eqb (gt_bm t) 128 && Nat.eqb (gt_threads t) 256 && Nat.eqb (gt_bn t) 256 && Nat.eqb (gt_wn t) 64
  | TmSmall64=>Nat.eqb (gt_bm t) 64 && Nat.eqb (gt_threads t) 64 && Nat.eqb (gt_bn t) 64 && Nat.eqb (gt_wn t) 32
  | _=>false end.
Definition tmc_mask_code (mask:gt_mask_kind) : nat := match mask with GtMaskNone=>0 | GtMaskUpper=>1 | GtMaskLower=>2 end.
Definition tmc_coveredb (plan:tm_print_plan) :=
  let s:=tmp_shape plan in let o:=gt_operands s in let t:=tmp_tile plan in
  tmc_tileb (tmp_schedule plan) t &&
  match tmp_batch plan with None=>true | Some _=>false end &&
  (Nat.eqb (tm_bk_of s) 16 || Nat.eqb (tm_bk_of s) 32) &&
  Nat.eqb (tm_tile_stages (gt_bn t)) (if Nat.eqb (gt_bn t) 256 then 3 else 4) &&
  (* a transposed A, unbatched ([tc_at]) *)
  (negb (gt_a_transposed o) || negb (gt_a_batched o)) &&
  Nat.leb (gt_bn t) (gt_columns s) && Nat.leb (gt_bm t) (gt_rows_cap s).

(** The header binding of value [v], with its printed type. *)
Definition tmc_binding (header:list (nat*normalized_type)) (v:nat) : option (normalized_type*string) :=
  match find (fun b=>Nat.eqb (fst b) v) header with
  | Some (_,ty)=>match normalized_print_type ty with Some text=>Some (ty,text) | None=>None end
  | None=>None end.
Definition tmc_max_id (header:list (nat*normalized_type)) := fold_left (fun m b=>Nat.max m (fst b)) header 0%nat.

(** The configuration of a covered plan: the operands' header types, the plan's shape, the static vector tests
    of the legacy kernel ([tm_pointers]: A rows of a multiple of four words, B rows and slices likewise, C rows
    of an even count), and the prelude's value numbers above every header value. *)
Definition tmc_cfg_of (plan:tm_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tcc :=
  if tmc_coveredb plan then
  let s:=tmp_shape plan in let o:=gt_operands s in
  match tmc_binding header (tmp_a plan),tmc_binding header (tmp_b plan),tmc_binding header (tmp_c plan),
    tmc_binding header (tmp_rows plan),tmc_binding header (tmp_count plan) with
  | Some (aty,atext),Some (bty,btext),Some (cty,ctext),Some (_,rtext),Some (_,ktext)=>
    if String.eqb rtext "index" && String.eqb ktext "index" then
    let m:=tmc_max_id header in
    let N:=gt_columns s in let RB:=gt_batch_rows o in let SBB:=gt_batch_stride o in
    let BT:=gt_b_transposed o in let Q:=gt_b_pitch o in let AB:=gt_a_batched o in let SAB:=gt_a_batch_stride o in
    Some (Tf32MmaLayout.mk_tcc (tmp_a plan) (tmp_b plan) (tmp_c plan) (tmp_rows plan) (tmp_count plan) aty bty cty atext btext ctext
      N (gt_pitch s) (gt_rows_cap s) (tmp_grid plan) (tm_group_of s (tmp_tile plan)) RB SBB (tmc_mask_code (gt_mask s))
      (Nat.eqb (gt_pitch s mod 4) 0 && (if AB then Nat.eqb (SAB mod 4) 0 else true) &&
       (if gt_a_transposed o then Nat.eqb (gt_rows_cap s mod 4) 0 else true))
      (Nat.eqb ((if BT then Q else N) mod 4) 0 && (if Nat.eqb RB 0 then true else Nat.eqb (SBB mod 4) 0))
      (Nat.eqb (N mod 2) 0) (m+1) (m+2) (m+3) (m+4)
      (tm_bk_of s) (gt_wn (tmp_tile plan)) BT Q AB SAB (gt_batch_shift o) (gt_bm (tmp_tile plan)) (gt_threads (tmp_tile plan))
      (match tmp_schedule plan with TmTileSetup=>Nat.eqb (tm_bk_of s) 32 && BT | _=>false end) (gt_warps_n (tmp_tile plan)) (gt_a_transposed o) 1 0 None false None false)
    else None
  | _,_,_,_,_=>None end
  else None.

(** ** The gate and the body *)
Definition tmc_gateb (c:Tf32MmaLayout.tcc) (k:vkernel) :=
  let prog:=vk_prog (Tf32MmaComposite.tc_ns c) k in
  Tf32MmaComposite.tc_gate c k && async_prims_renderb prog && async_acc_types_renderb prog && async_memref_texts_okb prog.
(** The gate's one-role theorem, for any kernel (no proof unfolds the term). *)
Lemma tmc_gateb_one_role : forall c k, tmc_gateb c k=true ->
  forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc k)) /\ thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc k).
Proof.
  intros c k Gate;unfold tmc_gateb in Gate;rewrite !Bool.andb_true_iff in Gate.
  exact (Tf32MmaComposite.tc_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.
Definition tmc_prelude_line (p v:nat) (text:string) :=
  tm_line (vreg p ++ " = memref.extract_aligned_pointer_as_index " ++ vreg v ++ " : " ++ text ++ " -> index").
Definition tmc_body (c:Tf32MmaLayout.tcc) (k:vkernel) :=
  tm_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (Tf32MmaComposite.tc_plan c))) ++
  tmc_prelude_line (Tf32MmaLayout.tc_pa c) (Tf32MmaLayout.tc_a c) (Tf32MmaLayout.tc_atext c) ++
  tmc_prelude_line (Tf32MmaLayout.tc_pb c) (Tf32MmaLayout.tc_b c) (Tf32MmaLayout.tc_btext c) ++
  tmc_prelude_line (Tf32MmaLayout.tc_pc c) (Tf32MmaLayout.tc_c c) (Tf32MmaLayout.tc_ctext c) ++
  Tf32MmaComposite.tc_print_body c async_prim_render normalized_print_type "      " k ++ tm_line "gpu.return".
Definition tmc_optinb (origin:option subgroup_native_origin) (c:Tf32MmaLayout.tcc) :=
  match origin with
  | Some original=>Nat.leb (sp_smem_bytes (Tf32MmaComposite.tc_plan c)) (subgroup_origin_optin_workgroup_bytes original)
  | None=>false end.

(** The composite text of a function, with the wrapper of [tm_print_function_free]. The kernel [k] is an argument,
    so the term is built once and no proof unfolds it. *)
Definition tmc_emit_with flags prefix (source:normalized_function) (header:list (nat*normalized_type)) (c:Tf32MmaLayout.tcc) (k:vkernel)
  : option string :=
  if tmc_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (function_attributes source)) with
  | Some arguments,Some parameters,Some declarations=>
    Some (tc_native_function_text_with_workgroup false flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ tmc_body c k) declarations)
  | _,_,_=>None end
  else None.
Lemma tmc_emit_with_gate : forall flags prefix source header c k text,
  tmc_emit_with flags prefix source header c k=Some text -> tmc_gateb c k=true.
Proof. intros flags prefix source header c k text Emitted;unfold tmc_emit_with in Emitted;destruct (tmc_gateb c k);[reflexivity|discriminate]. Qed.

Definition tmc_function_text origin flags prefix (plan:tm_print_plan) (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmc_cfg_of plan (normalized_block_arguments header) with
      | Some c=>if tmc_optinb origin c then tmc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
      | None=>None end end
  else None else None.

(** ** The guarded kernel (#1706 Wave 1)
    A stage the legacy selection prints with the guarded single-pass kernel ([tm_print_function]: no premises
    discharge the guard) prints the composite term of the plan's configuration with [tc_guard]: the machine guard
    folded over the staged words, the block vote after the tile, then the stores or the exact fallback. *)
Definition tmc_guarded_cfg (plan:tm_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tcc :=
  match tmc_cfg_of plan header with Some c=>Some (Tf32MmaLayout.tc_set_guard c true) | None=>None end.
(** The configurations of a plan's composite: the guard-free one or the guarded one. *)
Definition tmc_cfgs (plan:tm_print_plan) (header:list (nat*normalized_type)) (c:Tf32MmaLayout.tcc) : Prop :=
  tmc_cfg_of plan header=Some c \/ tmc_guarded_cfg plan header=Some c.

Definition tmc_guarded_function_text origin flags prefix (plan:tm_print_plan) (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmc_guarded_cfg plan (normalized_block_arguments header) with
      | Some c=>if tmc_optinb origin c then tmc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
      | None=>None end end
  else None else None.

(** ** The batched product ([contraction.tf32_mma_bmm], emit/Tf32MmaBmmPrinter.v)
    The guard-free batched kernel prints the composite term where it covers the plan: the GEMM over the rows of all
    batches ([tmp_batch]), whose B slice of batch [b] is slice [b / g] ([tc_bgroup]) and whose C slices are
    [tmb_c_stride] words apart ([tc_cgap]). The kernel's arguments are A, B, C (values 0, 1, 2) and, for a caller
    batch count, the index value 3; the prelude defines the rows ([tmc_bmm_rows]: the batches times the batch rows)
    and the depth ([tmc_bmm_count]: the plan's constant K), then the aligned base addresses. *)
Definition tmc_bmm_rows : nat := 5.
Definition tmc_bmm_count : nat := 6.
Definition tmc_bmm_predb (plan:tm_print_plan) :=
  let s:=tmp_shape plan in let o:=gt_operands s in let t:=tmp_tile plan in
  Nat.eqb (gt_bm t) 64 && Nat.eqb (gt_bn t) 64 && negb (gt_a_transposed o) &&
  negb (Nat.leb (gt_bn t) (gt_columns s) && Nat.leb (gt_bm t) (gt_rows_cap s) && Nat.eqb (gt_batch_rows o mod gt_bm t) 0).
Definition tmc_bmm_coveredb (plan:tm_print_plan) :=
  let s:=tmp_shape plan in let o:=gt_operands s in let t:=tmp_tile plan in
  match tmp_batch plan with
  | Some b=>
    tmc_tileb (tmp_schedule plan) t && negb (Nat.eqb (gt_batch_rows o) 0) && Nat.leb 1 (tmb_group b) &&
    Nat.leb (gt_batch_rows o*gt_columns s) (tmb_c_stride b) &&
    (Nat.eqb (tm_bk_of s) 16 || Nat.eqb (tm_bk_of s) 32) &&
    Nat.eqb (tm_tile_stages (gt_bn t)) (if Nat.eqb (gt_bn t) 256 then 3 else 4) &&
    ((Nat.leb (gt_bn t) (gt_columns s) && Nat.leb (gt_bm t) (gt_rows_cap s)) ||
     (Nat.eqb (gt_bm t) 64 && Nat.eqb (gt_bn t) 64 && negb (gt_a_transposed o) && gt_batch_shift o))
  | None=>false end.
Definition tmc_bmm_type (extent:Z) := NormalizedFloatingMemref Binary32 Memref.GlobalSpace [Some extent] NormalizedIdentity.
Definition tmc_bmm_cfg (guard:bool) (plan:tm_print_plan) : option Tf32MmaLayout.tcc :=
  match tmp_batch plan with
  | Some b=>if tmc_bmm_coveredb plan then
    let aty:=tmc_bmm_type (tmp_a_extent plan) in let bty:=tmc_bmm_type (tmp_b_extent plan) in
    let cty:=tmc_bmm_type (tmp_c_extent plan) in
    match normalized_print_type aty,normalized_print_type bty,normalized_print_type cty with
    | Some atext,Some btext,Some ctext=>
      let s:=tmp_shape plan in let o:=gt_operands s in
      let N:=gt_columns s in let RB:=gt_batch_rows o in let SBB:=gt_batch_stride o in
      let BT:=gt_b_transposed o in let Q:=gt_b_pitch o in let AB:=gt_a_batched o in let SAB:=gt_a_batch_stride o in
      let pred:=tmc_bmm_predb plan in
      Some (Tf32MmaLayout.mk_tcc 0 1 2 tmc_bmm_rows tmc_bmm_count aty bty cty atext btext ctext
        N (gt_pitch s) (gt_rows_cap s) (tmp_grid plan) (tm_group_of s (tmp_tile plan)) RB SBB (tmc_mask_code (gt_mask s))
        (Nat.eqb (gt_pitch s mod 4) 0 && (if AB then Nat.eqb (SAB mod 4) 0 else true) &&
         (if gt_a_transposed o then Nat.eqb (gt_rows_cap s mod 4) 0 else true))
        (Nat.eqb ((if BT then Q else N) mod 4) 0 && Nat.eqb (SBB mod 4) 0)
        (Nat.eqb (N mod 2) 0 && Nat.eqb (tmb_c_stride b mod 2) 0) 7 8 9 10
        (tm_bk_of s) (gt_wn (tmp_tile plan)) BT Q AB SAB (gt_batch_shift o || pred) (gt_bm (tmp_tile plan)) (gt_threads (tmp_tile plan))
        false (gt_warps_n (tmp_tile plan)) (gt_a_transposed o) (tmb_group b) (tmb_c_stride b-RB*N) None guard None pred)
    | _,_,_=>None end
    else None
  | None=>None end.
(** The rows and the depth: constants, or the caller's batch count (value 3) times the batch rows (value 4). *)
Definition tmc_bmm_sizes (plan:tm_print_plan) :=
  match tmp_batch plan with
  | Some b=>
    tm_line (vreg tmc_bmm_count ++ " = arith.constant " ++ tc_nat (tmb_count b) ++ " : index") ++
    match tmb_batches b with
    | Some batches=>tm_line (vreg tmc_bmm_rows ++ " = arith.constant " ++ tc_nat (batches*gt_batch_rows (gt_operands (tmp_shape plan))) ++ " : index")
    | None=>tm_line (vreg 4 ++ " = arith.constant " ++ tc_nat (gt_batch_rows (gt_operands (tmp_shape plan))) ++ " : index") ++
      tm_line (vreg tmc_bmm_rows ++ " = arith.muli " ++ vreg 3 ++ ", " ++ vreg 4 ++ " : index") end
  | None=>"" end.
(** The body of the batched kernel, guard-free or guarded ([guard], #1706 Wave 1): the composite where [tmc_bmm_cfg]
    covers the plan, its shared memory fits in the target's per-block opt-in [optin], and its term passes the gate. *)
Definition tmc_bmm_body (guard:bool) (optin:nat) (plan:tm_print_plan) : option string :=
  match tmc_bmm_cfg guard plan with
  | Some c=>let k:=Tf32MmaComposite.tc_kernel c in
    if Nat.leb (sp_smem_bytes (Tf32MmaComposite.tc_plan c)) optin && tmc_gateb c k
    then Some (tmc_bmm_sizes plan ++ tmc_body c k) else None
  | None=>None end.
Theorem tmc_bmm_body_proved : forall guard optin plan text, tmc_bmm_body guard optin plan=Some text ->
  exists c, tmc_bmm_cfg guard plan=Some c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    text=tmc_bmm_sizes plan ++ tmc_body c (Tf32MmaComposite.tc_kernel c) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros guard optin plan text Body;unfold tmc_bmm_body in Body.
  destruct (tmc_bmm_cfg guard plan) as [c|];[|discriminate].
  destruct (Nat.leb _ _ && tmc_gateb c _) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [_ Gate];injection Body as <-.
  exists c;split;[reflexivity|];split;[exact Gate|];split;[reflexivity|].
  exact (tmc_gateb_one_role c _ Gate).
Qed.

(** ** The split-TF32 GEMM composite (#1706 Wave 1 PR E)
    A stage the guard-free selection leaves to the legacy chain prints the split-TF32 composite where the chain's
    text is the split-TF32 kernel of a plan ([sg_native_plan_of]) the composite covers ([tmc_split_cfg_of]) and the
    term passes its gate ([tmc_split_gateb]). *)
Definition tmc_split_coveredb (plan:sg_print_plan) :=
  let t:=sgp_tile plan in let o:=gt_operands (sgp_shape plan) in
  negb (gt_a_transposed o) && (Nat.eqb (gt_bm t) 128 || Nat.eqb (gt_bm t) 64) &&
  existsb (Nat.eqb (gt_bn t)) [128;96;64;32]%nat.
(** The static vector tests of a split plan (the expressions of the split kernel's [sg_a_static], [sg_b_static] and
    [sg_pair_static], #1706 Wave 1 PR F): every 128-bit copy of a view stays 16-byte aligned, and C pairs. *)
Definition tmc_split_a_static (plan:sg_print_plan) : bool :=
  let s:=sgp_shape plan in let o:=gt_operands s in
  Nat.eqb (gt_pitch s mod 4) 0 && (if gt_a_transposed o then Nat.eqb (gt_rows_cap s mod 4) 0 else true) &&
  (if gt_a_batched o then Nat.eqb (gt_a_batch_stride o mod 4) 0 else true).
Definition tmc_split_b_static (plan:sg_print_plan) : bool :=
  let s:=sgp_shape plan in let o:=gt_operands s in
  (if gt_b_transposed o then Nat.eqb (gt_b_pitch o mod 4) 0 else Nat.eqb (gt_columns s mod 4) 0) &&
  (if negb (Nat.eqb (gt_batch_rows o) 0) then Nat.eqb (gt_batch_stride o mod 4) 0 else true).
Definition tmc_split_pair_static (plan:sg_print_plan) : bool := Nat.eqb (gt_columns (sgp_shape plan) mod 2) 0.
(** The configuration of a covered plan: the operands' header types, the plan's shape, the split kernel's static
    vector tests, and the prelude's value numbers above every header value. *)
Definition tmc_split_cfg_of (plan:sg_print_plan) (header:list (nat*normalized_type))
  : option SplitTf32Composite.sgc :=
  if tmc_split_coveredb plan then
  let s:=sgp_shape plan in let o:=gt_operands s in let t:=sgp_tile plan in
  match tmc_binding header (sgp_a plan),tmc_binding header (sgp_b plan),
    tmc_binding header (sgp_c plan),tmc_binding header (sgp_rows plan),
    tmc_binding header (sgp_count plan) with
  | Some (aty,atext),Some (bty,btext),Some (cty,ctext),Some (_,rtext),Some (_,ktext)=>
    if String.eqb rtext "index" && String.eqb ktext "index" then
    let m:=tmc_max_id header in let BT:=gt_b_transposed o in let AB:=gt_a_batched o in
    Some (SplitTf32Composite.mk_sgc (sgp_a plan) (sgp_b plan)
      (sgp_c plan) (sgp_rows plan) (sgp_count plan)
      aty bty cty atext btext ctext (gt_columns s) (gt_pitch s) (if BT then gt_b_pitch o else 0) (gt_rows_cap s)
      (sgp_grid plan) (gt_batch_rows o) (gt_batch_stride o) AB (if AB then gt_a_batch_stride o else 0) BT
      (tmc_split_a_static plan) (tmc_split_b_static plan) (tmc_split_pair_static plan)
      (m+1) (m+2) (m+3) (m+4) (gt_bm t) (gt_bn t))
    else None
  | _,_,_,_,_=>None end
  else None.
Definition tmc_split_prog (k:tkernel) := tk_prog SplitTf32Composite.sg_ns k.
Definition tmc_split_gateb (c:SplitTf32Composite.sgc) (k:tkernel) :=
  SplitTf32Composite.sg_gate c k && async_prims_renderb (tmc_split_prog k) &&
  async_acc_types_renderb (tmc_split_prog k) && async_memref_texts_okb (tmc_split_prog k).
(** The one-role theorem of the gate: the two operand rings and the vote bank, for any kernel. *)
Definition tmc_split_one_role (k:tkernel) := forall bo tc,
  bridge_safe (ring_st0g (S (2*SplitTf32Composite.sg_ns)) SplitTf32Composite.sg_nt)
    (solo (tk_trace SplitTf32Composite.sg_ns SplitTf32Composite.sg_nt bo tc k)) /\
  thread_settled (tk_trace SplitTf32Composite.sg_ns SplitTf32Composite.sg_nt bo tc k).
Lemma tmc_split_gateb_one_role : forall c k, tmc_split_gateb c k=true -> tmc_split_one_role k.
Proof.
  intros c k Gate;unfold tmc_split_gateb in Gate;rewrite !Bool.andb_true_iff in Gate.
  exact (SplitTf32Composite.sg_gate_one_role c k (proj1 (proj1 (proj1 Gate)))).
Qed.
Definition tmc_split_body (c:SplitTf32Composite.sgc) (k:tkernel) :=
  tm_line ("// kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes (SplitTf32Composite.sg_plan c))) ++
  tmc_prelude_line (SplitTf32Composite.sg_pa c) (SplitTf32Composite.sg_a c) (SplitTf32Composite.sg_atext c) ++
  tmc_prelude_line (SplitTf32Composite.sg_pb c) (SplitTf32Composite.sg_b c) (SplitTf32Composite.sg_btext c) ++
  tmc_prelude_line (SplitTf32Composite.sg_pc c) (SplitTf32Composite.sg_c c) (SplitTf32Composite.sg_ctext c) ++
  SplitTf32Composite.sg_print_body async_prim_render normalized_print_type c "      " k ++ tm_line "gpu.return".
Definition tmc_split_optinb (origin:option subgroup_native_origin) (c:SplitTf32Composite.sgc) :=
  match origin with
  | Some original=>Nat.leb (sp_smem_bytes (SplitTf32Composite.sg_plan c)) (subgroup_origin_optin_workgroup_bytes original)
  | None=>false end.
(** The legacy split kernel's wrapper ([sg_native_function_text]: 256 threads, [nvvm.minctasm = 2]) without its
    static workgroup attributions: the composite's shared memory is dynamic. *)
Definition tmc_split_emit_with flags prefix (source:normalized_function) (header:list (nat*normalized_type))
  (c:SplitTf32Composite.sgc) (k:tkernel) : option string :=
  if tmc_split_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (function_attributes source)) with
  | Some arguments,Some parameters,Some declarations=>
    Some (tc_native_function_text_with_workgroup false flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ tmc_split_body c k) (declarations ++ ["nvvm.minctasm = 2 : i32"]))
  | _,_,_=>None end
  else None.
Lemma tmc_split_emit_with_gate : forall flags prefix source header c k text,
  tmc_split_emit_with flags prefix source header c k=Some text -> tmc_split_gateb c k=true.
Proof. intros flags prefix source header c k text Emitted;unfold tmc_split_emit_with in Emitted;destruct (tmc_split_gateb c k);[reflexivity|discriminate]. Qed.
Definition tmc_split_function_text origin flags prefix (plan:sg_print_plan) (source:normalized_function)
  : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmc_split_cfg_of plan (normalized_block_arguments header) with
      | Some c=>if tmc_split_optinb origin c
        then tmc_split_emit_with flags prefix source (normalized_block_arguments header) c (SplitTf32Composite.sg_kernel c)
        else None
      | None=>None end end
  else None else None.

(** ** The batched kernel ([contraction.tf32_mma_bmm], moved from emit/Tf32MmaBmmPrinter.v, #1706 Wave 1 PR F)
    The kernel takes A, B, C and, for a caller batch count, the index argument. Its body is the composite
    ([tmc_bmm_body]), guard-free or guarded as the plan's kernel is; a plan the composite refuses is refused when it
    is bound ([bmm_composite_okb], core/Tf32MmaBmm.v), so no other body is printed. *)
Definition bmm_memref_type (extent:Z) := "memref<" ++ normalized_decimal extent ++ "xf32>".
Definition bmm_arguments plan : list string := let p:=bmp_print plan in
  app [normalized_ssa 0 ++ ": " ++ bmm_memref_type (tmp_a_extent p);normalized_ssa 1 ++ ": " ++ bmm_memref_type (tmp_b_extent p);
    normalized_ssa 2 ++ ": " ++ bmm_memref_type (tmp_c_extent p)]
  match bmp_batches plan with BmmArgument _=>[normalized_ssa 3 ++ ": index"] | BmmConstant _=>[] end.
Definition bmm_threads plan := gt_threads (tmp_tile (bmp_print plan)).
Definition bmm_smem_bytes plan := let p:=bmp_print plan in let s:=tmp_shape p in
  tm_smem_bytes_bm (gt_bm (tmp_tile p)) (gt_a_transposed (gt_operands s)) (gt_bn (tmp_tile p)) (tm_bk_of s) (gt_b_transposed (gt_operands s)).
Definition bmm_composite plan : option string := tmc_bmm_body (negb (bmp_free plan)) (bmp_optin plan) (bmp_print plan).
Definition bmm_composite_okb plan : bool := match bmm_composite plan with Some _=>true | None=>false end.
(** The body: the composite; empty for a plan the composite refuses, which [bmm_bind] never binds. *)
Definition bmm_body plan : string := match bmm_composite plan with Some body=>body | None=>"" end.
Definition bmm_native plan : string := let p:=bmp_print plan in
  "module {" ++ normalized_newline ++ "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ bmm_entry ++ "(" ++ normalized_join ", " (bmm_arguments plan) ++ ") kernel attributes {" ++
  "known_block_size = array<i32: " ++ tc_nat (bmm_threads plan) ++ ", 1, 1>, known_grid_size = array<i32: " ++ tc_nat (tmp_grid p) ++
  ", 1, 1>} {" ++ normalized_newline ++ bmm_body plan ++
  "    }" ++ normalized_newline ++ "  }" ++ normalized_newline ++ "}" ++ normalized_newline.
(** A plan the composite accepts prints the composite body, whose one-role trace is bridge-safe and settled. *)
Theorem bmm_body_proved : forall plan, bmm_composite_okb plan=true ->
  exists c, tmc_bmm_cfg (negb (bmp_free plan)) (bmp_print plan)=Some c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    bmm_body plan=tmc_bmm_sizes (bmp_print plan) ++ tmc_body c (Tf32MmaComposite.tc_kernel c) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros plan Ok;unfold bmm_composite_okb in Ok;unfold bmm_body.
  destruct (bmm_composite plan) as [body|] eqn:Body;[|discriminate].
  exact (tmc_bmm_body_proved _ _ _ _ Body).
Qed.

(** * The async-sync-proved TF32 GEMM composite with a scalar epilogue in the guard-free route (KCert #1697)

    For a stage the guard-free single-pass GEMM epilogue route selects ([tmef_native_plan_of], the plan
    the retired emit/Tf32MmaGemmPremisedPrinter.v printed with [tme_print_function_free]), this printer prints the composite
    term of analyses/staged/Tf32MmaComposite.v with the source's epilogue at its stores
    (analyses/staged/Tf32MmaEpilogueGen.v) instead, when the GEMM plan is one the composite covers ([tmc_cfg_of])
    and the epilogue's instructions are ones the composite prints ([tmec_epilogue_of]), and the term passes its gate
    ([tmc_gateb]); the guarded route ([tme_native_plan_of]) prints the guarded composite. Every other stage, and
    every stage whose term fails its gate, is refused: no text ([tmec_function_selected_legacy], #1706 Wave 1 PR F:
    the legacy epilogue kernels are retired). The labels are those of emit/Tf32MmaCompositePrinter.v. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR NormalizedTypes NormalizedDeclarations
  NormalizedStructured FloatingOps FloatingCompute FloatingMode FloatingConversions.
From Kcert.Spec.machine Require Import Tf32MmaGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32MmaLayout Tf32MmaComposite.
From Kcert.Analyses.plans Require Import Tf32MmaPlan Tf32MmaGemmPartialsPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan ContractBoundsPrinter Tf32MmaCompositeText Tf32MmaCompositePrinter.
Import ListNotations.
Open Scope string_scope.

Definition tme_view_type plan view :=
  match find (fun entry=>Nat.eqb (fst entry) view) (tmep_views plan) with
  | Some (_,extent)=>Some ("memref<" ++ normalized_decimal extent ++ "xf32>")
  | None=>None end.

(** ** The epilogue of a plan *)
Definition tmec_binary_name (operation:floating_compute_binary_operation) : string := match operation with
  | ComputeAdd=>"arith.addf" | ComputeSubtract=>"arith.subf" | ComputeMultiply=>"arith.mulf" | ComputeDivide=>"arith.divf" end.
(** One instruction of the epilogue: [Some (Some o)] an op the composite prints, [Some None] an index computation
    the legacy printer does not print either, [None] an instruction neither prints. *)
Definition tmec_op (instruction:structured_instruction) : option (option Tf32MmaLayout.te_op) :=
  match instruction with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [a;b]=>
      Some (Some (Tf32MmaLayout.TeBin id (tmec_binary_name operation) a b))
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c]=>Some (Some (Tf32MmaLayout.TeFma id a b c))
  | FloatingInstruction id (FloatCompare Binary32 predicate) [a;b]=>Some (Some (Tf32MmaLayout.TeCmp id predicate a b))
  | FloatingInstruction id (FloatSelect Binary32) [k;a;b]=>Some (Some (Tf32MmaLayout.TeSel id k a b))
  | LoadInstruction id view [position]=>Some (Some (Tf32MmaLayout.TeLoad id view position))
  | ScalarInstruction _ _ _=>Some None
  | _=>None end.
Fixpoint tmec_ops (instructions:list structured_instruction) : option (list Tf32MmaLayout.te_op) :=
  match instructions with
  | []=>Some []
  | instruction::rest=>match tmec_op instruction,tmec_ops rest with
    | Some (Some o),Some os=>Some (o::os)
    | Some None,Some os=>Some os
    | _,_=>None end end.
Fixpoint tmec_options {A:Type} (l:list (option A)) : option (list A) :=
  match l with []=>Some [] | Some x::r=>match tmec_options r with Some xs=>Some (x::xs) | None=>None end | None::_=>None end.

(** The composite's epilogue: the ops, the root literals with their words, the loaded views with their header types
    (each printed as the legacy kernel prints it, [tme_view_type]) and the stored value. *)
Definition tmec_epilogue_of (plan:tme_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tc_epilogue :=
  match tmec_ops (tmep_epilogue plan),
    tmec_options (map (fun id=>match ge_root_literal (tmep_root plan) id with Some word=>Some (id,word) | None=>None end)
      (tme_literals plan)),
    tmec_options (map (fun view=>match tmc_binding header (fst view),tme_view_type plan (fst view) with
      | Some (ty,text),Some legacy=>if String.eqb text legacy then Some (fst view,(ty,text)) else None
      | _,_=>None end) (tmep_views plan)),
    ge_tail_value (tmep_epilogue plan) with
  | Some ops,Some lits,Some views,Some stored=>
      Some (Tf32MmaLayout.mk_tc_epilogue ops lits (tmep_dot plan) (tmep_row plan) (tmep_column plan)
        (tme_output_indices (tmep_epilogue plan)) views stored)
  | _,_,_,_=>None end.

Definition tmec_cfg_of (plan:tme_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tcc :=
  match tmc_cfg_of (tmep_gemm plan) header,tmec_epilogue_of plan header with
  | Some c,Some e=>Some (Tf32MmaLayout.tc_set_epi c e)
  | _,_=>None end.

(** The composite text of a function, with the wrapper of [tme_print_function_free]. *)
Definition tmec_function_text origin flags prefix (plan:tme_print_plan) (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmec_cfg_of plan (normalized_block_arguments header) with
      | Some c=>if tmc_optinb origin c then tmc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
      | None=>None end end
  else None else None.

(** ** The guarded kernel (#1706 Wave 1): the plan's configuration with [tc_guard], the text of a stage the legacy
    route prints with the guarded epilogue kernel ([tme_print_function]) *)
Definition tmec_guarded_cfg (plan:tme_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tcc :=
  match tmec_cfg_of plan header with Some c=>Some (Tf32MmaLayout.tc_set_guard c true) | None=>None end.
Definition tmec_cfgs (plan:tme_print_plan) (header:list (nat*normalized_type)) (c:Tf32MmaLayout.tcc) : Prop :=
  tmec_cfg_of plan header=Some c \/ tmec_guarded_cfg plan header=Some c.
Definition tmec_guarded_function_text origin flags prefix (plan:tme_print_plan) (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmec_guarded_cfg plan (normalized_block_arguments header) with
      | Some c=>if tmc_optinb origin c then tmc_emit_with flags prefix source (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
      | None=>None end end
  else None else None.

(** ** The selection: the composite in place of the guard-free and guarded epilogue texts, everything else unchanged *)
Definition tmec_function_selected premises origin bits flags sites prefix function : tmc_label * option string :=
  match tmef_native_plan_of premises origin bits flags sites function with
  | Some plan=>match tmec_function_text origin flags prefix plan function with
    | Some text=>(TmcAsyncSyncProved,Some text)
    | None=>(TmcLegacy,None) end
  | None=>match tme_native_plan_of origin bits flags sites function with
    | Some plan=>match tmec_guarded_function_text origin flags prefix plan function with
      | Some text=>(TmcAsyncSyncProved,Some text)
      | None=>(TmcLegacy,None) end
    | None=>(TmcLegacy,None) end end.

Theorem tmec_function_selected_legacy : forall premises origin bits flags sites prefix function out,
  tmec_function_selected premises origin bits flags sites prefix function=(TmcLegacy,out) -> out=None.
Proof.
  intros premises origin bits flags sites prefix function out Selected.
  unfold tmec_function_selected in Selected.
  destruct (tmef_native_plan_of _ _ _ _ _ _) as [plan|].
  - destruct (tmec_function_text _ _ _ _ _);[discriminate|injection Selected as <-;reflexivity].
  - destruct (tme_native_plan_of _ _ _ _ _) as [plan|];[|injection Selected as <-;reflexivity].
    destruct (tmec_guarded_function_text _ _ _ _ _);[discriminate|injection Selected as <-;reflexivity].
Qed.

Theorem tmec_function_selected_proved : forall premises origin bits flags sites prefix function out,
  tmec_function_selected premises origin bits flags sites prefix function=(TmcAsyncSyncProved,out) ->
  exists plan header body c text,
    (tmef_native_plan_of premises origin bits flags sites function=Some plan \/
     tme_native_plan_of origin bits flags sites function=Some plan) /\
    function_body function=NormalizedRegion header body /\
    tmec_cfgs plan (normalized_block_arguments header) c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\ out=Some text /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros premises origin bits flags sites prefix function out Selected.
  unfold tmec_function_selected in Selected.
  destruct (tmef_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Plan.
  - destruct (tmec_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
    injection Selected as <-.
    destruct (tmc_text_proved (tmec_cfg_of plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
    exists plan,header,body,c,text. split;[left;reflexivity|]. split;[exact Fb|]. split;[left;exact Cfg|].
    split;[exact Gate|]. split;[reflexivity|exact Role].
  - destruct (tme_native_plan_of _ _ _ _ _) as [plan|] eqn:Guarded;[|discriminate].
    destruct (tmec_guarded_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
    injection Selected as <-.
    destruct (tmc_text_proved (tmec_guarded_cfg plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
    exists plan,header,body,c,text. split;[right;reflexivity|]. split;[exact Fb|]. split;[right;exact Cfg|].
    split;[exact Gate|]. split;[reflexivity|exact Role].
Qed.

(** ** The contract route: [print_contract_bounds_module_checked_with_tf32_mma_gemm_epilogue_premised] with the
    composite *)
Definition tmec_module_labelled premises origin bits flags sites prefix source : tmc_label * option string :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  match tmc_one_function source with
  | Some function=>let r:=tmec_function_selected premises origin bits flags sites prefix function in
    (fst r,print_normalized_module_scoped_packets_using_function (fun _=>snd r) source)
  | None=>(TmcLegacy,None) end
  else (TmcLegacy,None) else (TmcLegacy,None).

Definition print_contract_bounds_module_checked_with_tf32_epilogue_composite premises origin bits (iw:index_width)
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source : tmc_label * option string :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>
    let flags:=if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters in
    tmec_module_labelled premises origin bits flags sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>(TmcLegacy,None) end else (TmcLegacy,None).

(** A legacy label prints nothing: the stage is refused (#1706 Wave 1 PR F). *)
Theorem print_contract_bounds_module_checked_with_tf32_epilogue_composite_legacy :
  forall premises origin bits iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_epilogue_composite premises origin bits iw include_noalias parameters schema source
    =(TmcLegacy,out) -> out=None.
Proof.
  intros premises origin bits iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_epilogue_composite,tmec_module_labelled in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|injection Labelled as <-;reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|injection Labelled as <-;reflexivity].
  destruct (normalized_distinct_naturalsb _);[|injection Labelled as <-;reflexivity].
  destruct (normalized_int4_module_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (tmc_one_function source) as [function|] eqn:One;[|injection Labelled as <-;reflexivity].
  match type of Labelled with context[tmec_function_selected ?p ?o ?b ?f ?s ?x function] =>
    destruct (tmec_function_selected p o b f s x function) as [label r] eqn:Selected end.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  rewrite (tmec_function_selected_legacy _ _ _ _ _ _ _ _ Selected).
  exact (tmc_module_render_none source).
Qed.

(** A proved label: the module prints around the composite text of its one function, whose term passed the gate,
    so its one-role trace is bridge-safe and settled. *)
Theorem print_contract_bounds_module_checked_with_tf32_epilogue_composite_proved :
  forall premises origin bits iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_epilogue_composite premises origin bits iw include_noalias parameters schema source
    =(TmcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmec_cfgs plan (normalized_block_arguments header) c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros premises origin bits iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_epilogue_composite,tmec_module_labelled in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  match type of Labelled with context[tmec_function_selected ?p ?o ?b ?f ?s ?x function] =>
    destruct (tmec_function_selected p o b f s x function) as [label r] eqn:Selected end.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (tmec_function_selected_proved _ _ _ _ _ _ _ _ Selected)
    as (plan & header & body & c & text & _ & Fb & Cfg & Gate & Out & Role).
  subst r;exists function,plan,header,body,c,text.
  split;[first [exact One|reflexivity]|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[reflexivity|]. exact Role.
Qed.

(** ** GroupNorm moment partials composite ([contraction.tf32_mma_gemm_epilogue [grid, W]], #1343, #1701)
    Replaces [tmp_print_function_free] with the async-sync-proved [Tf32MmaComposite.tc_kernel] carrying
    [tc_partials] (2-butterfly quad-leader broadcast + thread-local fold + 2-step butterfly sum via
    [NvvmShflBflyF32], zero [shfl.sync idx]). *)
Definition tmpc_cfg_of (pplan:tmp_print_plan) (header:list (nat*normalized_type)) : option Tf32MmaLayout.tcc :=
  match tmec_cfg_of (tmpp_epilogue pplan) header, tmc_binding header (tmpp_partials pplan) with
  | Some c, Some (pty, ptext) =>
      Some (Tf32MmaLayout.tc_set_part c
        (Tf32MmaLayout.mk_tc_partials (tmpp_width pplan) (tmpp_partials pplan) pty ptext))
  | _, _ => None
  end.

Definition tmpc_emit_with flags prefix (pplan:tmp_print_plan) (source:normalized_function)
    (header:list (nat*normalized_type)) (c:Tf32MmaLayout.tcc) (k:vkernel) : option string :=
  if tmc_gateb c k then
  match normalized_options (map normalized_print_binding header),
    normalized_print_types (function_parameters source),
    normalized_options (map normalized_print_declaration (map (tmp_launch_declaration pplan) (function_attributes source))) with
  | Some arguments,Some parameters,Some declarations=>
    Some (tc_native_function_text_with_workgroup false flags source arguments parameters
      (normalized_function_software_prefix source ++ prefix ++ tmc_body c k) declarations)
  | _,_,_=>None end
  else None.

Lemma tmpc_emit_with_gate : forall flags prefix pplan source header c k text,
  tmpc_emit_with flags prefix pplan source header c k=Some text -> tmc_gateb c k=true.
Proof.
  intros flags prefix pplan source header c k text Emitted;unfold tmpc_emit_with in Emitted.
  destruct (tmc_gateb c k);[reflexivity|discriminate].
Qed.

Definition tmpc_function_text origin flags prefix (pplan:tmp_print_plan) (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match tmpc_cfg_of pplan (normalized_block_arguments header) with
      | Some c=>if tmc_optinb origin c then tmpc_emit_with flags prefix pplan source (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
      | None=>None end end
  else None else None.

Definition tmpc_function_selected premises origin bits flags sites grid W prefix function : tmc_label * option string :=
  match tmp_native_plan_of premises origin bits flags sites grid W function with
  | Some pplan=>match tmpc_function_text origin flags prefix pplan function with
    | Some text=>(TmcAsyncSyncProved,Some text)
    | None=>(TmcLegacy,None) end
  | None=>(TmcLegacy,None) end.

Theorem tmpc_function_selected_proved : forall premises origin bits flags sites grid W prefix function out,
  tmpc_function_selected premises origin bits flags sites grid W prefix function=(TmcAsyncSyncProved,out) ->
  exists pplan header body c text,
    tmp_native_plan_of premises origin bits flags sites grid W function=Some pplan /\
    function_body function=NormalizedRegion header body /\
    tmpc_cfg_of pplan (normalized_block_arguments header)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\ out=Some text /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros premises origin bits flags sites grid W prefix function out Selected.
  unfold tmpc_function_selected in Selected.
  destruct (tmp_native_plan_of _ _ _ _ _ _ _ _) as [pplan|] eqn:Plan;[|discriminate].
  destruct (tmpc_function_text origin flags prefix pplan function) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-.
  unfold tmpc_function_text in Text.
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (String.eqb _ _ && normalized_symbol _ && Nat.eqb _ 0 && Nat.eqb _ 0);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (tmpc_cfg_of pplan (normalized_block_arguments header)) as [c|] eqn:Cfg;[|discriminate].
  destruct (tmc_optinb origin c);[|discriminate].
  pose proof (tmpc_emit_with_gate _ _ _ _ _ _ _ _ Text) as Gate.
  exists pplan,header,body,c,text.
  repeat split;try assumption;try reflexivity.
  - exact (proj1 (tmc_gateb_one_role c (Tf32MmaComposite.tc_kernel c) Gate bo tc)).
  - exact (proj2 (tmc_gateb_one_role c (Tf32MmaComposite.tc_kernel c) Gate bo tc)).
Qed.

Definition print_contract_bounds_module_checked_with_tf32_partials_composite premises origin bits (iw:index_width)
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema (grid:Z) (W:nat) source : tmc_label * option string :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>
    let flags:=if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters in
    if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
    if normalized_int4_module_checkedb Index64 source then
    match tmc_one_function source with
    | Some function=>let r:=tmpc_function_selected premises origin bits flags sites grid W
        (native_bound_plan_text sites++native_alignment_plan_text aligned) function in
      (fst r,print_normalized_module_scoped_packets_using_function (fun _=>snd r) source)
    | None=>(TmcLegacy,None) end
    else (TmcLegacy,None) else (TmcLegacy,None)
  | _,_=>(TmcLegacy,None) end else (TmcLegacy,None).

Theorem print_contract_bounds_module_checked_with_tf32_partials_composite_proved :
  forall premises origin bits iw include_noalias parameters schema grid W source out,
  print_contract_bounds_module_checked_with_tf32_partials_composite premises origin bits iw include_noalias parameters schema grid W source
    =(TmcAsyncSyncProved,out) ->
  exists function pplan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmpc_cfg_of pplan (normalized_block_arguments header)=Some c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros premises origin bits iw include_noalias parameters schema grid W source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_partials_composite in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  match type of Labelled with context[tmpc_function_selected ?p ?o ?b ?f ?s ?g ?w ?x function] =>
    destruct (tmpc_function_selected p o b f s g w x function) as [label r] eqn:Selected end.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (tmpc_function_selected_proved _ _ _ _ _ _ _ _ _ _ Selected)
    as (pplan & header & body & c & text & _ & Fb & Cfg & Gate & Out & Role).
  subst r;exists function,pplan,header,body,c,text.
  repeat split;try assumption;try reflexivity;apply Role.
Qed.

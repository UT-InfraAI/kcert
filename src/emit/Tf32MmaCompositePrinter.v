(** * The async-sync-proved TF32 GEMM composite in the guard-free route (KCert #1697)

    For a stage the guard-free single-pass GEMM route selects ([tmf_native_plan_of], the plan the retired
    emit/Tf32MmaGemmPremisedPrinter.v printed with [tm_print_function_free]), this printer prints the composite
    term of analyses/staged/Tf32MmaComposite.v instead, when the plan is one the composite covers
    ([tmc_cfg_of]) and the term passes its gate ([tmc_gateb]: [tc_gate], the extension's checks, plus the
    render checks of emit/AsyncKernelExtPrinter.v). The guarded and split-TF32 GEMM stages print their composites
    ([tmc_guarded_plan_of], [tmc_split_plan_of]). Every other stage keeps the selection's text, which prints no
    TF32 GEMM kernel other than these composites; a GEMM stage whose term fails its gate gets no text
    ([tmc_function_selected_legacy], #1706 Wave 1 PR F).

    The labels:
    - [TmcAsyncSyncProved]: the text is the print of a composite term that passed [tmc_gateb], so its one-role
      trace is bridge-safe and settled ([tc_gate_one_role]); the theorem covers the synchronisation of the
      cp.async ring, not the arithmetic of the kernel (docs/TRUST_BOUNDARY.md);
    - [TmcSplitTrailProved]: the text is the print of the split-TF32 composite term
      (analyses/staged/SplitTf32Composite.v) that passed [tmc_split_gateb], for a stage with a split-TF32 plan
      ([sg_native_plan_of]); its one-role trace over the two operand rings and the
      vote bank is bridge-safe and settled ([sg_gate_one_role], through [fring_items_one_role] for the vote path);
      the theorem covers the synchronisation, not the arithmetic;
    - [TmcLegacy]: the text of the selection.

    The function header, the argument attributes, the software prefix and the bound plan's assumes are the
    ones the legacy guard-free kernel printed; the body is the dynamic shared memory marker, three aligned base
    addresses (the prelude the signature [tc_sig] names) and [tc_print_body]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding FloatingBits.
From Kcert.Spec.machine Require Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm Tf32MmaGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32MmaLayout Tf32MmaComposite SplitTf32Composite.
From Kcert.Analyses.staged Require Import AsyncTrailKernel.
From Kcert.Emit Require Export Tf32MmaCompositeText.
From Kcert.Analyses.plans Require Import Tf32MmaPlan Tf32PhaseConvPlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan Tf32Dispatch AsyncKernelExtPrinter TargetMacroPrinter ContractBoundsPrinter.
Import ListNotations.
Open Scope string_scope.


(** The plan of a stage the legacy selection prints with the guarded kernel: no block-tap plan, no split request,
    no guard-free GEMM or phase plan, no phase plan, and not one of the row-run or generalized-convolution plans that
    the premised selection prints before the GEMM ([tq_premised_function_selected]). *)
Definition tmc_guarded_plan_of premises origin bits flags sites function : option tm_print_plan :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _=>None
  | None=>if t3_requestedb function then None else
    match tmf_native_plan_of premises origin bits flags sites function with
    | Some _=>None
    | None=>
      match Tf32PhaseConvPlan.tqf_native_plan_of premises origin bits flags sites function,
        Tf32PhaseConvPlan.tq_native_plan_of origin bits flags sites function with
      | None,None=>
        match Tf32MmaPlan.sg_native_plan_of origin bits flags sites function,tc_native_plan_of origin bits flags sites function,
          Tf32RowConvPlan.tr_native_plan_of premises origin bits flags sites function,
          Tf32ConvPlan.tg_premised_plan_of premises origin bits flags sites function with
        | None,None,Some _,_=>None
        | None,None,None,Some _=>None
        | _,_,_,_=>tm_native_plan_of origin bits flags sites function end
      | _,_=>None end end end.

(** Such a stage's text, from the input-range selection on, is the guarded composite's (or none): the selections
    below no longer print the legacy guarded kernel (#1706 Wave 1 PR F). *)
Theorem tmc_guarded_plan_tir : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tmc_guarded_plan_of premises origin bits flags sites function=Some plan ->
  tir_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=
  tmc_guarded_function_text origin flags prefix plan function.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan Reach.
  unfold tmc_guarded_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _);[discriminate|].
  destruct (t3_requestedb function) eqn:T3;[discriminate|].
  destruct (tmf_native_plan_of _ _ _ _ _ _) eqn:Tmf;[discriminate|].
  destruct (Tf32PhaseConvPlan.tqf_native_plan_of _ _ _ _ _ _) eqn:Tqf;[discriminate|].
  destruct (Tf32PhaseConvPlan.tq_native_plan_of _ _ _ _ _) eqn:Tq;[discriminate|].
  unfold tir_function_selected;rewrite T3,Tmf.
  unfold Tf32Dispatch.tqf_premised_function_selected;rewrite Tqf.
  unfold Tf32Dispatch.tq_premised_function_selected,Tf32Dispatch.tq_premised_function_selected_base;rewrite Tq.
  unfold Tf32Dispatch.tq_print_function_selected;rewrite Tq.
  unfold Tf32Dispatch.tq_gemm_selected.
  destruct (Tf32MmaPlan.sg_native_plan_of origin bits flags sites function);
  destruct (tc_native_plan_of origin bits flags sites function);
  destruct (Tf32RowConvPlan.tr_native_plan_of premises origin bits flags sites function);
  destruct (Tf32ConvPlan.tg_premised_plan_of premises origin bits flags sites function);
  try discriminate; rewrite Reach; reflexivity.
Qed.
Theorem tmc_guarded_plan_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tmc_guarded_plan_of premises origin bits flags sites function=Some plan ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=
  tmc_guarded_function_text origin flags prefix plan function.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan Reach.
  pose proof (tmc_guarded_plan_tir allowed _ _ _ capabilities enabled _ _ prefix _ _ Reach) as Tir.
  unfold tmc_guarded_plan_of in Reach. unfold tb_function_selected.
  destruct (tb_native_plan_of _ _ _ _ _ _);[discriminate|exact Tir].
Qed.

(** The plan of a stage the legacy selection prints with the split-TF32 kernel: the conditions of
    [tmc_guarded_plan_of], no single-pass plan, and a split plan ([sg_native_plan_of]). Such a stage's text, from the
    input-range selection on, is the split composite's or none ([tmc_split_plan_tir], #1706 Wave 1 PR F). *)
Definition tmc_split_plan_of premises origin bits flags sites function : option sg_print_plan :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _=>None
  | None=>if t3_requestedb function then None else
    match tmf_native_plan_of premises origin bits flags sites function with
    | Some _=>None
    | None=>
      match Tf32PhaseConvPlan.tqf_native_plan_of premises origin bits flags sites function,
        Tf32PhaseConvPlan.tq_native_plan_of origin bits flags sites function with
      | None,None=>
        match Tf32MmaPlan.sg_native_plan_of origin bits flags sites function,tc_native_plan_of origin bits flags sites function,
          Tf32RowConvPlan.tr_native_plan_of premises origin bits flags sites function,
          Tf32ConvPlan.tg_premised_plan_of premises origin bits flags sites function with
        | None,None,Some _,_=>None
        | None,None,None,Some _=>None
        | _,_,_,_=>match tm_native_plan_of origin bits flags sites function with
          | Some _=>None
          | None=>Tf32MmaPlan.sg_native_plan_of origin bits flags sites function end end
      | _,_=>None end end end.
Lemma tmc_split_plan_sg : forall premises origin bits flags sites function plan,
  tmc_split_plan_of premises origin bits flags sites function=Some plan ->
  Tf32MmaPlan.sg_native_plan_of origin bits flags sites function=Some plan.
Proof.
  intros premises origin bits flags sites function plan Reach;unfold tmc_split_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _);[discriminate|].
  destruct (t3_requestedb function);[discriminate|].
  destruct (tmf_native_plan_of _ _ _ _ _ _);[discriminate|].
  destruct (Tf32PhaseConvPlan.tqf_native_plan_of _ _ _ _ _ _);[discriminate|].
  destruct (Tf32PhaseConvPlan.tq_native_plan_of _ _ _ _ _);[discriminate|].
  destruct (Tf32MmaPlan.sg_native_plan_of origin bits flags sites function);
  destruct (tc_native_plan_of origin bits flags sites function);
  destruct (Tf32RowConvPlan.tr_native_plan_of premises origin bits flags sites function);
  destruct (Tf32ConvPlan.tg_premised_plan_of premises origin bits flags sites function);
  destruct (tm_native_plan_of origin bits flags sites function);
  first [discriminate|exact Reach].
Qed.
Theorem tmc_split_plan_tir : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tmc_split_plan_of premises origin bits flags sites function=Some plan ->
  tir_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=
  tmc_split_function_text origin flags prefix plan function.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan Reach.
  unfold tmc_split_plan_of in Reach.
  destruct (tb_native_plan_of _ _ _ _ _ _);[discriminate|].
  destruct (t3_requestedb function) eqn:T3;[discriminate|].
  destruct (tmf_native_plan_of _ _ _ _ _ _) eqn:Tmf;[discriminate|].
  destruct (Tf32PhaseConvPlan.tqf_native_plan_of _ _ _ _ _ _) eqn:Tqf;[discriminate|].
  destruct (Tf32PhaseConvPlan.tq_native_plan_of _ _ _ _ _) eqn:Tq;[discriminate|].
  unfold tir_function_selected;rewrite T3,Tmf.
  unfold Tf32Dispatch.tqf_premised_function_selected;rewrite Tqf.
  unfold Tf32Dispatch.tq_premised_function_selected,Tf32Dispatch.tq_premised_function_selected_base;rewrite Tq.
  unfold Tf32Dispatch.tq_print_function_selected;rewrite Tq.
  unfold Tf32Dispatch.tq_gemm_selected.
  destruct (Tf32MmaPlan.sg_native_plan_of origin bits flags sites function);
  destruct (tc_native_plan_of origin bits flags sites function);
  destruct (Tf32RowConvPlan.tr_native_plan_of premises origin bits flags sites function);
  destruct (Tf32ConvPlan.tg_premised_plan_of premises origin bits flags sites function);
  destruct (tm_native_plan_of origin bits flags sites function);
  first [discriminate|injection Reach as ->;reflexivity].
Qed.
Theorem tmc_split_plan_tb : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tmc_split_plan_of premises origin bits flags sites function=Some plan ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=
  tmc_split_function_text origin flags prefix plan function.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function plan Reach.
  pose proof (tmc_split_plan_tir allowed _ _ _ capabilities enabled _ _ prefix _ _ Reach) as Tir.
  unfold tmc_split_plan_of in Reach. unfold tb_function_selected.
  destruct (tb_native_plan_of _ _ _ _ _ _);[discriminate|exact Tir].
Qed.

(** ** The selection: the composite in place of the guard-free and guarded GEMM texts, everything else unchanged *)
Inductive tmc_label := TmcAsyncSyncProved | TmcSplitTrailProved | TmcLegacy.

(** The guarded composite where it covers the stage, otherwise [legacy]. *)
Definition tmc_guarded_selected (legacy:option string) premises origin bits flags sites prefix function : tmc_label * option string :=
  match tmc_guarded_plan_of premises origin bits flags sites function with
  | Some plan=>match tmc_guarded_function_text origin flags prefix plan function with
    | Some text=>(TmcAsyncSyncProved,Some text)
    | None=>(TmcLegacy,legacy) end
  | None=>(TmcLegacy,legacy) end.
Lemma tmc_guarded_selected_legacy : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_selected legacy premises origin bits flags sites prefix function=(TmcLegacy,out) -> out=legacy.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_selected in Selected.
  destruct (tmc_guarded_plan_of _ _ _ _ _ _);[destruct (tmc_guarded_function_text _ _ _ _ _);[discriminate|]|];
  injection Selected as <-;reflexivity.
Qed.
Lemma tmc_guarded_selected_proved : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_selected legacy premises origin bits flags sites prefix function=(TmcAsyncSyncProved,out) ->
  exists plan text,tmc_guarded_plan_of premises origin bits flags sites function=Some plan /\ out=Some text /\
    tmc_guarded_function_text origin flags prefix plan function=Some text.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_selected in Selected.
  destruct (tmc_guarded_plan_of _ _ _ _ _ _) as [plan|];[|discriminate].
  destruct (tmc_guarded_function_text _ _ _ _ _) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-. exists plan,text. split;[reflexivity|]. split;[reflexivity|exact Text].
Qed.
(** The text facts of a split composite: the stage has a split plan, [legacy] is the printed text, and the printed
    term passed its gate. No legacy printer text is involved: [legacy] equals the gated composite text. *)
Definition tmc_split_facts origin bits flags sites prefix function (legacy out:option string) :=
  exists plan header body c text,
    sg_native_plan_of origin bits flags sites function=Some plan /\
    legacy=Some text /\
    function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\
    tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\ out=Some text /\
    tmc_split_function_text origin flags prefix plan function=Some text /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Lemma tmc_split_text_facts : forall origin bits flags sites prefix function plan text legacy,
  sg_native_plan_of origin bits flags sites function=Some plan ->
  tmc_split_function_text origin flags prefix plan function=Some text -> legacy=Some text ->
  tmc_split_facts origin bits flags sites prefix function legacy (Some text).
Proof.
  intros origin bits flags sites prefix function plan text legacy Plan Text Legacy.
  pose proof Text as Body;unfold tmc_split_function_text in Body.
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (_ && _ && _ && _);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (tmc_split_cfg_of plan _) as [c|] eqn:Cfg;[|discriminate].
  destruct (tmc_split_optinb origin c);[|discriminate].
  pose proof (tmc_split_emit_with_gate _ _ _ _ _ _ _ Body) as Gate.
  exists plan,header,body,c,text.
  split;[exact Plan|]. split;[exact Legacy|]. split;[exact Fb|]. split;[exact Cfg|].
  split;[exact Gate|]. split;[reflexivity|]. split;[exact Text|].
  exact (tmc_split_gateb_one_role _ _ Gate).
Qed.

(** The choice over a selection's printed text [legacy] (the [wgmma] route, emit/WgmmaTf32CompositePrinter.v):
    dispatch on the stage's split plan ([sg_native_plan_of]); the split label where the printed text is exactly
    the plan's gate-checked composite text ([tmc_split_function_text]), [legacy] unlabelled otherwise. The comparison
    is against the proved text, not a legacy kernel's: a label is only given to a gate-checked term (#1706 Wave 1
    PR F, review 053). *)
Definition tmc_split_choice origin bits flags sites prefix function (legacy:option string) : tmc_label * option string :=
  match sg_native_plan_of origin bits flags sites function with
  | Some plan=>match tmc_split_function_text origin flags prefix plan function,legacy with
    | Some text,Some l=>if String.eqb l text then (TmcSplitTrailProved,Some text) else (TmcLegacy,legacy)
    | _,_=>(TmcLegacy,legacy) end
  | None=>(TmcLegacy,legacy) end.
Lemma tmc_split_choice_legacy : forall origin bits flags sites prefix function legacy out,
  tmc_split_choice origin bits flags sites prefix function legacy=(TmcLegacy,out) -> out=legacy.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold tmc_split_choice in Chosen.
  destruct (sg_native_plan_of _ _ _ _ _);[|injection Chosen as <-;reflexivity].
  destruct (tmc_split_function_text _ _ _ _ _) as [text|];[|injection Chosen as <-;reflexivity].
  destruct legacy as [l|];[|injection Chosen as <-;reflexivity].
  destruct (String.eqb l text);[discriminate|injection Chosen as <-;reflexivity].
Qed.
Lemma tmc_split_choice_not_async : forall origin bits flags sites prefix function legacy out,
  tmc_split_choice origin bits flags sites prefix function legacy<>(TmcAsyncSyncProved,out).
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold tmc_split_choice in Chosen.
  destruct (sg_native_plan_of _ _ _ _ _);[|discriminate].
  destruct (tmc_split_function_text _ _ _ _ _) as [text|];[|discriminate].
  destruct legacy as [l|];[|discriminate].
  destruct (String.eqb l text);discriminate.
Qed.
Lemma tmc_split_choice_proved : forall origin bits flags sites prefix function legacy out,
  tmc_split_choice origin bits flags sites prefix function legacy=(TmcSplitTrailProved,out) ->
  tmc_split_facts origin bits flags sites prefix function legacy out.
Proof.
  intros origin bits flags sites prefix function legacy out Chosen;unfold tmc_split_choice in Chosen.
  destruct (sg_native_plan_of _ _ _ _ _) as [plan|] eqn:Plan;[|discriminate].
  destruct (tmc_split_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
  destruct legacy as [l|];[|discriminate].
  destruct (String.eqb l text) eqn:Same;[|discriminate].
  apply String.eqb_eq in Same;subst l.
  injection Chosen as <-.
  exact (tmc_split_text_facts _ _ _ _ _ _ _ _ _ Plan Text eq_refl).
Qed.

(** The split composite of a stage the input-range selection prints with the split-TF32 kernel
    ([tmc_split_plan_of]); [legacy] otherwise. *)
Definition tmc_split_selected (legacy:option string) premises origin bits flags sites prefix function : tmc_label * option string :=
  match tmc_split_plan_of premises origin bits flags sites function with
  | Some plan=>match tmc_split_function_text origin flags prefix plan function with
    | Some text=>(TmcSplitTrailProved,Some text)
    | None=>(TmcLegacy,legacy) end
  | None=>(TmcLegacy,legacy) end.
Lemma tmc_split_selected_legacy : forall legacy premises origin bits flags sites prefix function out,
  tmc_split_selected legacy premises origin bits flags sites prefix function=(TmcLegacy,out) -> out=legacy.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_split_selected in Selected.
  destruct (tmc_split_plan_of _ _ _ _ _ _);[destruct (tmc_split_function_text _ _ _ _ _);[discriminate|]|];
  injection Selected as <-;reflexivity.
Qed.
Lemma tmc_split_selected_not_async : forall legacy premises origin bits flags sites prefix function out,
  tmc_split_selected legacy premises origin bits flags sites prefix function<>(TmcAsyncSyncProved,out).
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_split_selected in Selected.
  destruct (tmc_split_plan_of _ _ _ _ _ _);[destruct (tmc_split_function_text _ _ _ _ _)|];discriminate.
Qed.
Lemma tmc_split_selected_proved : forall legacy premises origin bits flags sites prefix function out,
  tmc_split_selected legacy premises origin bits flags sites prefix function=(TmcSplitTrailProved,out) ->
  exists plan text,tmc_split_plan_of premises origin bits flags sites function=Some plan /\
    tmc_split_function_text origin flags prefix plan function=Some text /\ out=Some text.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_split_selected in Selected.
  destruct (tmc_split_plan_of _ _ _ _ _ _) as [plan|];[|discriminate].
  destruct (tmc_split_function_text _ _ _ _ _) as [text|] eqn:Text;[|discriminate].
  injection Selected as <-. exists plan,text. split;[reflexivity|]. split;[exact Text|reflexivity].
Qed.

(** The guarded composite, then the split composite where the guarded one does not print. *)
Definition tmc_guarded_split (legacy:option string) premises origin bits flags sites prefix function : tmc_label * option string :=
  match tmc_guarded_selected legacy premises origin bits flags sites prefix function with
  | (TmcLegacy,_)=>tmc_split_selected legacy premises origin bits flags sites prefix function
  | r=>r end.
Lemma tmc_guarded_selected_not_split : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_selected legacy premises origin bits flags sites prefix function<>(TmcSplitTrailProved,out).
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_selected in Selected.
  destruct (tmc_guarded_plan_of _ _ _ _ _ _);[destruct (tmc_guarded_function_text _ _ _ _ _)|];discriminate.
Qed.
Lemma tmc_guarded_split_legacy : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_split legacy premises origin bits flags sites prefix function=(TmcLegacy,out) -> out=legacy.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_split in Selected.
  destruct (tmc_guarded_selected _ _ _ _ _ _ _ _) as [[| |] r];try discriminate.
  exact (tmc_split_selected_legacy _ _ _ _ _ _ _ _ _ Selected).
Qed.
Lemma tmc_guarded_split_async : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_split legacy premises origin bits flags sites prefix function=(TmcAsyncSyncProved,out) ->
  tmc_guarded_selected legacy premises origin bits flags sites prefix function=(TmcAsyncSyncProved,out).
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_split in Selected.
  destruct (tmc_guarded_selected _ _ _ _ _ _ _ _) as [[| |] r];try exact Selected.
  exfalso;exact (tmc_split_selected_not_async _ _ _ _ _ _ _ _ _ Selected).
Qed.
Lemma tmc_guarded_split_split : forall legacy premises origin bits flags sites prefix function out,
  tmc_guarded_split legacy premises origin bits flags sites prefix function=(TmcSplitTrailProved,out) ->
  exists plan text,tmc_split_plan_of premises origin bits flags sites function=Some plan /\
    tmc_split_function_text origin flags prefix plan function=Some text /\ out=Some text.
Proof.
  intros legacy premises origin bits flags sites prefix function out Selected;unfold tmc_guarded_split in Selected.
  destruct (tmc_guarded_selected _ _ _ _ _ _ _ _) as [[| |] r] eqn:Guarded.
  - discriminate.
  - exfalso;exact (tmc_guarded_selected_not_split _ _ _ _ _ _ _ _ _ Guarded).
  - exact (tmc_split_selected_proved _ _ _ _ _ _ _ _ _ Selected).
Qed.
Definition tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function
  : tmc_label * option string :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _=>(TmcLegacy,tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function)
  | None=>if t3_requestedb function
    then (TmcLegacy,tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function)
    else match tmf_native_plan_of premises origin bits flags sites function with
    | Some plan=>match tmc_function_text origin flags prefix plan function with
      | Some text=>(TmcAsyncSyncProved,Some text)
      | None=>(TmcLegacy,None) end
    | None=>tmc_guarded_split (tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function)
        premises origin bits flags sites prefix function end end.

Theorem tmc_function_selected_legacy : forall allowed premises origin bits capabilities enabled flags sites prefix function out,
  tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=(TmcLegacy,out) ->
  out=tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function out Selected.
  unfold tmc_function_selected in Selected.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tap;[injection Selected as <-;reflexivity|].
  destruct (t3_requestedb function) eqn:Requested;[injection Selected as <-;reflexivity|].
  destruct (tmf_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Plan;[|exact (tmc_guarded_split_legacy _ _ _ _ _ _ _ _ _ Selected)].
  destruct (tmc_function_text origin flags prefix plan function) eqn:Text;[discriminate|injection Selected as <-].
  unfold tb_function_selected;rewrite Tap;unfold tir_function_selected;rewrite Requested,Plan,Text;reflexivity.
Qed.

(** A composite text of a configuration [cfg] of the function's header: the gate passed, so its one-role trace is
    bridge-safe and settled. *)
Lemma tmc_text_proved : forall (cfg:list (nat*normalized_type) -> option Tf32MmaLayout.tcc) origin flags prefix function text,
  (if normalized_native_argument_mask_valid flags (function_parameters function) then
   if String.eqb (function_operation function) "gpu.func" && normalized_symbol (function_symbol function) &&
     Nat.eqb (List.length (function_private function)) 0 && Nat.eqb (List.length (function_returns function)) 0 then
     match function_body function with NormalizedRegion header _=>
       match cfg (normalized_block_arguments header) with
       | Some c=>if tmc_optinb origin c then tmc_emit_with flags prefix function (normalized_block_arguments header) c (Tf32MmaComposite.tc_kernel c) else None
       | None=>None end end
   else None else None)=Some text ->
  exists header body c,function_body function=NormalizedRegion header body /\ cfg (normalized_block_arguments header)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros cfg origin flags prefix function text Body.
  destruct (normalized_native_argument_mask_valid _ _);[|discriminate].
  destruct (_ && _ && _ && _);[|discriminate].
  destruct (function_body function) as [header body] eqn:Fb.
  destruct (cfg _) as [c|] eqn:Cfg;[|discriminate].
  destruct (tmc_optinb origin c);[|discriminate].
  pose proof (tmc_emit_with_gate _ _ _ _ _ _ _ Body) as Gate.
  exists header,body,c. split;[reflexivity|]. split;[exact Cfg|]. split;[exact Gate|].
  exact (tmc_gateb_one_role c (Tf32MmaComposite.tc_kernel c) Gate).
Qed.

Theorem tmc_function_selected_proved : forall allowed premises origin bits capabilities enabled flags sites prefix function out,
  tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=(TmcAsyncSyncProved,out) ->
  exists plan header body c text,
    (tmf_native_plan_of premises origin bits flags sites function=Some plan \/
     tmc_guarded_plan_of premises origin bits flags sites function=Some plan) /\
    function_body function=NormalizedRegion header body /\
    tmc_cfgs plan (normalized_block_arguments header) c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\ out=Some text /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function out Selected.
  unfold tmc_function_selected in Selected.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tap;[discriminate|].
  destruct (t3_requestedb function) eqn:Requested;[discriminate|].
  destruct (tmf_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Plan.
  - destruct (tmc_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
    injection Selected as <-.
    destruct (tmc_text_proved (tmc_cfg_of plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
    exists plan,header,body,c,text. split;[left;reflexivity|]. split;[exact Fb|]. split;[left;exact Cfg|].
    split;[exact Gate|]. split;[reflexivity|exact Role].
  - destruct (tmc_guarded_selected_proved _ _ _ _ _ _ _ _ _ (tmc_guarded_split_async _ _ _ _ _ _ _ _ _ Selected)) as (plan & text & Reach & Out & Text).
    destruct (tmc_text_proved (tmc_guarded_cfg plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
    exists plan,header,body,c,text. split;[right;exact Reach|]. split;[exact Fb|]. split;[right;exact Cfg|].
    split;[exact Gate|]. split;[exact Out|exact Role].
Qed.

(** A split label: the stage has a split-TF32 plan, the selection's text is the plan's split composite text, and
    its term passed its gate, so its one-role trace is bridge-safe and settled. *)
Theorem tmc_function_selected_split : forall allowed premises origin bits capabilities enabled flags sites prefix function out,
  tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=(TmcSplitTrailProved,out) ->
  tmc_split_facts origin bits flags sites prefix function
    (tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function) out.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix function out Selected.
  unfold tmc_function_selected in Selected.
  destruct (tb_native_plan_of _ _ _ _ _ _) eqn:Tap;[discriminate|].
  destruct (t3_requestedb function) eqn:Requested;[discriminate|].
  destruct (tmf_native_plan_of _ _ _ _ _ _) as [plan|] eqn:Plan.
  - destruct (tmc_function_text _ _ _ _ _);discriminate.
  - destruct (tmc_guarded_split_split _ _ _ _ _ _ _ _ _ Selected) as (splan & text & Reach & Text & ->).
    exact (tmc_split_text_facts _ _ _ _ _ _ _ _ _ (tmc_split_plan_sg _ _ _ _ _ _ _ Reach) Text
      (eq_trans (tmc_split_plan_tb allowed _ _ _ capabilities enabled _ _ prefix _ _ Reach) Text)).
Qed.

(** ** The module: one selection for its one function *)
Definition tmc_one_function source : option normalized_function :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function | _=>None end
  | _=>None end.
Definition tmc_module_labelled allowed premises origin bits capabilities enabled flags sites prefix source
  : tmc_label * option string :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  match tmc_one_function source with
  | Some function=>let r:=tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function in
    (fst r,print_normalized_module_scoped_packets_using_function (fun _=>snd r) source)
  | None=>(TmcLegacy,print_normalized_module_scoped_packets_using_function
      (tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix) source) end
  else (TmcLegacy,None) else (TmcLegacy,None).

(** The module printer renders only the one function of a module of one GPU module of one function. *)
Lemma tmc_module_render_one : forall source function (r:option string) (render:normalized_function->option string),
  tmc_one_function source=Some function -> render function=r ->
  print_normalized_module_scoped_packets_using_function (fun _=>r) source=
  print_normalized_module_scoped_packets_using_function render source.
Proof.
  intros source function r render One Render.
  unfold tmc_one_function in One.
  destruct (module_items source) as [|[|gpu|] [|]] eqn:Items;try discriminate.
  destruct (gpu_module_functions gpu) as [|f [|]] eqn:Functions;try discriminate.
  injection One as ->.
  unfold print_normalized_module_scoped_packets_using_function.
  destruct (decode_normalized_module Index64 source);[|reflexivity].
  destruct (_ && _);[|reflexivity]. destruct (normalized_packet_scopes_check _);[|reflexivity].
  rewrite Items. destruct (module_symbol source);[reflexivity|].
  destruct (module_attributes source) as [|[key []] [|]];try reflexivity.
  destruct (_ && _ && _);[|reflexivity]. rewrite Functions,Render. reflexivity.
Qed.

(** A refused function refuses its module. *)
Lemma tmc_module_render_none : forall source,
  print_normalized_module_scoped_packets_using_function (fun _=>None) source=None.
Proof.
  intros source;unfold print_normalized_module_scoped_packets_using_function.
  destruct (decode_normalized_module Index64 source);[|reflexivity].
  destruct (_ && _);[|reflexivity]. destruct (normalized_packet_scopes_check _);[|reflexivity].
  destruct (module_symbol source);[reflexivity|].
  destruct (module_attributes source) as [|[key []] [|]];try reflexivity;
  destruct (module_items source) as [|[|gpu|] [|]];try reflexivity.
  destruct (_ && _ && _);[|reflexivity]. destruct (gpu_module_functions gpu) as [|f [|]];reflexivity.
Qed.

(** A legacy label prints the block-tap module of emit/Tf32PhaseBlockTapPrinter.v, the text the route
    printed before the composite. *)
Theorem tmc_module_labelled_legacy : forall allowed premises origin bits capabilities enabled flags sites prefix source out,
  tmc_module_labelled allowed premises origin bits capabilities enabled flags sites prefix source=(TmcLegacy,out) ->
  out=print_normalized_module_with_tf32_blocktap allowed premises origin bits capabilities enabled flags sites prefix source.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix source out Labelled.
  unfold tmc_module_labelled in Labelled;unfold print_normalized_module_with_tf32_blocktap.
  destruct (normalized_distinct_naturalsb _);[|injection Labelled as <-;reflexivity].
  destruct (normalized_int4_module_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (tmc_one_function source) as [function|] eqn:One;[|injection Labelled as <-;reflexivity].
  destruct (tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  apply tmc_module_render_one with (function:=function);[exact One|].
  symmetry;exact (tmc_function_selected_legacy _ _ _ _ _ _ _ _ _ _ _ Selected).
Qed.

(** A proved label prints the module around the composite text of its one function. *)
Theorem tmc_module_labelled_proved : forall allowed premises origin bits capabilities enabled flags sites prefix source out,
  tmc_module_labelled allowed premises origin bits capabilities enabled flags sites prefix source=(TmcAsyncSyncProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function=(TmcAsyncSyncProved,Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix source out Labelled.
  unfold tmc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (tmc_function_selected_proved _ _ _ _ _ _ _ _ _ _ _ Selected) as (plan & header & body & c & text & _ & _ & _ & _ & Out & _).
  subst r;exists function,text;repeat split;assumption.
Qed.

(** A split label prints the module around the split composite text of its one function. *)
Theorem tmc_module_labelled_split : forall allowed premises origin bits capabilities enabled flags sites prefix source out,
  tmc_module_labelled allowed premises origin bits capabilities enabled flags sites prefix source=(TmcSplitTrailProved,out) ->
  exists function text,tmc_one_function source=Some function /\
    tmc_split_facts origin bits flags sites prefix function
      (tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function) (Some text) /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source.
Proof.
  intros allowed premises origin bits capabilities enabled flags sites prefix source out Labelled.
  unfold tmc_module_labelled in Labelled.
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  destruct (tmc_function_selected allowed premises origin bits capabilities enabled flags sites prefix function) as [label r] eqn:Selected.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  pose proof (tmc_function_selected_split _ _ _ _ _ _ _ _ _ _ _ Selected) as Facts.
  destruct Facts as [plan [header [body [c [text Rest]]]]].
  pose proof Rest as [_ [_ [_ [_ [_ [Out _]]]]]]. subst r.
  exists function,text;split;[reflexivity|split;[|reflexivity]].
  exists plan,header,body,c,text;exact Rest.
Qed.

(** ** The contract route: [print_contract_bounds_module_checked_with_tf32_blocktap] with the composite *)
Definition print_contract_bounds_module_checked_with_tf32_composite allowed (premises:list value_premise) origin bits capabilities
  floating iw (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source : tmc_label * option string :=
  match premises with
  | []=>(TmcLegacy,print_contract_bounds_module_checked_with_tf32_blocktap allowed [] origin bits capabilities floating iw
      include_noalias parameters schema source)
  | _=>
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>tmc_module_labelled allowed premises origin bits capabilities
    (selected_macro_arithmetic floating)
    (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
    sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>(TmcLegacy,None) end else (TmcLegacy,None) end.

Theorem print_contract_bounds_module_checked_with_tf32_composite_legacy :
  forall allowed premises origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_composite allowed premises origin bits capabilities floating iw include_noalias
    parameters schema source=(TmcLegacy,out) ->
  out=print_contract_bounds_module_checked_with_tf32_blocktap allowed premises origin bits capabilities floating iw include_noalias
    parameters schema source.
Proof.
  intros allowed premises origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_composite in Labelled;unfold print_contract_bounds_module_checked_with_tf32_blocktap.
  destruct premises as [|premise rest];[injection Labelled as <-;reflexivity|].
  destruct (cache_module_contract_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|injection Labelled as <-;reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|injection Labelled as <-;reflexivity].
  exact (tmc_module_labelled_legacy _ _ _ _ _ _ _ _ _ _ _ Labelled).
Qed.

(** A proved label: the module prints around the composite text of its one function, whose term passed the gate,
    so its one-role trace is bridge-safe and settled. *)
Theorem print_contract_bounds_module_checked_with_tf32_composite_proved :
  forall allowed premises origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_composite allowed premises origin bits capabilities floating iw include_noalias
    parameters schema source=(TmcAsyncSyncProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_cfgs plan (normalized_block_arguments header) c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros allowed premises origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_composite in Labelled.
  destruct premises as [|premise rest];[discriminate|].
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (tmc_module_labelled_proved _ _ _ _ _ _ _ _ _ _ _ Labelled) as [function [text [One [Selected Out]]]].
  destruct (tmc_function_selected_proved _ _ _ _ _ _ _ _ _ _ _ Selected)
    as (plan & header & body & c & text' & _ & Fb & Cfg & Gate & Same & Role).
  injection Same as <-.
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

(** A split label: the module prints around the split composite text of its one function. *)
Theorem print_contract_bounds_module_checked_with_tf32_composite_split :
  forall allowed premises origin bits capabilities floating iw include_noalias parameters schema source out,
  print_contract_bounds_module_checked_with_tf32_composite allowed premises origin bits capabilities floating iw include_noalias
    parameters schema source=(TmcSplitTrailProved,out) ->
  exists function plan header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmc_split_cfg_of plan (normalized_block_arguments header)=Some c /\
    tmc_split_gateb c (SplitTf32Composite.sg_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    tmc_split_one_role (SplitTf32Composite.sg_kernel c).
Proof.
  intros allowed premises origin bits capabilities floating iw include_noalias parameters schema source out Labelled.
  unfold print_contract_bounds_module_checked_with_tf32_composite in Labelled.
  destruct premises as [|premise rest];[discriminate|].
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (tmc_module_labelled_split _ _ _ _ _ _ _ _ _ _ _ Labelled)
    as [function [text [One [[plan [header [body [c [text' [_ [_ [Fb [Cfg [Gate [Same [_ Role]]]]]]]]]]]] Out]]]].
  exists function,plan,header,body,c,text.
  split;[exact One|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[exact Out|]. exact Role.
Qed.

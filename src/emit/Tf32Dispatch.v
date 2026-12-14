(** * Zero-synchronization TF32 route dispatchers (#1706 Wave 2).

    Replaces the retired legacy TF32 convolution / phase / block-tap / split /
    row-run dispatchers. Wave 1 GEMM plans emit their proved composites
    ([Tf32MmaCompositeText]); every retired Wave 2 plan is refused ([None]) so
    the composite emitters in front never fall back to legacy text; every other
    stage falls through to [wf_print_function] (TargetMacroPrinter).
    This module prints no synchronization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.plans Require Import Tf32MmaPlan Tf32PhaseConvPlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32MmaCompositeText Tf32ConvPlan.
Import ListNotations.

(** Non-premised TF32 route fallback (replaces [tg_print_function_selected] /
    [tq_print_function_selected]): Wave 1 composites print; Wave 2 convolution
    and phase plans are refused; every other stage falls through to
    [wf_print_function]. *)
Definition tg_print_function_selected origin bits capabilities enabled flags sites prefix function :=
  match tc_native_plan_of origin bits flags sites function with
  | Some _ => None
  | None =>
    match tg_native_plan_of origin bits flags sites function with
    | Some _ => None
    | None =>
      match tp_native_plan_of origin bits flags sites function with
      | Some _ => None
      | None => wf_print_function origin bits capabilities enabled flags sites prefix function
      end
    end
  end.

Definition tq_gemm_selected origin bits capabilities enabled flags sites prefix function :=
  match tm_native_plan_of origin bits flags sites function with
  | Some plan => tmc_guarded_function_text origin flags prefix plan function
  | None =>
    match sg_native_plan_of origin bits flags sites function with
    | Some plan => tmc_split_function_text origin flags prefix plan function
    | None => tg_print_function_selected origin bits capabilities enabled flags sites prefix function
    end
  end.

Definition tq_print_function_selected origin bits capabilities enabled flags sites prefix function :=
  match tq_native_plan_of origin bits flags sites function with
  | Some _ => None
  | None => tq_gemm_selected origin bits capabilities enabled flags sites prefix function
  end.

Definition print_normalized_module_with_tf32_phase origin bits capabilities enabled flags sites prefix source :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  print_normalized_module_scoped_packets_using_function
    (tq_print_function_selected origin bits capabilities enabled flags sites prefix) source else None else None.

Definition print_contract_bounds_module_checked_with_tf32_phase origin bits capabilities floating iw (include_noalias:bool)
  (parameters:list (nat*runtime_type)) schema source :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>print_normalized_module_with_tf32_phase origin bits capabilities (selected_macro_arithmetic floating)
    (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
    sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>None end else None.

(** Premised TF32 input-range route fallback (replaces [tb_function_selected] /
    [tir_function_selected]): Wave 1 guard-free, guarded, and split composites
    print; every retired Wave 2 plan (block-tap, split-conv, phase, row-run,
    premised/guarded/prerounded conv, Conv1d) is refused; every other stage
    falls through to [wf_print_function]. *)
Definition tq_premised_function_selected_base premises origin bits capabilities enabled flags sites prefix function :=
  match tq_native_plan_of origin bits flags sites function,sg_native_plan_of origin bits flags sites function,
    tc_native_plan_of origin bits flags sites function,tg_premised_plan_of premises origin bits flags sites function with
  | None,None,None,Some _ => None
  | _,_,_,_ => tq_print_function_selected origin bits capabilities enabled flags sites prefix function
  end.

Definition tq_premised_function_selected premises origin bits capabilities enabled flags sites prefix function :=
  match tq_native_plan_of origin bits flags sites function,sg_native_plan_of origin bits flags sites function,
    tc_native_plan_of origin bits flags sites function,tr_native_plan_of premises origin bits flags sites function with
  | None,None,None,Some _ => None
  | _,_,_,_ => tq_premised_function_selected_base premises origin bits capabilities enabled flags sites prefix function
  end.

Definition tqf_premised_function_selected premises origin bits capabilities enabled flags sites prefix function :=
  match tqf_native_plan_of premises origin bits flags sites function with
  | Some _ => None
  | None => tq_premised_function_selected premises origin bits capabilities enabled flags sites prefix function
  end.

Definition tir_function_selected (allowed:bool) premises origin bits capabilities enabled flags sites prefix function :=
  if t3_requestedb function then None
  else match tmf_native_plan_of premises origin bits flags sites function with
  | Some plan => tmc_function_text origin flags prefix plan function
  | None => tqf_premised_function_selected premises origin bits capabilities enabled flags sites prefix function
  end.

Definition tb_function_selected (allowed:bool) premises origin bits capabilities enabled flags sites prefix function :=
  match tb_native_plan_of premises origin bits flags sites function with
  | Some _ => None
  | None => tir_function_selected allowed premises origin bits capabilities enabled flags sites prefix function
  end.

Definition print_normalized_module_with_tf32_blocktap allowed premises origin bits capabilities enabled flags sites prefix source :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  print_normalized_module_scoped_packets_using_function
    (tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix) source else None else None.

Definition print_contract_bounds_module_checked_with_tf32_blocktap allowed (premises:list value_premise) origin bits capabilities floating iw
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source :=
  match premises with
  | [] =>
    if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
    | Some sites,Some aligned=>print_normalized_module_with_tf32_blocktap allowed [] origin bits capabilities
      (selected_macro_arithmetic floating)
      (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
      sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
    | _,_=>None end else None
  | _ =>
    if cache_module_contract_checkedb schema source then
    match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
    | Some sites,Some aligned=>print_normalized_module_with_tf32_blocktap allowed premises origin bits capabilities
      (selected_macro_arithmetic floating)
      (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
      sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
    | _,_=>None end else None
  end.

(** ** Refusal theorems for the retired Wave 2 plans *)
Theorem tq_print_selected_refuses_phase : forall origin bits capabilities enabled flags sites prefix function plan,
  tq_native_plan_of origin bits flags sites function = Some plan ->
  tq_print_function_selected origin bits capabilities enabled flags sites prefix function = None.
Proof. intros; unfold tq_print_function_selected; rewrite H; reflexivity. Qed.

Theorem tg_print_selected_refuses_wave2 : forall origin bits capabilities enabled flags sites prefix function,
  (tc_native_plan_of origin bits flags sites function <> None \/
   tg_native_plan_of origin bits flags sites function <> None \/
   tp_native_plan_of origin bits flags sites function <> None) ->
  tg_print_function_selected origin bits capabilities enabled flags sites prefix function = None.
Proof.
  intros origin bits capabilities enabled flags sites prefix function H.
  unfold tg_print_function_selected.
  destruct (tc_native_plan_of _ _ _ _ _); [reflexivity |].
  destruct (tg_native_plan_of _ _ _ _ _); [reflexivity |].
  destruct (tp_native_plan_of _ _ _ _ _); [reflexivity |].
  destruct H as [H | [H | H]]; contradiction.
Qed.

Theorem tb_function_selected_refuses_blocktap : forall allowed premises origin bits capabilities enabled flags sites prefix function plan,
  tb_native_plan_of premises origin bits flags sites function = Some plan ->
  tb_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof. intros; unfold tb_function_selected; rewrite H; reflexivity. Qed.

Theorem tir_function_selected_refuses_split3 : forall allowed premises origin bits capabilities enabled flags sites prefix function,
  t3_requestedb function = true ->
  tir_function_selected allowed premises origin bits capabilities enabled flags sites prefix function = None.
Proof. intros; unfold tir_function_selected; rewrite H; reflexivity. Qed.

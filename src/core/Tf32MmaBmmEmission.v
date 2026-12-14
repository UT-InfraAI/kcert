(** The assurance label of the [contraction.tf32_mma_bmm] launch (#1706 Wave 1, review 055).

    A bound batched product ([bmm_bind], core/Tf32MmaBmm.v) prints [bmm_native] of its plan: the module around the
    plan's composite body (emit/Tf32MmaCompositeText.v). [bmm_labelled_native] dispatches on that plan's composite
    ([bmm_composite], the gate-checked print of [tmc_bmm_body]) and returns [BmmAsyncSyncProved] only when the printed
    text equals the module around that composite text; otherwise the printed text, labelled [BmmLegacy]. No legacy
    kernel's text is compared (review 053). The text is [bmm_native] in either case ([bmm_labelled_native_text]).

    [bmm_emit_bmm_proved]: a proved label prints the module around the print of a composite term that passed
    [tmc_gateb], whose one-role trace is bridge-safe and settled, as for the other composite routes
    (core/Tf32MmaCompositeEmission.v, core/WgmmaTf32CompositeEmission.v). [bmm_bind_emit_bmm_proved] states the same
    for the binding of a pipeline stage. The arithmetic is the legacy kernel's; the theorem covers the cp.async ring
    and, for the guarded kernel, the block vote and the exact fallback. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Tf32MmaLayout Tf32MmaComposite.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan Tf32MmaCompositeText.
From Kcert.Framework Require Import SourceApi SourcePass SourcePipeline.
From Kcert.Core Require Import Tf32MmaBmm.
Import ListNotations.
Open Scope string_scope.

(** The module of [bmm_native] around a given body. *)
Definition bmm_module plan (body:string) : string := let p:=bmp_print plan in
  "module {" ++ normalized_newline ++ "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @" ++ bmm_entry ++ "(" ++ normalized_join ", " (bmm_arguments plan) ++ ") kernel attributes {" ++
  "known_block_size = array<i32: " ++ tc_nat (bmm_threads plan) ++ ", 1, 1>, known_grid_size = array<i32: " ++ tc_nat (tmp_grid p) ++
  ", 1, 1>} {" ++ normalized_newline ++ body ++
  "    }" ++ normalized_newline ++ "  }" ++ normalized_newline ++ "}" ++ normalized_newline.
Lemma bmm_native_module : forall plan, bmm_native plan=bmm_module plan (bmm_body plan).
Proof. reflexivity. Qed.

Inductive bmm_label := BmmAsyncSyncProved | BmmLegacy.
(** The choice over a printed text: the proved label where it is the module around the plan's composite. *)
Definition bmm_choice plan (printed:string) : bmm_label * string :=
  match bmm_composite plan with
  | Some body=>let text:=bmm_module plan body in
    if String.eqb printed text then (BmmAsyncSyncProved,text) else (BmmLegacy,printed)
  | None=>(BmmLegacy,printed) end.
(** The label and text of a bound launch. *)
Definition bmm_labelled_native (binding:bmm_binding) : bmm_label * string :=
  let plan:=bmb_plan binding in bmm_choice plan (bmm_native plan).

Lemma bmm_choice_text : forall plan printed, snd (bmm_choice plan printed)=printed.
Proof.
  intros plan printed;unfold bmm_choice.
  destruct (bmm_composite plan) as [body|];[|reflexivity].
  destruct (String.eqb printed _) eqn:Same;[apply String.eqb_eq in Same;exact (eq_sym Same)|reflexivity].
Qed.
(** The label never changes the text. *)
Theorem bmm_labelled_native_text : forall binding, snd (bmm_labelled_native binding)=bmm_native (bmb_plan binding).
Proof. intros binding;exact (bmm_choice_text _ _). Qed.

(** A proved label: the text is the module around the print of the plan's composite term, which passed its gate, so
    its one-role trace is bridge-safe and settled. *)
Theorem bmm_emit_bmm_proved : forall binding out,
  bmm_labelled_native binding=(BmmAsyncSyncProved,out) ->
  let plan:=bmb_plan binding in
  exists c, tmc_bmm_cfg (negb (bmp_free plan)) (bmp_print plan)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=bmm_module plan (tmc_bmm_sizes (bmp_print plan) ++ tmc_body c (Tf32MmaComposite.tc_kernel c)) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros binding out Labelled plan;unfold bmm_labelled_native,bmm_choice in Labelled;fold plan in Labelled.
  destruct (bmm_composite plan) as [body|] eqn:Body;[|discriminate].
  destruct (String.eqb _ _);[|discriminate].
  injection Labelled as <-.
  destruct (tmc_bmm_body_proved _ _ _ _ Body) as (c & Cfg & Gate & Text & Role).
  exists c;split;[exact Cfg|];split;[exact Gate|];split;[rewrite Text;reflexivity|exact Role].
Qed.

(** Every bound launch is labelled proved: [bmm_bind] binds only a plan the composite accepts. *)
Theorem bmm_bind_labelled_proved : forall target component powers normals free schedule grid binding,
  bmm_bind target component powers normals free schedule grid=Some binding ->
  bmm_labelled_native binding=(BmmAsyncSyncProved,bmm_native (bmb_plan binding)).
Proof.
  intros target component powers normals free schedule grid binding Bind.
  destruct (bmm_bind_sound _ _ _ _ _ _ _ _ Bind) as (_ & _ & _ & Ok & _).
  unfold bmm_labelled_native,bmm_choice;rewrite bmm_native_module;unfold bmm_body.
  unfold bmm_composite_okb in Ok;destruct (bmm_composite (bmb_plan binding)) as [body|];[|discriminate].
  rewrite String.eqb_refl;reflexivity.
Qed.

(** The binding of a pipeline stage: its plan is the stage's [bmm_plan_of] plan, and a proved label prints the module
    around that plan's gate-checked composite (the theorem the public label cites). *)
Theorem bmm_bind_emit_bmm_proved : forall target component powers normals free schedule grid binding out,
  bmm_bind target component powers normals free schedule grid=Some binding ->
  bmm_labelled_native binding=(BmmAsyncSyncProved,out) ->
  let session:=pipeline_session _ component in let plan:=bmb_plan binding in
  bmm_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan /\
  exists c, tmc_bmm_cfg (negb (bmp_free plan)) (bmp_print plan)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=bmm_module plan (tmc_bmm_sizes (bmp_print plan) ++ tmc_body c (Tf32MmaComposite.tc_kernel c)) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros target component powers normals free schedule grid binding out Bind Labelled session plan.
  destruct (bmm_bind_sound _ _ _ _ _ _ _ _ Bind) as (_ & Plan & _).
  split;[exact Plan|exact (bmm_emit_bmm_proved _ _ Labelled)].
Qed.

Theorem bmm_bind_pred_labelled_proved : forall target component powers normals free schedule grid binding,
  bmm_bind_pred target component powers normals free schedule grid=Some binding ->
  bmm_labelled_native binding=(BmmAsyncSyncProved,bmm_native (bmb_plan binding)).
Proof.
  intros target component powers normals free schedule grid binding Bind.
  destruct (bmm_bind_pred_sound _ _ _ _ _ _ _ _ Bind) as (_ & _ & _ & Ok & _).
  unfold bmm_labelled_native,bmm_choice;rewrite bmm_native_module;unfold bmm_body.
  unfold bmm_composite_okb in Ok;destruct (bmm_composite (bmb_plan binding)) as [body|];[|discriminate].
  rewrite String.eqb_refl;reflexivity.
Qed.

Theorem bmm_bind_pred_emit_bmm_proved : forall target component powers normals free schedule grid binding out,
  bmm_bind_pred target component powers normals free schedule grid=Some binding ->
  bmm_labelled_native binding=(BmmAsyncSyncProved,out) ->
  let session:=pipeline_session _ component in let plan:=bmb_plan binding in
  bmm_pred_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan /\
  exists c, tmc_bmm_cfg (negb (bmp_free plan)) (bmp_print plan)=Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=bmm_module plan (tmc_bmm_sizes (bmp_print plan) ++ tmc_body c (Tf32MmaComposite.tc_kernel c)) /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros target component powers normals free schedule grid binding out Bind Labelled session plan.
  destruct (bmm_bind_pred_sound _ _ _ _ _ _ _ _ Bind) as (_ & Plan & _).
  split;[exact Plan|exact (bmm_emit_bmm_proved _ _ Labelled)].
Qed.

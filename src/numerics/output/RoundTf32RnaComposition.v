(** * [tf32-rna/v1] composed with [a100-tf32-mma/v1] (#1618).

    The [round_tf32_rna] step makes the rounded GEMM stage ([GtTf32] body) the session's admitted original, so the
    native TF32 refinement ([source_api_tf32_mma_gemm_refinement_at]) applies to it unchanged: every native output
    word is within [tm_output_budget_at] of the rounded source word. [rna_gemm_output] relates the rounded source word
    to the strict FP32 source word ([GtFma] body) within [rna_gemm_budget] under the TF32 input-range premise and
    [kact <= 2^16]. This file chains the two: every native output word is within
    [rna_gemm_budget + max 0 tm_output_budget_at] FP32 units of the strict FP32 source word
    ([floating_budget_equiv], additive as in [numerical_stage_refines_trans]). *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget.
From Kcert.Spec.machine Require Import I32Subgroup Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics Tf32RnaChainRounding.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPremiseRange.
From Kcert.Numerics.output Require Import Tf32MmaGemmNativeRefinement.
From Kcert.Forms.round_tf32_rna Require Import Output.
Open Scope Z_scope.

(** One word: a budgeted step followed by a native-related step. *)
Lemma rna_compose_word : forall first second x y z,
  floating_budget_equiv Binary32 first x y -> tc_output_related second y z ->
  floating_budget_equiv Binary32 (first+Z.max 0 second) x z.
Proof.
  intros first second x y z Hxy Hyz.
  destruct Hyz as [->|[us [un [Us [Un Hd]]]]].
  - eapply floating_budget_monotone;[|exact Hxy];lia.
  - apply floating_budget_trans with (y:=y);[exact Hxy|].
    destruct Hxy as [_ [_ [Vy _]]].
    split;[lia|]. split;[exact Vy|]. split;[eapply finite_units_valid;exact Un|].
    right;exists us,un;split;[exact Us|split;[exact Un|lia]].
Qed.

(** The composed per-output budget in FP32 units. *)
Definition rna_tf32_mma_budget params s A B kact r c :=
  rna_gemm_budget s A B kact r c+Z.max 0 (tm_output_budget_at params (rna_shape_with s GtTf32) A B kact r c).

(** Every native output word of the rounded stage is within the composed budget of the strict FP32 source word. *)
Theorem rna_tf32_mma_outputs : forall params s A B rows kact state,
  tm_words_in_range A -> tm_words_in_range B -> (kact<=rna_premised_steps)%nat ->
  tm_outputs_related_at params (rna_shape_with s GtTf32) A B rows kact state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    floating_budget_equiv Binary32 (rna_tf32_mma_budget params s A B kact r c)
      (gt_output (rna_shape_with s GtFma) A B kact r c) v.
Proof.
  intros params s A B rows kact state Ar Br Steps Related idx Idx r c.
  destruct (Related idx Idx) as [v [Log Native]].
  exists v;split;[exact Log|].
  apply rna_compose_word with (y:=gt_output (rna_shape_with s GtTf32) A B kact r c);
    [apply rna_gemm_output;assumption|exact Native].
Qed.

(** The A100 instance. *)
Theorem rna_a100_tf32_mma_outputs : forall s A B rows kact state,
  tm_words_in_range A -> tm_words_in_range B -> (kact<=rna_premised_steps)%nat ->
  tm_outputs_related (rna_shape_with s GtTf32) A B rows kact state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    floating_budget_equiv Binary32 (rna_tf32_mma_budget a100_mma_tf32_envelope_parameters s A B kact r c)
      (gt_output (rna_shape_with s GtFma) A B kact r c) v.
Proof.
  intros s A B rows kact state Ar Br Steps Related.
  apply rna_tf32_mma_outputs;[exact Ar|exact Br|exact Steps|].
  apply tm_outputs_related_profile;exact Related.
Qed.

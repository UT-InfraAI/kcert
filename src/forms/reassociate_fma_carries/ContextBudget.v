(** * The selected per-output limit of the FMA context is the proved chain limit.
    For a slot with observed operands [terms], the [fp32-reassociated-fma/v1]
    recipe selects [reassociated_fma_output_budget] of their count and norm
    when every operand is finite, and 0 otherwise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext
  NumericalBudgetRecipe GuardedFP16ExecutionAssembly.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer Context Initialization.
Import ListNotations.
Open Scope Z_scope.

Lemma reassociated_limit_is_profile : forall count norm,
  reassociated_fma_limit count norm=profile_output_budget DotFP32Reassociated count norm.
Proof. intros [|count] norm;reflexivity. Qed.

Theorem fma_context_budget : forall target (session:source_session target) bound policy
  (initialized:compiled_fma_initialization target session bound policy) input slot,
  let terms:=fma_slot_terms target session (fma_initialized_shape initialized) input slot in
  original_selected_limit_budget (initialized_fma_context initialized) input slot=
    if terms_finiteb terms then reassociated_fma_limit (length terms) (term_units_norm terms) else 0.
Proof.
  intros target session bound policy initialized input slot terms.
  unfold original_selected_limit_budget,source_context_limit.
  rewrite (fma_initialized_profile initialized).
  cbn [initialized_fma_context fma_numerical_context source_context_descriptor source_context_of source_context_limit_recipe
    fma_context_descriptor context_descriptor_finite_path context_descriptor_dot_path].
  unfold numerical_recipe_value,fma_context_of,fma_recipe_context;cbn [evaluate_numerical_recipe recipe_context_guards recipe_context_dots].
  fold terms.
  destruct (terms_finiteb terms) eqn:Finite;cbn.
  - assert (Norm:0<=term_units_norm terms) by (unfold term_units_norm;apply reduction_terms_norm_nonnegative).
    destruct (0<=?term_units_norm terms) eqn:Check;[|apply Z.leb_gt in Check;lia].
    rewrite reassociated_limit_is_profile;reflexivity.
  - reflexivity.
Qed.

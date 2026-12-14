From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding SequenceAdmission.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass NumericalSourcePass.
From Kcert.Analyses Require Import admission.ValueRegionAdmission.
From Kcert.Framework Require Import NumericalBudgetRecipe.
Import ListNotations.
Open Scope Z_scope.

Definition recipe_test_context source :=
  {|recipe_context_source:=source;
    recipe_context_dots:=[([3%nat],(16%nat,2^48));([4%nat],(0%nat,0));([5%nat],(2%nat,-1))];
    recipe_context_guards:=[([1%nat],true);([2%nat],false)]|}.
Example recipe_zero_is_data : forall source,
  evaluate_numerical_recipe RecipeZero (recipe_test_context source)=Some 0.
Proof. reflexivity. Qed.
Example recipe_rounded_half_budget : forall source,
  evaluate_numerical_recipe (RecipeRoundedDot DotFP16 [3%nat]) (recipe_test_context source)=Some 148027.
Proof. intros;vm_compute;reflexivity. Qed.
Example recipe_sum_is_exact : forall source,
  evaluate_numerical_recipe
    (RecipeAdd (RecipeRoundedDot DotFP16 [3%nat]) (RecipeRoundedDot DotFP16 [3%nat]))
    (recipe_test_context source)=Some 296054.
Proof. intros;vm_compute;reflexivity. Qed.
Example recipe_empty_fold_is_zero : forall source,
  evaluate_numerical_recipe (RecipeRoundedDot DotFP16 [4%nat]) (recipe_test_context source)=Some 0.
Proof. reflexivity. Qed.
Example recipe_missing_dot_fails : forall source,
  evaluate_numerical_recipe (RecipeRoundedDot DotFP16 [99%nat]) (recipe_test_context source)=None.
Proof. reflexivity. Qed.
Example recipe_negative_norm_fails : forall source,
  evaluate_numerical_recipe (RecipeRoundedDot DotFP16 [5%nat]) (recipe_test_context source)=None.
Proof. reflexivity. Qed.
Example recipe_missing_guard_fails : forall source,
  evaluate_numerical_recipe (RecipeGuarded [99%nat] RecipeZero RecipeZero) (recipe_test_context source)=None.
Proof. reflexivity. Qed.
Example recipe_guard_true_uses_yes : forall source,
  evaluate_numerical_recipe (RecipeGuarded [1%nat] (RecipeRoundedDot DotFP16 [3%nat]) RecipeZero)
    (recipe_test_context source)=Some 148027.
Proof. intros;vm_compute;reflexivity. Qed.
Example recipe_guard_false_uses_exact_fallback : forall source,
  evaluate_numerical_recipe (RecipeGuarded [2%nat] (RecipeRoundedDot DotFP16 [99%nat]) RecipeZero)
    (recipe_test_context source)=Some 0.
Proof. reflexivity. Qed.
Example recipe_guard_true_requires_defined_selected_branch : forall source,
  evaluate_numerical_recipe (RecipeGuarded [1%nat] (RecipeRoundedDot DotFP16 [99%nat]) RecipeZero)
    (recipe_test_context source)=None.
Proof. reflexivity. Qed.
Example recipe_guard_ignores_undefined_unselected_branch : forall source,
  evaluate_numerical_recipe (RecipeGuarded [1%nat] RecipeZero (RecipeRoundedDot DotFP16 [99%nat]))
    (recipe_test_context source)=Some 0.
Proof. reflexivity. Qed.
Example recipe_add_does_not_hide_missing_branch : forall source,
  evaluate_numerical_recipe (RecipeAdd RecipeZero (RecipeRoundedDot DotFP16 [99%nat]))
    (recipe_test_context source)=None.
Proof. reflexivity. Qed.
Example recipe_context_is_bound_to_original_source : forall source input slot,
  source_indexed_recipe_context source (fun _ _ _ _=>True) input slot (recipe_test_context source).
Proof. intros;split;[reflexivity|exact I]. Qed.
Example recipe_foreign_source_is_rejected : forall first second meaning input slot,
  first<>second ->
  ~source_indexed_recipe_context first meaning input slot (recipe_test_context second).
Proof. intros first second meaning input slot Different [Source _];apply Different;symmetry;exact Source. Qed.

(** Existing typed scalar binding supports more than one loop carry. The public
    scalar carry interface retains this order in conversion and emission. *)
Example typed_admission_binds_half_and_boolean_carries :
  admission_bind_typed [] [1%nat;2%nat] [FloatingType Binary16;ScalarType (Integer W1)]=
  Some [(2%nat,AdmissionScalar (Integer W1));(1%nat,AdmissionFloating Binary16)].
Proof. reflexivity. Qed.

Example exact_step_wrap_has_zero_recipe : forall original meaning context_of order slots target source selector schema checked
  (step:source_step target source selector schema checked)
  (Indexed:forall input slot,source_stage_callers _ _ _ _ checked input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot)),
  evidenced_recipe _ _ _ _ _ _
    (represented_step_evidence _ _ _ _ _ _ _ _ _ _
      (represented_exact_step original meaning context_of order slots target source selector schema checked step Indexed))=RecipeZero.
Proof. reflexivity. Qed.
Example initial_candidate_has_zero_recipe : forall meaning context_of order slots target original selector schema initial
  (Indexed:forall input slot,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot)),
  evidenced_recipe _ _ _ _ _ _
    (represented_candidate_evidence _ _ _ _ _ _ _ _ _
      (initial_represented_numerical_candidate meaning context_of order slots target original selector schema initial Indexed))=RecipeZero.
Proof. reflexivity. Qed.
Example represented_recipe_matches_actual_candidate_budget : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
  evaluate_numerical_recipe
    (evidenced_recipe _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current))
    (context_of input slot)=Some (numerical_candidate_budget _ _ _ _ _ _ _
      (represented_candidate _ _ _ _ _ _ _ _ _ current) input slot).
Proof. intros;apply evidenced_evaluation;assumption. Qed.
Example represented_recipe_keeps_original_context : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
  recipe_context_source (context_of input slot)=original /\ meaning original input slot (context_of input slot).
Proof.
  intros meaning context_of order slots target original selector schema initial current input slot Caller Slot.
  exact (evidenced_context _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current)
    input slot Caller Slot).
Qed.
Example represented_composition_records_addition : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial)
  (step:represented_numerical_step original meaning context_of order slots target
    (numerical_candidate_source _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)) selector schema
    (numerical_candidate_checked _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current))),
  evidenced_recipe _ _ _ _ _ _
    (represented_candidate_evidence _ _ _ _ _ _ _ _ _
      (compose_represented_numerical_step meaning context_of order slots target original selector schema initial current step))=
  RecipeAdd (evidenced_recipe _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current))
    (evidenced_recipe _ _ _ _ _ _ (represented_step_evidence _ _ _ _ _ _ _ _ _ _ step)).
Proof. reflexivity. Qed.
Example represented_composition_advances_generation : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial)
  (step:represented_numerical_step original meaning context_of order slots target
    (numerical_candidate_source _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)) selector schema
    (numerical_candidate_checked _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current))),
  numerical_candidate_generation _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _
    (compose_represented_numerical_step meaning context_of order slots target original selector schema initial current step))=
  S (numerical_candidate_generation _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)).
Proof. reflexivity. Qed.
Example represented_composition_keeps_checked_signature : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial),
  source_stage_parameters _ _ _ _ (SerialSourceStage initial)=source_stage_parameters _ _ _ _
    (numerical_candidate_checked _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)).
Proof. intros;apply numerical_candidate_parameters. Qed.
Example represented_candidate_remains_complete : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) input,
  source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
  exists memory,source_stage_outcome _ _ _ _ (numerical_candidate_checked _ _ _ _ _ _ _
    (represented_candidate _ _ _ _ _ _ _ _ _ current)) input memory.
Proof. exact represented_candidate_recipe_completion. Qed.

Print Assumptions numerical_budget_recipe.
Print Assumptions numerical_recipe_context.
Print Assumptions recipe_path_eqb.
Print Assumptions recipe_path_eqb_spec.
Print Assumptions recipe_lookup.
Print Assumptions recipe_option_add.
Print Assumptions evaluate_numerical_recipe.
Print Assumptions evaluated_numerical_recipe_nonnegative.
Print Assumptions numerical_recipe_add_evaluation.
Print Assumptions numerical_recipe_guard_evaluation.
Print Assumptions source_indexed_recipe_context.
Print Assumptions numerical_recipe_evidence.
Print Assumptions zero_numerical_recipe_evidence.
Print Assumptions add_numerical_recipe_evidence.
Print Assumptions guarded_numerical_recipe_evidence.
Print Assumptions represented_numerical_step.
Print Assumptions wrap_numerical_step.
Print Assumptions represented_exact_step.
Print Assumptions represented_numerical_candidate.
Print Assumptions initial_represented_numerical_candidate.
Print Assumptions compose_represented_numerical_step.
Print Assumptions numerical_recipe_le.
Print Assumptions numerical_recipe_value.
Print Assumptions represented_candidate_within_recipe_limit.
Print Assumptions represented_candidate_recipe_acceptance.
Print Assumptions represented_candidate_recipe_completion.
Print Assumptions recipe_test_context.
Print Assumptions recipe_zero_is_data.
Print Assumptions recipe_rounded_half_budget.
Print Assumptions recipe_sum_is_exact.
Print Assumptions recipe_empty_fold_is_zero.
Print Assumptions recipe_missing_dot_fails.
Print Assumptions recipe_negative_norm_fails.
Print Assumptions recipe_missing_guard_fails.
Print Assumptions recipe_guard_true_uses_yes.
Print Assumptions recipe_guard_false_uses_exact_fallback.
Print Assumptions recipe_guard_true_requires_defined_selected_branch.
Print Assumptions recipe_guard_ignores_undefined_unselected_branch.
Print Assumptions recipe_add_does_not_hide_missing_branch.
Print Assumptions recipe_context_is_bound_to_original_source.
Print Assumptions recipe_foreign_source_is_rejected.
Print Assumptions typed_admission_binds_half_and_boolean_carries.
Print Assumptions exact_step_wrap_has_zero_recipe.
Print Assumptions initial_candidate_has_zero_recipe.
Print Assumptions represented_recipe_matches_actual_candidate_budget.
Print Assumptions represented_recipe_keeps_original_context.
Print Assumptions represented_composition_records_addition.
Print Assumptions represented_composition_advances_generation.
Print Assumptions represented_composition_keeps_checked_signature.
Print Assumptions represented_candidate_remains_complete.

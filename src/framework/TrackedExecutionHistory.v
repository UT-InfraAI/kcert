(** Optional exact evidence is internal proof state. Numerical recipe zero is a separate fact. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe SourceNumericalHandle OwnedStageRepresentation NumericalExecutionPass NumericalExecutionRecipe NumericalExecutionHandle.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
From Kcert.Framework Require Import ExactStageOutcomeTransport.
Unset Implicit Arguments.
Section TrackedHistory.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Record retained_exact_execution_history(handle:numerical_execution_handle context):Prop:={
 retained_execution_exact:execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))(execution_handle_checked context handle);
 retained_execution_zero_recipe:syntactic_zero_recipeb(execution_handle_recipe context handle)=true
}.
Definition initial_execution_exact_history:retained_exact_execution_history(initial_numerical_execution_handle context).
Proof. constructor;[apply execution_stage_refines_refl|reflexivity]. Defined.
Definition embedded_source_execution_exact_history(current:source_handle target session):
 retained_exact_execution_history(embed_legacy_numerical_handle context(embed_exact_source_handle context current)).
Proof. constructor;[exact(stage_refinement _ _ _ _ _ current)|reflexivity]. Defined.
Definition preserve_exact_execution_history(handle:numerical_execution_handle context)
 (step:exact_execution_step(execution_handle_source context handle)(execution_handle_checked context handle))
 (history:retained_exact_execution_history handle):retained_exact_execution_history
 (compose_numerical_execution_transition context handle(exact_execution_transition context handle step)).
Proof.
 constructor.
 - change(execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))(exact_execution_checked _ _ step)).
   intros input memory Caller Outcome;apply(retained_execution_exact _ history input memory Caller).
   apply(exact_execution_refinement _ _ step input memory);[|exact Outcome].
   apply(proj1(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
   (execution_handle_checked context handle)(execution_handle_signature context handle)input));exact Caller.
 - rewrite(execution_transition_recipe context handle(exact_execution_transition context handle step)).
   change(syntactic_zero_recipeb(RecipeAdd(execution_handle_recipe context handle)RecipeZero)=true).
   cbn[syntactic_zero_recipeb];rewrite(retained_execution_zero_recipe _ history);reflexivity.
Defined.
Record tracked_execution_handle:={
 tracked_execution_core:numerical_execution_handle context;
 tracked_execution_exact:option(retained_exact_execution_history tracked_execution_core)
}.
Definition initial_tracked_execution_handle:tracked_execution_handle:=
 {|tracked_execution_core:=initial_numerical_execution_handle context;tracked_execution_exact:=Some initial_execution_exact_history|}.
Definition tracked_from_exact_source(current:source_handle target session):tracked_execution_handle:=
 {|tracked_execution_core:=embed_legacy_numerical_handle context(embed_exact_source_handle context current);
 tracked_execution_exact:=Some(embedded_source_execution_exact_history current)|}.
Definition tracked_exact_transition(current:tracked_execution_handle)
 (step:exact_execution_step(execution_handle_source context(tracked_execution_core current))(execution_handle_checked context(tracked_execution_core current)))
 :tracked_execution_handle:=
 {|tracked_execution_core:=compose_numerical_execution_transition context(tracked_execution_core current)(exact_execution_transition context(tracked_execution_core current)step);
 tracked_execution_exact:=match tracked_execution_exact current with
 |Some history=>Some(preserve_exact_execution_history(tracked_execution_core current)step history)|None=>None end|}.
Definition tracked_numerical_transition(current:tracked_execution_handle)
 (transition:numerical_execution_transition context(tracked_execution_core current)):tracked_execution_handle:=
 {|tracked_execution_core:=compose_numerical_execution_transition context(tracked_execution_core current)transition;tracked_execution_exact:=None|}.
Theorem tracked_exact_transition_retains_real_refinement:forall current step history,
 tracked_execution_exact current=Some history ->exists next,
 tracked_execution_exact(tracked_exact_transition current step)=Some next /\
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
 (execution_handle_checked context(tracked_execution_core(tracked_exact_transition current step))).
Proof. intros current step history Known;cbn[tracked_exact_transition tracked_execution_exact];rewrite Known.
 exists(preserve_exact_execution_history(tracked_execution_core current)step history);split;[reflexivity|].
 exact(retained_execution_exact _ (preserve_exact_execution_history(tracked_execution_core current)step history)). Qed.
Theorem tracked_numerical_transition_drops_exact_evidence:forall current transition,
 tracked_execution_exact(tracked_numerical_transition current transition)=None.
Proof. reflexivity. Qed.
Theorem tracked_from_source_preserves_opaque_core:forall current,
 execution_handle_source context(tracked_execution_core(tracked_from_exact_source current))=stage_source _ _ _ _ _ current /\
 execution_handle_generation context(tracked_execution_core(tracked_from_exact_source current))=stage_generation _ _ _ _ _ current.
Proof. intros;split;reflexivity. Qed.
End TrackedHistory.

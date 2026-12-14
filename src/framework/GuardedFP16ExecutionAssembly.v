(** Internal assembly only. A registered pass must construct the raw step from actual execution laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe OwnedStageRepresentation NumericalExecutionPass NumericalExecutionRecipe NumericalExecutionHandle.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Fixpoint syntactic_zero_recipeb recipe:=match recipe with
 |RecipeZero=>true|RecipeAdd first second=>syntactic_zero_recipeb first&&syntactic_zero_recipeb second|_=>false end.
Theorem syntactic_zero_recipe_evaluation :forall recipe context,
 syntactic_zero_recipeb recipe=true ->evaluate_numerical_recipe recipe context=Some 0.
Proof.
 induction recipe;intros context Zero;cbn[syntactic_zero_recipeb]in Zero;try discriminate;[reflexivity|].
 apply andb_true_iff in Zero as[First Second];cbn[evaluate_numerical_recipe];rewrite IHrecipe1,IHrecipe2 by assumption;reflexivity.
Qed.
(** The selected-limit assembly serves the FP16 dot policy and the reassociated FMA policies. *)
Definition fp16_policy_assemblyb policy:=match policy with SourceDotPolicy DotFP16|SourceDotPolicy DotFP32Reassociated|SourceDotPolicy DotFP16Reassociated=>true|_=>false end.
Section Assembly.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition original_selected_limit_budget input slot:=numerical_recipe_value(source_context_limit context)(source_context_of context input slot).
Definition selected_limit_step_evidence(handle:numerical_execution_handle context)
 (step:numerical_execution_step(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
  (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle))
 (Budget:forall input slot,numerical_execution_step_budget _ _ _ _ _ _ _ _ step input slot=original_selected_limit_budget input slot)
 :numerical_recipe_evidence(session_original _ session)(source_context_meaning relations)(source_context_of context)
 (execution_stage_callers _ _ _ _(execution_handle_checked context handle))(source_context_slots context)
 (numerical_execution_step_budget _ _ _ _ _ _ _ _ step).
Proof.
 refine{|evidenced_recipe:=source_context_limit context|}.
 - intros input slot Caller Slot;apply source_context_indexed;[|exact Slot].
   apply(proj2(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
   (execution_handle_checked context handle)(execution_handle_signature context handle)input));exact Caller.
 - intros input slot Caller Slot.
   assert(Original:source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input).
   { apply(proj2(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
   (execution_handle_checked context handle)(execution_handle_signature context handle)input));exact Caller. }
   destruct(@source_context_limit_total _ _ _ _ context input slot Original Slot)as[value[Evaluated Meaning]].
   rewrite Budget;unfold original_selected_limit_budget,numerical_recipe_value;rewrite Evaluated;reflexivity.
Defined.
Definition assemble_zero_error_selected_limit_transition(handle:numerical_execution_handle context)
 (step:numerical_execution_step(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
  (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle))
 (Budget:forall input slot,numerical_execution_step_budget _ _ _ _ _ _ _ _ step input slot=original_selected_limit_budget input slot)
 (Zero:syntactic_zero_recipeb(execution_handle_recipe context handle)=true)
 :numerical_execution_transition context handle.
Proof.
 refine{|execution_transition_step:=wrap_numerical_execution_step(session_original _ session)(source_context_meaning relations)
 (source_context_of context)(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
 (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle)step(selected_limit_step_evidence handle step Budget)|}.
 intros input slot Caller Slot.
 destruct(@source_context_limit_total _ _ _ _ context input slot Caller Slot)as[value[Evaluated Meaning]].
 exists(0+value),value;split;[|split;[exact Evaluated|lia]].
 cbn[execution_represented_recipe compose_represented_execution_step add_numerical_recipe_evidence
 represented_execution_candidate_evidence wrap_numerical_execution_step represented_execution_step_evidence
 selected_limit_step_evidence evidenced_recipe evaluate_numerical_recipe recipe_option_add].
 fold(execution_handle_recipe context handle).
 rewrite(syntactic_zero_recipe_evaluation _ _ Zero),Evaluated;reflexivity.
Defined.
(** This is an internal assembler for already proved steps. It is not a public pass constructor. *)
Definition prepare_guarded_fp16_transition(handle:numerical_execution_handle context)
 (step:numerical_execution_step(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
  (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle))
 (Budget:forall input slot,numerical_execution_step_budget _ _ _ _ _ _ _ _ step input slot=original_selected_limit_budget input slot)
 :option(numerical_execution_transition context handle).
Proof.
 destruct(fp16_policy_assemblyb(bound_numerical_policy _ _ _ _ _ policy))eqn:Supported;[|exact None].
 destruct(Bool.bool_dec(syntactic_zero_recipeb(execution_handle_recipe context handle))true)as[Zero|NotZero];[|exact None].
 exact(Some(assemble_zero_error_selected_limit_transition handle step Budget Zero)).
Defined.
Theorem guarded_fp16_assembly_rejects_other_policy :forall handle step Budget,
 fp16_policy_assemblyb(bound_numerical_policy _ _ _ _ _ policy)=false ->prepare_guarded_fp16_transition handle step Budget=None.
Proof. intros;unfold prepare_guarded_fp16_transition;rewrite H;reflexivity. Qed.
Theorem guarded_fp16_assembly_rejects_spent_budget :forall handle step Budget,
 syntactic_zero_recipeb(execution_handle_recipe context handle)=false ->prepare_guarded_fp16_transition handle step Budget=None.
Proof. intros;unfold prepare_guarded_fp16_transition;destruct(fp16_policy_assemblyb _);[|reflexivity].
 destruct(Bool.bool_dec _ true)as[Zero|NotZero];[exfalso;pose proof Zero as Copy;rewrite H in Copy;discriminate|reflexivity]. Qed.
Theorem guarded_fp16_assembly_accepts_proved_zero_budget_step :forall handle step Budget,
 fp16_policy_assemblyb(bound_numerical_policy _ _ _ _ _ policy)=true ->syntactic_zero_recipeb(execution_handle_recipe context handle)=true ->
 exists transition,prepare_guarded_fp16_transition handle step Budget=Some transition.
Proof. intros;unfold prepare_guarded_fp16_transition;rewrite H;destruct(Bool.bool_dec _ true)as[Zero|NotZero];[eexists;reflexivity|contradiction]. Qed.
End Assembly.

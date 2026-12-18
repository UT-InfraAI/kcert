(** * Compiled, immutable source contexts for numerical source handles.
    A concrete constructor supplies actual source/output/term/guard relations
    and proves its context producer. Requests cannot supply these relations,
    context callbacks, dot norms, output slots, or policy limits. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy NumericalBudgetRecipe.
Import ListNotations.
Open Scope Z_scope.
Set Implicit Arguments.

Record source_numerical_context_descriptor := {
  context_descriptor_name:string;
  context_descriptor_version:nat;
  context_descriptor_dot_path:list nat;
  context_descriptor_finite_path:list nat
}.
(** These predicates are supplied by compiled proof constructors. In a concrete
    half-dot instantiation they describe original readonly prefix execution,
    its actual term count/norm, the original output slot, and its finite guard.
    Descriptor or path equality alone cannot construct the required evidence. *)
Record source_numerical_context_relations := {
  context_output_fact:normalized_module->normalized_invocation_input->floating_output_slot->Prop;
  context_dot_fact:normalized_module->normalized_invocation_input->floating_output_slot->list nat->nat->Z->Prop;
  context_guard_fact:normalized_module->normalized_invocation_input->floating_output_slot->list nat->bool->Prop
}.
Definition source_context_meaning relations original input slot context : Prop :=
  context_output_fact relations original input slot /\
  (forall path count norm,recipe_lookup path (recipe_context_dots context)=Some (count,norm) ->
    context_dot_fact relations original input slot path count norm) /\
  (forall path flag,recipe_lookup path (recipe_context_guards context)=Some flag ->
    context_guard_fact relations original input slot path flag).
Definition source_context_policy_supportedb policy := match policy with
  | SourceExactPolicy | SourceDotPolicy _=>true
  | SourceMmaDotPolicy | SourceH100MmaDotPolicy=>false end.
Definition source_context_limit_recipe policy descriptor := match policy with
  | SourceExactPolicy=>RecipeZero
  | SourceDotPolicy profile=>RecipeGuarded (context_descriptor_finite_path descriptor)
      (RecipeRoundedDot profile (context_descriptor_dot_path descriptor)) RecipeZero
  | SourceMmaDotPolicy | SourceH100MmaDotPolicy=>RecipeZero end.
Definition source_context_policy_readyb policy descriptor context := match policy with
  | SourceExactPolicy=>true
  | SourceDotPolicy _=>match recipe_lookup (context_descriptor_finite_path descriptor) (recipe_context_guards context) with
      | Some false=>true
      | Some true=>match recipe_lookup (context_descriptor_dot_path descriptor) (recipe_context_dots context) with
          | Some (_,norm)=>0<=?norm | None=>false end
      | None=>false end
  | SourceMmaDotPolicy | SourceH100MmaDotPolicy=>false end.
Definition source_context_policy_meaning relations original policy descriptor input slot budget : Prop := match policy with
  | SourceExactPolicy=>budget=0
  | SourceDotPolicy profile=>exists flag,
      context_guard_fact relations original input slot (context_descriptor_finite_path descriptor) flag /\
      match flag with
      | false=>budget=0
      | true=>exists count norm,
          context_dot_fact relations original input slot (context_descriptor_dot_path descriptor) count norm /\
          0<=norm /\ budget=profile_output_budget profile count norm end
  | SourceMmaDotPolicy | SourceH100MmaDotPolicy=>False end.

Theorem source_context_ready_limit : forall relations original policy descriptor input slot context,
  source_context_meaning relations original input slot context ->
  source_context_policy_readyb policy descriptor context=true ->
  exists budget,evaluate_numerical_recipe (source_context_limit_recipe policy descriptor) context=Some budget /\
    source_context_policy_meaning relations original policy descriptor input slot budget.
Proof.
  intros relations original [|profile| |] descriptor input slot context [Output [Dots Guards]] Ready.
  - exists 0;split;reflexivity.
  - cbn [source_context_policy_readyb] in Ready.
    destruct (recipe_lookup (context_descriptor_finite_path descriptor) (recipe_context_guards context)) as [flag|] eqn:Guard;[|discriminate].
    destruct flag.
    + destruct (recipe_lookup (context_descriptor_dot_path descriptor) (recipe_context_dots context)) as [[count norm]|] eqn:Dot;[|discriminate].
      exists (profile_output_budget profile count norm);split.
      * cbn [source_context_limit_recipe evaluate_numerical_recipe];rewrite Guard,Dot,Ready;reflexivity.
      * cbn [source_context_policy_meaning];exists true;split;[apply Guards;exact Guard|].
        exists count,norm;split;[apply Dots;exact Dot|];split;[apply Z.leb_le;exact Ready|reflexivity].
    + exists 0;split.
      * cbn [source_context_limit_recipe evaluate_numerical_recipe];rewrite Guard;reflexivity.
      * cbn [source_context_policy_meaning];exists false;split;[apply Guards;exact Guard|reflexivity].
  - discriminate.
  - discriminate.
Qed.

Record source_numerical_context target (session:source_session target)
  (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) relations := {
  source_context_descriptor:source_numerical_context_descriptor;
  source_context_order:byte_order;
  source_context_slots:normalized_invocation_input->list floating_output_slot;
  source_context_of:normalized_invocation_input->floating_output_slot->numerical_recipe_context;
  source_context_premise:normalized_invocation_input->Prop;
  source_context_indexed:forall input slot,
    source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
    In slot (source_context_slots input) ->
    source_indexed_recipe_context (session_original _ session) (source_context_meaning relations)
      input slot (source_context_of input slot);
  source_context_policy_supported:source_context_policy_supportedb (bound_numerical_policy _ _ _ _ _ policy)=true;
  source_context_policy_ready:forall input slot,
    source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
    In slot (source_context_slots input) ->
    source_context_policy_readyb (bound_numerical_policy _ _ _ _ _ policy)
      source_context_descriptor (source_context_of input slot)=true
}.
Arguments source_numerical_context target session policy relations : clear implicits.
Arguments source_context_descriptor {_ _ _ _} _.
Arguments source_context_order {_ _ _ _} _.
Arguments source_context_slots {_ _ _ _} _ _.
Arguments source_context_of {_ _ _ _} _ _ _.
Arguments source_context_premise {_ _ _ _} _ _.
Arguments source_context_indexed {_ _ _ _} _ _ _ _ _.
Arguments source_context_policy_supported {_ _ _ _} _.
Arguments source_context_policy_ready {_ _ _ _} _ _ _ _ _.
Definition source_context_limit {target session policy relations} (context:source_numerical_context target session policy relations) :=
  source_context_limit_recipe (bound_numerical_policy _ _ _ _ _ policy) (source_context_descriptor context).
Theorem source_context_limit_total : forall target session policy relations
  (context:source_numerical_context target session policy relations) input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
  In slot (source_context_slots context input) ->
  exists budget,evaluate_numerical_recipe (source_context_limit context) (source_context_of context input slot)=Some budget /\
    source_context_policy_meaning relations (session_original _ session) (bound_numerical_policy _ _ _ _ _ policy)
      (source_context_descriptor context) input slot budget.
Proof.
  intros target session policy relations context input slot Caller Slot.
  apply source_context_ready_limit.
  - exact (proj2 (source_context_indexed context input slot Caller Slot)).
  - exact (source_context_policy_ready context input slot Caller Slot).
Qed.
Theorem source_context_limit_nonnegative : forall target session policy relations
  (context:source_numerical_context target session policy relations) input slot budget,
  evaluate_numerical_recipe (source_context_limit context) (source_context_of context input slot)=Some budget ->0<=budget.
Proof. intros;eapply evaluated_numerical_recipe_nonnegative;eassumption. Qed.
Theorem source_context_rejects_mma : forall target session policy relations
  (context:source_numerical_context target session policy relations),
  bound_numerical_policy _ _ _ _ _ policy<>SourceMmaDotPolicy.
Proof.
  intros target session policy relations context Equal.
  pose proof (source_context_policy_supported context) as Supported.
  rewrite Equal in Supported;discriminate.
Qed.
Theorem source_context_rejects_h100_mma : forall target session policy relations
  (context:source_numerical_context target session policy relations),
  bound_numerical_policy _ _ _ _ _ policy<>SourceH100MmaDotPolicy.
Proof.
  intros target session policy relations context Equal.
  pose proof (source_context_policy_supported context) as Supported.
  rewrite Equal in Supported;discriminate.
Qed.

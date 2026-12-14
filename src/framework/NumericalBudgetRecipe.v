(** First-order budget descriptions with checked source-indexed meanings.
    Source trace evaluators and registered contributions are separate obligations.
    Missing context data and negative norms fail evaluation. Only the selected
    branch of a guarded recipe needs a value. Public serialization may use the
    recipe and context data; semantic callbacks stay inside proved evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation NumericalProfiles.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass NumericalSourcePass.
Import ListNotations.
Open Scope Z_scope.

Inductive numerical_budget_recipe :=
  | RecipeZero
  | RecipeAdd (first second:numerical_budget_recipe)
  | RecipeRoundedDot (profile:dot_accuracy_profile) (source_path:list nat)
  | RecipeGuarded (source_path:list nat) (yes no:numerical_budget_recipe).
Record numerical_recipe_context := {
  recipe_context_source:normalized_module;
  recipe_context_dots:list (list nat*(nat*Z));
  recipe_context_guards:list (list nat*bool)
}.
Fixpoint recipe_path_eqb first second := match first,second with
  | [],[]=>true
  | x::xs,y::ys=>Nat.eqb x y && recipe_path_eqb xs ys
  | _,_=>false end.
Theorem recipe_path_eqb_spec : forall first second,
  recipe_path_eqb first second=true <-> first=second.
Proof.
  induction first as [|x xs IH];intros [|y ys];cbn;try (split;intro;discriminate).
  - split;intro;reflexivity.
  - rewrite Bool.andb_true_iff,Nat.eqb_eq,IH.
    split;[intros [-> ->];reflexivity|intro E;inversion E;auto].
Qed.
Fixpoint recipe_lookup {A:Type} path (values:list (list nat*A)) := match values with
  | []=>None
  | (key,value)::rest=>if recipe_path_eqb path key then Some value else recipe_lookup path rest end.
Definition recipe_option_add first second := match first,second with
  | Some x,Some y=>Some (x+y) | _,_=>None end.
Fixpoint evaluate_numerical_recipe recipe context : option Z := match recipe with
  | RecipeZero=>Some 0
  | RecipeAdd first second=>recipe_option_add
      (evaluate_numerical_recipe first context) (evaluate_numerical_recipe second context)
  | RecipeRoundedDot profile path=>match recipe_lookup path (recipe_context_dots context) with
      | Some (count,norm)=>if 0<=?norm then Some (profile_output_budget profile count norm) else None
      | None=>None end
  | RecipeGuarded path yes no=>match recipe_lookup path (recipe_context_guards context) with
      | Some true=>evaluate_numerical_recipe yes context
      | Some false=>evaluate_numerical_recipe no context
      | None=>None end end.

Theorem evaluated_numerical_recipe_nonnegative : forall recipe context value,
  evaluate_numerical_recipe recipe context=Some value ->0<=value.
Proof.
  induction recipe as [|first IHfirst second IHsecond|profile path|path yes IHyes no IHno];
    intros context value Evaluated;cbn [evaluate_numerical_recipe] in Evaluated.
  - inversion Evaluated;lia.
  - destruct (evaluate_numerical_recipe first context) as [x|] eqn:First,
      (evaluate_numerical_recipe second context) as [y|] eqn:Second;
      cbn [recipe_option_add] in Evaluated;try discriminate.
    inversion Evaluated;subst;pose proof (IHfirst _ _ First);pose proof (IHsecond _ _ Second);lia.
  - destruct (recipe_lookup path (recipe_context_dots context)) as [[count norm]|];[|discriminate].
    destruct (0<=?norm) eqn:Norm;[|discriminate];inversion Evaluated;subst.
    apply profile_output_budget_nonnegative;apply Z.leb_le;exact Norm.
  - destruct (recipe_lookup path (recipe_context_guards context)) as [[]|];
      [eapply IHyes|eapply IHno|discriminate];eassumption.
Qed.
Theorem numerical_recipe_add_evaluation : forall first second context x y,
  evaluate_numerical_recipe first context=Some x ->
  evaluate_numerical_recipe second context=Some y ->
  evaluate_numerical_recipe (RecipeAdd first second) context=Some (x+y).
Proof. intros;cbn [evaluate_numerical_recipe];rewrite H,H0;reflexivity. Qed.
Theorem numerical_recipe_guard_evaluation : forall path yes no context flag,
  recipe_lookup path (recipe_context_guards context)=Some flag ->
  evaluate_numerical_recipe (RecipeGuarded path yes no) context=
    evaluate_numerical_recipe (if flag then yes else no) context.
Proof. intros;cbn [evaluate_numerical_recipe];rewrite H;destruct flag;reflexivity. Qed.

(** The meaning predicate is an explicit compiled obligation. Equality of the
    immutable original source is checked independently of that predicate. *)
Definition source_indexed_recipe_context original
  (meaning:normalized_module->normalized_invocation_input->floating_output_slot->numerical_recipe_context->Prop)
  input slot context := recipe_context_source context=original /\ meaning original input slot context.
Record numerical_recipe_evidence original meaning context_of callers slots budget := {
  evidenced_recipe:numerical_budget_recipe;
  evidenced_context:forall input slot,callers input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot);
  evidenced_evaluation:forall input slot,callers input ->In slot (slots input) ->
    evaluate_numerical_recipe evidenced_recipe (context_of input slot)=Some (budget input slot)
}.
Definition zero_numerical_recipe_evidence original meaning context_of callers slots
  (Indexed:forall input slot,callers input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot))
  : numerical_recipe_evidence original meaning context_of callers slots (fun _ _=>0) :=
  {|evidenced_recipe:=RecipeZero;evidenced_context:=Indexed;evidenced_evaluation:=fun _ _ _ _=>eq_refl|}.
Definition add_numerical_recipe_evidence original meaning context_of first_callers second_callers slots first_budget second_budget
  (first:numerical_recipe_evidence original meaning context_of first_callers slots first_budget)
  (second:numerical_recipe_evidence original meaning context_of second_callers slots second_budget)
  (Transport:forall input,first_callers input ->second_callers input)
  : numerical_recipe_evidence original meaning context_of first_callers slots
      (fun input slot=>first_budget input slot+second_budget input slot).
Proof.
  refine {|evidenced_recipe:=RecipeAdd (evidenced_recipe _ _ _ _ _ _ first)
    (evidenced_recipe _ _ _ _ _ _ second);evidenced_context:=evidenced_context _ _ _ _ _ _ first|}.
  intros input slot Caller Slot;apply numerical_recipe_add_evaluation;
    [apply evidenced_evaluation;assumption|apply evidenced_evaluation;[apply Transport;exact Caller|exact Slot]].
Defined.
Definition guarded_numerical_recipe_evidence original meaning context_of callers slots path guard yes no yes_budget no_budget
  (Indexed:forall input slot,callers input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot))
  (Guard:forall input slot,callers input ->In slot (slots input) ->
    recipe_lookup path (recipe_context_guards (context_of input slot))=Some (guard input slot))
  (Yes:forall input slot,callers input ->In slot (slots input) ->guard input slot=true ->
    evaluate_numerical_recipe yes (context_of input slot)=Some (yes_budget input slot))
  (No:forall input slot,callers input ->In slot (slots input) ->guard input slot=false ->
    evaluate_numerical_recipe no (context_of input slot)=Some (no_budget input slot))
  : numerical_recipe_evidence original meaning context_of callers slots
      (fun input slot=>if guard input slot then yes_budget input slot else no_budget input slot).
Proof.
  refine {|evidenced_recipe:=RecipeGuarded path yes no;evidenced_context:=Indexed|}.
  intros input slot Caller Slot.
  rewrite (numerical_recipe_guard_evaluation path yes no _ (guard input slot) (Guard _ _ Caller Slot)).
  destruct (guard input slot) eqn:Selected;[apply Yes|apply No];assumption.
Defined.

Record represented_numerical_step original meaning context_of order slots target source selector schema
  (checked:checked_source_stage target source selector schema) := {
  represented_step:numerical_source_step order slots target source selector schema checked;
  represented_step_evidence:numerical_recipe_evidence original meaning context_of
    (source_stage_callers _ _ _ _ checked) slots (numerical_step_budget _ _ _ _ _ _ _ represented_step)
}.
Definition wrap_numerical_step original meaning context_of order slots target source selector schema checked
  (step:numerical_source_step order slots target source selector schema checked)
  (evidence:numerical_recipe_evidence original meaning context_of (source_stage_callers _ _ _ _ checked)
    slots (numerical_step_budget _ _ _ _ _ _ _ step))
  : represented_numerical_step original meaning context_of order slots target source selector schema checked :=
  {|represented_step:=step;represented_step_evidence:=evidence|}.
Definition represented_exact_step original meaning context_of order slots target source selector schema checked
  (step:source_step target source selector schema checked)
  (Indexed:forall input slot,source_stage_callers _ _ _ _ checked input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot))
  : represented_numerical_step original meaning context_of order slots target source selector schema checked :=
  wrap_numerical_step original meaning context_of order slots target source selector schema checked
    (lift_exact_source_step order slots _ _ _ _ _ step)
    (zero_numerical_recipe_evidence original meaning context_of _ _ Indexed).

Record represented_numerical_candidate meaning context_of order slots target original selector schema
  (initial:checked_serial_source target original selector schema) := {
  represented_candidate:numerical_source_candidate order slots target original selector schema initial;
  represented_candidate_evidence:numerical_recipe_evidence original meaning context_of
    (source_stage_callers _ _ _ _ (SerialSourceStage initial)) slots
    (numerical_candidate_budget _ _ _ _ _ _ _ represented_candidate)
}.
Definition initial_represented_numerical_candidate meaning context_of order slots target original selector schema initial
  (Indexed:forall input slot,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot))
  : represented_numerical_candidate meaning context_of order slots target original selector schema initial :=
  {|represented_candidate:=initial_numerical_candidate order slots _ _ _ _ _;
    represented_candidate_evidence:=zero_numerical_recipe_evidence original meaning context_of _ _ Indexed|}.
Definition compose_represented_numerical_step meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial)
  (step:represented_numerical_step original meaning context_of order slots target
    (numerical_candidate_source _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current))
    selector schema (numerical_candidate_checked _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)))
  : represented_numerical_candidate meaning context_of order slots target original selector schema initial.
Proof.
  pose (candidate:=represented_candidate _ _ _ _ _ _ _ _ _ current).
  pose (next:=represented_step _ _ _ _ _ _ _ _ _ _ step).
  refine {|represented_candidate:=compose_numerical_step order slots _ _ _ _ _ candidate next;
    represented_candidate_evidence:=add_numerical_recipe_evidence original meaning context_of
      _ _ slots _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current)
      (represented_step_evidence _ _ _ _ _ _ _ _ _ _ step) _|}.
  intros input Caller.
  apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial)
    (numerical_candidate_checked _ _ _ _ _ _ _ candidate)
    (numerical_candidate_parameters _ _ _ _ _ _ _ candidate) input));exact Caller.
Defined.

Definition numerical_recipe_le context first second : Prop := exists x y,
  evaluate_numerical_recipe first context=Some x /\ evaluate_numerical_recipe second context=Some y /\x<=y.
Definition numerical_recipe_value recipe context := match evaluate_numerical_recipe recipe context with
  | Some value=>value | None=>0 end.
Theorem represented_candidate_within_recipe_limit : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) limit,
  (forall input slot,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
    numerical_recipe_le (context_of input slot)
      (evidenced_recipe _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current)) limit) ->
  numerical_candidate_within_limit _ _ _ _ _ _ _ (represented_candidate _ _ _ _ _ _ _ _ _ current)
    (fun input slot=>numerical_recipe_value limit (context_of input slot)).
Proof.
  intros meaning context_of order slots target original selector schema initial current limit Fits input Caller slot Slot.
  destruct (Fits input slot Caller Slot) as [x [y [First [Second Bound]]]].
  pose proof (evidenced_evaluation _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current)
    input slot Caller Slot) as Evaluated.
  rewrite First in Evaluated;inversion Evaluated;subst x.
  unfold numerical_recipe_value;rewrite Second;exact Bound.
Qed.
Theorem represented_candidate_recipe_acceptance : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) limit,
  (forall input slot,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->In slot (slots input) ->
    numerical_recipe_le (context_of input slot)
      (evidenced_recipe _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ current)) limit) ->
  forall input actual,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
    source_stage_outcome _ _ _ _ (numerical_candidate_checked _ _ _ _ _ _ _
      (represented_candidate _ _ _ _ _ _ _ _ _ current)) input actual ->
    exists reference,source_stage_outcome _ _ _ _ (SerialSourceStage initial) input reference /\
      budgeted_memory_observation order (slots input)
        (fun slot=>numerical_recipe_value limit (context_of input slot)) reference actual.
Proof.
  intros meaning context_of order slots target original selector schema initial current limit Fits.
  apply numerical_candidate_acceptance.
  apply represented_candidate_within_recipe_limit;exact Fits.
Qed.
Theorem represented_candidate_recipe_completion : forall meaning context_of order slots target original selector schema initial
  (current:represented_numerical_candidate meaning context_of order slots target original selector schema initial) input,
  source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
  exists memory,source_stage_outcome _ _ _ _ (numerical_candidate_checked _ _ _ _ _ _ _
    (represented_candidate _ _ _ _ _ _ _ _ _ current)) input memory.
Proof. intros;apply numerical_candidate_completion;exact H. Qed.

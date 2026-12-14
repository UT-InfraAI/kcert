(** * Source numerical context of a serial FP32 FMA output fold.
    Each output slot carries the step count and operand norm of its FMA chain
    (units of 2^-298) and a finite flag, all recovered by the observer from the
    immutable original and the caller. The relations state exactly what the
    observer returned; the refinement proof ties those values to executions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments LaunchContext NormalizedInvocation SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles ValuePremise.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourceApi SourceNumericalPolicy
  NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer.
Import ListNotations.
Open Scope Z_scope.

Definition fma_context_descriptor : source_numerical_context_descriptor :=
  {|context_descriptor_name:="reassociated-fma-fold";context_descriptor_version:=1;
    context_descriptor_dot_path:=[0%nat];context_descriptor_finite_path:=[1%nat]|}.
Definition fma_recipe_context original (terms:list (Z*Z)) : numerical_recipe_context :=
  {|recipe_context_source:=original;
    recipe_context_dots:=[([0%nat],(List.length terms,term_units_norm terms))];
    recipe_context_guards:=[([1%nat],terms_finiteb terms)]|}.

Section Context.
Variable target:baseline_target.
Variable session:source_session target.
Variable shape:fma_source_shape.
Let checked:=session_admission _ session.
Let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked).
Definition fma_source_fuel:=source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)).
Definition fma_serial_context:=PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context.
(** All operand observations of one caller. *)
Definition fma_observe_input (input:normalized_invocation_input) : execution_outcome (list fma_slot_observation) :=
  bind_execution (attach_arguments (decoded_function_parameters kernel) (input_values input)) (fun arguments=>
  fma_observe_kernel (source_contract_index target) (source_contract_memory target) fma_serial_context fma_source_fuel shape
    (argument_environment arguments) (listed_memory (input_caller input))).
Definition fma_context_slots input : list floating_output_slot :=
  match fma_observe_input input with Returned observations=>map observed_slot observations | _=>[] end.
Definition fma_slot_terms input slot : list (Z*Z) :=
  match fma_observe_input input with
  | Returned observations=>match fma_find_observation slot observations with Some found=>map fma_term_word (observed_terms found) | None=>[] end
  | _=>[] end.
Definition fma_context_of input slot := fma_recipe_context (session_original _ session) (fma_slot_terms input slot).

Definition fma_context_relations : source_numerical_context_relations :=
  {|context_output_fact:=fun original input slot=>original=session_original _ session /\ In slot (fma_context_slots input);
    context_dot_fact:=fun original input slot path count norm=>original=session_original _ session /\ path=[0%nat] /\
      count=List.length (fma_slot_terms input slot) /\ norm=term_units_norm (fma_slot_terms input slot);
    context_guard_fact:=fun original input slot path flag=>original=session_original _ session /\ path=[1%nat] /\
      flag=terms_finiteb (fma_slot_terms input slot)|}.

Lemma fma_context_indexed : forall input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage checked) input -> In slot (fma_context_slots input) ->
  source_indexed_recipe_context (session_original _ session) (source_context_meaning fma_context_relations)
    input slot (fma_context_of input slot).
Proof.
  intros input slot _ Slot;split;[reflexivity|].
  split;[split;[reflexivity|exact Slot]|].
  split.
  - intros path count norm Lookup;cbn in Lookup.
    destruct path as [|[|[|n]] rest];try discriminate;destruct rest;try discriminate.
    inversion Lookup;subst;cbn;repeat split;reflexivity.
  - intros path flag Lookup;cbn in Lookup.
    destruct path as [|[|[|n]] rest];try discriminate;destruct rest;try discriminate.
    inversion Lookup;subst;cbn;repeat split;reflexivity.
Qed.
Lemma fma_context_ready : forall (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) input slot,
  bound_numerical_policy _ _ _ _ _ policy=SourceDotPolicy DotFP32Reassociated ->
  source_context_policy_readyb (bound_numerical_policy _ _ _ _ _ policy) fma_context_descriptor (fma_context_of input slot)=true.
Proof.
  intros policy input slot Profile;rewrite Profile;cbn.
  destruct (terms_finiteb (fma_slot_terms input slot));[|reflexivity].
  apply Z.leb_le;unfold term_units_norm;apply reduction_terms_norm_nonnegative.
Qed.
Definition fma_numerical_context (premises:list value_premise)
  (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session))
  (Profile:bound_numerical_policy _ _ _ _ _ policy=SourceDotPolicy DotFP32Reassociated)
  : source_numerical_context target session policy fma_context_relations.
Proof.
  refine {|source_context_descriptor:=fma_context_descriptor;
    source_context_order:=config_byte_order (source_contract_memory target);
    source_context_slots:=fma_context_slots;source_context_of:=fma_context_of;
    source_context_premise:=fun input=>value_premises_valid (source_contract_index target) (source_contract_memory target)
      (execution_access_context fma_serial_context) (listed_memory (input_caller input)) (input_values input) premises;
    source_context_indexed:=fma_context_indexed|}.
  - rewrite Profile;reflexivity.
  - intros input slot _ _;apply fma_context_ready;exact Profile.
Defined.
End Context.

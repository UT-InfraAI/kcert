(** Complete observation certificates accept changed interpreter budgets.
    Test sources remain data fixtures, with only shared production proof rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import FiniteMemory LaunchContext SerialInvocation KernelArguments.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import SourceRefinement.
From Kcert.Analyses Require Import base.ScalarEffects admission.SourceAdmission.
From Kcert.Framework Require Import SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck CompleteRefinement LaunchRefinement SerialRefinement.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression.
Import ListNotations.
Open Scope string_scope.

Definition scalar_source (extra:bool):=module_for_function (replace_function_body (function_source false)
  (region parameters (if extra then
    NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,ni32)]
      [("value",IntegerLiteral 11 ni32)] 0)) (NormalizedEnd (operation "gpu.return" [] [] [] 0))
  else NormalizedEnd (operation "gpu.return" [] [] [] 0)))).
Lemma scalar_intake_succeeds : forall extra,
  match intake_serial_source target (scalar_source extra) selector full_schema (values 2) (entries 16) with
  | Some _=>True | None=>False end.
Proof.
  intros [];vm_compute;exact I.
Qed.
Definition scalar_checked extra : checked_serial_source target (scalar_source extra) selector full_schema.
Proof.
  pose proof (scalar_intake_succeeds extra) as H.
  destruct (intake_serial_source target (scalar_source extra) selector full_schema (values 2) (entries 16)) as [checked|].
  - exact checked.
  - contradiction.
Defined.
Example sources_have_different_budgets :
  source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (scalar_checked false)))=1%nat /\
  source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (scalar_checked true)))=2%nat.
Proof. vm_compute;auto. Qed.
Example same_fuel_equality_cannot_certify_this_change :
  ~serial_execution_equal target (checked_body _ _ _ _ (SerialSourceStage (scalar_checked false))) (checked_body _ _ _ _ (SerialSourceStage (scalar_checked true))).
Proof.
  intros H;specialize (H 1%nat (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (fun _=>None) (listed_memory (entries 16))).
  vm_compute in H;discriminate.
Qed.
Definition scalar_observation_step (extra next:bool) : source_step target (scalar_source extra) selector full_schema (SerialSourceStage (scalar_checked extra)).
Proof.
  assert (Eparameters:checked_parameters _ _ _ _ (SerialSourceStage (scalar_checked extra))=checked_parameters _ _ _ _ (SerialSourceStage (scalar_checked next)))
    by (destruct extra,next;vm_compute;reflexivity).
  refine {|step_source:=scalar_source next;step_checked:=SerialSourceStage (scalar_checked next);step_parameters:=Eparameters;step_refinement:=_|}.
  apply complete_serial_stages_refine;[exact Eparameters|].
  apply scalar_sequences_complete_refine;destruct extra,next;vm_compute;reflexivity.
Defined.
Definition shortened_stage:=compose_source_step _ _ _ _ _ (initial_source_stage _ _ _ _ (scalar_checked true))
  (scalar_observation_step true false).
Definition restored_stage:=compose_source_step _ _ _ _ _ shortened_stage (scalar_observation_step false true).
Example complete_certificates_use_the_existing_stage_engine : stage_generation _ _ _ _ _ shortened_stage=1%nat.
Proof. reflexivity. Qed.
Example complete_certificates_compose : stage_generation _ _ _ _ _ restored_stage=2%nat.
Proof. reflexivity. Qed.
Example equality_checker_remains_a_conservative_rule :
  match certify_source_step _ _ _ _ (SerialSourceStage (scalar_checked true)) (scalar_source false) with Some _=>true | None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example loads_are_not_scalar_effects : scalar_return_sequence_check
  (RegionDo (LoadInstruction 5 0 [4%nat]) (RegionEnd ReturnExit []))=false.
Proof. reflexivity. Qed.
Example stores_are_not_scalar_effects : scalar_return_sequence_check
  (RegionDo (StoreInstruction 2 3 [4%nat]) (RegionEnd ReturnExit []))=false.
Proof. reflexivity. Qed.
Example structured_loops_need_another_effect_rule : scalar_return_sequence_check
  (RegionDo (ForInstruction 0 1 2 3 [] [] [] [] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. reflexivity. Qed.

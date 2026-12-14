(** * Registered source-bound nonwrapping readonly index narrowing. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StaticTypes StructuredIR NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.machine Require Import SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.SourceAdmission base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain readonly.ReadonlyIndexNarrowPath.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.index_lanes Require Import Extension.
From Kcert.Forms.index_narrow Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition certify_readonly_index_narrow_step target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module) :
  option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  pose (bound:=replay_source_bound (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage serial))).
  destruct (structured_identity_bound_check bound (checked_body _ _ _ _ (SerialSourceStage serial))) eqn:Bounded;[|exact None].
  apply structured_identity_bound_check_spec in Bounded.
  destruct (forallb (fun id=>Nat.ltb id bound) (map fst (checked_parameters _ _ _ _ (SerialSourceStage serial)))) eqn:ArgumentBounds;
    [|exact None].
  apply (forallb_Forall_spec nat (fun id=>(id<bound)%nat) (fun id=>Nat.ltb id bound)
    (fun id=>Nat.ltb_lt id bound)) in ArgumentBounds.
  pose (execution:=plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_scoped_index_narrow (source_contract_index target) bound
    (source_initial_facts _ _ _ _ _ execution) W32 path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) as [refinement|];[|exact None].
  destruct (Nat.eqb (scoped_index_narrow_extra _ _ _ _ _ refinement) 0);[exact None|].
  apply Some.
  intros values entries arguments fuel final Contract Arguments Original.
  exists (scoped_index_narrow_extra _ _ _ _ _ refinement+fuel)%nat.
  assert (Context:check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)=Returned tt).
  { destruct fuel;cbn [eval_region_in_context] in Original;
      destruct (check_execution_context _ _) as [[]|reason| |reason|reason] eqn:CheckedContext;
      cbn [bind_execution] in Original;try discriminate;reflexivity. }
  eapply (scoped_index_narrow_complete _ _ _ _ _ refinement);
    [exact Context| |apply memory_initialized_extension_refl| |exact Bounded|exact Original].
  - eapply generated_argument_environment;[exact Contract|exact Arguments|apply source_facts_generated].
  - eapply bounded_arguments_absent_above;[exact ArgumentBounds|exact Arguments].
Defined.

Definition checked_readonly_index_narrow_extension target source selector schema
    (checked:checked_source_stage target source selector schema) (parameters:pass_parameters) :
  option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  pose (bound:=replay_source_bound (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage serial))).
  destruct (narrow_index_source bound parameters source) as [next|];[|exact None].
  exact (certify_readonly_index_narrow_step target source selector schema (SerialSourceStage serial) (parameter_sites parameters) next).
Defined.
Definition readonly_index_narrow_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="index.narrow_readonly";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_readonly_index_narrow_extension _ _ _ _ checked parameters|}.

(** * Registered exact causal upper-bound narrowing pass ([loop.narrow_causal_domain]).
    Clamps a causally guarded [scf.for] loop's upper bound to [min(hi, B)]
    (mode 0 / default) or directly to [B] when admission facts prove [B <= hi]
    (mode 1), removes the causal [arith.cmpi]/[scf.if] guard, and certifies
    exact bit-for-bit forward serial refinement via [certify_forward_serial_step]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR
  StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory
  KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.SourceAdmission.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract
  SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialStep.
From Kcert.Forms.loop_narrow_causal_domain Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

Definition certify_narrow_causal_domain_step target source selector schema
    (checked : checked_source_stage target source selector schema)
    (path : list nat) (next : normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched]; [|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun after => _)).
  destruct (list_equalb parameter_pair_eqb
    (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:Parameters; [|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Parameters.
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_narrow_causal_domain (source_contract_index target) ReturnExit
    (source_initial_facts _ _ _ _ _ execution) [] path
    (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage after))) as [refinement|]; [|exact None].
  apply Some; intros values entries arguments fuel final Contract Arguments Original.
  assert (Context : check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) = Returned tt).
  { destruct fuel; cbn [eval_region_in_context] in Original;
    destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:CheckedContext;
    cbn [bind_execution] in Original; try discriminate; reflexivity. }
  pose (candidate := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after)).
  assert (CandidateContract : input_contract_valid (source_contract_index target)
    (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage after))) schema values entries).
  { rewrite <- Parameters; exact Contract. }
  assert (CandidateArguments : attach_arguments
    (checked_parameters _ _ _ _ (SerialSourceStage after)) values = Returned arguments).
  { rewrite <- Parameters; exact Arguments. }
  destruct (source_execution_total _ _ _ _ _ candidate _ _ _ _ CandidateContract CandidateArguments Context)
    as [other [Candidate Initialized]].
  exists (source_execution_fuel _ _ _ _ _ candidate).
  destruct (narrow_causal_joint _ _ _ _ _ _ refinement (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    fuel (source_execution_fuel _ _ _ _ _ candidate) [] final [] other Context
    ltac:(eapply generated_argument_environment; [exact Contract|exact Arguments|apply source_facts_generated])
    (memory_initialized_extension_refl _) Original Candidate) as [_ SameMemory].
  subst other; exact Candidate.
Defined.

Definition checked_narrow_causal_domain_extension target source selector schema checked parameters :=
  match narrow_causal_domain_source parameters source with
  | Some next => certify_narrow_causal_domain_step target source selector schema checked
      (parameter_sites parameters) next
  | None => None
  end.

Definition narrow_causal_domain_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "loop.narrow_causal_domain";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters =>
       checked_narrow_causal_domain_extension _ _ _ _ checked parameters |}.

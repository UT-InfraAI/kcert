(** * Registered exact alignment specialization pass [loop.specialize_aligned].
    Supports 6 deterministic modes over normalized GPU serial functions:
    - [[0]] ([drop_empty_loop]): deletes a statically 0-trip plain void [scf.for].
    - [[1]] ([fold_unit_loop]): unfolds a statically 1-trip plain void [scf.for].
    - [[2; 1]] / [[2; 0]] ([specialize_if]): splices the statically taken branch of a void [scf.if].
    - [[3; 1]] / [[3; 0]] ([fold_compare]): folds an [arith.cmpi] on bounded [Index] operands to [i1] constant.
    - [[4; 1]] / [[4; 0]] ([fold_select]): eliminates a statically decided [arith.select].
    - [[5; 1]] / [[5; 0]] ([fold_compare_select]): atomically folds an [arith.cmpi] on bounded [Index]
      operands to [i1] constant and eliminates an immediately following [arith.select] using its result.
    All modes certify exact bitwise refinement via [certify_forward_serial_step]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ArgumentAdmission admission.SourceAdmission
  admission.PreciseContextualAdmission contextual.ContextualAdmission.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck
  SerialSourceReintake ForwardSerialStep.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_specialize_aligned Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

Theorem specialize_aligned_forward_sound :
  forall target source next selector schema
    (serial : checked_serial_source target source selector schema)
    (after : checked_serial_source target next selector schema)
    (Parameters : list_equalb parameter_pair_eqb
      (checked_parameters _ _ _ _ (SerialSourceStage serial))
      (checked_parameters _ _ _ _ (SerialSourceStage after)) = true)
    (refinement : specialize_region_rewrite (source_contract_index target) (fun _ => True)
      ReturnExit (source_initial_facts _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)))
      [] (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage after))),
    serial_forward_execution target source next selector schema serial after.
Proof.
  intros target source next selector schema serial after Parameters refinement
    values entries arguments fuel final Contract Arguments Original.
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Parameters.
  assert (Context : check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) = Returned tt).
  { destruct fuel; cbn [eval_region_in_context] in Original;
      destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:CheckedContext;
      cbn [bind_execution] in Original; try discriminate; reflexivity. }
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  pose (candidate := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after)).
  assert (CandidateContract : input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage after))) schema values entries).
  { rewrite <- Parameters; exact Contract. }
  assert (CandidateArguments : attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage after)) values = Returned arguments).
  { rewrite <- Parameters; exact Arguments. }
  destruct (source_execution_total _ _ _ _ _ candidate _ _ _ _ CandidateContract CandidateArguments Context)
    as [other [Candidate Initialized]].
  exists (source_execution_fuel _ _ _ _ _ candidate).
  destruct (specialize_region_joint _ _ _ _ _ _ _ refinement (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    fuel (source_execution_fuel _ _ _ _ _ candidate) [] final [] other I Context
    ltac:(eapply generated_argument_environment; [exact Contract | exact Arguments | apply source_facts_generated])
    (memory_initialized_extension_refl _) Original Candidate) as [Same Memory].
  subst other; exact Candidate.
Qed.

Definition certify_specialize_aligned_step target source selector schema
    (checked : checked_source_stage target source selector schema)
    (mode : specialize_mode) (path : list nat) (next : normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched]; [|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun after => _)).
  destruct (list_equalb parameter_pair_eqb
    (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:Parameters; [|exact None].
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_specialize_path (source_contract_index target) (fun _ => True)
    (serial_tile_primitive_checker (source_contract_index target))
    mode ReturnExit (source_initial_facts _ _ _ _ _ execution) [] path
    (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage after))) as [refinement|]; [|exact None].
  exact (Some (specialize_aligned_forward_sound target source next selector schema serial after Parameters refinement)).
Defined.

Definition checked_specialize_aligned_extension target source selector schema checked parameters :=
  match parameter_strings parameters,
        decode_specialize_mode (parameter_integers parameters),
        specialize_aligned_source parameters source with
  | [], Some mode, Some next =>
      certify_specialize_aligned_step target source selector schema checked
        mode (parameter_sites parameters) next
  | _, _, _ => None
  end.

Definition specialize_aligned_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "loop.specialize_aligned";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters =>
       checked_specialize_aligned_extension _ _ _ _ checked parameters |}.

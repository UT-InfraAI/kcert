(** * Registered [loop.hoist_invariant] exact pass.
    Hoists a loop-invariant primitive instruction (pure computation or readonly
    rank-one [memref.load] separated from all loop-body stores by the caller's
    input contract) from 0-based index [k] inside a [scf.for] loop (void or
    carried) to immediately before the loop, at any void-loop or conditional
    nesting depth.
    Certified via [certify_forward_serial_step] to [source_stage_refines] with
    exact memory equality and zero axioms. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import
  admission.AdmissionCertificate
  admission.ArgumentAdmission
  admission.SourceAdmission
  admission.PreciseContextualAdmission
  contextual.ContextualAdmission.
From Kcert.Framework Require Import
  SourcePass
  SourceLaunch
  SourceInputContract
  SourceAdmission
  SourceFamily
  SourceStepCheck
  SerialSourceReintake
  ForwardSerialStep.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_hoist_invariant Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

Definition certify_loop_hoist_invariant_step target source selector schema
  (checked : checked_source_stage target source selector schema)
  (path : list nat) (k : nat) (next : normalized_module)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched]; [|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun after => _)).
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_hoist_path
    (source_contract_index target) (fun _ => True)
    (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (serial_tile_primitive_checker (source_contract_index target))
    ReturnExit (source_initial_facts _ _ _ _ _ execution) []
    path k
    (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage after))) as [refinement|]; [|exact None].
  apply Some.
  intros values entries arguments fuel final Contract Arguments Original.
  assert (Context : check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) = Returned tt).
  { destruct fuel; cbn [eval_region_in_context] in Original;
    destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:CheckedContext;
    cbn [bind_execution] in Original; try discriminate; reflexivity. }
  exists (S fuel).
  eapply (hoist_region_forward _ _ _ _ _ _ _ _ _ refinement
    (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    fuel [] final I Context).
  - eapply generated_argument_environment; [exact Contract|exact Arguments|apply source_facts_generated].
  - exists values, entries, arguments; split; [exact Contract|split; [exact Arguments|intros id v Bound; exact Bound]].
  - apply memory_initialized_extension_refl.
  - exact Original.
Defined.

Definition checked_loop_hoist_invariant_extension target source selector schema checked parameters :=
  match hoist_invariant_index parameters, hoist_invariant_source parameters source with
  | Some k, Some next =>
      certify_loop_hoist_invariant_step target source selector schema checked
        (parameter_sites parameters) k next
  | _, _ => None
  end.

Definition loop_hoist_invariant_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "loop.hoist_invariant";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters =>
       checked_loop_hoist_invariant_extension _ _ _ _ checked parameters |}.

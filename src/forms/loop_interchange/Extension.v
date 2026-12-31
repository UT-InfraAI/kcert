(** * Registered [loop.interchange] source extension.
    Swaps adjacent carry-free perfect [scf.for] loops at any site path through
    enclosing void loops, supporting nested [ForInstruction] (void or carried),
    [IfInstruction], [DimInstruction], [CastInstruction], outer loop-invariant
    linear bases, inner bounded-loop spans, and cross-iteration disjoint
    multi-store footprints. Certified up to pointwise memory equivalence
    ([byte_memory_equiv]) under the stage's input contract.
    Parameters: [integers = []], [strings = []], [sites = path]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ArgumentAdmission admission.SourceAdmission
  admission.PreciseContextualAdmission contextual.ContextualAdmission
  reindex.EquivReplacement reindex.NestedInterchangeFootprint.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck
  SerialSourceReintake.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_reindex Require Import EquivStep.
From Kcert.Forms.loop_interchange Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

Definition certify_loop_interchange_step target source selector schema
    (checked : checked_source_stage target source selector schema) (path : list nat)
    (next : normalized_module) :
    option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial | launched]; [|exact None].
  refine (certify_equiv_serial_step target source selector schema serial next (fun after => _)).
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:Parameters; [|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Parameters.
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_nested_equiv_replacement_path (source_contract_index target) (fun _ => True)
    (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (serial_tile_primitive_checker (source_contract_index target))
    (loop_interchange_local_checker (source_contract_index target)
      (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema)
    ReturnExit (source_initial_facts _ _ _ _ _ execution) [] path
    (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage after))) as [refinement|]; [|exact None].
  apply Some; intros values entries arguments fuel final Contract Arguments Original.
  assert (Context : check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) = Returned tt).
  { destruct fuel; cbn [eval_region_in_context] in Original;
    destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:CheckedContext;
    cbn [bind_execution] in Original; try discriminate; reflexivity. }
  pose (candidate := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after)).
  assert (CandidateContract : input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage after))) schema values entries).
  { rewrite <- Parameters; exact Contract. }
  assert (CandidateArguments : attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage after)) values = Returned arguments).
  { rewrite <- Parameters; exact Arguments. }
  destruct (source_execution_total _ _ _ _ _ candidate _ _ _ _ CandidateContract CandidateArguments Context)
    as [other [Candidate Initialized]].
  exists (source_execution_fuel _ _ _ _ _ candidate), other.
  destruct (equiv_region_joint _ _ _ _ _ _ _ _ _ refinement (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    fuel (source_execution_fuel _ _ _ _ _ candidate) [] final [] other I Context
    ltac:(eapply generated_argument_environment; [exact Contract | exact Arguments | apply source_facts_generated])
    ltac:(exists values, entries, arguments; split; [exact Contract | split; [exact Arguments | intros id v Bound; exact Bound]])
    (memory_initialized_extension_refl _) Original Candidate) as [_ Memory].
  split; [exact Candidate | exact Memory].
Defined.

Definition checked_loop_interchange_extension target source selector schema checked parameters :=
  match loop_interchange_source parameters source with
  | Some next =>
    certify_loop_interchange_step target source selector schema checked (parameter_sites parameters) next
  | None => None
  end.

Definition loop_interchange_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "loop.interchange";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters =>
       checked_loop_interchange_extension _ _ _ _ checked parameters |}.

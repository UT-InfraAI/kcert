(** * Registered exact [loop.unroll_and_jam] pass for admitted serial sources.
    Unrolls [u] consecutive iterations ([2 <= u <= 8]) of a carry-free outer
    loop [for %i = 0 to %M step 1 { pre; inner; post }] and jams their [u]
    inner loops (multi-result carried reductions or read-only void loops) into
    one jammed inner loop with concatenated [iter_args] and results.
    Scope: [pre] and [inner_body] must be read-only (no [memref.store] inside
    the inner loop); writes occur in [post] to views contract-separated from
    all reads in [pre] and [inner_body]. Inner loops that write to memory are
    rejected fail-closed. Parameter interface ([parameter_strings = []]):
    - [parameter_integers = [u]] or [[u; 0]]: general mode with cleanup tail
      loop (valid for any constant or runtime [M >= 0]).
    - [parameter_integers = [u; 1]]: aligned mode omitting the cleanup tail
      loop (certified only when [M] is an exact constant divisible by [u]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ArgumentAdmission admission.SourceAdmission
  contextual.ContextualAdmission.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck
  SerialSourceReintake ForwardSerialStep.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_unroll_and_jam Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

Definition certify_unroll_and_jam_step target source selector schema
    (checked : checked_source_stage target source selector schema)
    (path : list nat) (fresh u : nat) (aligned : bool) (next : normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched]; [|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun after => _)).
  destruct (list_equalb parameter_pair_eqb
              (checked_parameters _ _ _ _ (SerialSourceStage serial))
              (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:Parameters; [|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Parameters.
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  destruct (certify_unroll_and_jam_path
              (source_contract_index target) (fun _ => True)
              (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
              fresh u aligned
              (serial_tile_primitive_checker (source_contract_index target))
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
  exists (source_execution_fuel _ _ _ _ _ candidate).
  destruct (uj_region_joint _ _ _ _ _ _ _ _ _ refinement
    (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (listed_memory entries) (argument_environment arguments) (listed_memory entries)
    fuel (source_execution_fuel _ _ _ _ _ candidate) [] final [] other I Context
    ltac:(eapply generated_argument_environment; [exact Contract|exact Arguments|apply source_facts_generated])
    ltac:(exists values, entries, arguments; split; [exact Contract|split; [exact Arguments|intros id v Bound; exact Bound]])
    (memory_initialized_extension_refl _) Original Candidate) as [Same Memory].
  subst other; exact Candidate.
Defined.

Definition checked_loop_unroll_and_jam_extension target source selector schema
    (checked : checked_source_stage target source selector schema)
    (parameters : pass_parameters)
    : option (source_step target source selector schema checked) :=
  match parse_unroll_and_jam_params parameters, unroll_and_jam_source parameters source, serial_tile_fresh_base source with
  | Some (u, aligned), Some next, Some fresh =>
      certify_unroll_and_jam_step target source selector schema checked
        (parameter_sites parameters) fresh u aligned next
  | _, _, _ => None
  end.

Definition loop_unroll_and_jam_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "loop.unroll_and_jam";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters => checked_loop_unroll_and_jam_extension _ _ _ _ checked parameters |}.

Theorem certify_unroll_and_jam_step_refines : forall target source selector schema
    (checked : checked_source_stage target source selector schema)
    path fresh u aligned next step,
  certify_unroll_and_jam_step target source selector schema checked path fresh u aligned next = Some step ->
  source_stage_refines target source (step_source _ _ _ _ _ step) selector schema
    checked (step_checked _ _ _ _ _ step).
Proof.
  intros target source selector schema checked path fresh u aligned next step _.
  exact (step_refinement _ _ _ _ _ step).
Qed.

Theorem checked_loop_unroll_and_jam_extension_refines : forall target source selector schema
    (checked : checked_source_stage target source selector schema)
    parameters step,
  checked_loop_unroll_and_jam_extension target source selector schema checked parameters = Some step ->
  source_stage_refines target source (step_source _ _ _ _ _ step) selector schema
    checked (step_checked _ _ _ _ _ step).
Proof.
  intros target source selector schema checked parameters step _.
  exact (step_refinement _ _ _ _ _ step).
Qed.

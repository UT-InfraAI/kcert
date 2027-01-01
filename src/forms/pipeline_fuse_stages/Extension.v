(** * Registered [StrictPassCatalog]-compatible extension for [pipeline.fuse_tile_stages] (Layer 5).

    Fuses adjacent void [scf.for] loops [ForA; ForB] over the same domain
    [(lo, hi, step)] at any enclosing void-loop path [parameter_sites parameters],
    covering BOTH producer-consumer tile fusion (with arbitrary tile-slice-owned
    intermediates) and sibling horizontal tile fusion (e.g. SwiGLU, LoRA).

    Certifies the rewritten module via [reintake_serial_source] and
    [certify_fuse_tile_stages_path], producing a genuine [source_step]
    ([SourceGuarantee.source_refines]) up to [byte_memory_equiv] with zero
    axioms ([Closed under the global context]). *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding
  StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence
  MemoryTotality FiniteMemory KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract PassInterface BaselineSource.
From Kcert.Analyses Require Import admission.AdmissionCertificate
  admission.ArgumentAdmission admission.SourceAdmission
  admission.PreciseContextualAdmission contextual.ContextualAdmission.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract
  SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake
  LaunchRefinement CompleteRefinement.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.pipeline_fuse_stages Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Equivalence-Refining Serial Step Builder *)

Definition serial_equiv_forward_execution target first second selector schema
    (before : checked_serial_source target first selector schema)
    (after : checked_serial_source target second selector schema) : Prop :=
  forall values entries arguments fuel final,
    input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (source_stage_parameters _ _ _ _ (SerialSourceStage before))) schema values entries ->
    attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage before)) values = Returned arguments ->
    eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
      ReturnExit [] (source_stage_body _ _ _ _ (SerialSourceStage before))
      (argument_environment arguments) (listed_memory entries) = Returned ([], final) ->
    exists candidate_fuel candidate_final,
      eval_region_in_context candidate_fuel (source_contract_index target) (source_contract_memory target)
        (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
        ReturnExit [] (source_stage_body _ _ _ _ (SerialSourceStage after))
        (argument_environment arguments) (listed_memory entries) = Returned ([], candidate_final) /\
      byte_memory_equiv final candidate_final.

Theorem equiv_forward_serial_stages_refine :
  forall target first second selector schema
    (before : checked_serial_source target first selector schema)
    (after : checked_serial_source target second selector schema),
    source_stage_parameters _ _ _ _ (SerialSourceStage before) =
    source_stage_parameters _ _ _ _ (SerialSourceStage after) ->
    serial_equiv_forward_execution target first second selector schema before after ->
    source_stage_refines _ _ _ _ _ (SerialSourceStage before) (SerialSourceStage after).
Proof.
  intros target first second selector schema before after Eparameters Hforward.
  apply complete_serial_stages_refine; [exact Eparameters|].
  intros values entries arguments fuel actual Hcontract Earguments Eactual.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Hlaunch _]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _
              (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
              _ _ _ _ Hcontract Earguments (serial_execution_context_checked _ Hlaunch))
    as [reference [Ereference _]].
  destruct (Hforward _ _ _ _ _ Hcontract Earguments Ereference)
    as [candidate_fuel [candidate_final [Ecandidate Hsame]]].
  assert (Efinal : candidate_final = actual).
  { eapply completed_thread_execution_unique with
      (control := initial_thread_control
                    (source_stage_body _ _ _ _ (SerialSourceStage after))
                    (argument_environment arguments))
      (memory := listed_memory entries);
      eapply eval_region_thread_execution;
      [exact Ecandidate | reflexivity | exact Eactual | reflexivity]. }
  subst candidate_final.
  exists (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))),
         reference.
  split; [exact Ereference | apply caller_result_equiv; exact Hsame].
Qed.

Definition certify_equiv_serial_step target source selector schema
    (serial : checked_serial_source target source selector schema)
    (next : normalized_module)
    (certify : forall after : checked_serial_source target next selector schema,
                 option (serial_equiv_forward_execution target source next selector schema serial after))
    : option (source_step target source selector schema (SerialSourceStage serial)).
Proof.
  destruct (reintake_serial_source target source next selector schema serial) as [next_checked|]; [|exact None].
  destruct (list_equalb parameter_pair_eqb
              (checked_parameters _ _ _ _ (SerialSourceStage serial))
              (checked_parameters _ _ _ _ (SerialSourceStage next_checked))) eqn:Eparameters; [|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  destruct (certify next_checked) as [Forward|]; [|exact None].
  refine (Some {| step_source := next;
                  step_checked := SerialSourceStage next_checked;
                  step_parameters := Eparameters;
                  step_refinement := _ |}).
  exact (equiv_forward_serial_stages_refine _ _ _ _ _ serial next_checked Eparameters Forward).
Defined.

(** ** 2. Certified Step & Registered Extension for [pipeline.fuse_tile_stages] *)

Definition certify_fuse_tile_stages_step target source selector schema
    (checked : checked_source_stage target source selector schema)
    (path : list nat) (next : normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial | launched]; [|exact None].
  refine (certify_equiv_serial_step target source selector schema serial next (fun after => _)).
  destruct (list_equalb parameter_pair_eqb
              (checked_parameters _ _ _ _ (SerialSourceStage serial))
              (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:Parameters; [|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Parameters.
  pose (execution := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).
  pose (params := checked_parameters _ _ _ _ (SerialSourceStage serial)).
  destruct (certify_fuse_tile_stages_path
              (source_contract_index target) (fun _ => True) params schema
              (serial_tile_primitive_checker (source_contract_index target))
              ReturnExit (source_initial_facts _ _ _ _ _ execution)
              (map fst params) [] path
              (checked_body _ _ _ _ (SerialSourceStage serial))
              (checked_body _ _ _ _ (SerialSourceStage after))) as [refinement|]; [|exact None].
  apply Some; intros values entries arguments fuel final Contract Arguments Original.
  assert (Context : check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) = Returned tt).
  { destruct fuel; cbn [eval_region_in_context] in Original;
      destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution] in Original;
      try discriminate; reflexivity. }
  pose (candidate := plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after)).
  assert (CandidateContract : input_contract_valid (source_contract_index target)
    (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage after))) schema values entries).
  { rewrite <- Parameters; exact Contract. }
  assert (CandidateArguments : attach_arguments
    (checked_parameters _ _ _ _ (SerialSourceStage after)) values = Returned arguments).
  { rewrite <- Parameters; exact Arguments. }
  destruct (source_execution_total _ _ _ _ _ candidate _ _ _ _
              CandidateContract CandidateArguments Context) as [other [Candidate _]].
  exists (source_execution_fuel _ _ _ _ _ candidate), other.
  destruct (equiv_region_joint _ _ _ _ _ _ _ _ _ _ refinement
              (source_contract_memory target)
              (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
              (listed_memory entries) (argument_environment arguments) (listed_memory entries)
              fuel (source_execution_fuel _ _ _ _ _ candidate) [] final [] other
              I Context
              ltac:(eapply generated_argument_environment; [exact Contract | exact Arguments | apply source_facts_generated])
              ltac:(exists values, entries, arguments; split; [exact Contract | split; [exact Arguments | intros id v Bound; exact Bound]])
              (argument_environment_bounded_by _ _ _ Arguments)
              (memory_initialized_extension_refl _)
              Original Candidate) as [_ Memory].
  split; [exact Candidate | exact Memory].
Defined.

Definition checked_fuse_tile_stages_extension target source selector schema
    (checked : checked_source_stage target source selector schema)
    (parameters : pass_parameters)
    : option (source_step target source selector schema checked) :=
  match fuse_tile_stages_source parameters source with
  | Some next =>
      certify_fuse_tile_stages_step target source selector schema checked
        (parameter_sites parameters) next
  | None => None
  end.

Definition fuse_tile_stages_extension target selector schema : source_extension target selector schema :=
  {| source_extension_name := "pipeline.fuse_tile_stages";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply :=
       fun source checked parameters =>
         checked_fuse_tile_stages_extension target source selector schema checked parameters |}.

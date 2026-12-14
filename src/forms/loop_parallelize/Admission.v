(** * Universal collective admission for checked parallel preparation.
    The original caller contract supplies every invocation premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  Progress CollectiveRank OperationalConfluence PhaseAdmission SourceInitialization Invocation CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationFootprints execution.IterationIndependence execution.IterationControl collective.IterationCollective base.LaunchInitialization admission.MappedCollectiveAdmission affine.GridStride.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded Generated Preparation MappedRefinement.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_parallel_iteration_shape : forall target source selector schema checked parameters
    (prepared:parallel_preparation target source selector schema checked parameters),
  exists prefix upper induction body footprints,
    forallb pure_prefix_instruction (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))=true /\
    region_iteration_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked)) induction body=Some footprints /\
    iteration_footprints_independent (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema footprints /\
    decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))))=
      iteration_prefix_region (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))
        (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+5)%nat upper (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+6)%nat induction body.
Proof.
  intros target source selector schema checked parameters prepared.
  destruct (parallel_decoded_rewrite_shape _ _ _ _ _ (mapped_decoded_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))
    as [prefix [lower [upper [step [induction [body [Hpure [Hpath [Eoriginal Ecandidate]]]]]]]]].
  rewrite (mapped_site_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) in Hpath;inversion Hpath as [Einstruction].
  destruct (parallel_independence_checked _ _ _ _ _ _ prepared) as [footprints [Efootprints Hindependent]].
  cbn [loop_iteration_footprints] in Efootprints;rewrite Einstruction in Efootprints.
  exists prefix,upper,induction,body,footprints;split.
  - rewrite forallb_app,Hpure,parallel_generated_pure;reflexivity.
  - split;[exact Efootprints|];split;[exact Hindependent|exact Ecandidate].
Qed.

Theorem prepared_parallel_iteration_owned : forall target source selector schema checked parameters
    (prepared:parallel_preparation target source selector schema checked parameters)
    values entries invocation grid block prefix upper induction body footprints,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) selector
    (source_launch_input (mapped_launch_plan _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) (serial_input values entries))=Returned invocation ->
  mapped_prepared_shape _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)=parallel_shape grid block ->
  forallb pure_prefix_instruction (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))=true ->
  region_iteration_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked)) induction body=Some footprints ->
  decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))))=
    iteration_prefix_region (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))
      (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+5)%nat upper (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+6)%nat induction body ->
  exists arguments,attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage checked)) values=Returned arguments /\
    forall state,reachable_collective (prepared_initial invocation) state ->
    iteration_collective_owned (checked_parameters _ _ _ _ (SerialSourceStage checked)) values
      (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))) (argument_environment arguments)
      (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+5)%nat upper (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+6)%nat induction body
      (parallel_context_owner block) (grid_stride grid block) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation grid block prefix upper induction body footprints
    Hi Hglobals Ep Eshape Hprefix Hbody Ecandidate.
  destruct (mapped_initialized _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite <-(mapped_parameters_equal _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) in Earguments.
  exists arguments;split;[exact Earguments|].
  assert (Hstride:0<grid_stride grid block<scalar_half (source_contract_index target) Index).
  { pose proof (mapped_stride_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) as E;rewrite Eshape in E;cbn [parallel_shape launch_grid launch_block dim_x] in E.
    rewrite Bool.andb_true_iff,!Z.ltb_lt in E;exact E. }
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (parallel_shape grid block)).
  { rewrite Einitial,Eshape;reflexivity. }
  apply (iteration_collective_reachable _ _ _ _ _ _ _ _ _ _ _ footprints (listed_memory entries)).
  - exact Hprefix.
  - exact Hbody.
  - eapply attached_parameter_environment;[|exact Earguments].
    destruct (launch_kernel_check_sound _ _ _ (mapped_kernel_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))) as [_ [Hids Hrest]].
    rewrite <-(mapped_parameters_equal _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) in Hids;exact Hids.
  - rewrite Hsettings;exact Hstride.
  - rewrite Hsettings;intros context Hcontext;eapply parallel_context_owner_range;exact Hcontext.
  - rewrite Hsettings;intros context env Hcontext Eenv.
    destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
    apply (parallel_full_prefix_bindings prefix (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) (source_contract_index target) (baseline_launch (selected_contract target)) context grid block
      (argument_environment arguments) env);[eapply bound_context_execution;exact Hcontext|exact Hshape|exact Hstride|exact Eenv].
  - intros state Hr;eapply (mapped_collective_invariant _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared));[exact Hi|exact Hglobals|exact Ep|exact Hr].
  - rewrite Einitial,Ecandidate;apply iteration_initial_launch_owned.
    exact (initialization_contexts_checked _ _ _ _ (mapped_initialization _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))).
Qed.

Theorem prepared_parallel_phase_certificate : forall target source selector schema checked parameters
    (prepared:parallel_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) selector
    (source_launch_input (mapped_launch_plan _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) (serial_input values entries))=Returned invocation ->
  phase_source_certificate (prepared_initial invocation).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (parallel_parameter_schema_exact _ _ _ (mapped_schema_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)))
    as [grid [block [Esites [Eintegers [Estrings [Eshape Hdimensions]]]]]].
  destruct (prepared_parallel_iteration_shape _ _ _ _ _ _ prepared)
    as [prefix [upper [induction [body [footprints [Hprefix [Hbody [Hindependent Ecandidate]]]]]]]].
  destruct (prepared_parallel_iteration_owned _ _ _ _ _ _ prepared _ _ _ _ _ _ _ _ _ _
    Hi Hglobals Ep Eshape Hprefix Hbody Ecandidate) as [arguments [Earguments Howned]].
  assert (Hadmitted:forall state,reachable_collective (prepared_initial invocation) state ->
    mapped_collective_admitted (listed_memory entries) state).
  { intros state Hr;eapply (mapped_collective_invariant _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared));[exact Hi|exact Hglobals|exact Ep|exact Hr]. }
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (parallel_shape grid block)).
  { destruct (mapped_initialized _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
      as [reference [attached [Ereference [Eattached Einitial]]]].
    rewrite Ep in Ereference;inversion Ereference;subst reference;rewrite Einitial,Eshape;reflexivity. }
  assert (Hstride:0<grid_stride grid block<scalar_half (source_contract_index target) Index).
  { pose proof (mapped_stride_checked _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) as E;rewrite Eshape in E;cbn [parallel_shape launch_grid launch_block dim_x] in E.
    rewrite Bool.andb_true_iff,!Z.ltb_lt in E;exact E. }
  destruct (prepared_source_initial_valid _ _ _ _ _ Ep) as [[Hvalid Hgrid] Hpositive].
  constructor.
  - constructor.
    + exact Hpositive.
    + exact Hvalid.
    + intros state Hr;apply (mapped_collective_local_safety (listed_memory entries));apply Hadmitted;exact Hr.
    + intros state Hr;apply (mapped_collective_uniform (listed_memory entries));apply Hadmitted;exact Hr.
    + intros state Hr;apply (iteration_collective_frontier
        (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema values entries
        (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))) (argument_environment arguments)
        (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+5)%nat upper (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+6)%nat induction body
        (parallel_context_owner block) (grid_stride grid block) footprints state).
      * rewrite (reachable_collective_settings _ _ Hr),Hsettings;exact Hi.
      * exact Hprefix.
      * exact Hbody.
      * exact Hindependent.
      * exact (proj1 Hstride).
      * rewrite (reachable_collective_settings _ _ Hr),Hsettings;intros context Hcontext;eapply parallel_context_owner_range;exact Hcontext.
      * rewrite (reachable_collective_settings _ _ Hr),Hsettings;intros first second Hfirst Hsecond Eowner;
          eapply parallel_context_owner_injective;[exact Hfirst|exact Hsecond|exact Eowner].
      * apply initialized_extension_headers_equal;exact (proj1 (Hadmitted state Hr)).
      * eapply reachable_collective_valid;[exact Hvalid|exact Hr].
      * apply Howned;exact Hr.
  - intros state Hr;apply (mapped_collective_layouts (listed_memory entries));apply Hadmitted;exact Hr.
  - intros schedule final events E;apply (iteration_collective_phase_order
      (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema values entries
      (prefix++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))) (argument_environment arguments)
      (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+5)%nat upper (mapped_decoded_base _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)+6)%nat induction body
      (parallel_context_owner block) (grid_stride grid block) footprints (prepared_initial invocation) schedule final events).
    + rewrite Hsettings;exact Hi.
    + exact Hprefix.
    + exact Hbody.
    + exact Hindependent.
    + exact (proj1 Hstride).
    + rewrite Hsettings;intros context Hcontext;eapply parallel_context_owner_range;exact Hcontext.
    + rewrite Hsettings;intros first second Hfirst Hsecond Eowner;
        eapply parallel_context_owner_injective;[exact Hfirst|exact Hsecond|exact Eowner].
    + intros state Hr;split;[apply initialized_extension_headers_equal;exact (proj1 (Hadmitted state Hr))|apply Howned;exact Hr].
    + exact E.
Qed.

Definition prepared_parallel_admitted target source selector schema checked parameters
    (prepared:parallel_preparation target source selector schema checked parameters)
    : admitted_launch_source target (mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared)) selector schema :=
  mapped_admitted _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared) (prepared_parallel_phase_certificate _ _ _ _ _ _ prepared).
Theorem prepared_parallel_refines : forall target source selector schema checked parameters
    (prepared:parallel_preparation target source selector schema checked parameters),
  source_stage_refines _ _ _ _ _ (SerialSourceStage checked)
    (LaunchedSourceStage (prepared_parallel_admitted _ _ _ _ _ _ prepared)).
Proof. intros;apply mapped_refines. Qed.

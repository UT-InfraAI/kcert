(** * Exact source refinement for every checked elementwise mapping.
    A form supplies its phase certificate; admission, the exact run and the
    refinement are proved once. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace Progress
  CompactParticipants SourceInitialization Invocation SerialInvocation SingleThread FixedViews NormalizedInvocation MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract BaselineSource SourceRefinement.
From Kcert.Spec.machine Require Import CollectiveRank OperationalConfluence.
From Kcert.Analyses Require Import memory.GlobalMemoryContext mapping.ElementwiseMappingRefinement mapping.SerialElementwiseForm base.LaunchInitialization admission.MappedCollectiveAdmission admission.MappedSourceAdmission prefix.PurePrefix prefix.PurePrefixCorrespondence affine.GridStride admission.SourceAdmission execution.IterationControl.
From Kcert.Spec.machine Require Import AddressBinding PhaseAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded Generated Preparation.
From Kcert.Framework Require Import CollectiveSourceRefinement.
Import ListNotations.
Open Scope Z_scope.

Definition mapped_phase_certificate target source selector schema checked parameters
    (prepared:mapped_preparation target source selector schema checked parameters) :=
  forall values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  phase_source_certificate (prepared_initial invocation).

Definition mapped_admitted target source selector schema checked parameters
    (prepared:mapped_preparation target source selector schema checked parameters)
    (phase:mapped_phase_certificate target source selector schema checked parameters prepared)
    : admitted_launch_source target (mapped_next_source _ _ _ _ _ _ prepared) selector schema.
Proof.
  refine {|launch_source_contract:=mapped_next_contract _ _ _ _ _ _ prepared;
    launch_source_plan:=mapped_launch_plan _ _ _ _ _ _ prepared|}.
  - destruct (serial_source_contract_nonempty _ _ _ _ checked) as [input Hinput].
    destruct Hinput as [values [entries [Einput [Hi Hglobals]]]];subst input.
    exists (serial_input values entries);exists values,entries;split;[reflexivity|];split;[|exact Hglobals].
    change (input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries) in Hi.
    unfold decoded_input_contract;rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    unfold decoded_input_contract in Hi;rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    destruct (mapped_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [invocation [arguments [Einvocation Hrest]]];exists invocation;exact Einvocation.
  - intros input invocation [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    unfold decoded_input_contract in Hi;rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    exact (phase values entries invocation Hi Hglobals Ep).
Defined.

Theorem mapped_exact_run : forall target source selector schema checked parameters
    (prepared:mapped_preparation target source selector schema checked parameters) values entries arguments invocation fuel reference,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true -> attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage checked)) values=Returned arguments ->
  prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (checked_body _ _ _ _ (SerialSourceStage checked)) (argument_environment arguments) (listed_memory entries)=Returned ([],reference) ->
  exists schedule final events,run_trace schedule (prepared_initial invocation)=Returned (final,events) /\ collective_finished final /\
    collective_memory final=reference.
Proof.
  intros target source selector schema checked parameters prepared values entries arguments invocation fuel reference Hi Hglobals Earguments Ep Eeval.
  destruct (mapped_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [actual [attached [Eactual [Eattached Estate]]]].
  rewrite Ep in Eactual;inversion Eactual;subst actual.
  assert (Enext:attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))
    values=Returned arguments) by (rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared);exact Earguments).
  rewrite Enext in Eattached;inversion Eattached;subst attached.
  destruct (parallel_parameter_schema_exact _ _ _ (mapped_schema_checked _ _ _ _ _ _ prepared))
    as [grid [block [Hsites [Hintegers [Hstrings [Eshape Hdimensions]]]]]].
  assert (Hlaunch:check_launch (baseline_launch (selected_contract target)) (parallel_shape grid block)=Returned tt) by
    (rewrite <-Eshape;exact (mapped_launch_checked _ _ _ _ _ _ prepared)).
  assert (Hstride:0<grid_stride grid block<scalar_half (source_contract_index target) Index).
  { pose proof (mapped_stride_checked _ _ _ _ _ _ prepared) as H;rewrite Eshape in H;
      cbn [parallel_shape launch_grid launch_block dim_x] in H;rewrite Bool.andb_true_iff,!Z.ltb_lt in H;exact H. }
  pose (base:=mapped_decoded_base _ _ _ _ _ _ prepared).
  pose (form:=mapped_original_form _ _ _ _ _ _ prepared).
  pose (description:=serial_elementwise_data _ _ form).
  pose (settings:=baseline_settings target (parallel_shape grid block)).
  pose (contexts:=materialize_participants (parallel_shape grid block) CompleteLaunchParticipants).
  pose (full:=iteration_prefix_region (elementwise_prefix description++parallel_decoded_generated base) (base+5)%nat
    (elementwise_upper description) (base+6)%nat (elementwise_induction description) (elementwise_body description)).
  assert (Ebody:decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))=full)
    by (exact (mapped_form_mapping_checked _ _ _ _ _ _ prepared)).
  rewrite Eshape,Ebody in Estate;fold settings contexts in Estate.
  pose proof (mapped_collective_invariant _ _ _ _ _ _ prepared values entries invocation Hi Hglobals Ep
    (prepared_initial invocation) (ReachInitial _)) as Hadmitted.
  rewrite Estate in Hadmitted;destruct Hadmitted as [Hmemory Hpool].
  cbn [initial_launch_state collective_settings collective_threads] in Hpool.
  assert (Hchecked:Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts).
  { pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (mapped_initialization _ _ _ _ _ _ prepared))) as H;
      rewrite Eshape in H;exact H. }
  assert (Hcontexts:contexts<>[]).
  { intros Eempty;pose proof (materialized_participant_count (parallel_shape grid block)) as Ecount;fold contexts in Ecount;
      rewrite Eempty,parallel_participant_count in Ecount;cbn [length] in Ecount;lia. }
  assert (Hserial:check_execution_context (source_contract_index target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)=Returned tt).
  { destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
      as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hserial_launch Hrest]]]]]]]]].
    apply serial_execution_context_checked;exact Hserial_launch. }
  assert (Hresult:exists schedule events final,run_trace schedule
    (initial_launch_state settings (baseline_barriers (selected_contract target)) contexts full (argument_environment arguments) (listed_memory entries))=
      Returned (final,events) /\ collective_finished final /\ collective_memory final=reference).
  { eapply (elementwise_mapping_complete_memory base settings (baseline_barriers (selected_contract target)) descriptor_injective
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (checked_body _ _ _ _ (SerialSourceStage checked)) form (parallel_decoded_generated base) (base+5)%nat (base+6)%nat
    (parallel_context_owner block) (grid_stride grid block) contexts (argument_environment arguments) (listed_memory entries) fuel reference
    Hserial Hcontexts (caller_memory_global_domains _ Hglobals) Hchecked).
  - intros context Hin;apply parallel_context_owner_range with (limits:=settings_limits settings).
    apply (proj1 (Forall_forall _ _) Hchecked);exact Hin.
  - apply (parallel_materialized_owners_unique _ _ _ Hlaunch).
  - intros value Hvalue;apply (parallel_materialized_owners_complete _ _ _ _ Hlaunch Hvalue).
  - apply parallel_generated_fresh_below.
  - apply parallel_generated_pure.
  - intros context Hin parent Eparent;apply (parallel_full_prefix_bindings (elementwise_prefix description) base
      (source_contract_index target) (baseline_launch (selected_contract target)) context grid block (argument_environment arguments) parent).
    + apply bound_context_execution with (shape:=parallel_shape grid block);apply (proj1 (Forall_forall _ _) Hchecked);exact Hin.
    + apply (proj1 (check_bound_launch_context_sound _ _ _ ((proj1 (Forall_forall _ _) Hchecked) _ Hin))).
    + exact Hstride.
    + exact Eparent.
  - intros context Hin.
    assert (Hmember:In (single_thread context (initial_thread_control full (argument_environment arguments)))
      (initial_launch_threads contexts full (argument_environment arguments))).
    { unfold initial_launch_threads;apply in_map_iff;exists context;split;[reflexivity|exact Hin]. }
    pose proof ((proj1 (Forall_forall _ _) Hpool) _ Hmember) as Hparticipant.
    destruct Hparticipant as [actual [control [Ethread [Hcontext [Hcontrol Hviews]]]]].
    inversion Ethread;subst actual control;split;[exact Hcontrol|];split;[exact Hviews|].
    destruct (mapped_thread_complete _ _ _ _ _ _ prepared (baseline_launch (selected_contract target)) context values entries arguments
      Hi Enext (bound_context_execution _ _ _ Hcontext) ltac:(rewrite Eshape;apply (proj1 (check_bound_launch_context_sound _ _ _ Hcontext))))
      as [next Enext_body].
    set (budget:=N.to_nat (mapped_execution_budget _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ prepared))) in Enext_body.
    rewrite Ebody in Enext_body;exists budget,next;exact Enext_body.
  - exact Eeval. }
  destruct Hresult as [schedule [events [final [Erun [Hfinished Ememory]]]]].
  exists schedule,final,events;rewrite Estate;split;[exact Erun|auto].
Qed.

Theorem mapped_refines : forall target source selector schema checked parameters
    (prepared:mapped_preparation target source selector schema checked parameters) phase,
  source_stage_refines _ _ _ _ _ (SerialSourceStage checked)
    (LaunchedSourceStage (mapped_admitted _ _ _ _ _ _ prepared phase)).
Proof.
  intros target source selector schema checked parameters prepared phase.
  apply complete_collective_stage_refines.
  - exact (mapped_parameters_equal _ _ _ _ _ _ prepared).
  - intros values entries arguments fuel reference invocation Hi Hglobals Earguments Eeval Eprepare.
    destruct (mapped_exact_run _ _ _ _ _ _ prepared values entries arguments invocation fuel reference
      Hi Hglobals Earguments Eprepare Eeval) as [schedule [final [events [Erun [Hfinished Ememory]]]]].
    exists schedule,final,events;split;[exact Erun|];split;[exact Hfinished|].
    change (byte_memory_equiv (caller_result (serial_input values entries) reference)
      (caller_result (serial_input values entries) (collective_memory final))).
    rewrite Ememory;apply byte_memory_equiv_refl.
Qed.

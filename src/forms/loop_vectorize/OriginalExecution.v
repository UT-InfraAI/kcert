(** * The current mapped source has the same successful scalar reference.
    Structure and execution are checked again from the current AST.
    Existing complete mapping correspondence constructs an actual run. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier
  CompactParticipants SingleThread FixedViews NormalizedInvocation SourceInitialization Invocation Progress AddressBinding Trace PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import mapping.ElementwiseMappingRefinement memory.GlobalMemoryContext prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl admission.MappedCollectiveAdmission admission.MappedSourceAdmission base.LaunchInitialization affine.GridStride mapping.SerialElementwiseForm admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded Generated.
From Kcert.Forms.loop_vectorize Require Import Description Preparation Facts Invocation Reference RuntimeFacts.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_vector_original_complete_run : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) grid block values entries arguments invocation
    reference_context reference_memory,
  source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)=parallel_shape grid block ->
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  attach_arguments (checked_parameters _ _ _ _ checked) values=Returned arguments ->
  source_stage_prepare _ _ _ _ checked (serial_input values entries)=Returned invocation ->
  check_execution_context (source_contract_index target) reference_context=Returned tt ->
  let description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared) in
  let reference:=vector_reference _ _ _ _ _ _ prepared in
  eval_region_in_context (source_execution_fuel _ _ _ _ _ (vector_reference_execution _ _ _ _ _ reference))
    (source_contract_index target) (source_contract_memory target) reference_context ReturnExit []
    (vector_serial_reference_region description (vector_reference_lower _ _ _ _ _ reference) (vector_reference_step _ _ _ _ _ reference))
    (argument_environment arguments) (listed_memory entries)=Returned ([],reference_memory) ->
  exists schedule events finished,run_trace schedule (prepared_initial invocation)=Returned (finished,events) /\
    collective_finished finished /\ collective_memory finished=reference_memory.
Proof.
  intros target source selector schema checked parameters prepared grid block values entries arguments invocation reference_context reference_memory
    Eshape Hi Hglobals Earguments Ep Hreference description reference Eeval.
  set (settings:=baseline_settings target (parallel_shape grid block)).
  set (contexts:=materialize_participants (parallel_shape grid block) CompleteLaunchParticipants).
  destruct (prepared_vector_original_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [actual [attached [Eactual [Eattached Estate]]]].
  rewrite Ep in Eactual;inversion Eactual;subst actual.
  rewrite Earguments in Eattached;inversion Eattached;subst attached.
  pose proof (prepared_vector_original_invariant _ _ _ _ _ _ prepared _ _ _ Hi Hglobals Ep _ (ReachInitial _)) as Hadmitted.
  pose proof (vector_mapped_shape _ (vector_original_form _ _ _ _ _ _ prepared)) as Eoriginal;fold description in Eoriginal.
  assert (Ebody:checked_body _ _ _ _ checked=iteration_prefix_region
    (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (vector_mapping_base description+5)%nat (vector_original_upper description) (vector_mapping_base description+6)%nat
    (vector_original_induction description) (vector_original_body description)).
  { rewrite Eoriginal;unfold vector_described_mapped_region,parallel_decoded_mapping,parallel_prepend,iteration_prefix_region;
    rewrite fold_right_app;reflexivity. }
  rewrite Estate,Eshape,Ebody in Hadmitted;fold settings contexts in Hadmitted.
  destruct Hadmitted as [Hmemory Hpool].
  assert (Hlaunch:check_launch (settings_limits settings) (parallel_shape grid block)=Returned tt).
  { pose proof (initialization_shape_checked _ _ _ _ (vector_original_initialization _ _ _ _ _ _ prepared)) as H;rewrite Eshape in H;exact H. }
  assert (Hchecked:Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts).
  { pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (vector_original_initialization _ _ _ _ _ _ prepared))) as H;
    rewrite Eshape in H;exact H. }
  assert (Hstride:0<grid_stride grid block<scalar_half (source_contract_index target) Index).
  { pose proof (vector_stride_checked _ _ _ _ _ _ prepared) as H;rewrite Eshape in H;unfold vector_stride_check in H;
    cbn [parallel_shape launch_grid launch_block dim_x] in H;rewrite Bool.andb_true_iff,!Z.ltb_lt in H;exact H. }
  assert (Hnonempty:contexts<>[]).
  { intros Eempty;pose proof (materialized_participant_count (parallel_shape grid block)) as Ecount;fold contexts in Ecount;
    rewrite Eempty,parallel_participant_count in Ecount;cbn [length] in Ecount;
    pose proof (Z2Nat.id (grid_stride grid block) ltac:(lia));lia. }
  set (form:=vector_reference_form _ _ _ _ _ reference).
  set (data:=serial_elementwise_data _ _ form).
  assert (Edata:data=vector_serial_reference_description description (vector_reference_lower _ _ _ _ _ reference)
    (vector_reference_step _ _ _ _ _ reference)) by (exact (vector_reference_data _ _ _ _ _ reference)).
  assert (Hresult:exists schedule events finished,run_trace schedule
    (initial_launch_state settings (baseline_barriers (selected_contract target)) contexts
      (iteration_prefix_region (elementwise_prefix data++parallel_decoded_generated (vector_mapping_base description))
        (vector_mapping_base description+5)%nat (elementwise_upper data) (vector_mapping_base description+6)%nat
        (elementwise_induction data) (elementwise_body data)) (argument_environment arguments) (listed_memory entries))=
      Returned (finished,events) /\ collective_finished finished /\ collective_memory finished=reference_memory).
  { eapply (elementwise_mapping_complete_memory (vector_mapping_base description) settings (baseline_barriers (selected_contract target))
      descriptor_injective reference_context _ form (parallel_decoded_generated (vector_mapping_base description))
      (vector_mapping_base description+5)%nat (vector_mapping_base description+6)%nat
      (parallel_context_owner block) (grid_stride grid block) contexts (argument_environment arguments) (listed_memory entries)
      _ reference_memory Hreference Hnonempty (caller_memory_global_domains _ Hglobals) Hchecked).
    - intros context Hin;eapply parallel_context_owner_range;apply (proj1 (Forall_forall _ _) Hchecked);exact Hin.
    - exact (parallel_materialized_owners_unique _ _ _ Hlaunch).
    - intros value Hvalue;exact (parallel_materialized_owners_complete _ _ _ _ Hlaunch Hvalue).
    - apply parallel_generated_fresh_below.
    - apply parallel_generated_pure.
    - intros context Hin parent Eparent;eapply parallel_full_prefix_bindings;
        [eapply bound_context_execution;apply (proj1 (Forall_forall _ _) Hchecked);exact Hin|
         exact (proj1 (check_bound_launch_context_sound _ _ _ ((proj1 (Forall_forall _ _) Hchecked _ Hin))))|
         exact Hstride|exact Eparent].
    - unfold description,form;rewrite (vector_reference_data _ _ _ _ _ reference).
      fold description;cbn [vector_serial_reference_description elementwise_prefix elementwise_upper elementwise_induction elementwise_body].
      set (mapped_region:=iteration_prefix_region
        (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
        (vector_mapping_base description+5)%nat (vector_original_upper description) (vector_mapping_base description+6)%nat
        (vector_original_induction description) (vector_original_body description)).
      intros context Hin.
      assert (Hmember:In (single_thread context (initial_thread_control mapped_region (argument_environment arguments)))
        (initial_launch_threads contexts mapped_region (argument_environment arguments)))
        by (unfold initial_launch_threads;apply in_map_iff;exists context;split;[reflexivity|exact Hin]).
      cbn [initial_launch_state collective_settings collective_threads] in Hpool.
      destruct (proj1 (Forall_forall _ _) Hpool _ Hmember) as [same [control [Ethread [Hcontext [Hcontrol Hviews]]]]].
      inversion Ethread;subst same control;split;[exact Hcontrol|];split;[exact Hviews|].
      destruct (mapped_source_execution_total _ _ _ _ _ _ (vector_original_execution _ _ _ _ _ _ prepared)
        (settings_limits settings) context values entries arguments Hi Earguments (bound_context_execution _ _ _ Hcontext)
        ltac:(rewrite Eshape;exact (proj1 (check_bound_launch_context_sound _ _ _ Hcontext)))) as [written [Ewhole Hwritten]].
      remember (N.to_nat (mapped_execution_budget _ _ _ _ _ _
        (vector_original_execution _ _ _ _ _ _ prepared))) as mapped_fuel in Ewhole.
      rewrite Ebody in Ewhole;exists mapped_fuel,written;exact Ewhole.
    - exact Eeval. }
  rewrite Edata in Hresult;cbn [vector_serial_reference_description elementwise_prefix elementwise_upper elementwise_induction elementwise_body] in Hresult.
  rewrite Estate,Eshape,Ebody;exact Hresult.
Qed.

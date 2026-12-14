(** * Actual checked source execution supplies the common scalar reference.
    Original mapped admission establishes portable count and stride bounds.
    The reference uses a checked physical launch participant. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier
  CompactParticipants SingleThread FixedViews NormalizedInvocation SourceInitialization Invocation AddressBinding Trace Progress PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings execution.IterationControl admission.MappedCollectiveAdmission admission.MappedSourceAdmission mapping.MappedIterationSetup admission.SourceAdmission correspondence.SerialLoopEvaluation base.LaunchInitialization affine.GridStride mapping.SerialElementwiseForm.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded Generated.
From Kcert.Forms.loop_vectorize Require Import Description Preparation Facts Invocation Reference RuntimeFacts.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_vector_reference_runtime : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) grid block values entries,
  source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)=parallel_shape grid block ->
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  let description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared) in
  let reference:=vector_reference _ _ _ _ _ _ prepared in
  exists arguments context first count body_fuel final,
    attach_arguments (checked_parameters _ _ _ _ checked) values=Returned arguments /\
    check_execution_context (source_contract_index target) (PhysicalContext (baseline_launch (selected_contract target)) context)=Returned tt /\
    eval_pure_prefix (source_contract_index target) (PhysicalContext (baseline_launch (selected_contract target)) context)
      (vector_common_prefix description) (argument_environment arguments)=Returned first /\
    first (vector_original_upper description)=Some (ScalarBinding (Bits Index count)) /\
    0<=count<scalar_half (source_contract_index target) Index /\
    0<grid_stride grid block<scalar_half (source_contract_index target) Index /\
    count+grid_stride grid block<=scalar_half (source_contract_index target) Index /\
    eval_region_in_context (source_execution_fuel _ _ _ _ _ (vector_reference_execution _ _ _ _ _ reference))
      (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) context) ReturnExit []
      (vector_serial_reference_region description (vector_reference_lower _ _ _ _ _ reference) (vector_reference_step _ _ _ _ _ reference))
      (argument_environment arguments) (listed_memory entries)=Returned ([],final) /\
    run_runtime_for body_fuel (source_contract_index target) []
      (loop_region_body (source_contract_index target) (iteration_parent first) (vector_original_induction description) [] []
        (vector_original_body description)
        (eval_region_in_context body_fuel (source_contract_index target) (source_contract_memory target)
          (PhysicalContext (baseline_launch (selected_contract target)) context)))
      0 count 1 [] (listed_memory entries)=Returned ([],final).
Proof.
  intros target source selector schema checked parameters prepared grid block values entries Eshape Hi Hglobals description reference.
  set (settings:=baseline_settings target (parallel_shape grid block)).
  set (contexts:=materialize_participants (parallel_shape grid block) CompleteLaunchParticipants).
  destruct (prepared_vector_original_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [invocation [arguments [Ep [Earguments Estate]]]].
  pose proof (prepared_vector_original_invariant _ _ _ _ _ _ prepared _ _ _ Hi Hglobals Ep _ (ReachInitial _)) as Hadmitted.
  rewrite Estate,Eshape in Hadmitted;fold settings contexts in Hadmitted.
  destruct Hadmitted as [Hmemory Hpool].
  assert (Hchecked:Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts).
  { pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _
      (vector_original_initialization _ _ _ _ _ _ prepared))) as H;rewrite Eshape in H;exact H. }
  assert (Hstride:0<grid_stride grid block<scalar_half (source_contract_index target) Index).
  { pose proof (vector_stride_checked _ _ _ _ _ _ prepared) as H;rewrite Eshape in H.
    unfold vector_stride_check in H;cbn [parallel_shape launch_grid launch_block dim_x] in H.
    rewrite Bool.andb_true_iff,!Z.ltb_lt in H;exact H. }
  assert (Hnonempty:contexts<>[]).
  { pose proof (vector_one_dimensional_shape_exact _ (vector_shape_checked _ _ _ _ _ _ prepared)) as [_ [Hg Hb]].
    rewrite Eshape in Hg,Hb;cbn [parallel_shape launch_grid launch_block dim_x] in Hg,Hb.
    intros Eempty;pose proof (materialized_participant_count (parallel_shape grid block)) as Ecount;fold contexts in Ecount;
      rewrite Eempty,parallel_participant_count in Ecount;cbn [length] in Ecount;
      pose proof (Z2Nat.id (grid_stride grid block) ltac:(lia));lia. }
  destruct contexts as [|context remaining] eqn:Econtexts;[contradiction|].
  assert (Hin:In context (materialize_participants (parallel_shape grid block) CompleteLaunchParticipants))
    by (fold contexts;rewrite Econtexts;left;reflexivity).
  assert (Hcontext:check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt)
    by (inversion Hchecked;assumption).
  pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
  destruct (source_execution_total _ _ _ _ _ (vector_reference_execution _ _ _ _ _ reference)
    (PhysicalContext (settings_limits settings) context) values entries arguments Hi Earguments Hphysical)
    as [final [Ereference Hfinal]].
  destruct (prepared_vector_scope_facts _ _ _ _ _ _ prepared) as [Hprefix [Hupper [Hinduction [Hbody Hscope]]]].
  fold description in Hprefix,Hupper,Hinduction,Hbody.
  assert (Hpure:forallb pure_prefix_instruction (vector_common_prefix description)=true) by (eapply bounded_scalar_prefix_pure;exact Hprefix).
  destruct (successful_pure_prefix_entry (vector_common_prefix description)
    (source_execution_fuel _ _ _ _ _ (vector_reference_execution _ _ _ _ _ reference))
    (source_contract_index target) (source_contract_memory target) (PhysicalContext (settings_limits settings) context) ReturnExit []
    (iteration_loop_region (vector_reference_lower _ _ _ _ _ reference) (vector_original_upper description)
      (vector_reference_step _ _ _ _ _ reference) (vector_original_induction description) (vector_original_body description))
    (argument_environment arguments) (listed_memory entries) [] final Hphysical Hpure Ereference)
    as [reference_remaining [first [Efirst Eremaining]]].
  pose proof (vector_mapped_shape _ (vector_original_form _ _ _ _ _ _ prepared)) as Eoriginal;fold description in Eoriginal.
  assert (Emapped:checked_body _ _ _ _ checked=iteration_prefix_region
    (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (vector_mapping_base description+5)%nat (vector_original_upper description) (vector_mapping_base description+6)%nat
    (vector_original_induction description) (vector_original_body description)).
  { rewrite Eoriginal;unfold vector_described_mapped_region,parallel_decoded_mapping,parallel_prepend,iteration_prefix_region;
    rewrite fold_right_app;reflexivity. }
  assert (Hmember:In (single_thread context (initial_thread_control (checked_body _ _ _ _ checked) (argument_environment arguments)))
    (initial_launch_threads (context::remaining) (checked_body _ _ _ _ checked) (argument_environment arguments)))
    by (unfold initial_launch_threads;left;reflexivity).
  cbn [initial_launch_state collective_settings collective_threads] in Hpool.
  destruct (proj1 (Forall_forall _ _) Hpool _ Hmember)
    as [actual [control [Ethread [Hactual [Hcontrol Hviews]]]]].
  inversion Ethread;subst actual control;rewrite Emapped in Hcontrol,Hviews.
  destruct (mapped_source_execution_total _ _ _ _ _ _ (vector_original_execution _ _ _ _ _ _ prepared)
    (settings_limits settings) context values entries arguments Hi Earguments Hphysical
    ltac:(rewrite Eshape;exact (proj1 (check_bound_launch_context_sound _ _ _ Hcontext)))) as [mapped_final [Ewhole Hmapped_final]].
  remember (N.to_nat (mapped_execution_budget _ _ _ _ _ _
    (vector_original_execution _ _ _ _ _ _ prepared))) as mapped_fuel in Ewhole.
  rewrite Emapped in Ewhole.
  destruct (mapped_participant_setup (vector_mapping_base description) settings descriptor_injective
    (PhysicalContext (settings_limits settings) context) context (vector_common_prefix description)
    (parallel_decoded_generated (vector_mapping_base description)) (argument_environment arguments) first
    (vector_mapping_base description+5)%nat (vector_original_upper description) (vector_mapping_base description+6)%nat
    (vector_original_induction description) (vector_original_body description) (parallel_context_owner block) (grid_stride grid block)
    (listed_memory entries) _ mapped_final Hphysical Hcontext
    (parallel_context_owner_range _ _ _ _ Hcontext) Hupper Hprefix (parallel_generated_fresh_below _)
    ltac:(rewrite forallb_app,Hpure,parallel_generated_pure;reflexivity) Efirst
    ltac:(intros parent Eparent;eapply parallel_full_prefix_bindings;
      [exact Hphysical|exact (proj1 (check_bound_launch_context_sound _ _ _ Hcontext))|exact Hstride|exact Eparent])
    Hcontrol Hviews Ewhole) as [count [active [Bcount [Hcount [Hstride_actual [Hlast Hrest]]]]]].
  change (count+grid_stride grid block<=scalar_half (source_contract_index target) Index) in Hlast.
  assert (Hcount_range:0<=count<scalar_half (source_contract_index target) Index) by lia.
  pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _
    (vector_find_common_constant_present _ _ _ (vector_reference_zero _ _ _ _ _ reference)) Efirst) as Bzero.
  pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _
    (vector_find_common_constant_present _ _ _ (vector_reference_one _ _ _ _ _ reference)) Efirst) as Bone.
  rewrite (proj1 (zero_unit_index_bits _)) in Bzero;rewrite (proj2 (zero_unit_index_bits _)) in Bone.
  destruct (serial_void_loop_evaluation reference_remaining (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (settings_limits settings) context) (vector_reference_lower _ _ _ _ _ reference)
    (vector_original_upper description) (vector_reference_step _ _ _ _ _ reference) (vector_original_induction description)
    (vector_original_body description) first (listed_memory entries) count final Hphysical Bzero Bcount Bone Hcount_range Eremaining)
    as [body_fuel Eloop].
  exists arguments,context,first,count,body_fuel,final;
    split;[exact Earguments|];split;[exact Hphysical|];split;[exact Efirst|];split;[exact Bcount|];
    split;[exact Hcount_range|];split;[exact Hstride|];split;[exact Hlast|];split;[exact Ereference|exact Eloop].
Qed.

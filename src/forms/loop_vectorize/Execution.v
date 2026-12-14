(** * Actual candidate schedules execute full groups and the scalar tail.
    The saved parent predicate records checked actual prefix execution.
    The existing machine produces the final byte-equivalent memory. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier
  CompactParticipants SingleThread FixedViews NormalizedInvocation SourceInitialization Invocation Progress AddressBinding Trace MemoryEquivalence PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.BoundedEnvironment admission.ArgumentAdmission rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl execution.IterationFootprints memory.GlobalMemoryContext base.LaunchInitialization admission.MappedCollectiveAdmission admission.MappedSourceAdmission execution.SequentialIterationControl execution.RuntimeLoopPartition correspondence.CanonicalIterationParent.
From Kcert.Forms.loop_vectorize Require Import VectorCanonicalSetup VectorTwoLoopExecution VectorGroupHeader VectorGroupInitialization VectorTemplateCheck.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorSourceScope.
From Kcert.Analyses Require Import affine.GridStride.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Generated Decoded.
From Kcert.Forms.loop_vectorize Require Import Description Decoded Preparation Facts Invocation RuntimeFacts Executor Prefix Headers Progress.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_vector_complete_run : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) grid block values entries arguments invocation
    reference_context first count body_fuel final,
  source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)=parallel_shape grid block ->
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  attach_arguments (checked_parameters _ _ _ _ checked) values=Returned arguments ->
  prepare_source_invocation target (vector_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (vector_prepared_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  check_execution_context (source_contract_index target) reference_context=Returned tt ->
  let description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared) in
  eval_pure_prefix (source_contract_index target) reference_context (vector_common_prefix description)
    (argument_environment arguments)=Returned first ->
  first (vector_original_upper description)=Some (ScalarBinding (Bits Index count)) ->
  0<=count<scalar_half (source_contract_index target) Index ->
  0<grid_stride grid block<scalar_half (source_contract_index target) Index ->
  count+grid_stride grid block<=scalar_half (source_contract_index target) Index ->
  run_runtime_for body_fuel (source_contract_index target) []
    (loop_region_body (source_contract_index target) (iteration_parent first) (vector_original_induction description) [] []
      (vector_original_body description) (eval_region_in_context body_fuel (source_contract_index target)
        (source_contract_memory target) reference_context)) 0 count 1 [] (listed_memory entries)=Returned ([],final) ->
  exists schedule events finished,run_trace schedule (prepared_initial invocation)=Returned (finished,events) /\
    collective_finished finished /\ byte_memory_equiv final (collective_memory finished).
Proof.
  intros target source selector schema checked parameters prepared grid block values entries arguments invocation reference_context first count body_fuel final
    Eshape Hi Hglobals Earguments Ep Hreference description Efirst Bcount Hcount Hstride Hlast Eloop.
  set (settings:=baseline_settings target (parallel_shape grid block)).
  set (contexts:=materialize_participants (parallel_shape grid block) CompleteLaunchParticipants).
  set (fresh:=vector_fresh _ _ _ _ _ _ prepared).
  set (width:=vector_prepared_width _ _ _ _ _ _ prepared).
  pose proof (prepared_vector_width_cases _ _ _ _ _ _ prepared) as Hwidth;fold width in Hwidth.
  assert (Hpositive:(0<width)%nat) by lia.
  assert (Hquad:(Nat.modulo width 4=0)%nat) by (destruct Hwidth as [E|E];rewrite E;reflexivity).
  pose proof (vector_small_width (source_contract_index target) width Hwidth) as Hsmall.
  assert (Hconstants:(width<=List.length (vector_decoded_constants width fresh))%nat)
    by (unfold vector_decoded_constants;rewrite length_map,length_seq;lia).
  set (result:=vector_template _ _ _ _ _ _ prepared).
  set (expanded:=vector_template_expanded result).
  set (groups:=count/Z.of_nat width).
  set (Q:=fun context parent=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    vector_actual_saved_prefix width (settings_limits settings) fresh description arguments context parent).
  assert (Ehalf:scalar_half (source_contract_index target) Index=
    scalar_half (launch_index_width (settings_limits settings)) Index) by reflexivity.
  destruct (prepared_vector_scope_facts _ _ _ _ _ _ prepared)
    as [Hprefix [Hupper [Hinduction [Hbody [Hfresh [Hparameters Hunique]]]]]].
  fold description fresh in Hprefix,Hupper,Hinduction,Hbody,Hfresh,Hparameters,Hunique.
  destruct (prepared_vector_actual_template _ _ _ _ _ _ prepared) as [Etemplate [Hunused Ebody]].
  fold description fresh width result expanded in Etemplate,Ebody.
  destruct (prepared_vector_footprints _ _ _ _ _ _ prepared) as [footprints [Efoot Hfoot_independent]];fold description in Efoot.
  destruct (vector_source_local_scope _ _ _ _ _ _ _ _ Earguments Hunique Efirst) as [Hfree Hnone].
  assert (Hgroups:0<=groups) by (unfold groups;apply Z.div_pos;lia).
  assert (Hfull:Z.of_nat width*groups<=count).
  { unfold groups;pose proof (Z.div_mod count (Z.of_nat width) ltac:(lia));pose proof (Z.mod_pos_bound count (Z.of_nat width) ltac:(lia));lia. }
  assert (Hheaders:forall context parent,Q context parent ->
    environments_agree_below (vector_mapping_base description) first parent /\
    vector_group_saved_parent (checked_parameters _ _ _ _ checked) values width (fresh+width+4)%nat (fresh+width)%nat
      (vector_decoded_constants width fresh) (vector_decoded_divisors description) parent /\
    sequential_loop_headers (source_contract_index target) (grid_stride grid block)
      (vector_checked_loops width fresh description expanded (parallel_context_owner block) groups count context) parent /\
    parent (vector_original_induction description)=None /\ parent (fresh+width+4)%nat=None).
  { intros context parent [Hcontext Eparent];eapply vector_actual_prefix_headers;try eassumption. }
  assert (Hexecutor:canonical_parent_executor_equiv (vector_mapping_base description) settings descriptor_injective Q
    (memory_headers_equal (listed_memory entries)) first (vector_decoded_tail width fresh description) FinishThread
    (fresh+width+4)%nat (vector_decoded_group_body width fresh description expanded) (parallel_context_owner block) groups (grid_stride grid block)
    (runtime_group_iteration_body width (source_contract_index target)
      (loop_region_body (source_contract_index target) (iteration_parent first) (vector_original_induction description) [] []
        (vector_original_body description) (eval_region_in_context body_fuel (source_contract_index target)
          (source_contract_memory target) reference_context)))).
  { eapply canonical_parent_executor_strengthen with
      (Q:=fun _=>vector_group_saved_parent (checked_parameters _ _ _ _ checked) values width (fresh+width+4)%nat (fresh+width)%nat
        (vector_decoded_constants width fresh) (vector_decoded_divisors description)).
    - intros context parent HQ;exact (proj1 (proj2 (Hheaders context parent HQ))).
    - unfold vector_decoded_group_body,vector_decoded_canonical.
      eapply (vector_group_reference_iteration_executor width (vector_mapping_base description) fresh (fresh+width+6)%nat
        (vector_decoded_local_ids description) (vector_original_induction description) (vector_original_body description)
        (vector_decoded_divisors description) (fresh+width+5)%nat (vector_normalized_source_transports (vector_next_source _ _ _ _ _ _ prepared)) result
        settings (baseline_barriers (selected_contract target))) with
        (parameters:=checked_parameters _ _ _ _ checked) (schema:=schema)
        (values:=values) (entries:=entries) (footprints:=footprints) (lower:=(vector_mapping_base description+5)%nat)
        (upper:=vector_original_upper description) (step:=(vector_mapping_base description+6)%nat);
        try exact Hbody;try exact Etemplate;try exact Efoot;try exact Hi;try exact Hfree;try exact Hreference;
        try exact Hsmall;try exact Hconstants;try exact Hquad;try lia.
      + exact (vector_bounded_region_monotone (vector_original_body description)
          (vector_mapping_base description) fresh ltac:(lia) Hbody).
      + intros id Hin;apply prepared_vector_result_locals;exact Hin.
      + unfold vector_decoded_local_ids;left;reflexivity.
      + intros id Hid Hin Hneq;apply Hnone;exact Hin.
      + exact (proj1 (prepared_vector_header_scope width fresh description ltac:(lia))).
      + exact (proj2 (prepared_vector_header_scope width fresh description ltac:(lia))).
      + exact (vector_macro_order_checked _ _ _ _ _ _ prepared).
      + eapply vector_bounded_region_fixed_views;exact Hbody.
      + exact (vector_independence_checked _ _ _ _ _ _ prepared). }
  destruct (prepared_vector_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [actual [attached [Eactual [Eattached Estate]]]].
  rewrite Ep in Eactual;inversion Eactual;subst actual.
  rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared),Earguments in Eattached;inversion Eattached;subst attached.
  assert (Hadmitted:mapped_collective_admitted (listed_memory entries) (prepared_initial invocation)) by
    (eapply prepared_vector_collective_invariant;[exact Hi|exact Hglobals|exact Ep|constructor]).
  rewrite Estate,Eshape,Ebody in Hadmitted;fold settings contexts in Hadmitted.
  destruct Hadmitted as [Hmemory Hpool].
  assert (Hlaunch:check_launch (settings_limits settings) (parallel_shape grid block)=Returned tt).
  { pose proof (initialization_shape_checked _ _ _ _ (vector_initialization _ _ _ _ _ _ prepared)) as H;rewrite Eshape in H;exact H. }
  assert (Hchecked:Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts).
  { pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (vector_initialization _ _ _ _ _ _ prepared))) as H;
    rewrite Eshape in H;exact H. }
  assert (Hsetup:forall context,In context contexts ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=parallel_context_owner block context<grid_stride grid block /\
    control_views descriptor_injective (initial_thread_control (vector_decoded_grouped_region width fresh description expanded)
      (argument_environment arguments)) /\
    exists parent,eval_pure_prefix (source_contract_index target) (PhysicalContext (settings_limits settings) context)
      (vector_decoded_full_prefix width fresh description) (argument_environment arguments)=Returned parent /\
    environments_agree_below (vector_mapping_base description) first parent /\ Q context parent /\ parent (fresh+width+4)%nat=None /\
    parent (vector_mapping_base description+5)%nat=Some (ScalarBinding (Bits Index (parallel_context_owner block context))) /\
    parent (fresh+width+1)%nat=Some (ScalarBinding (Bits Index groups)) /\
    parent (vector_mapping_base description+6)%nat=Some (ScalarBinding (Bits Index (grid_stride grid block)))).
  { intros context Hin.
    assert (Hcontext:check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt)
      by (apply (proj1 (Forall_forall _ _) Hchecked);exact Hin).
    assert (Hmember:In (single_thread context (initial_thread_control (vector_decoded_grouped_region width fresh description expanded)
      (argument_environment arguments))) (initial_launch_threads contexts (vector_decoded_grouped_region width fresh description expanded)
        (argument_environment arguments))) by
      (unfold initial_launch_threads;apply in_map_iff;exists context;split;[reflexivity|exact Hin]).
    cbn [initial_launch_state collective_settings collective_threads] in Hpool.
    destruct (proj1 (Forall_forall _ _) Hpool _ Hmember) as [same [control [Ethread [Hsame [Hcontrol Hviews]]]]].
    inversion Ethread;subst same control.
    destruct (mapped_source_execution_total _ _ _ _ _ _ (vector_next_execution _ _ _ _ _ _ prepared)
      (settings_limits settings) context values entries arguments
      ltac:(rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared);exact Hi)
      ltac:(rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared);exact Earguments)
      (bound_context_execution _ _ _ Hcontext) ltac:(rewrite Eshape;exact (proj1 (check_bound_launch_context_sound _ _ _ Hcontext))))
      as [written [Ewhole Hwritten]].
    remember (N.to_nat (mapped_execution_budget _ _ _ _ _ _
      (vector_next_execution _ _ _ _ _ _ prepared))) as mapped_fuel in Ewhole.
    rewrite Ebody in Ewhole.
    destruct (successful_pure_prefix_entry (vector_decoded_full_prefix width fresh description) _ (source_contract_index target)
      (source_contract_memory target) (PhysicalContext (settings_limits settings) context) ReturnExit []
      (RegionDo (ForInstruction (vector_mapping_base description+5)%nat (fresh+width+1)%nat (vector_mapping_base description+6)%nat
        (fresh+width+4)%nat [] [] [] [] (vector_decoded_group_body width fresh description expanded)) (vector_decoded_tail width fresh description))
      (argument_environment arguments) (listed_memory entries) [] written (bound_context_execution _ _ _ Hcontext)
      (vector_full_prefix_pure _ _ _ Hprefix) Ewhole) as [remaining [parent [Eparent Eremaining]]].
    assert (HQ:Q context parent) by (split;assumption).
    destruct (Hheaders context parent HQ) as [Hagree [Hsaved [Hloopheaders [Hiv Hgroup_none]]]].
    destruct (Hloopheaders (vector_checked_group_loop width fresh description expanded (parallel_context_owner block context) groups)
      (or_introl eq_refl)) as [Blower [Bupper Bstep]].
    split;[exact Hcontext|];split;[eapply parallel_context_owner_range;exact Hcontext|];split;[exact Hviews|].
    exists parent;split;[exact Eparent|];split;[exact Hagree|];split;[exact HQ|];split;[exact Hgroup_none|];repeat split;assumption. }
  destruct (vector_canonical_prefix_setup (vector_mapping_base description) settings (baseline_barriers (selected_contract target))
    descriptor_injective Q (memory_headers_equal (listed_memory entries)) first (vector_decoded_full_prefix width fresh description)
    (argument_environment arguments) (vector_decoded_tail width fresh description) (vector_mapping_base description+5)%nat (fresh+width+1)%nat
    (vector_mapping_base description+6)%nat (fresh+width+4)%nat (vector_decoded_group_body width fresh description expanded)
    (parallel_context_owner block) groups (grid_stride grid block) contexts (listed_memory entries)
    (caller_memory_global_domains _ Hglobals) ltac:(intros id;reflexivity) ltac:(lia) Hstride ltac:(lia)
    (vector_full_prefix_pure _ _ _ Hprefix) Hsetup) as [prefix_schedule [prefix_events [group_state [Esetup [Ememory Hfrontier]]]]].
  assert (Htail:forall context parent,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=parallel_context_owner block context<grid_stride grid block ->
    environments_agree_below (vector_mapping_base description) first parent -> Q context parent ->
    parent (fresh+width+3)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*groups+parallel_context_owner block context))) /\
    parent (vector_original_upper description)=Some (ScalarBinding (Bits Index count)) /\
    parent (vector_mapping_base description+6)%nat=Some (ScalarBinding (Bits Index (grid_stride grid block))) /\
    parent (vector_original_induction description)=None /\
    0<=Z.of_nat width*groups+parallel_context_owner block context<scalar_half (source_contract_index target) Index).
  { intros context parent Hcontext Howner Hagree HQ.
      destruct (Hheaders context parent HQ) as [_ [_ [Hloopheaders [Hiv Hgroup_none]]]].
      destruct (Hloopheaders (vector_checked_tail_loop width fresh description (parallel_context_owner block context) groups count)
        (or_intror (or_introl eq_refl))) as [Blower [Bupper Bstep]].
      repeat split;try assumption;nia. }
  destruct (vector_groups_tail_complete_execution width body_fuel (vector_mapping_base description) settings descriptor_injective Q first
      (fresh+width+4)%nat (vector_decoded_group_body width fresh description expanded) (fresh+width+3)%nat (vector_original_upper description)
      (vector_mapping_base description+6)%nat (vector_original_induction description) (vector_original_body description)
      (parallel_context_owner block) (map (parallel_context_owner block) contexts) groups count (grid_stride grid block)
      reference_context body_fuel (listed_memory entries) group_state (listed_memory entries) final Hpositive Hstride Hcount Hgroups Hfull Hlast
      (parallel_materialized_owners_unique _ _ _ Hlaunch)
      ltac:(apply Forall_map;apply Forall_forall;intros context Hin;eapply parallel_context_owner_range;apply (proj1 (Forall_forall _ _) Hchecked);exact Hin)
      (fun value Hvalue=>parallel_materialized_owners_complete _ _ _ _ Hlaunch Hvalue) Hreference Hinduction Hbody Hexecutor Hfrontier Htail
      ltac:(rewrite Ememory;apply byte_memory_equiv_refl) Eloop)
      as [rest_schedule [rest_events [finished [Erest [Hfinished Hequiv]]]]].
  exists (prefix_schedule++rest_schedule),(prefix_events++rest_events),finished;split;[|split;assumption].
      rewrite Estate,Eshape,Ebody;fold settings contexts.
      unfold vector_decoded_grouped_region,parallel_prepend.
      rewrite run_trace_append,Esetup;cbn [bind_execution];rewrite Erest;reflexivity.
Qed.

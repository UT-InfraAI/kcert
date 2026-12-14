(** Shared rectangular launch geometry and actual GPU prefix construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress FixedViews SingleThread KernelArguments FiniteMemory.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixFreshness base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence readonly.ReadonlySetup execution.IterationControl base.LaunchInitialization correspondence.CanonicalGroupedIteration mapping.NestedGroupedExecution mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings mapping.RectangularMappingInitialization mapping.RectangularMappingRefinement.
From Kcert.Tests Require Import ContextualAdmissionRegression.
Import ListNotations.
Open Scope Z_scope.
Definition rectangle_empty_environment : runtime_environment := fun _=>None.
Example every_checked_rectangular_launch_has_the_existing_pool_order : forall limits grid block controls,
  check_launch limits (rectangular_launch grid block)=Returned tt ->
  iteration_group_pool (rectangular_launch_groups grid block controls)=
    map (fun context=>single_thread context (controls context))
      (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants).
Proof. exact rectangular_launch_groups_pool. Qed.
Example every_checked_rectangular_launch_covers_all_owner_residues : forall limits grid block controls,
  check_launch limits (rectangular_launch grid block)=Returned tt ->
  NoDup (map iteration_group_owner (rectangular_launch_groups grid block controls)) /\
  (forall value,0<=value<grid -> In value (map iteration_group_owner (rectangular_launch_groups grid block controls))).
Proof. intros;split;[apply rectangular_launch_groups_unique|apply rectangular_launch_groups_complete]. Qed.
Example a100_108_by_256_uses_complete_participants :
  check_launch a100_launch_limits (rectangular_launch 108 256)=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Example a100_large_pool_order_follows_the_symbolic_proof : forall controls,
  iteration_group_pool (rectangular_launch_groups 108 256 controls)=
    map (fun context=>single_thread context (controls context))
      (materialize_participants (rectangular_launch 108 256) CompleteLaunchParticipants).
Proof. intros;apply rectangular_launch_groups_pool with (limits:=a100_launch_limits);exact a100_108_by_256_uses_complete_participants. Qed.
Example zero_grid_has_no_admitted_launch : match check_launch a100_launch_limits (rectangular_launch 0 256) with Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example oversized_block_has_no_admitted_launch : match check_launch a100_launch_limits (rectangular_launch 108 1025) with Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example out_of_bounds_column_has_no_checked_context : match
  check_bound_launch_context a100_launch_limits (rectangular_launch 108 256) (rectangular_context 108 256 0 256) with Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example four_gpu_queries_bind_both_owners_and_strides : forall context,
  check_bound_launch_context a100_launch_limits (rectangular_launch 108 256) context=Returned tt ->
  exists local,eval_pure_prefix Index64 (PhysicalContext a100_launch_limits context) (rectangular_generated_prefix 100) rectangle_empty_environment=Returned local /\
    rectangular_generated_bindings 100 108 256 context local.
Proof.
  intros context Hcontext.
  destruct (rectangular_prefix_environment_correct [] 100 a100_launch_limits canonical_setup_serial_context context 108 256
    rectangle_empty_environment rectangle_empty_environment eq_refl Hcontext eq_refl ltac:(intros;reflexivity) eq_refl) as [E H].
  exists (rectangular_prefix_environment Index64 a100_launch_limits [] 100 rectangle_empty_environment context);split;[exact E|exact (proj2 H)].
Qed.
Example gpu_queries_preserve_original_bindings : forall base iw context first second,
  eval_pure_prefix iw context (rectangular_generated_prefix base) first=Returned second -> environments_agree_below base first second.
Proof. exact rectangular_generated_preserves_original. Qed.
Example repeated_generated_identity_fails : match eval_pure_prefix Index64
  (PhysicalContext contextual_test_limits (rectangular_context 2 2 0 0))
  [generated_identity_instruction GpuBlockId 100;generated_identity_instruction GpuThreadId 100] rectangle_empty_environment with
  | Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example existing_generated_identity_fails : match eval_pure_prefix Index64
  (PhysicalContext contextual_test_limits (rectangular_context 2 2 0 0)) (rectangular_generated_prefix 3)
  (argument_environment (contextual_test_arguments 3)) with Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example gpu_queries_require_physical_context : match eval_pure_prefix Index64 canonical_setup_serial_context
  (rectangular_generated_prefix 100) rectangle_empty_environment with Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Example mismatched_index_width_fails : match eval_pure_prefix Index32
  (PhysicalContext a100_launch_limits (rectangular_context 108 256 0 0)) (rectangular_generated_prefix 100) rectangle_empty_environment with
  | Returned _=>False | _=>True end.
Proof. vm_compute;exact I. Qed.
Lemma rectangle_fixture_generated_fresh : forall rows id,(100<=id<104)%nat -> argument_environment (contextual_test_arguments rows) id=None.
Proof.
  intros rows id Hid;apply lookup_argument_absent.
  change (~In id [0%nat;1%nat;2%nat;3%nat]);cbn;intuition lia.
Qed.
Example source_prefix_retains_generated_freshness : forall context first rows id,
  (100<=id)%nat -> eval_pure_prefix Index64 context nested_complete_source_prefix
    (argument_environment (contextual_test_arguments rows))=Returned first -> first id=None.
Proof.
  intros context first rows id Hid E.
  rewrite (bounded_scalar_prefix_frames_above nested_complete_source_prefix 100 _ _ _ _ _ eq_refl Hid E).
  apply lookup_argument_absent;change (~In id [0%nat;1%nat;2%nat;3%nat]);cbn;intuition lia.
Qed.
Definition rectangle_fixture_initial grid block := initial_launch_state (contextual_test_settings (rectangular_launch grid block)) contextual_test_capabilities
  (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants)
  (rectangular_mapped_region nested_complete_source_prefix 100 3 10 contextual_test_setup 4 13 (admission_inner admission_int_add))
  (argument_environment (contextual_test_arguments 3)) (listed_memory contextual_test_entries).
Example arbitrary_checked_geometry_refines_the_three_row_source : forall grid block,
  check_launch contextual_test_limits (rectangular_launch grid block)=Returned tt ->
  exists schedule events next,run_trace schedule (rectangle_fixture_initial grid block)=Returned (next,events) /\
    collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  intros grid block Hlaunch.
  destruct (rectangular_launch_positive _ _ _ Hlaunch) as [Hgrid Hblock].
  destruct (check_launch_sound _ _ Hlaunch) as [_ [_ [_ [Hgrid_limit [Hblock_limit Hvolume]]]]].
  unfold dimensions_bounded in Hgrid_limit,Hblock_limit;cbn in Hgrid_limit,Hblock_limit.
  eapply rectangular_mapping_complete with (base:=100%nat) (settings:=contextual_test_settings (rectangular_launch grid block)) (P:=fun _=>True)
    (prefix:=nested_complete_source_prefix) (initial:=argument_environment (contextual_test_arguments 3)) (first:=nested_complete_first)
    (row_induction:=10%nat) (column_induction:=13%nat) (instructions:=contextual_test_setup)
    (source_lower:=5%nat) (rows_id:=3%nat) (upper_id:=4%nat) (source_step:=6%nat) (body:=admission_inner admission_int_add)
    (columns:=4) (rows:=3) (grid:=grid) (block:=block) (source_context:=canonical_setup_serial_context) (fuel:=64%nat).
  - reflexivity.
  - exact Hlaunch.
  - reflexivity.
  - vm_compute;reflexivity.
  - exact (rectangle_fixture_generated_fresh 3).
  - vm_compute;reflexivity.
  - lia.
  - lia.
  - lia.
  - lia.
  - discriminate.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - apply bounded_elementwise_regionb_sound;vm_compute;reflexivity.
  - lia.
  - change (0<block<9223372036854775808);lia.
  - change (4+block<=9223372036854775808);lia.
  - lia.
  - change (0<grid<9223372036854775808);lia.
  - change (3+grid<=9223372036854775808);lia.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - vm_compute;repeat split;intros;try exact I;
      match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
  - reflexivity.
  - reflexivity.
  - exact the_serial_outer_loop_supplies_its_actual_final_memory.
Qed.
Example generated_geometry_handles_inactive_columns_and_extra_blocks : exists schedule events next,
  run_trace schedule (rectangle_fixture_initial 4 8)=Returned (next,events) /\
    collective_finished next /\ collective_memory next=nested_complete_reference.
Proof. apply arbitrary_checked_geometry_refines_the_three_row_source;vm_compute;reflexivity. Qed.
Example generated_geometry_handles_one_thread_and_reused_blocks : exists schedule events next,
  run_trace schedule (rectangle_fixture_initial 1 1)=Returned (next,events) /\
    collective_finished next /\ collective_memory next=nested_complete_reference.
Proof. apply arbitrary_checked_geometry_refines_the_three_row_source;vm_compute;reflexivity. Qed.
Definition rectangle_empty_source_parent := match eval_pure_prefix Index64 canonical_setup_serial_context nested_complete_source_prefix
  (argument_environment (contextual_test_arguments 0)) with Returned local=>local | _=>rectangle_empty_environment end.
Definition rectangle_empty_initial grid block := initial_launch_state (contextual_test_settings (rectangular_launch grid block)) contextual_test_capabilities
  (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants)
  (rectangular_mapped_region nested_complete_source_prefix 100 3 10 contextual_test_setup 4 13 (admission_inner admission_int_add))
  (argument_environment (contextual_test_arguments 0)) (listed_memory contextual_test_entries).
Example generated_geometry_completes_every_zero_row_participant : forall grid block,
  check_launch contextual_test_limits (rectangular_launch grid block)=Returned tt ->
  exists schedule events next,run_trace schedule (rectangle_empty_initial grid block)=Returned (next,events) /\
    collective_finished next /\ collective_memory next=listed_memory contextual_test_entries.
Proof.
  intros grid block Hlaunch.
  destruct (rectangular_launch_positive _ _ _ Hlaunch) as [Hgrid Hblock].
  destruct (check_launch_sound _ _ Hlaunch) as [_ [_ [_ [Hgrid_limit [Hblock_limit Hvolume]]]]].
  unfold dimensions_bounded in Hgrid_limit,Hblock_limit;cbn in Hgrid_limit,Hblock_limit.
  eapply rectangular_mapping_complete with (base:=100%nat) (settings:=contextual_test_settings (rectangular_launch grid block)) (P:=fun _=>True)
    (prefix:=nested_complete_source_prefix) (initial:=argument_environment (contextual_test_arguments 0)) (first:=rectangle_empty_source_parent)
    (row_induction:=10%nat) (column_induction:=13%nat) (instructions:=contextual_test_setup)
    (source_lower:=5%nat) (rows_id:=3%nat) (upper_id:=4%nat) (source_step:=6%nat) (body:=admission_inner admission_int_add)
    (columns:=4) (rows:=0) (grid:=grid) (block:=block) (source_context:=canonical_setup_serial_context) (fuel:=64%nat).
  - reflexivity.
  - exact Hlaunch.
  - reflexivity.
  - vm_compute;reflexivity.
  - exact (rectangle_fixture_generated_fresh 0).
  - vm_compute;reflexivity.
  - lia.
  - lia.
  - lia.
  - lia.
  - discriminate.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - apply bounded_elementwise_regionb_sound;vm_compute;reflexivity.
  - lia.
  - change (0<block<9223372036854775808);lia.
  - change (4+block<=9223372036854775808);lia.
  - lia.
  - change (0<grid<9223372036854775808);lia.
  - change (0+grid<=9223372036854775808);lia.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - vm_compute;repeat split;intros;try exact I;
      match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
Qed.
Print Assumptions rectangular_launch_groups_pool.
Print Assumptions rectangular_context_checked.
Print Assumptions rectangular_launch_groups_unique.
Print Assumptions rectangular_launch_groups_complete.
Print Assumptions rectangular_initial_groups_ready.
Print Assumptions rectangular_launch_owner_ranges.
Print Assumptions generated_identity_pure_exact.
Print Assumptions generated_identity_queries_total.
Print Assumptions rectangular_generated_total.
Print Assumptions rectangular_generated_values.
Print Assumptions rectangular_full_prefix_values.
Print Assumptions pure_instruction_frames_identity.
Print Assumptions pure_prefix_frames_identity.
Print Assumptions bounded_scalar_prefix_frames_above.
Print Assumptions rectangular_retained_prefix_total.
Print Assumptions rectangular_prefix_environment_correct.
Print Assumptions rectangular_mapping_initialize.
Print Assumptions rectangular_mapping_complete.
Print Assumptions every_checked_rectangular_launch_has_the_existing_pool_order.
Print Assumptions four_gpu_queries_bind_both_owners_and_strides.
Print Assumptions arbitrary_checked_geometry_refines_the_three_row_source.
Print Assumptions generated_geometry_handles_inactive_columns_and_extra_blocks.
Print Assumptions generated_geometry_handles_one_thread_and_reused_blocks.

Print Assumptions generated_geometry_completes_every_zero_row_participant.

(** Audit all remaining shared geometry and query lemmas. *)
Print Assumptions sequence_offset.
Print Assumptions sequence_rectangular_product.
Print Assumptions rectangular_launch_positive.
Print Assumptions rectangular_context_ordinal.
Print Assumptions rectangular_context_at.
Print Assumptions rectangular_participant_count.
Print Assumptions rectangular_launch_group_columns.
Print Assumptions rectangular_launch_group_owners.
Print Assumptions integer_sequence_unique.
Print Assumptions integer_sequence_complete.
Print Assumptions rectangular_generated_pure.
Print Assumptions rectangular_generated_fresh.
Print Assumptions rectangular_generated_preserves_original.

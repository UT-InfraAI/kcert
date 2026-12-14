(** * Actual typed controls and traces over extensionally equal byte memories *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence ThreadRank
  Interleaving Barrier AccessEvents Trace Ordering MemoryEquivalence AddressBinding Progress CollectiveRank OperationalMemory.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Test.ir Require Import TypedViewsRegression ThreadCorrespondenceRegression CollectiveRankRegression EventCommutationRegression.
Import ListNotations.
Open Scope Z_scope.
Definition alternate_allocation : byte_allocation := {|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=16;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
  allocation_cells:=fun address=>if Z.leb address 0 then None else None|}.
Definition alternate_memory : byte_memory := fun id=>if Nat.eqb id 7 then Some alternate_allocation else None.
Lemma alternate_cells_equiv : byte_memory_equiv TypedViewsRegression.memory alternate_memory.
Proof.
  intros id. unfold TypedViewsRegression.memory,alternate_memory. destruct (Nat.eqb id 7);[|exact I].
  split;[reflexivity|]. intros address. cbn. destruct (Z.leb address 0);reflexivity.
Qed.
Definition before : barrier_state := {|collective_settings:=TypedViewsRegression.settings;
  collective_capabilities:=a100_barrier_capabilities;collective_threads:=[start_collective
    {|thread_context:=TypedViewsRegression.context;thread_state:=ThreadCorrespondenceRegression.initial|}];
  collective_memory:=TypedViewsRegression.memory;collective_publications:=[]|}.
Definition alternate_before := with_collective before (collective_threads before) alternate_memory [].
Lemma alternate_state_equiv : collective_state_equiv before alternate_before.
Proof. unfold collective_state_equiv. repeat split;try reflexivity. exact alternate_cells_equiv. Qed.
Example equivalent_memories_have_the_same_descriptor_admission :
  admit_descriptor Index64 TypedViewsRegression.cfg TypedViewsRegression.memory TypedViewsRegression.view=
  admit_descriptor Index64 TypedViewsRegression.cfg alternate_memory TypedViewsRegression.view.
Proof. apply admit_descriptor_headers. apply byte_memory_equiv_headers. exact alternate_cells_equiv. Qed.
Example a_subview_keeps_the_same_admission :
  admit_descriptor Index64 TypedViewsRegression.cfg TypedViewsRegression.memory TypedViewsRegression.subview=
  admit_descriptor Index64 TypedViewsRegression.cfg alternate_memory TypedViewsRegression.subview.
Proof. apply admit_descriptor_headers. apply byte_memory_equiv_headers. exact alternate_cells_equiv. Qed.
Example uninitialized_loads_keep_the_same_undefined_outcome :
  eval_memref_load Index64 TypedViewsRegression.cfg TypedViewsRegression.owner TypedViewsRegression.memory TypedViewsRegression.view [Bits Index 0]=
  eval_memref_load Index64 TypedViewsRegression.cfg TypedViewsRegression.owner alternate_memory TypedViewsRegression.view [Bits Index 0].
Proof. apply eval_memref_load_equiv. exact alternate_cells_equiv. Qed.
Example store_outcomes_have_equivalent_updated_cells :
  memory_outcome_equiv
    (eval_memref_store Index64 TypedViewsRegression.cfg TypedViewsRegression.owner TypedViewsRegression.memory TypedViewsRegression.view [Bits Index 0] (Bits (Integer W32) 42))
    (eval_memref_store Index64 TypedViewsRegression.cfg TypedViewsRegression.owner alternate_memory TypedViewsRegression.view [Bits Index 0] (Bits (Integer W32) 42)).
Proof. apply eval_memref_store_equiv. exact alternate_cells_equiv. Qed.
Example the_first_view_step_keeps_the_same_control : exists final,
  step_thread Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
    ThreadCorrespondenceRegression.initial alternate_memory=Returned
      (ThreadRunning ReturnExit []
        (RegionDo (CastInstruction 11 10 TypedViewsRegression.dynamic_type)
          (match TypedViewsRegression.body with RegionDo _ (RegionDo _ next)=>next | _=>RegionEnd ReturnExit [] end))
        (fun id=>if Nat.eqb id 10 then Some (MemrefBinding TypedViewsRegression.subview) else TypedViewsRegression.env id) FinishThread,final) /\
  byte_memory_equiv TypedViewsRegression.memory final.
Proof.
  eapply step_thread_equiv;[exact alternate_cells_equiv|vm_compute;reflexivity].
Qed.
Example the_twelve_typed_transitions_keep_the_same_finished_control : exists final,
  run_thread_steps 12 Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
    ThreadCorrespondenceRegression.initial alternate_memory=Returned (ThreadFinished,final) /\
  byte_memory_equiv ThreadCorrespondenceRegression.final_memory final.
Proof. eapply (run_thread_steps_equiv 12 Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
  ThreadCorrespondenceRegression.initial TypedViewsRegression.memory ThreadFinished ThreadCorrespondenceRegression.final_memory alternate_memory);
  [exact ThreadCorrespondenceRegression.twelve_actual_transitions_complete_the_typed_program|exact alternate_cells_equiv]. Qed.
Example the_inductive_execution_keeps_its_finished_control : exists final,
  thread_execution Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
    ThreadCorrespondenceRegression.initial alternate_memory ThreadFinished final /\ byte_memory_equiv ThreadCorrespondenceRegression.final_memory final.
Proof. eapply thread_execution_equiv;[exact ThreadCorrespondenceRegression.actual_typed_program_has_a_transition_proof|exact alternate_cells_equiv]. Qed.
Example silent_view_access_observations_are_equal :
  thread_access Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
    ThreadCorrespondenceRegression.initial TypedViewsRegression.memory=
  thread_access Index64 TypedViewsRegression.cfg (PhysicalContext a100_launch_limits TypedViewsRegression.context)
    ThreadCorrespondenceRegression.initial alternate_memory.
Proof. apply thread_access_equiv. exact alternate_cells_equiv. Qed.
Definition schedule := repeat (AdvanceThread 0) 12.
Definition completed := match run_trace schedule before with Returned (next,_)=>next | _=>before end.
Definition events := match run_trace schedule before with Returned (_,events)=>events | _=>[] end.
Lemma source_schedule_checked : run_trace schedule before=Returned (completed,events).
Proof. vm_compute. reflexivity. Qed.
Example the_actual_access_trace_and_control_pool_are_preserved : exists final,
  run_trace schedule alternate_before=Returned (final,events) /\ collective_state_equiv completed final.
Proof. eapply run_trace_equiv;[exact alternate_state_equiv|exact source_schedule_checked]. Qed.
Example equivalent_unfinished_pools_have_the_same_enabled_status : enabled_action before<->enabled_action alternate_before.
Proof. apply enabled_action_equiv. exact alternate_state_equiv. Qed.
Example completion_status_is_independent_of_the_memory_function_form : collective_finished before<->collective_finished alternate_before.
Proof. apply collective_finished_equiv. exact alternate_state_equiv. Qed.
Example structural_variants_are_unchanged_by_memory_equivalence : collective_variant before=collective_variant alternate_before.
Proof. apply collective_variant_equiv. exact alternate_state_equiv. Qed.
Example maximal_completed_runs_preserve_the_exact_access_trace : exists final,
  maximal_finite_execution alternate_before schedule final events /\ collective_state_equiv completed final.
Proof. eapply maximal_finite_execution_equiv;[exact alternate_state_equiv|].
  apply finished_execution_maximal;[exact source_schedule_checked|apply collective_finishedb_spec;vm_compute;reflexivity]. Qed.
Example reachable_states_transport_with_the_actual_control : forall next,
  reachable_collective before next -> exists final,reachable_collective alternate_before final /\ collective_state_equiv next final.
Proof. intros. eapply reachable_collective_equiv;[exact H|exact alternate_state_equiv]. Qed.
Definition alternate_barrier_memory : byte_memory := fun id=>if Nat.eqb id 8 then Some
  (with_cells (BarrierRegression.object (WorkgroupDomain 0)) (fun address=>if Z.leb address 0 then None else None))
  else if Nat.eqb id 9 then Some (with_cells (BarrierRegression.object GlobalDomain) (fun address=>if Z.leb address 0 then None else None)) else None.
Definition alternate_barrier := with_collective CollectiveRankRegression.before
  (collective_threads CollectiveRankRegression.before) alternate_barrier_memory [].
Lemma barrier_memory_equiv : byte_memory_equiv BarrierRegression.memory alternate_barrier_memory.
Proof. intros id. unfold BarrierRegression.memory,alternate_barrier_memory. destruct (Nat.eqb id 8);[|destruct (Nat.eqb id 9)];
  try exact I;(split;[reflexivity|intros address;cbn;destruct (Z.leb address 0);reflexivity]). Qed.
Lemma barrier_state_equiv : collective_state_equiv CollectiveRankRegression.before alternate_barrier.
Proof. unfold collective_state_equiv. repeat split;try reflexivity. exact barrier_memory_equiv. Qed.
Example a_two_thread_arrival_and_release_keeps_its_publication : exists final,
  run_trace [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1] alternate_barrier=
    Returned (final,[PublicationEvent CollectiveRankRegression.publication]) /\ collective_state_equiv CollectiveRankRegression.both_done final.
Proof. eapply run_trace_equiv;[exact barrier_state_equiv|exact CollectiveRankRegression.the_actual_schedule_completes]. Qed.
Example local_safety_transfers_through_equivalent_memory : collective_local_safety alternate_barrier.
Proof. eapply collective_local_safety_transport;[exact barrier_state_equiv|apply CollectiveRankRegression.checkpoint_safety;left;reflexivity]. Qed.
Example uniform_barrier_participation_is_preserved : collective_uniform CollectiveRankRegression.before<->collective_uniform alternate_barrier.
Proof. apply collective_uniform_equiv. exact barrier_state_equiv. Qed.
Example valid_block_coverage_is_preserved : collective_valid CollectiveRankRegression.before<->collective_valid alternate_barrier.
Proof. apply collective_valid_equiv. exact barrier_state_equiv. Qed.
Example a_changed_initialized_byte_does_not_satisfy_memory_equivalence : ~byte_memory_equiv EventCommutationRegression.after0 BarrierRegression.memory.
Proof. exact EventCommutationRegression.later_reads_reject_equivalence_if_a_written_byte_changes. Qed.

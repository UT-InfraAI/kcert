(** * Missing grid blocks, exact 3D coverage, and scheduler preservation *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace LaunchCoverage.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Open Scope string_scope.
Definition two_blocks := {|launch_grid:=xyz 2 1 1;launch_block:=xyz 2 1 1|}.
Definition grid_settings shape : interleaving_settings :=
  {|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=cfg|}.
Definition grid_participant shape block thread : kernel_participant :=
  {|participant_context:={|context_launch:=shape;context_block_coordinates:=block;context_thread_coordinates:=thread|};
    participant_environment:=env 42|}.
Definition two_block_participants := [grid_participant two_blocks (xyz 0 0 0) (xyz 0 0 0);
  grid_participant two_blocks (xyz 0 0 0) (xyz 1 0 0);
  grid_participant two_blocks (xyz 1 0 0) (xyz 0 0 0);
  grid_participant two_blocks (xyz 1 0 0) (xyz 1 0 0)].
Definition starts body shape ps := initialize_full_launch (grid_settings shape) a100_barrier_capabilities body ps memory.
Definition accepted {A} (result : execution_outcome A) := match result with Returned _ => true | _ => false end.
Definition returns := RegionEnd ReturnExit [].
Example exact_two_block_launch_is_accepted : accepted (starts returns two_blocks two_block_participants)=true.
Proof. vm_compute. reflexivity. Qed.
Example represented_blocks_do_not_establish_full_grid_coverage :
  accepted (initialize_barriers (grid_settings two_blocks) a100_barrier_capabilities returns (firstn 2 two_block_participants) memory)=true /\
  starts returns two_blocks (firstn 2 two_block_participants)=Unsupported "incomplete launched grid".
Proof. vm_compute. auto. Qed.
Example an_empty_pool_cannot_cover_a_nonempty_launch : starts returns two_blocks []=Unsupported "incomplete launched grid".
Proof. vm_compute. reflexivity. Qed.
Example a_missing_thread_is_rejected : accepted (starts returns two_blocks (firstn 3 two_block_participants))=false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_threads_cannot_replace_missing_threads :
  accepted (starts returns two_blocks (two_block_participants++[hd (participant 0 (env 42)) two_block_participants]))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_foreign_block_is_rejected : accepted (starts returns two_blocks
  (two_block_participants++[grid_participant two_blocks (xyz 2 0 0) (xyz 0 0 0)]))=false.
Proof. vm_compute. reflexivity. Qed.
Example foreign_thread_coordinates_are_rejected : accepted (starts returns two_blocks
  (two_block_participants++[grid_participant two_blocks (xyz 1 0 0) (xyz 2 0 0)]))=false.
Proof. vm_compute. reflexivity. Qed.
Example inconsistent_launch_contexts_are_rejected : accepted (starts returns two_blocks participants)=false.
Proof. vm_compute. reflexivity. Qed.
Example zero_grid_volume_is_rejected : full_gridb {|launch_grid:=xyz 0 1 1;launch_block:=xyz 2 1 1|} []=false.
Proof. vm_compute. reflexivity. Qed.
Definition cube := {|launch_grid:=xyz 2 2 2;launch_block:=xyz 2 2 2|}.
Definition cube_coordinates := flat_map (fun z => flat_map (fun y => map (fun x => xyz x y z) [0;1]) [0;1]) [0;1].
Definition cube_participants := flat_map (fun block => map (grid_participant cube block) cube_coordinates) cube_coordinates.
Example all_three_axes_are_represented : length cube_participants=64%nat /\ accepted (starts returns cube cube_participants)=true.
Proof. vm_compute. auto. Qed.
Example removing_one_corner_rejects_a_three_dimensional_grid :
  accepted (starts returns cube (firstn 56 cube_participants))=false.
Proof. vm_compute. reflexivity. Qed.
Example participant_order_does_not_change_complete_coverage :
  accepted (starts returns cube (rev cube_participants))=true.
Proof. vm_compute. reflexivity. Qed.
Example a_zero_volume_launch_is_rejected_before_grid_execution :
  accepted (starts returns {|launch_grid:=xyz 0 1 1;launch_block:=xyz 2 1 1|} [])=false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_barrier_sites_are_still_rejected :
  accepted (starts (barrier 7 (barrier 7 returns)) two_blocks two_block_participants)=false.
Proof. vm_compute. reflexivity. Qed.
Definition trace_from_full body shape ps schedule := bind_execution (starts body shape ps) (execute_trace schedule).
Example every_block_can_terminate_without_interblock_waits :
  accepted (trace_from_full returns two_blocks two_block_participants
    [AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3])=true.
Proof. vm_compute. reflexivity. Qed.
Example different_block_orders_can_terminate :
  accepted (trace_from_full returns two_blocks two_block_participants
    [AdvanceThread 3;AdvanceThread 2;AdvanceThread 1;AdvanceThread 0])=true.
Proof. vm_compute. reflexivity. Qed.
Example full_grid_admission_does_not_make_an_incomplete_schedule_terminate :
  trace_from_full returns two_blocks two_block_participants [AdvanceThread 0;AdvanceThread 1]=Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example two_blocks_release_their_own_barriers :
  bind_execution (trace_from_full (barrier 7 returns) two_blocks two_block_participants
    [AdvanceThread 0;AdvanceThread 2;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 3;ReleaseBlock 2;
     AdvanceThread 3;AdvanceThread 0;AdvanceThread 1;AdvanceThread 2])
    (fun '(next,_) => Returned (map publication_block (collective_publications next)))=Returned [1%N;0%N].
Proof. vm_compute. reflexivity. Qed.
Example a_partial_block_cannot_release_despite_complete_launch_coverage :
  trace_from_full (barrier 7 returns) two_blocks two_block_participants [AdvanceThread 0;ReleaseBlock 0]=
    Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.
Example successful_schedules_preserve_full_grid_coverage : forall schedule initial next events,
  starts returns two_blocks two_block_participants=Returned initial ->
  run_trace schedule initial=Returned (next,events) -> launch_pool_complete next.
Proof. intros. eapply run_trace_preserves_full_launch; [eapply initialize_full_launch_sound;eassumption|eassumption]. Qed.
Example full_grid_coverage_contains_every_valid_context : forall context,
  launch_context_valid a100_launch_limits context -> context_launch context=cube ->
  In (physical_access_context context)
    (map (fun participant => physical_access_context (participant_context participant)) cube_participants).
Proof.
  intros context Hv Es. eapply full_grid_covers_context with (shape:=cube) (limits:=a100_launch_limits); [apply full_gridb_spec;vm_compute;reflexivity|exact Hv|exact Es].
Qed.

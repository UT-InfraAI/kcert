(** * Binary structural weights, positive loops, finite bounds, and no infinite transitions *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ThreadStep ThreadCorrespondence ThreadRank LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Test.ir Require Import TypedViewsRegression ThreadCorrespondenceRegression.
Import ListNotations TypedViewsRegression ThreadCorrespondenceRegression.
Open Scope Z_scope.
Definition return_parent : region_resume := {| resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
  resume_region:=RegionEnd ReturnExit [];resume_environment:=env |}.
Definition loop_record (step : Z) : loop_resume := {| loop_parent:=return_parent;loop_induction:=19;loop_arguments:=[];
  loop_types:=[];loop_region:=RegionEnd YieldExit [];loop_next_index:=1;loop_upper:=2;loop_step:=step |}.
Example index32_has_a_finite_signed_span : index_span Index32=4294967296.
Proof. vm_compute. reflexivity. Qed.
Example index64_has_a_finite_signed_span : index_span Index64=18446744073709551616.
Proof. vm_compute. reflexivity. Qed.
Example signed_interpretation_stays_inside_its_selected_span : forall iw bits,
  -scalar_half iw Index<=signed_bits iw Index bits<scalar_half iw Index.
Proof. apply signed_index_bounds. Qed.
Example a_void_return_has_one_remaining_control_action : region_weight Index64 (RegionEnd ReturnExit [])=1.
Proof. reflexivity. Qed.
Example a_branch_accounts_for_both_regions : instruction_weight Index64
  (IfInstruction 4 [] [] (RegionEnd YieldExit [])
    (RegionDo (CastInstruction 10 5 dynamic_type) (RegionDo (CastInstruction 11 10 dynamic_type) (RegionEnd YieldExit []))))=4.
Proof. vm_compute. reflexivity. Qed.
Example a_loop_weight_uses_binary_integer_arithmetic : instruction_weight Index64
  (ForInstruction 0 1 2 19 [] [] [] [] (RegionEnd YieldExit []))=36893488147419103233.
Proof. vm_compute. reflexivity. Qed.
Example barrier_weight_reserves_arrival_and_release_credit : instruction_weight Index64
  (BarrierInstruction {| barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[] |} [])=2.
Proof. reflexivity. Qed.
Example initial_thread_continuations_are_positive : control_positive initial.
Proof. apply initial_thread_positive. Qed.
Example saved_zero_step_does_not_satisfy_the_invariant : ~continuation_positive (ResumeLoop (loop_record 0) FinishThread).
Proof. vm_compute. intros [H _]. discriminate. Qed.
Example saved_negative_step_does_not_satisfy_the_invariant : ~continuation_positive (ResumeLoop (loop_record (-1)) FinishThread).
Proof. vm_compute. intros [H _]. discriminate. Qed.
Example completed_controls_have_zero_weight : control_weight Index64 ThreadFinished=0.
Proof. reflexivity. Qed.
Example running_controls_cannot_have_zero_weight : forall expected types region environment continuation,
  control_weight Index64 (ThreadRunning expected types region environment continuation)<>0.
Proof. intros. intros H. apply control_weight_zero in H. discriminate. Qed.
Example every_successful_typed_prefix_preserves_positive_loops : forall next next_memory,
  thread_execution Index64 cfg (PhysicalContext a100_launch_limits context) initial memory next next_memory -> control_positive next.
Proof. intros. eapply thread_execution_preserves_positive;[exact H|apply initial_thread_positive]. Qed.
Example every_successful_typed_step_decreases_the_weight : forall current current_memory next next_memory,
  thread_execution Index64 cfg (PhysicalContext a100_launch_limits context) initial memory current current_memory ->
  step_thread Index64 cfg (PhysicalContext a100_launch_limits context) current current_memory=Returned (next,next_memory) ->
  control_weight Index64 next<control_weight Index64 current.
Proof. intros. eapply step_thread_weight_decreases;[eapply thread_execution_preserves_positive;[exact H|apply initial_thread_positive]|exact H0]. Qed.
Example every_successful_typed_prefix_has_a_syntactic_bound : forall steps next next_memory,
  run_thread_steps steps Index64 cfg (PhysicalContext a100_launch_limits context) initial memory=Returned (next,next_memory) ->
  (steps<=thread_variant Index64 initial)%nat.
Proof. intros. eapply finite_thread_steps_bound;[apply initial_thread_positive|exact H]. Qed.
Example the_bound_contains_the_actual_twelve_transitions : (12<=thread_variant Index64 initial)%nat.
Proof. eapply (finite_thread_steps_bound 12 Index64 cfg (PhysicalContext a100_launch_limits context) initial memory ThreadFinished final_memory);
  [apply initial_thread_positive|exact twelve_actual_transitions_complete_the_typed_program]. Qed.
Example the_typed_program_has_no_infinite_actual_transition_path : forall states,
  states 0%nat=(initial,memory) ->
  (forall n,step_thread Index64 cfg (PhysicalContext a100_launch_limits context) (fst (states n)) (snd (states n))=Returned (states (S n))) -> False.
Proof. intros. eapply (no_infinite_thread_execution Index64 cfg (PhysicalContext a100_launch_limits context) states);[rewrite H;apply initial_thread_positive|exact H0]. Qed.

(** * Derived actual transitions for typed nested regions and terminating prefixes *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Test.ir Require Import TypedViewsRegression.
Import ListNotations TypedViewsRegression.
Open Scope string_scope.
Definition final_memory := match eval_physical_thread 24 a100_launch_limits shape context cfg body env memory with
  | Returned (_,next)=>next | _=>memory end.
Definition initial := initial_thread_control body env.
Definition execution := run_thread_steps 12 Index64 cfg (PhysicalContext a100_launch_limits context) initial memory.
Example typed_source_has_a_successful_hierarchical_execution :
  eval_physical_thread 24 a100_launch_limits shape context cfg body env memory=Returned ([],final_memory).
Proof. vm_compute. reflexivity. Qed.
Example hierarchical_proof_derives_a_finite_actual_execution :
  exists steps, run_thread_steps steps Index64 cfg (PhysicalContext a100_launch_limits context) initial memory=Returned (ThreadFinished,final_memory).
Proof. eapply (eval_physical_thread_finite_execution 24 a100_launch_limits shape context cfg body env memory final_memory).
  exact typed_source_has_a_successful_hierarchical_execution. Qed.
Example twelve_actual_transitions_complete_the_typed_program : execution=Returned (ThreadFinished,final_memory).
Proof. vm_compute. reflexivity. Qed.
Example actual_typed_program_has_a_transition_proof :
  thread_execution Index64 cfg (PhysicalContext a100_launch_limits context) initial memory ThreadFinished final_memory.
Proof. apply (run_thread_steps_execution 12). exact twelve_actual_transitions_complete_the_typed_program. Qed.
Example all_completed_executions_have_the_same_memory : forall steps actual_memory,
  run_thread_steps steps Index64 cfg (PhysicalContext a100_launch_limits context) initial memory=Returned (ThreadFinished,actual_memory) ->
  actual_memory=final_memory.
Proof. intros. eapply physical_thread_execution_matches_evaluation;
  [exact typed_source_has_a_successful_hierarchical_execution|eapply run_thread_steps_execution;exact H]. Qed.
Example source_and_actual_completion_correspond_under_proved_termination : forall actual_memory,
  (exists steps,run_thread_steps steps Index64 cfg (PhysicalContext a100_launch_limits context) initial memory=Returned (ThreadFinished,actual_memory)) <->
  (exists fuel,eval_physical_thread fuel a100_launch_limits shape context cfg body env memory=Returned ([],actual_memory)).
Proof. intros actual_memory. apply (physical_thread_terminating_correspondence a100_launch_limits shape context cfg body env memory).
  exists 24,final_memory. exact typed_source_has_a_successful_hierarchical_execution. Qed.
Example every_successful_typed_prefix_can_complete : forall steps next next_memory,
  run_thread_steps steps Index64 cfg (PhysicalContext a100_launch_limits context) initial memory=Returned (next,next_memory) ->
  exists remaining,run_thread_steps remaining Index64 cfg (PhysicalContext a100_launch_limits context) next next_memory=Returned (ThreadFinished,final_memory) /\
    (steps+remaining=12)%nat.
Proof. intros. eapply thread_steps_prefix_complete;[exact twelve_actual_transitions_complete_the_typed_program|exact H]. Qed.
Example every_unfinished_typed_prefix_has_an_actual_transition : forall next next_memory,
  thread_execution Index64 cfg (PhysicalContext a100_launch_limits context) initial memory next next_memory -> next<>ThreadFinished ->
  exists active active_memory,step_thread Index64 cfg (PhysicalContext a100_launch_limits context) next next_memory=Returned (active,active_memory).
Proof. intros. eapply hierarchical_thread_prefix_enabled;
  [exact typed_source_has_a_successful_hierarchical_execution|exact H|exact H0]. Qed.
Example a_finished_thread_cannot_execute_again :
  run_thread_steps 1 Index64 cfg (PhysicalContext a100_launch_limits context) ThreadFinished final_memory=Unsupported "scheduled finished thread".
Proof. vm_compute. reflexivity. Qed.
Example an_incomplete_prefix_keeps_its_running_control :
  match run_thread_steps 11 Index64 cfg (PhysicalContext a100_launch_limits context) initial memory with
  | Returned (ThreadRunning _ _ (RegionEnd ReturnExit []) _ FinishThread,_)=>True | _=>False end.
Proof. vm_compute. exact I. Qed.
Example returning_memref_values_does_not_finish_a_physical_thread :
  run_thread_steps 1 Index64 cfg (PhysicalContext a100_launch_limits context)
    (ThreadRunning ReturnExit [mt] (RegionEnd ReturnExit [5]%nat) env FinishThread) memory=Unsupported "physical thread return values".
Proof. vm_compute. reflexivity. Qed.
Example poison_branch_controls_have_no_successful_transition :
  step_thread Index64 cfg (PhysicalContext a100_launch_limits context)
    (initial_thread_control (RegionDo (IfInstruction 4 [] [] (RegionEnd YieldExit []) (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))
      (fun id=>if Nat.eqb id 4 then Some (ScalarBinding (Poison (Integer W1))) else env id)) memory=Undefined "poison branch condition".
Proof. vm_compute. reflexivity. Qed.

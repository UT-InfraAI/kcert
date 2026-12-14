(** Actual saved-loop transitions in the shared ownership model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import mapping.NestedOwnership collective.NestedCollectiveOwnership execution.ParametricIterationContinuation correspondence.SerialIterationContinuation mapping.RectangularOwnership.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition ownership_ids := {|nested_row_lower:=0; nested_row_upper:=1; nested_row_step:=2; nested_row_induction:=8;
  nested_column_lower:=3; nested_column_upper:=4; nested_column_step:=5; nested_column_induction:=9|}.
Definition ownership_constant id bits := ScalarInstruction id
  {|scalar_instruction:=Constant bits;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition ownership_binary id operation operands := ScalarInstruction id
  {|scalar_instruction:=Binary operation;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} operands.
Definition ownership_prefix rows column column_stride :=
  [ownership_constant 0 0;ownership_constant 1 rows;ownership_constant 2 2;
   ownership_constant 3 column;ownership_constant 4 8;ownership_constant 5 column_stride].
Definition ownership_setup := [ownership_binary 10 Mul [8%nat;4%nat]].
Definition ownership_body := RegionDo (ownership_binary 11 Add [10%nat;9%nat]) (RegionEnd YieldExit []).
Definition ownership_empty_environment : runtime_environment := fun _=>None.
Definition ownership_empty_memory : byte_memory := fun _=>None.
Definition ownership_run cfg steps rows column column_stride :=
  run_thread_steps steps Index64 cfg (LogicalContext {|context_block:=0;context_thread:=0|})
    (initial_thread_control (nested_top_region ownership_ids (ownership_prefix rows column column_stride) ownership_setup ownership_body)
      ownership_empty_environment) ownership_empty_memory.
Definition ownership_coordinates (outcome:execution_outcome (thread_control*byte_memory)) := match outcome with
  | Returned (ThreadRunning _ _ _ env _,_)=>Some (env 8%nat,env 9%nat,env 10%nat)
  | _=>None end.
Example first_inner_iteration_binds_both_coordinates : forall cfg,
  ownership_coordinates (ownership_run cfg 9 5 1 3)=
    Some (Some (ScalarBinding (Bits Index 0)),Some (ScalarBinding (Bits Index 1)),Some (ScalarBinding (Bits Index 0))).
Proof. intros;vm_compute;reflexivity. Qed.
Example inner_resume_advances_column_and_preserves_row : forall cfg,
  ownership_coordinates (ownership_run cfg 11 5 1 3)=
    Some (Some (ScalarBinding (Bits Index 0)),Some (ScalarBinding (Bits Index 4)),Some (ScalarBinding (Bits Index 0))).
Proof. intros;vm_compute;reflexivity. Qed.
Example inner_finish_restores_the_row_environment : forall cfg,
  ownership_coordinates (ownership_run cfg 15 5 1 3)=
    Some (Some (ScalarBinding (Bits Index 0)),None,Some (ScalarBinding (Bits Index 0))).
Proof. intros;vm_compute;reflexivity. Qed.
Example next_row_restarts_the_column_and_recomputes_the_row_offset : forall cfg,
  ownership_coordinates (ownership_run cfg 18 5 1 3)=
    Some (Some (ScalarBinding (Bits Index 2)),Some (ScalarBinding (Bits Index 1)),Some (ScalarBinding (Bits Index 16))).
Proof. intros;vm_compute;reflexivity. Qed.
Example inactive_column_resumes_the_outer_loop_without_a_column_binding : forall cfg,
  ownership_coordinates (ownership_run cfg 9 5 9 10)=
    Some (Some (ScalarBinding (Bits Index 0)),None,Some (ScalarBinding (Bits Index 0))).
Proof. intros;vm_compute;reflexivity. Qed.
Example zero_rows_do_not_enter_the_body : forall cfg,
  ownership_coordinates (ownership_run cfg 7 0 1 3)=Some (None,None,None).
Proof. intros;vm_compute;reflexivity. Qed.

Print Assumptions nested_control_step_preserves.
Print Assumptions nested_execution_preserves_ownership.
Print Assumptions nested_reachable_access_origin.

Print Assumptions nested_collective_step_preserves.
Print Assumptions nested_collective_reachable.
Print Assumptions nested_collective_access_origin.
Print Assumptions nested_collective_initial_owned.

(** The shared body executor can retain an outer-loop frame and fresh bindings. *)
Definition executor_parent : runtime_environment := fun id=>
  if Nat.eqb id 8 then Some (ScalarBinding (Bits Index 2)) else
  if Nat.eqb id 10 then Some (ScalarBinding (Bits Index 16)) else
  if Nat.eqb id 100 then Some (ScalarBinding (Bits Index 77)) else None.
Definition executor_outer := ResumeLoop
  (nested_outer_frame ownership_ids ownership_setup ownership_body ownership_empty_environment 2 5 2) FinishThread.
Definition executor_enter column := enter_loop Index64
  (empty_iteration_parent YieldExit executor_parent (RegionEnd YieldExit [])) 9 [] [] ownership_body column 8 3 [] executor_outer.
Definition executor_two_steps cfg := match executor_enter 1 with
  | Returned control=>run_thread_steps 2 Index64 cfg (LogicalContext {|context_block:=0;context_thread:=0|}) control ownership_empty_memory
  | _=>Unsupported "unexpected regression entry failure" end.
Example exact_body_execution_stops_at_the_next_inner_iteration : forall cfg,
  match executor_two_steps cfg with
  | Returned (ThreadRunning YieldExit [] _ env (ResumeLoop _ rest),_)=>
    env 8%nat=Some (ScalarBinding (Bits Index 2)) /\
    env 9%nat=Some (ScalarBinding (Bits Index 4)) /\
    env 100%nat=Some (ScalarBinding (Bits Index 77)) /\ rest=executor_outer
  | _=>False end.
Proof. intros;vm_compute;auto. Qed.
Example inner_boundary_retains_its_outer_frame :
  executor_enter 10=Returned (ThreadRunning YieldExit [] (RegionEnd YieldExit []) executor_parent executor_outer).
Proof. vm_compute;reflexivity. Qed.
Print Assumptions serial_body_parametric_iteration.
Print Assumptions serial_body_mapped_iteration_continuation.

Print Assumptions nested_active_element_bindings.

Example a_source_pitch_of_one_can_overlap_distinct_coordinates : 0*1+1=1*1+0.
Proof. reflexivity. Qed.
Example the_inner_bound_does_not_fit_that_pitch : ~ (0<=1<1).
Proof. lia. Qed.
Print Assumptions rectangular_linear_index_injective.
Print Assumptions rectangular_slots_of_distinct_owners.
Print Assumptions rectangular_same_argument_events_nonconflicting.

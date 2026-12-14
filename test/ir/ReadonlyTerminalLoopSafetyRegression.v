(** * The generated top-level For reaches its actual publication suffix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.ValueRegionAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety readonly.ReadonlyTerminalLoopSafety.
From Kcert.Test.ir Require Import ReadonlySuffixSafetyRegression.
Import ListNotations.
Open Scope Z_scope.
Definition loop_facts upper:admission_facts:=[(5%nat,AdmissionIntegerConstant W1 1);(4%nat,AdmissionIntegerConstant W32 1);
  (3%nat,AdmissionFloating Binary32);(2%nat,AdmissionIndex 1 2);(1%nat,AdmissionIndex upper(upper+1));(0%nat,AdmissionIndex 0 1)].
Definition loop_env upper:runtime_environment:=fun id=>nth_error
  [ScalarBinding(Bits Index 0);ScalarBinding(Bits Index upper);ScalarBinding(Bits Index 1);
   FloatingBinding(FloatBits Binary32 0);ScalarBinding(Bits(Integer W32)1);ScalarBinding(Bits(Integer W1)1)]id.
Definition terminal_checked upper:=certify_terminal_value_loop Index64(launch_context_scope shape)
  (certify_contextual_launch_instruction Index64 shape)(loop_facts upper)0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat
  [FloatingType Binary32;ScalarType(Integer W32)]nested_body.
Example checked_actual_terminal_for:accepted(terminal_checked 2)=true.
Proof. vm_compute;reflexivity. Qed.
Example checked_actual_empty_terminal_for:accepted(terminal_checked 0)=true.
Proof. vm_compute;reflexivity. Qed.
Example checked_actual_terminal_for_refuses_duplicate_results:
  accepted(certify_terminal_value_loop Index64(launch_context_scope shape)(certify_contextual_launch_instruction Index64 shape)
    (loop_facts 2)0 1 2 10[11;12]%nat[3;4]%nat[20;20]%nat
    [FloatingType Binary32;ScalarType(Integer W32)]nested_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_top_for_does_not_need_a_synthetic_branch:
  bind_execution(run_thread_steps 13 Index64 a100_byte_memory_config context
    (ThreadRunning ReturnExit [] (RegionDo(ForInstruction 0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat
      [FloatingType Binary32;ScalarType(Integer W32)]nested_body)publishing)(loop_env 2)FinishThread)emptymemory)
    (fun '(control,_)=>match control with
    |ThreadRunning ReturnExit [] _ env FinishThread=>Returned(env 20%nat,env 21%nat)
    |_=>Returned(None,None)end)=Returned(Some(FloatingBinding(FloatBits Binary32 0)),Some(ScalarBinding(Bits(Integer W32)1))).
Proof. vm_compute;reflexivity. Qed.
Theorem actual_checked_terminal_for_has_complete_readonly_prefix : forall upper
    (checked:checked_terminal_value_loop Index64(launch_context_scope shape)(loop_facts upper)0 1 2 10
      [11;12]%nat[3;4]%nat[20;21]%nat[FloatingType Binary32;ScalarType(Integer W32)]nested_body)
    cfg ctx base memory (Models:admission_environment_models Index64 cfg(execution_access_context ctx)base(loop_facts upper)(loop_env upper)),
  launch_context_scope shape ctx ->check_execution_context Index64 ctx=Returned tt ->memory_initialized_extension base memory ->
  exists local,thread_execution Index64 cfg ctx
    (ThreadRunning ReturnExit [] (RegionDo(ForInstruction 0 1 2 10[11;12]%nat[3;4]%nat[20;21]%nat
      [FloatingType Binary32;ScalarType(Integer W32)]nested_body)publishing)(loop_env upper)FinishThread)memory
    (ThreadRunning ReturnExit [] publishing local FinishThread)memory /\
    admission_environment_models Index64 cfg(execution_access_context ctx)base
      (terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)local.
Proof.
  intros upper checked cfg ctx base memory Models Scope Context Initialized.
  destruct(checked_terminal_value_loop_step _ _ _ _ _ _ _ _ _ _ _ _ checked cfg ctx base(loop_env upper)memory publishing Models Context)
    as [active[Step Capability]].
  destruct(admitted_readonly_suffix_total _ _ _ _ _ _ _ _ Scope Context Capability Initialized)
    as [local[Execution Ready]].
  exists local;split;[econstructor;eassumption|exact Ready].
Qed.

(** * Complete invocation execution with exact attributions and scratch retirement *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace
  Ordering AddressBinding FiniteMemory KernelArguments LaunchCoverage Invocation StaticScratch StaticAttributions AttributedInvocation.
From Kcert.Spec.target Require Import Launch Barrier Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression InvocationRegression StaticScratchRegression StaticAttributionRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Open Scope string_scope.
Definition accepted {A} (result : execution_outcome A) := match result with Returned _ => true | _ => false end.
Definition contexts := map participant_context participants.
Definition caller := InvocationRegression.caller.
Definition declarations := [StaticAttributionRegression.workgroup;
  StaticAttributionRegression.declaration 7 PrivateAttribution Store32 0 [4] [1]].
Definition instances := StaticAttributionRegression.instances.
Definition init body ds ins := initialize_attributed_invocation settings a100_barrier_capabilities body contexts
  InvocationRegression.parameters InvocationRegression.values caller ds ins.
Definition run body ds ins schedule := execute_attributed_invocation settings a100_barrier_capabilities body contexts
  InvocationRegression.parameters InvocationRegression.values caller ds ins schedule.
Definition returns := RegionEnd ReturnExit [].
Definition private_program := RegionDo (StoreInstruction 7 1 [0]%nat)
  (RegionDo (LoadInstruction 8 7 [0]%nat)
  (RegionDo (GpuIdentityInstruction 3 query [])
  (RegionDo (StoreInstruction 2 8 [3]%nat) returns))).
Definition shared_program := RegionDo (GpuIdentityInstruction 3 query [])
  (RegionDo (StoreInstruction 6 1 [3]%nat) (barrier 7
  (RegionDo (LoadInstruction 8 6 [0]%nat) (RegionDo (StoreInstruction 2 8 [3]%nat) returns)))).
Definition observe (result : execution_outcome (barrier_state*list machine_event)) :=
  bind_execution result (fun '(next,events) => Returned
    (option_map (fun a => (allocation_live a,allocation_cells a 0,allocation_cells a 4)) (collective_memory next 9%nat),
     map (fun id => option_map allocation_live (collective_memory next id)) [8;10;11]%nat,length events)).
Example complete_attributed_initialization_is_accepted : accepted (init returns declarations instances)=true.
Proof. vm_compute. reflexivity. Qed.
Example private_store_loads_are_separate_and_global_results_survive_retirement :
  observe (run private_program declarations instances (pairs 5))=
  Returned (Some (true,Some 42,Some 42),[Some false;Some false;Some false],6%nat).
Proof. vm_compute. reflexivity. Qed.
Example shared_communication_has_one_publication_and_retired_scratch :
  observe (run shared_program declarations instances (pairs 3++[ReleaseBlock 0]++pairs 3))=
  Returned (Some (true,Some 42,Some 42),[Some false;Some false;Some false],7%nat).
Proof. vm_compute. reflexivity. Qed.
Example reverse_arrival_order_has_the_same_shared_result :
  observe (run shared_program declarations instances
    (concat (repeat [AdvanceThread 1;AdvanceThread 0] 3)++[ReleaseBlock 1]++concat (repeat [AdvanceThread 1;AdvanceThread 0] 3)))=
  Returned (Some (true,Some 42,Some 42),[Some false;Some false;Some false],7%nat).
Proof. vm_compute. reflexivity. Qed.
Example unused_attributions_are_retired_after_return :
  observe (run returns declarations instances pair_steps)=
  Returned (Some (true,None,None),[Some false;Some false;Some false],0%nat).
Proof. vm_compute. reflexivity. Qed.
Example an_incomplete_schedule_cannot_return_a_retired_invocation :
  run private_program declarations instances pair_steps=Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example an_uninitialized_private_read_remains_undefined :
  accepted (run (RegionDo (LoadInstruction 8 7 [0]%nat) returns) declarations instances (pairs 2))=false.
Proof. vm_compute. reflexivity. Qed.
Example missing_private_reservations_fail_before_execution :
  init returns declarations (firstn 2 instances)=Unsupported "caller or static scratch contract".
Proof. vm_compute. reflexivity. Qed.
Example extra_private_reservations_fail_before_execution :
  init returns declarations (instances++[StaticAttributionRegression.instance 7 (StaticScratchRegression.reserve 12 (ThreadScratch 0 2) 0 0 16)])=
  Unsupported "caller or static scratch contract".
Proof. vm_compute. reflexivity. Qed.
Example scratch_cannot_shadow_a_parameter_during_initialization :
  init returns [StaticAttributionRegression.declaration 1 WorkgroupAttribution Store32 0 [4] [1]]
    [StaticAttributionRegression.instance 1 StaticScratchRegression.shared]=Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.
Example conflicting_shared_writes_fail_the_trace_check :
  run (RegionDo (StoreInstruction 6 1 [0]%nat) returns) declarations instances (pairs 2)=Unsupported "invocation byte trace".
Proof. vm_compute. reflexivity. Qed.
Example reading_other_thread_private_memory_requires_its_own_binding :
  bind_execution (init returns declarations instances) (fun initial => Returned
    (map (fun thread => match thread_state (collective_thread thread) with
      | ThreadRunning _ _ _ env _ => match env 7%nat with Some (MemrefBinding view) => Some (view_allocation view) | _ => None end
      | _ => None end) (collective_threads initial)))=Returned [Some 10%nat;Some 11%nat].
Proof. vm_compute. reflexivity. Qed.
Example an_empty_attribution_list_keeps_the_scratch_free_invocation :
  observe (run returns [] [] pair_steps)=Returned (Some (true,None,None),[None;None;None],0%nat).
Proof. vm_compute. reflexivity. Qed.
Example every_successful_attributed_run_finishes_the_full_grid : forall body schedule next events,
  run body declarations instances schedule=Returned (next,events) -> launch_pool_complete next /\
  Forall (fun thread => thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads next).
Proof. intros. eapply checked_attributed_invocation_complete;exact H. Qed.
Example every_successful_attributed_run_has_an_a100_visibility_witness : forall body schedule next events,
  run body declarations instances schedule=Returned (next,events) ->
  exists sources, admitted_visibility a100_visibility_contract (listed_memory (invocation_entries caller instances)) events sources.
Proof. intros. eapply checked_attributed_invocation_visibility_witness;exact H. Qed.
Example successful_retirement_preserves_final_caller_cells : forall body schedule next events,
  run body declarations instances schedule=Returned (next,events) -> forall entry,In entry caller -> exists initial finished,
    init body declarations instances=Returned initial /\ execute_trace schedule initial=Returned (finished,events) /\
    collective_memory next (entry_identity entry)=collective_memory finished (entry_identity entry).
Proof. intros. eapply checked_attributed_invocation_caller_frame;eassumption. Qed.

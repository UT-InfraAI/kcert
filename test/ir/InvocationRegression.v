(** * Typed uniform arguments, complete global caller memory, and real invocation traces *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace
  Ordering AddressBinding FiniteMemory KernelArguments LaunchCoverage Invocation.
From Kcert.Spec.target Require Import Launch Barrier Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression LaunchCoverageRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression LaunchCoverageRegression.
Open Scope Z_scope.
Open Scope string_scope.
Definition entry id allocation base : allocation_entry :=
  {|entry_identity:=id;entry_allocation:=allocation;entry_virtual_base:=base|}.
Definition caller := [entry 9 (object GlobalDomain) 4096].
Definition ty : memref_constraints := {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
  constraint_extents:=[Some 4];constraint_strides:=[Some 1]|}.
Definition parameters : list parameter := [(0%nat,ScalarType Index);(1%nat,ScalarType (Integer W32));(2%nat,MemrefType ty)].
Definition values := [ScalarBinding (Bits Index 0);ScalarBinding (Bits (Integer W32) 42);MemrefBinding (view 9 GlobalDomain)].
Definition args := [{|argument_identity:=0;argument_type:=ScalarType Index;argument_binding:=ScalarBinding (Bits Index 0)|};
  {|argument_identity:=1;argument_type:=ScalarType (Integer W32);argument_binding:=ScalarBinding (Bits (Integer W32) 42)|};
  {|argument_identity:=2;argument_type:=MemrefType ty;argument_binding:=MemrefBinding (view 9 GlobalDomain)|}].
Definition single := {|launch_grid:=xyz 1 1 1;launch_block:=xyz 1 1 1|}.
Definition contexts shape := [participant_context (grid_participant shape (xyz 0 0 0) (xyz 0 0 0))].
Definition store := RegionDo (StoreInstruction 2 1 [0]%nat) returns.
Definition load := RegionDo (LoadInstruction 3 2 [0]%nat) returns.
Definition init body params vals entries := initialize_invocation (grid_settings single) a100_barrier_capabilities
  body (contexts single) params vals entries.
Definition run body params vals entries schedule := execute_checked_invocation (grid_settings single) a100_barrier_capabilities
  body (contexts single) params vals entries schedule.
Example declared_parameters_receive_the_exact_supplied_values : attach_arguments parameters values=Returned args.
Proof. reflexivity. Qed.
Example checked_scalar_and_memref_arguments_are_accepted : check_arguments Index64 cfg (listed_memory caller) args=true.
Proof. vm_compute. reflexivity. Qed.
Example too_few_actual_arguments_are_rejected : init returns parameters (firstn 2 values) caller=Unsupported "kernel argument arity".
Proof. vm_compute. reflexivity. Qed.
Example too_many_actual_arguments_are_rejected : init returns parameters (values++[ScalarBinding (Bits Index 0)]) caller=
  Unsupported "kernel argument arity".
Proof. vm_compute. reflexivity. Qed.
Example poison_caller_scalars_are_rejected : check_argument Index64 cfg (listed_memory caller) (ScalarType Index)
  (ScalarBinding (Poison Index))=false.
Proof. reflexivity. Qed.
Example noncanonical_caller_scalars_are_rejected : check_argument Index64 cfg (listed_memory caller) (ScalarType (Integer W8))
  (ScalarBinding (Bits (Integer W8) 256))=false.
Proof. vm_compute. reflexivity. Qed.
Example mismatched_scalar_types_are_rejected : check_argument Index64 cfg (listed_memory caller) (ScalarType Index)
  (ScalarBinding (Bits (Integer W64) 0))=false.
Proof. reflexivity. Qed.
Example a_memref_cannot_supply_a_scalar_parameter : check_argument Index64 cfg (listed_memory caller) (ScalarType Index)
  (MemrefBinding (view 9 GlobalDomain))=false.
Proof. reflexivity. Qed.
Example duplicate_parameter_identities_are_rejected :
  init returns [(0%nat,ScalarType Index);(0%nat,ScalarType Index)]
    [ScalarBinding (Bits Index 0);ScalarBinding (Bits Index 1)] caller=Unsupported "kernel argument type, value, or identity".
Proof. vm_compute. reflexivity. Qed.
Example ordinary_aliased_parameters_share_one_global_allocation :
  accepted (init returns [(0%nat,MemrefType ty);(1%nat,MemrefType ty)]
    [MemrefBinding (view 9 GlobalDomain);MemrefBinding (view 9 GlobalDomain)] caller)=true.
Proof. vm_compute. reflexivity. Qed.
Example unknown_global_memref_allocations_are_rejected :
  check_argument Index64 cfg (listed_memory caller) (MemrefType ty) (MemrefBinding (view 99 GlobalDomain))=false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_declared_extents_are_rejected : check_argument Index64 cfg (listed_memory caller)
  (MemrefType {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[Some 5];constraint_strides:=[Some 1]|}) (MemrefBinding (view 9 GlobalDomain))=false.
Proof. vm_compute. reflexivity. Qed.
Example unknown_owned_memory_cannot_enter_as_caller_memory :
  init returns [] [] [entry 8 (object (WorkgroupDomain 0)) 0]=Unsupported "caller allocation table".
Proof. vm_compute. reflexivity. Qed.
Example overlapping_global_entries_are_rejected_even_when_unused :
  init returns [] [] [entry 9 (object GlobalDomain) 4096;entry 10 (object GlobalDomain) 8192]=Unsupported "caller allocation table".
Proof. vm_compute. reflexivity. Qed.
Example an_unused_disjoint_global_entry_is_permitted :
  accepted (init returns [] [] [entry 9 (object GlobalDomain) 4096;entry 10
    {|allocation_domain:=GlobalDomain;allocation_base:=16;allocation_size:=16;allocation_live:=true;
      allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None|} 4112])=true.
Proof. vm_compute. reflexivity. Qed.
Example uninitialized_output_buffers_can_be_arguments : accepted (init store parameters values caller)=true.
Proof. vm_compute. reflexivity. Qed.
Example actual_invocation_writes_the_supplied_argument :
  bind_execution (run store parameters values caller [AdvanceThread 0;AdvanceThread 0])
    (fun '(next,_) => Returned (option_map (fun allocation => allocation_cells allocation 0)
      (collective_memory next 9%nat)))=Returned (Some (Some 42)).
Proof. vm_compute. reflexivity. Qed.
Example an_uninitialized_load_fails_during_execution :
  accepted (run load parameters values caller [AdvanceThread 0;AdvanceThread 0])=false.
Proof. vm_compute. reflexivity. Qed.
Example short_schedules_do_not_establish_termination : run store parameters values caller [AdvanceThread 0]=Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example conflicting_uniform_writes_are_rejected :
  execute_checked_invocation settings a100_barrier_capabilities store (map participant_context participants)
    parameters values caller [AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1]=Unsupported "invocation byte trace".
Proof. vm_compute. reflexivity. Qed.
Example complete_launch_checks_still_reject_missing_blocks :
  initialize_invocation (grid_settings two_blocks) a100_barrier_capabilities returns (contexts two_blocks)
    [] [] caller=Unsupported "incomplete block participants".
Proof. vm_compute. reflexivity. Qed.
Example every_successful_invocation_has_exact_uniform_arguments : forall initial,
  init returns parameters values caller=Returned initial -> exists arguments,
  arguments_valid Index64 cfg (listed_memory caller) arguments /\ argument_signature arguments=parameters /\
  map argument_binding arguments=values /\ Forall (fun thread =>
    In (thread_context (collective_thread thread)) (contexts single) /\
    thread_state (collective_thread thread)=initial_thread_control returns (argument_environment arguments) /\
    collective_wait thread=None /\ collective_generation thread=0%N) (collective_threads initial).
Proof. intros. eapply initialize_invocation_threads with (settings:=grid_settings single) (capabilities:=a100_barrier_capabilities);exact H. Qed.
Example every_successful_checked_invocation_has_an_a100_witness : forall body schedule next events,
  run body parameters values caller schedule=Returned (next,events) ->
  exists sources, admitted_visibility a100_visibility_contract (listed_memory caller) events sources.
Proof. intros. eapply checked_invocation_visibility_witness;exact H. Qed.
Definition dead := [entry 9 {|allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=16;
  allocation_live:=false;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => Some 0|} 4096].
Example dead_memref_arguments_are_rejected : accepted (init returns parameters values dead)=false.
Proof. vm_compute. reflexivity. Qed.
Definition readonly := [entry 9 {|allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=16;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _ => Some 0|} 4096].
Example allocation_permissions_still_control_actual_writes :
  accepted (init store parameters values readonly)=true /\
  accepted (run store parameters values readonly [AdvanceThread 0;AdvanceThread 0])=false.
Proof. vm_compute. auto. Qed.
Example scalar_and_memref_names_outside_the_signature_are_unbound : argument_environment args 99%nat=None.
Proof. reflexivity. Qed.

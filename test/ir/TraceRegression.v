(** * Exact access intervals, observed bytes, SSA read results, and chronological publication *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Test.ir Require Import BarrierRegression.
Import ListNotations BarrierRegression.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition traced_prefix body ps schedule :=
  bind_execution (initialize_barriers settings a100_barrier_capabilities body ps memory) (run_trace schedule).
Definition traced_complete body ps schedule :=
  bind_execution (initialize_barriers settings a100_barrier_capabilities body ps memory) (execute_trace schedule).
Inductive snapshot := Access (mode : access_mode) (owner : access_context) (id : nat) (offset : Z)
    (value : scalar_value) (bytes : list Z) | Published (block : N) (token : barrier_occurrence).
Definition snapshot_event (e : machine_event) := match e with
  | MemoryEvent a => Access (event_mode a) (event_owner a) (event_allocation a) (event_offset a) (event_value a) (event_bytes a)
  | PublicationEvent p => Published (publication_block p) (publication_occurrence p) end.
Definition snapshots (o : execution_outcome (barrier_state * list machine_event)) :=
  bind_execution o (fun '(_,events) => Returned (map snapshot_event events)).
Definition owner (t : N) := {| context_block := 0;context_thread := t |}.

Example communication_trace_records_stores_release_and_actual_load_values :
  snapshots (traced_complete communicate participants communicate_schedule) = Returned
    [Access WriteAccess (owner 0) 8 0 (Bits (Integer W32) 42) [42;0;0;0];
     Access WriteAccess (owner 1) 8 4 (Bits (Integer W32) 43) [43;0;0;0];
     Published 0 {| occurrence_site := 7;occurrence_loops := [];occurrence_generation := 0 |};
     Access ReadAccess (owner 0) 8 4 (Bits (Integer W32) 43) [43;0;0;0];
     Access ReadAccess (owner 1) 8 0 (Bits (Integer W32) 42) [42;0;0;0];
     Access WriteAccess (owner 0) 9 0 (Bits (Integer W32) 43) [43;0;0;0];
     Access WriteAccess (owner 1) 9 4 (Bits (Integer W32) 42) [42;0;0;0]].
Proof. vm_compute. reflexivity. Qed.
Example identity_queries_do_not_create_memory_events :
  snapshots (traced_prefix communicate participants pair_steps) = Returned [].
Proof. vm_compute. reflexivity. Qed.
Example barrier_arrivals_are_not_publications :
  snapshots (traced_prefix program participants pair_steps) = Returned [].
Proof. vm_compute. reflexivity. Qed.
Example partial_release_keeps_the_original_blocked_outcome :
  traced_prefix program participants [AdvanceThread 0;ReleaseBlock 0] = Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.
Example advancing_a_waiting_thread_keeps_the_original_blocked_outcome :
  traced_prefix program participants [AdvanceThread 0;AdvanceThread 0] = Blocked "thread waiting at barrier".
Proof. vm_compute. reflexivity. Qed.
Example incomplete_trace_execution_is_exhausted :
  traced_complete program participants [AdvanceThread 0] = Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example loop_publications_have_chronological_generations :
  snapshots (traced_complete loop_program participants loop_schedule) = Returned
    [Published 0 {| occurrence_site := 7;occurrence_loops := [0];occurrence_generation := 0 |};
     Published 0 {| occurrence_site := 7;occurrence_loops := [1];occurrence_generation := 1 |}].
Proof. vm_compute. reflexivity. Qed.
Example nested_loop_publications_keep_both_induction_values :
  snapshots (traced_complete nested_loops participants nested_schedule) = Returned
    [Published 0 {| occurrence_site := 7;occurrence_loops := [0;0];occurrence_generation := 0 |};
     Published 0 {| occurrence_site := 7;occurrence_loops := [1;0];occurrence_generation := 1 |};
     Published 0 {| occurrence_site := 7;occurrence_loops := [0;1];occurrence_generation := 2 |};
     Published 0 {| occurrence_site := 7;occurrence_loops := [1;1];occurrence_generation := 3 |}].
Proof. vm_compute. reflexivity. Qed.
Example pre_release_prefix_contains_only_shared_stores :
  snapshots (traced_prefix communicate participants (pairs 3)) = Returned
    [Access WriteAccess (owner 0) 8 0 (Bits (Integer W32) 42) [42;0;0;0];
     Access WriteAccess (owner 1) 8 4 (Bits (Integer W32) 43) [43;0;0;0]].
Proof. vm_compute. reflexivity. Qed.

Definition trace_written value := traced_memref_store Index64 cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 0]
  (Bits (Integer W32) value).
Example typed_store_records_canonical_little_endian_bytes :
  bind_execution (trace_written 287454020) (fun '(_,e) => Returned
    (event_address e,event_end e,event_value e,event_bytes e)) =
  Returned (0,4,Bits (Integer W32) 287454020,[68;51;34;17]).
Proof. vm_compute. reflexivity. Qed.
Example typed_load_records_the_bytes_that_give_its_value :
  bind_execution (trace_written 287454020) (fun '(next,_) =>
    bind_execution (traced_memref_load Index64 cfg (owner 1) next (view 9 GlobalDomain) [Bits Index 0])
      (fun '(v,e) => Returned (v,event_bytes e,event_owner e))) =
  Returned (Bits (Integer W32) 287454020,[68;51;34;17],owner 1).
Proof. vm_compute. reflexivity. Qed.
Definition big_cfg : byte_memory_config := {| config_byte_order := BigEndian;
  config_address_width := fun _ => Index64;config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Example target_byte_order_changes_the_event_bytes :
  bind_execution (traced_memref_store Index64 big_cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 0]
    (Bits (Integer W32) 16909060)) (fun '(_,e) => Returned (event_bytes e)) = Returned [1;2;3;4].
Proof. vm_compute. reflexivity. Qed.
Definition half_view : memref_descriptor := {| view_allocation := 9;view_element := Store16;view_space := GlobalSpace;
  view_offset := 0;view_extents := [8];view_strides := [1] |}.
Example partially_overlapping_alias_load_has_its_actual_width_and_bytes :
  bind_execution (trace_written 287454020) (fun '(next,_) =>
    bind_execution (traced_memref_load Index64 cfg (owner 1) next half_view [Bits Index 1])
      (fun '(v,e) => Returned (event_allocation e,event_offset e,event_width e,v,event_bytes e))) =
  Returned (9%nat,2,Store16,Bits (Integer W16) 4386,[34;17]).
Proof. vm_compute. reflexivity. Qed.
Definition based_memory : byte_memory := fun id => if Nat.eqb id 9 then Some
  {| allocation_domain := GlobalDomain;allocation_base := 16;allocation_size := 16;allocation_live := true;
     allocation_readable := true;allocation_writable := true;allocation_cells := fun _ => None |} else memory id.
Example event_address_includes_the_allocation_base :
  bind_execution (traced_memref_store Index64 cfg (owner 0) based_memory (view 9 GlobalDomain) [Bits Index 1]
    (Bits (Integer W32) 42)) (fun '(_,e) => Returned (event_address e,event_end e)) = Returned (20,24).
Proof. vm_compute. reflexivity. Qed.
Example uninitialized_load_has_no_successful_event :
  traced_memref_load Index64 cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 0] = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.
Example unknown_allocation_keeps_the_original_failure :
  traced_memref_load Index64 cfg (owner 0) memory (view 10 GlobalDomain) [Bits Index 0] = Undefined "unknown memref allocation".
Proof. vm_compute. reflexivity. Qed.
Example out_of_bounds_access_keeps_the_original_failure :
  traced_memref_load Index64 cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 4] = Undefined "memref index out of bounds".
Proof. vm_compute. reflexivity. Qed.
Example wrong_workgroup_owner_cannot_create_a_store_event :
  traced_memref_store Index64 cfg {| context_block := 1;context_thread := 0 |} memory
    (view 8 (WorkgroupDomain 0)) [Bits Index 0] (Bits (Integer W32) 42) = Undefined "invalid byte write".
Proof. vm_compute. reflexivity. Qed.
Example poison_storage_keeps_the_original_rejection :
  traced_memref_store Index64 cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 0] (Poison (Integer W32)) =
    Unsupported "poison storage is excluded from the baseline".
Proof. vm_compute. reflexivity. Qed.
Example malformed_stored_byte_is_not_recorded_as_an_observation :
  let m := replace_allocation memory 9 (with_cells (object GlobalDomain) (fun _ => Some 256)) in
  traced_memref_load Index64 cfg (owner 0) m (view 9 GlobalDomain) [Bits Index 0] = Unsupported "noncanonical byte state".
Proof. vm_compute. reflexivity. Qed.
Example failed_ssa_binding_has_no_successful_transition_trace :
  bind_execution (trace_written 42) (fun '(m,_) =>
    bind_execution (initialize_barriers settings a100_barrier_capabilities
      (RegionDo (LoadInstruction 3 5 [0]%nat) (RegionEnd ReturnExit [])) participants m)
      (run_trace [AdvanceThread 0])) = Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.
Example return_only_execution_has_an_empty_trace :
  snapshots (traced_complete (RegionEnd ReturnExit []) participants pair_steps) = Returned [].
Proof. vm_compute. reflexivity. Qed.
Example empty_participant_trace_does_not_supply_launch_coverage :
  snapshots (traced_complete program [] []) = Returned [].
Proof. vm_compute. reflexivity. Qed.
Definition conflict := RegionDo (StoreInstruction 5 3 [0]%nat) (RegionEnd ReturnExit []).
Example conflicting_reference_writes_are_visible_in_the_trace :
  snapshots (traced_complete conflict participants (pairs 2)) = Returned
    [Access WriteAccess (owner 0) 9 0 (Bits (Integer W32) 42) [42;0;0;0];
     Access WriteAccess (owner 1) 9 0 (Bits (Integer W32) 43) [43;0;0;0]].
Proof. vm_compute. reflexivity. Qed.

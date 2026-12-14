(** * Collective arrival, occurrence matching, block coverage, and reference publication *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition xyz (x y z : Z) : dimensions := {| dim_x := x; dim_y := y; dim_z := z |}.
Definition shape := {| launch_grid := xyz 1 1 1; launch_block := xyz 2 1 1 |}.
Definition context (tid : Z) := {| context_launch := shape; context_block_coordinates := xyz 0 0 0;
  context_thread_coordinates := xyz tid 0 0 |}.
Definition cfg : byte_memory_config := {| config_byte_order := LittleEndian; config_address_width := fun _ => Index64;
  config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition settings : interleaving_settings :=
  {| settings_limits := a100_launch_limits; settings_shape := shape; settings_memory := cfg |}.
Definition op (site : N) : barrier_operation :=
  {| barrier_site := site; barrier_operand_types := []; barrier_result_types := []; barrier_properties := [] |}.
Definition barrier (site : N) (next : structured_region) := RegionDo (BarrierInstruction (op site) []) next.
Definition object (domain : memory_domain) : byte_allocation := {| allocation_domain := domain;
  allocation_base := 0; allocation_size := 16; allocation_live := true;
  allocation_readable := true; allocation_writable := true; allocation_cells := fun _ => None |}.
Definition memory : byte_memory := fun id => if Nat.eqb id 8 then Some (object (WorkgroupDomain 0))
  else if Nat.eqb id 9 then Some (object GlobalDomain) else None.
Definition view (id : nat) (domain : memory_domain) : memref_descriptor := {| view_allocation := id;
  view_element := Store32; view_space := domain_space domain; view_offset := 0; view_extents := [4]; view_strides := [1] |}.
Definition env (value : Z) : runtime_environment := fun id => match id with
  | 0%nat => Some (ScalarBinding (Bits Index 0)) | 1%nat => Some (ScalarBinding (Bits Index 2))
  | 2%nat => Some (ScalarBinding (Bits Index 1)) | 3%nat => Some (ScalarBinding (Bits (Integer W32) value))
  | 4%nat => Some (ScalarBinding (Bits (Integer W1) 1))
  | 5%nat => Some (MemrefBinding (view 9 GlobalDomain)) | 6%nat => Some (MemrefBinding (view 8 (WorkgroupDomain 0)))
  | 7%nat => Some (ScalarBinding (Bits Index 0)) | _ => None end.
Definition with_scalar (e : runtime_environment) (id : nat) (v : scalar_value) :=
  fun other => if Nat.eqb other id then Some (ScalarBinding v) else e other.
Definition participant (tid : Z) (e : runtime_environment) : kernel_participant :=
  {| participant_context := context tid; participant_environment := e |}.
Definition participants := [participant 0 (env 42); participant 1 (env 43)].
Definition program := barrier 7 (RegionEnd ReturnExit []).
Definition prefix (body : structured_region) (ps : list kernel_participant) (schedule : list barrier_action) :=
  bind_execution (initialize_barriers settings a100_barrier_capabilities body ps memory) (run_barrier_schedule schedule).
Definition complete (body : structured_region) (ps : list kernel_participant) (schedule : list barrier_action) :=
  execute_barriers settings a100_barrier_capabilities body ps memory schedule.
Definition tokens (s : barrier_state) := map publication_occurrence (collective_publications s).

Example all_block_threads_arrive_before_release_and_return :
  bind_execution (complete program participants [AdvanceThread 0; AdvanceThread 1; ReleaseBlock 0; AdvanceThread 0; AdvanceThread 1])
    (fun s => Returned (tokens s)) = Returned
    [{| occurrence_site := 7; occurrence_loops := []; occurrence_generation := 0 |}].
Proof. vm_compute. reflexivity. Qed.

Example arrival_order_does_not_change_the_matched_publication :
  map (fun schedule => bind_execution (complete program participants schedule) (fun s => Returned (tokens s)))
    [[AdvanceThread 0; AdvanceThread 1; ReleaseBlock 0; AdvanceThread 0; AdvanceThread 1];
     [AdvanceThread 1; AdvanceThread 0; ReleaseBlock 1; AdvanceThread 1; AdvanceThread 0]] = repeat
    (Returned [{| occurrence_site := 7; occurrence_loops := []; occurrence_generation := 0 |}]) 2.
Proof. vm_compute. reflexivity. Qed.

Example partial_arrivals_cannot_release_even_with_a_runnable_thread :
  prefix program participants [AdvanceThread 0; ReleaseBlock 0] = Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.

Example waiting_thread_cannot_execute_the_post_barrier_region :
  prefix program participants [AdvanceThread 0; AdvanceThread 0] = Blocked "thread waiting at barrier".
Proof. vm_compute. reflexivity. Qed.

Example an_unfinished_schedule_is_exhaustion_without_deadlock_classification :
  complete program participants [AdvanceThread 0] = Exhausted.
Proof. vm_compute. reflexivity. Qed.

Example partial_blocks_are_rejected_before_execution :
  initialize_barriers settings a100_barrier_capabilities program [participant 0 (env 42)] memory =
    Unsupported "incomplete block participants".
Proof. vm_compute. reflexivity. Qed.

Example duplicate_participants_cannot_substitute_for_the_missing_thread :
  initialize_barriers settings a100_barrier_capabilities program [participant 0 (env 42);participant 0 (env 43)] memory =
    Unsupported "duplicate physical participant".
Proof. vm_compute. reflexivity. Qed.

Example missing_barrier_or_visibility_capabilities_are_rejected :
  map (fun c => initialize_barriers settings c program participants memory)
    [{| block_barrier_supported := false; barrier_workgroup_visibility := true; barrier_global_visibility := true |};
     {| block_barrier_supported := true; barrier_workgroup_visibility := false; barrier_global_visibility := true |};
     {| block_barrier_supported := true; barrier_workgroup_visibility := true; barrier_global_visibility := false |}] =
    repeat (Unsupported "barrier capability, schema, or static site") 3.
Proof. vm_compute. reflexivity. Qed.

Example barrier_schema_excludes_operands_results_and_properties :
  map (fun o => initialize_barriers settings a100_barrier_capabilities
    (RegionDo (BarrierInstruction o []) (RegionEnd ReturnExit [])) participants memory)
    [{| barrier_site := 7; barrier_operand_types := [Index]; barrier_result_types := []; barrier_properties := [] |};
     {| barrier_site := 7; barrier_operand_types := []; barrier_result_types := [Index]; barrier_properties := [] |};
     {| barrier_site := 7; barrier_operand_types := []; barrier_result_types := []; barrier_properties := ["extra"] |}] =
    repeat (Unsupported "barrier capability, schema, or static site") 3.
Proof. vm_compute. reflexivity. Qed.

Example barrier_runtime_operands_are_rejected_during_static_barrier_check :
  initialize_barriers settings a100_barrier_capabilities
    (RegionDo (BarrierInstruction (op 7) [0]%nat) (RegionEnd ReturnExit [])) participants memory =
    Unsupported "barrier capability, schema, or static site".
Proof. vm_compute. reflexivity. Qed.

Example duplicate_sites_in_different_branches_are_rejected :
  initialize_barriers settings a100_barrier_capabilities
    (RegionDo (IfInstruction 4 [] [] (barrier 7 (RegionEnd YieldExit [])) (barrier 7 (RegionEnd YieldExit [])))
      (RegionEnd ReturnExit [])) participants memory = Unsupported "barrier capability, schema, or static site".
Proof. vm_compute. reflexivity. Qed.

Example malformed_barriers_in_untaken_branches_are_rejected :
  initialize_barriers settings a100_barrier_capabilities
    (RegionDo (IfInstruction 4 [] [] (RegionEnd YieldExit [])
      (RegionDo (BarrierInstruction (op 7) [0]%nat) (RegionEnd YieldExit []))) (RegionEnd ReturnExit []))
    participants memory = Unsupported "barrier capability, schema, or static site".
Proof. vm_compute. reflexivity. Qed.

Example release_requires_a_waiting_participant :
  prefix program participants [ReleaseBlock 0] = Unsupported "release participant not waiting".
Proof. vm_compute. reflexivity. Qed.

Example release_rejects_an_out_of_range_participant :
  prefix program participants [ReleaseBlock 2] = Unsupported "release participant out of range".
Proof. vm_compute. reflexivity. Qed.

Definition divergent_branch := RegionDo (IfInstruction 4 [] []
  (barrier 7 (RegionEnd YieldExit [])) (barrier 8 (RegionEnd YieldExit []))) (RegionEnd ReturnExit []).
Definition differing_conditions := [participant 0 (env 42);
  participant 1 (with_scalar (env 43) 4 (Bits (Integer W1) 0))].
Example different_barrier_sites_cannot_be_merged :
  prefix divergent_branch differing_conditions
    [AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0] =
    Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.

Definition early_exit := RegionDo (IfInstruction 4 [] [] (barrier 7 (RegionEnd YieldExit [])) (RegionEnd YieldExit []))
  (RegionEnd ReturnExit []).
Example early_exit_does_not_remove_a_thread_from_barrier_participation :
  prefix early_exit differing_conditions
    [AdvanceThread 0;AdvanceThread 0;AdvanceThread 1;AdvanceThread 1;AdvanceThread 1;ReleaseBlock 0] =
    Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.

Definition loop_program := RegionDo (ForInstruction 0 1 2 10 [] [] [] [] (barrier 7 (RegionEnd YieldExit [])))
  (RegionEnd ReturnExit []).
Definition loop_schedule := [AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;
  AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1;ReleaseBlock 1;
  AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1].
Example repeated_static_site_has_distinct_loop_occurrences_and_generations :
  bind_execution (complete loop_program participants loop_schedule) (fun s => Returned (tokens s)) = Returned
    [{| occurrence_site := 7; occurrence_loops := [1]; occurrence_generation := 1 |};
     {| occurrence_site := 7; occurrence_loops := [0]; occurrence_generation := 0 |}].
Proof. vm_compute. reflexivity. Qed.

Definition operation (k : scalar_opcode) (inputs : list scalar_type) (result : scalar_type) : scalar_operation :=
  {| scalar_instruction := k; scalar_operands := inputs; scalar_result := result; scalar_properties := [] |}.
Definition eq_index := operation (Compare Eq) [Index;Index] (Integer W1).
Definition skipped_iteration := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (ScalarInstruction 13 eq_index [10;7]%nat)
    (RegionDo (IfInstruction 13 [] [] (barrier 7 (RegionEnd YieldExit [])) (RegionEnd YieldExit []))
      (RegionEnd YieldExit [])))) (RegionEnd ReturnExit []).
Definition skip_participants := [participant 0 (env 42);participant 1 (with_scalar (env 43) 7 (Bits Index 1))].
Definition skip_prefix := repeat (AdvanceThread 0) 4 ++ repeat (AdvanceThread 1) 8.
Example same_site_and_generation_in_different_iterations_cannot_release :
  prefix skipped_iteration skip_participants (skip_prefix ++ [ReleaseBlock 0]) = Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.

Example loop_indices_are_checked_in_addition_to_generation :
  bind_execution (prefix skipped_iteration skip_participants skip_prefix) (fun s => Returned
    (map (fun t => match collective_wait t with Some w => Some (wait_occurrence w) | _ => None end) (collective_threads s))) =
  Returned [Some {| occurrence_site := 7; occurrence_loops := [0]; occurrence_generation := 0 |};
            Some {| occurrence_site := 7; occurrence_loops := [1]; occurrence_generation := 0 |}].
Proof. vm_compute. reflexivity. Qed.

Definition query : gpu_identity_operation := {| identity_kind := GpuThreadId; identity_axis := AxisX;
  identity_result := Index; identity_operands := []; identity_properties := [] |}.
Definition communicate := RegionDo (GpuIdentityInstruction 8 query [])
  (RegionDo (StoreInstruction 6 3 [8]%nat) (barrier 7
    (RegionDo (ScalarInstruction 9 (operation (Binary Sub) [Index;Index] Index) [2;8]%nat)
      (RegionDo (LoadInstruction 10 6 [9]%nat) (RegionDo (StoreInstruction 5 10 [8]%nat) (RegionEnd ReturnExit [])))))).
Definition communicate_schedule := [AdvanceThread 0;AdvanceThread 1;AdvanceThread 0;AdvanceThread 1;
  AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0] ++
  concat (repeat [AdvanceThread 0;AdvanceThread 1] 4).
Example workgroup_communication_after_release_has_reference_observations :
  bind_execution (complete communicate participants communicate_schedule) (fun s =>
    bind_execution (eval_memref_load Index64 cfg (physical_access_context (context 0)) (collective_memory s)
      (view 9 GlobalDomain) [Bits Index 0]) (fun a =>
      bind_execution (eval_memref_load Index64 cfg (physical_access_context (context 0)) (collective_memory s)
        (view 9 GlobalDomain) [Bits Index 1]) (fun b => Returned [a;b]))) =
    Returned [Bits (Integer W32) 43;Bits (Integer W32) 42].
Proof. vm_compute. reflexivity. Qed.

Example publication_contains_all_block_owner_identities :
  bind_execution (prefix program participants [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0])
    (fun s => Returned (map publication_participants (collective_publications s))) = Returned
    [[{| context_block := 0; context_thread := 0 |};{| context_block := 0; context_thread := 1 |}]].
Proof. vm_compute. reflexivity. Qed.

Example release_advances_all_block_generations_and_clears_waits :
  bind_execution (prefix program participants [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0]) (fun s => Returned
    (map (fun t => (collective_generation t, match collective_wait t with None => true | _ => false end)) (collective_threads s))) =
    Returned [(1%N,true);(1%N,true)].
Proof. vm_compute. reflexivity. Qed.

Example release_cannot_be_repeated_without_new_arrivals :
  prefix program participants [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;ReleaseBlock 1] =
    Unsupported "release participant not waiting".
Proof. vm_compute. reflexivity. Qed.

Example noncollective_thread_execution_rejects_the_barrier_instruction :
  eval_physical_thread 4 a100_launch_limits shape (context 0) cfg program (env 42) memory =
    Unsupported "gpu.barrier needs collective execution".
Proof. vm_compute. reflexivity. Qed.

Example occurrence_identity_checks_site_loop_stack_and_generation :
  map (occurrence_eqb {| occurrence_site := 7; occurrence_loops := [0;1]; occurrence_generation := 2 |})
    [{| occurrence_site := 8; occurrence_loops := [0;1]; occurrence_generation := 2 |};
     {| occurrence_site := 7; occurrence_loops := [1;0]; occurrence_generation := 2 |};
     {| occurrence_site := 7; occurrence_loops := [0;1]; occurrence_generation := 3 |}] = [false;false;false].
Proof. vm_compute. reflexivity. Qed.

Example coverage_check_requires_every_linear_thread_identity :
  map (block_completeb shape 0)
    [[{| context_block := 0;context_thread := 0 |}];
     [{| context_block := 0;context_thread := 0 |};{| context_block := 0;context_thread := 0 |}];
     [{| context_block := 0;context_thread := 0 |};{| context_block := 0;context_thread := 2 |}]] = [false;false;false].
Proof. vm_compute. reflexivity. Qed.

Example represented_blocks_can_release_independently :
  let s := {| launch_grid := xyz 2 1 1;launch_block := xyz 2 1 1 |} in
  let ps := map (fun pair => {| participant_context := {| context_launch := s;
    context_block_coordinates := xyz (fst pair) 0 0;context_thread_coordinates := xyz (snd pair) 0 0 |};
    participant_environment := env 42 |}) [(0,0);(0,1);(1,0);(1,1)] in
  bind_execution (execute_barriers {| settings_limits := a100_launch_limits;settings_shape := s;settings_memory := cfg |}
    a100_barrier_capabilities program ps memory
    [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1;
     AdvanceThread 2;AdvanceThread 3;ReleaseBlock 2;AdvanceThread 2;AdvanceThread 3])
    (fun final => Returned (map publication_block (collective_publications final))) = Returned [1%N;0%N].
Proof. vm_compute. reflexivity. Qed.

Example full_three_dimensional_block_coverage_is_admitted :
  let s := {| launch_grid := xyz 1 1 1;launch_block := xyz 2 2 2 |} in
  let coords := [xyz 0 0 0;xyz 1 0 0;xyz 0 1 0;xyz 1 1 0;xyz 0 0 1;xyz 1 0 1;xyz 0 1 1;xyz 1 1 1] in
  bind_execution (initialize_barriers {| settings_limits := a100_launch_limits;settings_shape := s;settings_memory := cfg |}
    a100_barrier_capabilities program (map (fun p => {| participant_context := {| context_launch := s;
      context_block_coordinates := xyz 0 0 0;context_thread_coordinates := p |}; participant_environment := env 42 |}) coords) memory)
    (fun initial => Returned (length (collective_threads initial))) = Returned 8%nat.
Proof. vm_compute. reflexivity. Qed.

Example empty_participant_set_does_not_claim_grid_coverage :
  bind_execution (complete program [] []) (fun s => Returned (length (collective_threads s))) = Returned 0%nat.
Proof. vm_compute. reflexivity. Qed.

Example full_blocks_are_required_even_when_this_body_has_no_barrier :
  initialize_barriers settings a100_barrier_capabilities (RegionEnd ReturnExit []) [participant 0 (env 42)] memory =
    Unsupported "incomplete block participants".
Proof. vm_compute. reflexivity. Qed.

Definition nested_loops := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (ForInstruction 0 1 2 20 [] [] [] [] (barrier 7 (RegionEnd YieldExit [])))
    (RegionEnd YieldExit []))) (RegionEnd ReturnExit []).
Definition pair_steps := [AdvanceThread 0;AdvanceThread 1].
Definition pairs (count : nat) := concat (repeat pair_steps count).
Definition nested_schedule := pairs 3 ++ [ReleaseBlock 0] ++ pairs 2 ++ [ReleaseBlock 0] ++
  pairs 4 ++ [ReleaseBlock 1] ++ pairs 2 ++ [ReleaseBlock 1] ++ pairs 3.
Example nested_loop_occurrences_keep_inner_and_outer_indices :
  bind_execution (complete nested_loops participants nested_schedule) (fun s => Returned (tokens s)) = Returned
    [{| occurrence_site := 7; occurrence_loops := [1;1]; occurrence_generation := 3 |};
     {| occurrence_site := 7; occurrence_loops := [0;1]; occurrence_generation := 2 |};
     {| occurrence_site := 7; occurrence_loops := [1;0]; occurrence_generation := 1 |};
     {| occurrence_site := 7; occurrence_loops := [0;0]; occurrence_generation := 0 |}].
Proof. vm_compute. reflexivity. Qed.

Example large_grid_identity_does_not_enumerate_unrepresented_blocks :
  let s := {| launch_grid := xyz 2147483647 1 1;launch_block := xyz 1 1 1 |} in
  let p := {| participant_context := {| context_launch := s;
    context_block_coordinates := xyz 2147483646 0 0;context_thread_coordinates := xyz 0 0 0 |};
    participant_environment := env 42 |} in
  bind_execution (execute_barriers {| settings_limits := a100_launch_limits;settings_shape := s;settings_memory := cfg |}
    a100_barrier_capabilities program [p] memory [AdvanceThread 0;ReleaseBlock 0;AdvanceThread 0])
    (fun final => Returned (map publication_block (collective_publications final))) = Returned [2147483646%N].
Proof. vm_compute. reflexivity. Qed.

Example matching_arrival_token_cannot_hide_a_stale_thread_generation :
  let token := {| occurrence_site := 7;occurrence_loops := [];occurrence_generation := 0 |} in
  waiting_matches token {| collective_thread := {| thread_context := context 0;thread_state := ThreadFinished |};
    collective_generation := 1;collective_wait := Some {| wait_occurrence := token;wait_resume := ThreadFinished |} |} = false.
Proof. vm_compute. reflexivity. Qed.

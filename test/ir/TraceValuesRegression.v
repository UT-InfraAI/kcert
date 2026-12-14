(** * Byte order, recorded values, poison, and typed target observations *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering ReadFrom ReferenceVisibility TraceValues.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression OrderingRegression VisibilityRegression ReferenceVisibilityRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression OrderingRegression VisibilityRegression ReferenceVisibilityRegression.
Open Scope Z_scope.
Definition claim e value : byte_access_event := {| event_owner:=event_owner e;event_mode:=event_mode e;
  event_allocation:=event_allocation e;event_domain:=event_domain e;event_base:=event_base e;event_offset:=event_offset e;
  event_width:=event_width e;event_value:=value;event_bytes:=event_bytes e |}.
Definition be_cfg : byte_memory_config := {|config_byte_order:=BigEndian;config_address_width:=config_address_width cfg;
  config_alignment:=config_alignment cfg;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Example little_endian_store_encodes_its_value : check_event_value Index64 cfg wide = true.
Proof. vm_compute. reflexivity. Qed.
Example little_endian_load_decodes_its_bytes : check_event_value Index64 cfg mixed_read = true.
Proof. vm_compute. reflexivity. Qed.
Example a_false_read_value_is_rejected : check_event_value Index64 cfg (claim mixed_read (Bits (Integer W32) 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_false_store_value_is_rejected : check_event_value Index64 cfg (claim wide (Bits (Integer W32) 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_read_result_type_must_match_the_width : check_event_value Index64 cfg (claim zero_read (Bits (Integer W32) 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_store_operand_type_must_match_the_width : check_event_value Index64 cfg (claim one_write (Bits (Integer W32) 7)) = false.
Proof. vm_compute. reflexivity. Qed.
Example poison_is_not_a_recorded_load_result : check_event_value Index64 cfg (claim zero_read (Poison (Integer W8))) = false.
Proof. vm_compute. reflexivity. Qed.
Example poison_is_not_a_recorded_store_value : check_event_value Index64 cfg (claim one_write (Poison (Integer W8))) = false.
Proof. vm_compute. reflexivity. Qed.
Definition big_read := claim (observed ReadAccess (owner 0) 0 Store32 [4;3;2;1]) (Bits (Integer W32) 67305985).
Definition big_write := claim (observed WriteAccess (owner 0) 0 Store32 [4;3;2;1]) (Bits (Integer W32) 67305985).
Example big_endian_load_uses_its_target_order : check_event_value Index64 be_cfg big_read = true.
Proof. vm_compute. reflexivity. Qed.
Example big_endian_store_uses_its_target_order : check_event_value Index64 be_cfg big_write = true.
Proof. vm_compute. reflexivity. Qed.
Example the_wrong_byte_order_cannot_validate_the_load : check_event_value Index64 cfg big_read = false.
Proof. vm_compute. reflexivity. Qed.
Example the_wrong_byte_order_cannot_validate_the_store : check_event_value Index64 cfg big_write = false.
Proof. vm_compute. reflexivity. Qed.
Example the_byte_witness_reconstructs_the_mixed_read_value :
  reconstructed_read_value Index64 cfg initial mixed_trace 2%nat mixed_read = Some (Bits (Integer W32) 67307777).
Proof. vm_compute. reflexivity. Qed.
Example absent_initial_bytes_cannot_reconstruct_a_value :
  reconstructed_read_value Index64 cfg memory [MemoryEvent zero_read] 0%nat zero_read = None.
Proof. vm_compute. reflexivity. Qed.
Example target_laws_determine_the_typed_load : forall sources,
  admitted_visibility a100_visibility_contract initial mixed_trace sources ->
  reconstructed_read_value Index64 cfg initial mixed_trace 2%nat mixed_read = Some (event_value mixed_read).
Proof.
  intros. eapply target_typed_read_value; [exact H|apply check_no_unordered_conflict_sound; vm_compute;reflexivity|reflexivity|reflexivity|reflexivity|].
  apply check_event_value_spec. vm_compute. reflexivity.
Qed.
Example every_successful_mixed_reference_trace_has_consistent_values : forall first w second n value r,
  actual_wide memory = Returned (first,w) -> actual_narrow first = Returned (second,n) ->
  actual_read second = Returned (value,r) -> trace_values_consistent Index64 cfg [MemoryEvent w;MemoryEvent n;MemoryEvent r].
Proof. intros. eapply reference_trace_values_consistent. eapply successful_mixed_accesses_form_a_reference_trace; eauto. Qed.
Example every_successful_mixed_read_is_reconstructed : forall first w second n value r,
  actual_wide memory = Returned (first,w) -> actual_narrow first = Returned (second,n) ->
  actual_read second = Returned (value,r) ->
  reconstructed_read_value Index64 cfg memory [MemoryEvent w;MemoryEvent n;MemoryEvent r] 2%nat r = Some (event_value r).
Proof.
  intros. eapply reference_trace_typed_read_value; [eapply successful_mixed_accesses_form_a_reference_trace; eauto|apply checked_bindings_derive_allocation_disjointness|reflexivity|].
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ H1) as [_ [[Hmode _] _]]. exact Hmode.
Qed.
Example actual_collective_trace_values_are_consistent : check_trace_values Index64 cfg communication_events = true.
Proof. vm_compute. reflexivity. Qed.
Example completed_publications_have_no_scalar_value_obligation : check_trace_values Index64 cfg [PublicationEvent publication] = true.
Proof. vm_compute. reflexivity. Qed.
Definition short_read := observed ReadAccess (owner 0) 0 Store32 [0].
Example value_consistency_does_not_validate_byte_lengths :
  check_event_value Index64 cfg short_read = true /\ check_sequential_visibility initial [MemoryEvent short_read] = false.
Proof. vm_compute. auto. Qed.
Definition noncanonical_store := claim one_write (Bits (Integer W8) 263).
Example value_consistency_does_not_validate_scalar_range :
  check_event_value Index64 cfg noncanonical_store = true /\ ~ value_well_formed Index64 (event_value noncanonical_store).
Proof. split; [vm_compute;reflexivity|]. cbn. lia. Qed.

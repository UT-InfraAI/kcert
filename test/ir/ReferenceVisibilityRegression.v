(** * Universal reference witnesses and the necessity of allocation separation *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Barrier Trace Ordering AddressBinding ReadFrom ReferenceVisibility.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression.
Open Scope Z_scope.
Definition byte_view (id : nat) : memref_descriptor := {| view_allocation:=id;view_element:=Store8;
  view_space:=GlobalSpace;view_offset:=0;view_extents:=[16];view_strides:=[1] |}.
Definition actual_wide m := traced_memref_store Index64 cfg (owner 0) m (view 9 GlobalDomain)
  [Bits Index 0] (Bits (Integer W32) 67305985).
Definition actual_narrow m := traced_memref_store Index64 cfg (owner 0) m (byte_view 9)
  [Bits Index 1] (Bits (Integer W8) 9).
Definition actual_read m := traced_memref_load Index64 cfg (owner 0) m (view 9 GlobalDomain) [Bits Index 0].
Example successful_mixed_accesses_form_a_reference_trace : forall first w second n value r,
  actual_wide memory = Returned (first,w) -> actual_narrow first = Returned (second,n) ->
  actual_read second = Returned (value,r) ->
  reference_trace Index64 cfg memory [MemoryEvent w;MemoryEvent n;MemoryEvent r] second.
Proof.
  intros first w second n value r Hw Hn Hr.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hw) as [Hwv [Hwe _]].
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hn) as [Hnv [Hne _]].
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Hr) as [Hrv [Hre _]].
  eapply ReferenceMore; [eapply ReferenceWrite; eauto|].
  eapply ReferenceMore; [eapply ReferenceWrite; eauto|].
  eapply ReferenceMore; [eapply ReferenceRead; eauto|constructor].
Qed.
Example successful_mixed_accesses_have_a_target_witness : forall contract first w second n value r,
  actual_wide memory = Returned (first,w) -> actual_narrow first = Returned (second,n) ->
  actual_read second = Returned (value,r) ->
  exists sources, admitted_visibility contract memory [MemoryEvent w;MemoryEvent n;MemoryEvent r] sources.
Proof.
  intros. eapply reference_trace_target_witness.
  - eapply successful_mixed_accesses_form_a_reference_trace; eauto.
  - apply checked_bindings_derive_allocation_disjointness.
Qed.
Definition mixed_result := bind_execution (actual_wide memory) (fun '(first,w) =>
  bind_execution (actual_narrow first) (fun '(second,n) =>
    bind_execution (actual_read second) (fun '(value,r) => Returned (value,[MemoryEvent w;MemoryEvent n;MemoryEvent r])))).
Example actual_mixed_width_load_decodes_the_updated_byte :
  bind_execution mixed_result (fun '(value,_) => Returned value) = Returned (Bits (Integer W32) 67307777).
Proof. vm_compute. reflexivity. Qed.
Example actual_mixed_width_read_has_the_expected_sources :
  bind_execution mixed_result (fun '(_,trace) => Returned (map (sequential_sources trace 2%nat) [0;1;2;3]%nat)) =
  Returned [Some (WriteSource 0);Some (WriteSource 1);Some (WriteSource 0);Some (WriteSource 0)].
Proof. vm_compute. reflexivity. Qed.
Example actual_mixed_width_trace_has_sequential_visibility :
  bind_execution mixed_result (fun '(_,trace) => Returned (check_sequential_visibility memory trace)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example actual_mixed_width_trace_has_no_unordered_conflict :
  bind_execution mixed_result (fun '(_,trace) => Returned (check_no_unordered_conflict trace)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example a_real_store_updates_the_physical_byte_fold : forall after w,
  actual_wide memory = Returned (after,w) ->
  initial_read_byte after w 1%nat = trace_byte_value memory [MemoryEvent w] w 1%nat.
Proof.
  intros after w Hw. destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hw) as [Hv [He _]].
  eapply reference_trace_byte_value; [eapply ReferenceMore; [eapply ReferenceWrite; eauto|constructor]|apply checked_bindings_derive_allocation_disjointness|exact Hv|].
  unfold actual_wide in Hw. vm_compute in Hw. inversion Hw; subst w. cbn. lia.
Qed.
Definition ambiguous_memory : byte_memory := fun id =>
  if Nat.eqb id 9 then Some (with_cells (object GlobalDomain) (fun _ => Some 0))
  else if Nat.eqb id 10 then Some (with_cells (object GlobalDomain) (fun _ => Some 0)) else None.
Definition hidden_overlap := bind_execution
  (traced_memref_store Index64 cfg (owner 0) ambiguous_memory (byte_view 9) [Bits Index 0] (Bits (Integer W8) 7))
  (fun '(after,w) => bind_execution
    (traced_memref_load Index64 cfg (owner 0) after (byte_view 10) [Bits Index 0])
    (fun '(_,r) => Returned [MemoryEvent w;MemoryEvent r])).
Example overlapping_allocation_objects_are_not_separated : ~ allocations_disjoint ambiguous_memory.
Proof.
  intros H. specialize (H 9%nat 10%nat _ _ ltac:(discriminate) eq_refl eq_refl eq_refl eq_refl eq_refl). cbn in H. lia.
Qed.
Example different_native_bases_cannot_admit_hidden_physical_overlap :
  check_canonical_bindings cfg ambiguous_memory [bind 9 4096;bind 10 8192] = false.
Proof. vm_compute. reflexivity. Qed.
Example hidden_overlapping_objects_can_break_the_byte_witness :
  bind_execution hidden_overlap (fun trace => Returned (check_sequential_visibility ambiguous_memory trace)) = Returned false.
Proof. vm_compute. reflexivity. Qed.
Example owner_order_cannot_repair_hidden_allocation_overlap :
  bind_execution hidden_overlap (fun trace => Returned (check_no_unordered_conflict trace)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example every_successful_collective_schedule_supplies_a_visibility_witness : forall contract schedule s next trace,
  allocations_disjoint (collective_memory s) -> run_trace schedule s = Returned (next,trace) ->
  exists sources, admitted_visibility contract (collective_memory s) trace sources.
Proof. intros. eapply run_trace_target_witness; eauto. Qed.

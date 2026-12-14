(** * Constructive visibility, partial aliases, stale reads, and target law use *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression OrderingRegression.
Import ListNotations BarrierRegression TraceRegression OrderingRegression.
Open Scope Z_scope.

Definition observed mode ctx offset width bytes : byte_access_event :=
  {| event_owner:=ctx;event_mode:=mode;event_allocation:=9;event_domain:=GlobalDomain;
     event_base:=0;event_offset:=offset;event_width:=width;
     event_value:=Bits (storage_type width) (decode_integer LittleEndian bytes);event_bytes:=bytes |}.
Definition wide := observed WriteAccess (owner 0) 0 Store32 [1;2;3;4].
Definition narrow := observed WriteAccess (owner 0) 1 Store8 [9].
Definition mixed_read := observed ReadAccess (owner 0) 0 Store32 [1;9;3;4].
Definition mixed_trace := [MemoryEvent wide;MemoryEvent narrow;MemoryEvent mixed_read].
Definition initial : byte_memory := replace_allocation memory 9 (with_cells (object GlobalDomain) (fun _ => Some 0)).
Example mixed_width_read_has_one_source_per_byte :
  map (sequential_sources mixed_trace 2%nat) [0;1;2;3]%nat =
    [Some (WriteSource 0);Some (WriteSource 1);Some (WriteSource 0);Some (WriteSource 0)].
Proof. vm_compute. reflexivity. Qed.
Example mixed_width_read_has_actual_byte_values : check_sequential_visibility initial mixed_trace = true.
Proof. vm_compute. reflexivity. Qed.
Example ordered_partial_aliases_have_no_unordered_conflicts : check_no_unordered_conflict mixed_trace = true.
Proof. vm_compute. reflexivity. Qed.
Example mixed_width_trace_has_an_a100_visibility_witness :
  exists sources, admitted_visibility a100_visibility_contract initial mixed_trace sources.
Proof. apply a100_visibility_has_witness,check_sequential_visibility_sound. vm_compute. reflexivity. Qed.
Example a_stricter_target_uses_the_same_witness :
  exists sources, admitted_visibility sequential_visibility_contract initial mixed_trace sources.
Proof. apply target_visibility_has_witness,check_sequential_visibility_sound. vm_compute. reflexivity. Qed.
Example sources_only_use_the_prefix : sequential_sources mixed_trace 0%nat 0%nat = Some InitialSource.
Proof. reflexivity. Qed.
Example missing_access_positions_have_no_source : sequential_sources mixed_trace 3%nat 0%nat = None.
Proof. reflexivity. Qed.
Example publications_are_not_byte_writes : write_byte_value (PublicationEvent publication) mixed_read 0 = None.
Proof. reflexivity. Qed.
Example another_domain_is_not_a_byte_source : write_byte_value (MemoryEvent (access_event (owner 0) WriteAccess 9 (object (WorkgroupDomain 0)) 0 Store32
  (Bits (Integer W32) 67305985) [1;2;3;4])) mixed_read 0 = None.
Proof. reflexivity. Qed.
Example adjacent_byte_ranges_do_not_supply_a_read_byte : write_byte_value (MemoryEvent narrow) mixed_read 0 = None.
Proof. reflexivity. Qed.

Definition stale := observed ReadAccess (owner 0) 0 Store32 [1;2;3;4].
Definition stale_trace := [MemoryEvent wide;MemoryEvent narrow;MemoryEvent stale].
Example a_stale_partial_byte_fails_sequential_visibility : check_sequential_visibility initial stale_trace = false.
Proof. vm_compute. reflexivity. Qed.
Example causal_laws_reject_stale_ordered_partial_bytes : forall sources, ~ causal_visibility initial stale_trace sources.
Proof.
  intros sources H. pose proof (causal_visibility_sequential_bytes _ _ _ H
    (check_no_unordered_conflict_sound stale_trace ltac:(vm_compute;reflexivity))) as E.
  specialize (E 2%nat stale 1%nat 2 eq_refl eq_refl ltac:(cbn;lia) eq_refl). vm_compute in E. discriminate.
Qed.
Definition one_write := observed WriteAccess (owner 0) 0 Store8 [7].
Definition one_read := observed ReadAccess (owner 0) 0 Store8 [7].
Definition future_trace := [MemoryEvent one_read;MemoryEvent one_write].
Example a_future_write_cannot_supply_an_ordered_read :
  ~ source_constraints initial future_trace 0 one_read 0 7 (WriteSource 1).
Proof.
  intros [_ [H _]]. apply H. apply OrderedEdge. eapply ProgramOrder; cbn; eauto; lia.
Qed.
Example ordered_future_value_has_no_causal_witness : forall sources, ~ causal_visibility initial future_trace sources.
Proof.
  intros sources H. pose proof (causal_visibility_sequential_bytes _ _ _ H
    (check_no_unordered_conflict_sound future_trace ltac:(vm_compute;reflexivity))) as E.
  specialize (E 0%nat one_read 0%nat 7 eq_refl eq_refl ltac:(cbn;lia) eq_refl). vm_compute in E. discriminate.
Qed.
Definition zero_read := observed ReadAccess (owner 0) 0 Store8 [0].
Example initialized_byte_has_a_visibility_witness :
  exists sources, admitted_visibility a100_visibility_contract initial [MemoryEvent zero_read] sources.
Proof. apply a100_visibility_has_witness,check_sequential_visibility_sound. vm_compute. reflexivity. Qed.
Example uninitialized_bytes_have_no_initial_value : check_sequential_visibility memory [MemoryEvent zero_read] = false.
Proof. vm_compute. reflexivity. Qed.
Example missing_recorded_bytes_are_rejected :
  check_sequential_visibility initial [MemoryEvent (observed ReadAccess (owner 0) 0 Store32 [0])] = false.
Proof. vm_compute. reflexivity. Qed.
Definition foreign_zero := observed ReadAccess {|context_block:=1;context_thread:=0|} 0 Store8 [0].
Definition racy_trace := [MemoryEvent one_write;MemoryEvent foreign_zero].
Example cross_block_conflict_fails_admission : check_no_unordered_conflict racy_trace = false.
Proof. vm_compute. reflexivity. Qed.
Example causal_visibility_alone_does_not_exclude_races :
  causal_visibility initial racy_trace (fun _ _ => Some InitialSource).
Proof.
  intros [|[|i]] r byte value Hr Hmode Hb Hv; cbn in Hr; try discriminate.
  - inversion Hr; subst r. discriminate.
  - inversion Hr; subst r. cbn in Hb. assert (byte=O) by lia. subst byte.
    cbn in Hv. inversion Hv; subst value. exists InitialSource. split; [reflexivity|]. split; [reflexivity|].
    intros [|[|j]] other Hw Hhb; destruct Hw as [w [Hw [Hm _]]]; cbn in Hw; try discriminate.
    + inversion Hw; subst w. exact (different_blocks_not_ordered racy_trace 0%nat 1%nat one_write foreign_zero eq_refl eq_refl ltac:(discriminate) Hhb).
    + inversion Hw; subst w. discriminate.
    + destruct j; discriminate.
  - destruct i; discriminate.
Qed.
Definition communication_events := match traced_complete communicate participants communicate_schedule with
  | Returned (_,events) => events | _ => [] end.
Example actual_collective_reads_have_sequential_byte_visibility : check_sequential_visibility memory communication_events = true.
Proof. vm_compute. reflexivity. Qed.
Example actual_collective_trace_has_an_a100_visibility_witness :
  exists sources, admitted_visibility a100_visibility_contract memory communication_events sources.
Proof. apply a100_visibility_has_witness,check_sequential_visibility_sound. vm_compute. reflexivity. Qed.
Example publication_orders_the_actual_collective_trace : check_no_unordered_conflict communication_events = true.
Proof. vm_compute. reflexivity. Qed.
Example post_barrier_read_observes_the_other_thread_write :
  sequential_sources communication_events 3%nat 0%nat = Some (WriteSource 1) /\
  sequential_sources communication_events 4%nat 0%nat = Some (WriteSource 0).
Proof. vm_compute. auto. Qed.

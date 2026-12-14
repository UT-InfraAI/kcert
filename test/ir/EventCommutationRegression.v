(** * Commuting actual byte effects without crossing publication boundaries *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Trace Ordering Barrier Interleaving
  StableReads MemoryEquivalence EventCommutation.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Definition write0 := access_event (owner 0) WriteAccess 8 (object (WorkgroupDomain 0)) 0 Store32 (Bits (Integer W32) 42) [42;0;0;0].
Definition write1 := access_event (owner 1) WriteAccess 8 (object (WorkgroupDomain 0)) 4 Store32 (Bits (Integer W32) 43) [43;0;0;0].
Definition read0 := access_event (owner 0) ReadAccess 8 (object (WorkgroupDomain 0)) 0 Store32 (Bits (Integer W32) 42) [42;0;0;0].
Definition read1 := access_event (owner 1) ReadAccess 8 (object (WorkgroupDomain 0)) 4 Store32 (Bits (Integer W32) 43) [43;0;0;0].
Definition after0 := apply_event_write memory write0.
Definition after_both := apply_event_write after0 write1.
Lemma first_real_store : traced_memref_store Index64 cfg (owner 0) memory (view 8 (WorkgroupDomain 0))
  [Bits Index 0] (Bits (Integer W32) 42)=Returned (after0,write0).
Proof. vm_compute. reflexivity. Qed.
Lemma second_real_store : traced_memref_store Index64 cfg (owner 1) after0 (view 8 (WorkgroupDomain 0))
  [Bits Index 1] (Bits (Integer W32) 43)=Returned (after_both,write1).
Proof. vm_compute. reflexivity. Qed.
Lemma first_real_load : traced_memref_load Index64 cfg (owner 0) after_both (view 8 (WorkgroupDomain 0))
  [Bits Index 0]=Returned (Bits (Integer W32) 42,read0).
Proof. vm_compute. reflexivity. Qed.
Lemma source_trace : reference_trace Index64 cfg memory [MemoryEvent write0;MemoryEvent write1;MemoryEvent read0] after_both.
Proof.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ first_real_store) as [Hv0 [Hw0 _]].
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ second_real_store) as [Hv1 [Hw1 _]].
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ first_real_load) as [Hvr [Hrr _]].
  eapply ReferenceMore;[apply ReferenceWrite;[exact Hv0|exact Hw0]|].
  eapply ReferenceMore;[apply ReferenceWrite;[exact Hv1|exact Hw1]|].
  eapply ReferenceMore;[apply ReferenceRead;[exact Hvr|exact Hrr]|constructor].
Qed.
Example disjoint_byte_intervals_do_not_conflict : byte_conflictb write0 write1=false.
Proof. vm_compute. reflexivity. Qed.
Example overlapping_write_and_read_intervals_conflict : byte_conflictb write0 read0=true.
Proof. vm_compute. reflexivity. Qed.
Example overlapping_reads_can_still_commute : byte_conflictb read0 read0=false.
Proof. vm_compute. reflexivity. Qed.
Example distinct_private_domains_do_not_conflict_at_equal_numeric_addresses :
  byte_conflictb (access_event (owner 0) WriteAccess 10 (object (PrivateDomain 0 0)) 0 Store32 (Bits (Integer W32) 42) [42;0;0;0])
    (access_event (owner 1) WriteAccess 11 (object (PrivateDomain 0 1)) 0 Store32 (Bits (Integer W32) 43) [43;0;0;0])=false.
Proof. vm_compute. reflexivity. Qed.
Lemma store_swap : phase_reordering [MemoryEvent write0;MemoryEvent write1;MemoryEvent read0]
  [MemoryEvent write1;MemoryEvent write0;MemoryEvent read0].
Proof.
  apply (PhaseSwap [] [MemoryEvent read0] write0 write1);[intros E;inversion E|].
  intros H. apply byte_conflictb_spec in H. vm_compute in H. discriminate.
Qed.
Lemma read_swap : phase_reordering [MemoryEvent write0;MemoryEvent write1;MemoryEvent read0]
  [MemoryEvent write0;MemoryEvent read0;MemoryEvent write1].
Proof.
  apply (PhaseSwap [MemoryEvent write0] [] write1 read0);[intros E;inversion E|].
  intros H. apply byte_conflictb_spec in H. vm_compute in H. discriminate.
Qed.
Example swapped_stores_keep_actual_read_values_and_final_bytes : exists final,
  reference_trace Index64 cfg memory [MemoryEvent write1;MemoryEvent write0;MemoryEvent read0] final /\ byte_memory_equiv after_both final.
Proof. eapply phase_reordering_preserves_reference;[exact store_swap|exact source_trace]. Qed.
Example a_nonconflicting_read_can_move_before_another_thread_store : exists final,
  reference_trace Index64 cfg memory [MemoryEvent write0;MemoryEvent read0;MemoryEvent write1] final /\ byte_memory_equiv after_both final.
Proof. eapply phase_reordering_preserves_reference;[exact read_swap|exact source_trace]. Qed.
Example repeated_swaps_compose_with_equivalent_final_memory : exists final,
  reference_trace Index64 cfg memory [MemoryEvent write0;MemoryEvent read0;MemoryEvent write1] final /\ byte_memory_equiv after_both final.
Proof.
  eapply phase_reordering_preserves_reference;[eapply PhaseTrans;[exact store_swap|]|exact source_trace].
  eapply PhaseTrans;[apply phase_reordering_symmetric;exact store_swap|exact read_swap].
Qed.
Example owner_zero_keeps_its_store_before_its_read : owner_projection (owner 0)
  [MemoryEvent write1;MemoryEvent write0;MemoryEvent read0]=[MemoryEvent write0;MemoryEvent read0].
Proof. vm_compute. reflexivity. Qed.
Example each_owner_projection_is_preserved_by_a_legal_swap : forall context,
  owner_projection context [MemoryEvent write0;MemoryEvent write1;MemoryEvent read0]=
  owner_projection context [MemoryEvent write1;MemoryEvent write0;MemoryEvent read0].
Proof. intros. apply phase_reordering_owner_projection. exact store_swap. Qed.
Example a_memory_swap_cannot_change_the_event_count : forall first last,
  phase_reordering first last -> length first=length last.
Proof. apply phase_reordering_length. Qed.
Example same_owner_reordering_cannot_change_program_order : ~phase_reordering
  [MemoryEvent write0;MemoryEvent read0] [MemoryEvent read0;MemoryEvent write0].
Proof.
  intros H. pose proof (phase_reordering_owner_projection _ _ (owner 0) H) as He.
  vm_compute in He. discriminate.
Qed.
Definition publication : barrier_publication := {|publication_block:=0;publication_occurrence:=
  {|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|};publication_participants:=[owner 0;owner 1]|}.
Example a_block_publication_cannot_move_past_its_owner_access : ~phase_reordering
  [MemoryEvent write0;PublicationEvent publication] [PublicationEvent publication;MemoryEvent write0].
Proof.
  intros H. pose proof (phase_reordering_owner_projection _ _ (owner 0) H) as He.
  vm_compute in He. discriminate.
Qed.
Example legal_swaps_keep_all_publications_in_order : forall first last,
  phase_reordering first last -> publication_events first=publication_events last.
Proof. apply phase_reordering_publications. Qed.
Example later_reads_reject_equivalence_if_a_written_byte_changes :
  ~byte_memory_equiv after0 memory.
Proof.
  intros H. specialize (H 8%nat). cbn in H. destruct H as [_ Hcells]. specialize (Hcells 0). vm_compute in Hcells. discriminate.
Qed.
Example context_prefixes_and_suffixes_keep_their_actual_effects : forall prefix suffix initial final,
  reference_trace Index64 cfg initial (prefix++MemoryEvent write0::MemoryEvent write1::suffix) final ->
  exists next, reference_trace Index64 cfg initial (prefix++MemoryEvent write1::MemoryEvent write0::suffix) next /\ byte_memory_equiv final next.
Proof.
  intros. eapply reference_trace_contextual_memory_swap;[exact H|].
  intros Hconf. apply byte_conflictb_spec in Hconf. vm_compute in Hconf. discriminate.
Qed.

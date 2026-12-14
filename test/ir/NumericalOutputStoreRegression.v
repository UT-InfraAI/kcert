From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory ExecutionOutcome FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import memory.NumericalOutputStore.
Import ListNotations.
Open Scope Z_scope.
Definition store_cfg order : byte_memory_config :=
  {|config_byte_order:=order;config_address_width:=fun _=>Index64;
    config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition store_context : access_context := {|context_block:=0%N;context_thread:=0%N|}.
Definition store_allocation : byte_allocation :=
  {|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=32;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
    allocation_cells:=fun address=>if (4<=?address) then Some 0 else None|}.
Definition store_initial : byte_memory :=fun id=>if Nat.eqb id 0 then Some store_allocation else None.
Definition store_view : memref_descriptor :=
  {|view_allocation:=0;view_element:=Store16;view_space:=GlobalSpace;
    view_offset:=0;view_extents:=[16];view_strides:=[1]|}.
Definition output_slot offset := {|output_format:=Binary16;output_allocation:=0;output_offset:=offset|}.
Definition source_after_first order := floating_write_memory order store_initial 0 store_allocation 0 Binary16 0.
Definition candidate_after_first order := floating_write_memory order store_initial 0 store_allocation 0 Binary16 1.
Definition source_after_second order :=floating_write_memory order (source_after_first order) 0
  (with_cells store_allocation (write_bytes (allocation_cells store_allocation) 0
    (typed_storage_encode order {|typed_storage_kind:=FloatingStorage Binary16;typed_storage_bits:=0|}))) 2 Binary16 2.
Definition candidate_after_second order :=floating_write_memory order (candidate_after_first order) 0
  (with_cells store_allocation (write_bytes (allocation_cells store_allocation) 0
    (typed_storage_encode order {|typed_storage_kind:=FloatingStorage Binary16;typed_storage_bits:=1|}))) 2 Binary16 3.

Example actual_first_source_store : forall order,
  eval_runtime_memref_store Index64 (store_cfg order) store_context store_initial
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 0] (FloatingBinding(FloatBits Binary16 0))=
    Returned(source_after_first order).
Proof. intros [];vm_compute;reflexivity. Qed.
Example actual_first_candidate_store : forall order,
  eval_runtime_memref_store Index64 (store_cfg order) store_context store_initial
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 0] (FloatingBinding(FloatBits Binary16 1))=
    Returned(candidate_after_first order).
Proof. intros [];vm_compute;reflexivity. Qed.
Example first_approximate_store_initializes_only_processed_slot : forall order,
  budgeted_memory_observation order [output_slot 0] (fun _=>1)
    (source_after_first order) (candidate_after_first order) /\
  floating_observation_defined order [output_slot 0] (source_after_first order).
Proof.
  intros order.
  destruct (budgeted_observation_empty order (fun _=>1) store_initial store_initial
    (byte_memory_equiv_refl store_initial)) as [Prior Defined].
  eapply actual_floating_store_extend with (iw:=Index64) (cfg:=store_cfg order) (source_context:=store_context) (candidate_context:=store_context)
    (source_view:=store_view) (candidate_view:=store_view) (source_args:=[Bits Index 0])
    (candidate_args:=[Bits Index 0]) (reference:=0) (actual:=1) (offset:=0) (id:=0%nat).
  - exact Prior.
  - exact Defined.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - apply actual_first_source_store.
  - apply actual_first_candidate_store.
  - intros slot [].
  - apply floating_budget_equivb_spec;vm_compute;reflexivity.
Qed.
Example future_output_still_uninitialized : forall order,
  floating_slot_value order (source_after_first order) (output_slot 2)=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example complete_numerical_relation_requires_completion : forall order,
  ~numerical_memory_observation order [output_slot 0;output_slot 2] (fun _=>1)
    (source_after_first order) (candidate_after_first order).
Proof.
  intros order [_ [_ Observe]].
  destruct(Observe (output_slot 2) ltac:(right;left;reflexivity)) as [x [y [Source _]]].
  rewrite future_output_still_uninitialized in Source;discriminate.
Qed.
Example actual_second_source_store : forall order,
  eval_runtime_memref_store Index64 (store_cfg order) store_context (source_after_first order)
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 1] (FloatingBinding(FloatBits Binary16 2))=
    Returned(source_after_second order).
Proof. intros [];vm_compute;reflexivity. Qed.
Example actual_second_candidate_store : forall order,
  eval_runtime_memref_store Index64 (store_cfg order) store_context (candidate_after_first order)
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 1] (FloatingBinding(FloatBits Binary16 3))=
    Returned(candidate_after_second order).
Proof. intros [];vm_compute;reflexivity. Qed.
Example second_disjoint_store_completes_outputs : forall order,
  budgeted_memory_observation order [output_slot 2;output_slot 0] (fun _=>1)
    (source_after_second order) (candidate_after_second order) /\
  floating_observation_defined order [output_slot 2;output_slot 0] (source_after_second order).
Proof.
  intros order;destruct(first_approximate_store_initializes_only_processed_slot order) as [Prior Defined].
  eapply actual_floating_store_extend with (iw:=Index64) (cfg:=store_cfg order) (source_context:=store_context) (candidate_context:=store_context)
    (source_view:=store_view) (candidate_view:=store_view) (source_args:=[Bits Index 1])
    (candidate_args:=[Bits Index 1]) (reference:=2) (actual:=3) (offset:=2) (id:=0%nat).
  - exact Prior.
  - exact Defined.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - apply actual_second_source_store.
  - apply actual_second_candidate_store.
  - intros slot [<-|[]];unfold floating_slot_disjoint,output_slot;cbn;right;right;lia.
  - apply floating_budget_equivb_spec;vm_compute;reflexivity.
Qed.
Example complete_original_slot_order_may_differ : forall order,
  budgeted_memory_observation order [output_slot 0;output_slot 2] (fun _=>1)
    (source_after_second order) (candidate_after_second order).
Proof.
  intros order;apply budgeted_observation_complete_coverage with (processed:=[output_slot 2;output_slot 0]);
    [intros slot;cbn;tauto|exact(proj1(second_disjoint_store_completes_outputs order))].
Qed.
Example overlapping_slots_refused : ~floating_slot_disjoint (output_slot 0) (output_slot 1).
Proof. unfold floating_slot_disjoint,output_slot;cbn;intuition lia. Qed.
Example same_allocation_nonoutput_input_cells_exact : forall order,
  allocation_cells (with_cells store_allocation (write_bytes (allocation_cells store_allocation) 0
    (typed_storage_encode order {|typed_storage_kind:=FloatingStorage Binary16;typed_storage_bits:=0|}))) 8=
  allocation_cells (with_cells store_allocation (write_bytes (allocation_cells store_allocation) 0
    (typed_storage_encode order {|typed_storage_kind:=FloatingStorage Binary16;typed_storage_bits:=1|}))) 8.
Proof. intros [];vm_compute;reflexivity. Qed.
Example same_allocation_nonoutput_runtime_load : forall order,
  eval_runtime_memref_load Index64 (store_cfg order) store_context (source_after_second order)
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 4]=
  eval_runtime_memref_load Index64 (store_cfg order) store_context (candidate_after_second order)
    (FloatingMemrefBinding Binary16 store_view) [Bits Index 4].
Proof. intros [];vm_compute;reflexivity. Qed.
Example exact_nonoutput_frame_from_relation : forall order,
  memory_framing [output_slot 0;output_slot 2] (source_after_second order) (candidate_after_second order).
Proof.
  intros order;destruct(complete_original_slot_order_may_differ order) as [_ [Exact|[_ [Frame _]]]];[|exact Frame].
  intros id address Outside;specialize(Exact id);destruct(source_after_second order id),(candidate_after_second order id);
    try contradiction;[exact(proj2 Exact address)|exact I].
Qed.

Print Assumptions store_cfg.
Print Assumptions store_context.
Print Assumptions store_allocation.
Print Assumptions store_initial.
Print Assumptions store_view.
Print Assumptions output_slot.
Print Assumptions source_after_first.
Print Assumptions candidate_after_first.
Print Assumptions source_after_second.
Print Assumptions candidate_after_second.
Print Assumptions actual_first_source_store.
Print Assumptions actual_first_candidate_store.
Print Assumptions first_approximate_store_initializes_only_processed_slot.
Print Assumptions future_output_still_uninitialized.
Print Assumptions complete_numerical_relation_requires_completion.
Print Assumptions actual_second_source_store.
Print Assumptions actual_second_candidate_store.
Print Assumptions second_disjoint_store_completes_outputs.
Print Assumptions complete_original_slot_order_may_differ.
Print Assumptions overlapping_slots_refused.
Print Assumptions same_allocation_nonoutput_input_cells_exact.
Print Assumptions same_allocation_nonoutput_runtime_load.
Print Assumptions exact_nonoutput_frame_from_relation.

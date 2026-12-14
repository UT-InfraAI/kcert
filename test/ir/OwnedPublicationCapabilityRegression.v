(** * Publication-derived leader reads and byte ownership regressions. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory SequenceAdmission StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref MemoryTotality AccessEvents StaticScratch StaticAttributions AttributedInvocation
  LaunchContext ThreadStep Interleaving Barrier Ordering Trace.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Analyses Require Import publication.BlockWordPublication publication.BlockPublicationLedger collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication.
From Kcert.Test.ir Require Import OwnedBlockPhaseRegression.
Import ListNotations.
Open Scope Z_scope.
Definition owned_base:=listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)).
Definition partial_view:memref_descriptor:={|view_allocation:=100;view_element:=Store32;view_space:=WorkgroupSpace;
  view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition flag_view:memref_descriptor:={|view_allocation:=101;view_element:=Store32;view_space:=WorkgroupSpace;
  view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition owner_zero:access_context:={|context_block:=0;context_thread:=0|}.
Lemma owned_partial_access: dense_owned_word_access Index64 a100_byte_memory_config owner_zero owned_base partial_view 32.
Proof.
  destruct(owned_dense_word_access_derived settings declarations caller plan realization owner_zero partials 32 owned_base
    ltac:(vm_compute;auto)ltac:(left;reflexivity)eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(memory_initialized_extension_refl _))as [instance[Lookup Access]].
  vm_compute in Lookup;inversion Lookup;subst instance;exact Access.
Qed.
Lemma owned_flag_access: dense_owned_word_access Index64 a100_byte_memory_config owner_zero owned_base flag_view 32.
Proof.
  destruct(owned_dense_word_access_derived settings declarations caller plan realization owner_zero flags 32 owned_base
    ltac:(vm_compute;auto)ltac:(right;left;reflexivity)eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(memory_initialized_extension_refl _))as [instance[Lookup Access]].
  vm_compute in Lookup;inversion Lookup;subst instance;exact Access.
Qed.
Theorem every_released_partial_word_is_an_exact_fp32_runtime_load : forall memory lane raw,
  memory_initialized_extension owned_base memory ->0<=lane<32 ->initialized_word a100_byte_memory_config memory 100(4*lane)raw ->
  value_well_formed Index64(Bits(Integer W32)raw) ->exists event,
  traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero memory(FloatingMemrefBinding Binary32 partial_view)[Bits Index lane]=
    Returned(FloatingBinding(FloatBits Binary32 raw),event) /\event_owner event=owner_zero /\event_allocation event=100%nat /\
    event_width event=Store32 /\event_offset event=4*lane.
Proof.
  intros memory lane raw Extension Range Ready Valid.
  eapply dense_owned_exact_fp32_published_read;[eapply dense_owned_word_access_initialized_extension;[exact owned_partial_access|exact Extension]|exact Range|exact Ready|exact Valid].
Qed.
Theorem every_released_flag_word_is_an_exact_i32_runtime_load : forall memory lane raw,
  memory_initialized_extension owned_base memory ->0<=lane<32 ->initialized_word a100_byte_memory_config memory 101(4*lane)raw ->
  value_well_formed Index64(Bits(Integer W32)raw) ->exists event,
  traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero memory(MemrefBinding flag_view)[Bits Index lane]=
    Returned(ScalarBinding(Bits(Integer W32)raw),event) /\event_owner event=owner_zero /\event_allocation event=101%nat /\
    event_width event=Store32 /\event_offset event=4*lane.
Proof.
  intros memory lane raw Extension Range Ready Valid.
  eapply dense_owned_exact_i32_published_read;[eapply dense_owned_word_access_initialized_extension;[exact owned_flag_access|exact Extension]|exact Range|exact Ready|exact Valid].
Qed.
Definition store_load raw:=bind_execution(traced_runtime_memref_store Index64 a100_byte_memory_config owner_zero owned_base
  (FloatingMemrefBinding Binary32 partial_view)[Bits Index 0](FloatingBinding(FloatBits Binary32 raw)))
  (fun '(memory,_)=>bind_execution(traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero memory
    (FloatingMemrefBinding Binary32 partial_view)[Bits Index 0])(fun '(value,_)=>Returned value)).
Example actual_zero_publication_read_bits:store_load 0=Returned(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example actual_signed_zero_publication_read_bits:store_load 2147483648=Returned(FloatingBinding(FloatBits Binary32 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Example actual_nan_payload_publication_read_bits:store_load 2143289399=Returned(FloatingBinding(FloatBits Binary32 2143289399)).
Proof. vm_compute;reflexivity. Qed.
Example actual_nonfinite_publication_has_no_numerical_premise:store_load 2139095040=Returned(FloatingBinding(FloatBits Binary32 2139095040)).
Proof. vm_compute;reflexivity. Qed.
Example malformed_fp32_raw_publication_refused:returned(store_load 4294967296)=false.
Proof. vm_compute;reflexivity. Qed.
Example uninitialized_scratch_cannot_supply_read_facts:
  returned(traced_runtime_memref_load Index64 a100_byte_memory_config owner_zero owned_base(FloatingMemrefBinding Binary32 partial_view)[Bits Index 0])=false.
Proof. vm_compute;reflexivity. Qed.
Definition event lane offset:=access_event {|context_block:=0;context_thread:=lane|}WriteAccess 100
  {|allocation_domain:=WorkgroupDomain 0;allocation_base:=8448;allocation_size:=128;allocation_live:=true;
    allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}offset Store32(Bits(Integer W32)0)[0;0;0;0].
Example different_physical_lanes_have_disjoint_words:byte_conflictb(event 0 0)(event 1 4)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_lane_index_has_an_actual_conflict:byte_conflictb(event 0 0)(event 1 0)=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_lane_index_does_not_satisfy_publication_scope:~dense_lane_publication_event(event 1 0).
Proof. intros[_[_[_ Offset]]];cbn in Offset;discriminate. Qed.
Example whole_array_has_256_bytes:attribution_bytes partials+attribution_bytes flags=256.
Proof. reflexivity. Qed.
Theorem publication_adds_the_actual_lane_to_an_empty_ledger : forall iw cfg memory next event id lane raw,
  write_event_effect cfg memory next event ->event_allocation event=id ->event_width event=Store32 ->event_offset event=4*lane ->
  event_value event=Bits(Integer W32)raw ->value_well_formed iw(Bits(Integer W32)raw) ->published_lane_set iw cfg next id[lane].
Proof. intros;eapply actual_dense_publication_extends_ledger;try eassumption;apply published_lane_set_empty. Qed.
Theorem actual_release_establishes_complete_32_lane_scratch : forall state next selected wait,
  collective_settings state=settings ->release_block 0 state=Returned next ->nth_error(collective_threads state)0=Some selected ->
  collective_wait selected=Some wait ->waiting_lane_publication Index64 a100_byte_memory_config 100(block_of_thread selected)state ->
  published_dense_word_array Index64 a100_byte_memory_config(collective_memory next)partial_view 32.
Proof.
  intros state next selected wait Settings Released Selected Wait Ledger lane Range.
  eapply actual_complete_release_has_published_lane;try eassumption;rewrite Settings;exact Range.
Qed.
Theorem complete_published_partial_array_admits_the_leader_view : forall memory,
  memory_initialized_extension owned_base memory ->published_dense_word_array Index64 a100_byte_memory_config memory partial_view 32 ->
  admission_binding_models Index64 a100_byte_memory_config owner_zero memory(AdmissionFloatingView Binary32 32 true false)
    (FloatingMemrefBinding Binary32 partial_view).
Proof. intros;eapply dense_owned_published_floating_view_models;[eapply dense_owned_word_access_initialized_extension;[exact owned_partial_access|exact H]|exact H0]. Qed.

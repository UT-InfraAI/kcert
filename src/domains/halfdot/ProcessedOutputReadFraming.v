(** Checked input provenance discharges every dynamic read-frame obligation
    needed after earlier approximate output stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import execution.IterationControl readonly.ReadonlyPrefixReadSetTransport memory.NumericalOutputStore.
From Kcert.Analyses Require Import memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
Import ListNotations.
Open Scope Z_scope.

Lemma processed_output_slots_allocation:forall format allocation base index slots,
 processed_slots_before format allocation base index slots ->
 forall slot,In slot slots ->output_allocation slot=allocation.
Proof. intros format allocation base index slots Before slot Member;exact(proj1(proj2(Before _ Member))). Qed.

Theorem processed_checked_source_candidate_reads:forall order budget initial_source initial_candidate slots source candidate
 iw cfg signature schema values entries parameters environment output output_view instructions context format base index,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 processed_slots_before format(view_allocation output_view)base index slots ->
 processed_output_memory order budget initial_source initial_candidate slots source candidate ->
 prefix_load_memory_agreement iw cfg context instructions environment source candidate.
Proof.
 intros order budget initial_source initial_candidate slots source candidate iw cfg signature schema values entries parameters environment output output_view
 instructions context format base index Contract Parameters Output Checked Before[Observe _].
 eapply budgeted_checked_parameter_prefix_reads;[exact Contract|exact Parameters|exact Output|exact Checked|
   apply processed_output_slots_allocation with(format:=format)(base:=base)(index:=index);exact Before|exact Observe].
Qed.

Theorem processed_checked_original_source_reads:forall order budget initial_source initial_candidate slots source candidate
 iw cfg signature schema values entries parameters environment output output_view instructions context format base index,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 processed_slots_before format(view_allocation output_view)base index slots ->
 processed_output_memory order budget initial_source initial_candidate slots source candidate ->
 prefix_load_memory_agreement iw cfg context instructions environment initial_source source.
Proof.
 intros order budget initial_source initial_candidate slots source candidate iw cfg signature schema values entries parameters environment output output_view
 instructions context format base index Contract Parameters Output Checked Before[_[_[Headers[Frame _]]]].
 eapply framed_checked_parameter_prefix_reads;[exact Contract|exact Parameters|exact Output|exact Checked|
   apply processed_output_slots_allocation with(format:=format)(base:=base)(index:=index);exact Before|exact Headers|exact Frame].
Qed.

Theorem processed_checked_original_candidate_reads:forall order budget initial_source initial_candidate slots source candidate
 iw cfg signature schema values entries parameters environment output output_view instructions context format base index,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 processed_slots_before format(view_allocation output_view)base index slots ->
 processed_output_memory order budget initial_source initial_candidate slots source candidate ->
 prefix_load_memory_agreement iw cfg context instructions environment initial_candidate candidate.
Proof.
 intros order budget initial_source initial_candidate slots source candidate iw cfg signature schema values entries parameters environment output output_view
 instructions context format base index Contract Parameters Output Checked Before[_[_[_[_[Headers Frame]]]]].
 eapply framed_checked_parameter_prefix_reads;[exact Contract|exact Parameters|exact Output|exact Checked|
   apply processed_output_slots_allocation with(format:=format)(base:=base)(index:=index);exact Before|exact Headers|exact Frame].
Qed.

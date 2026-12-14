(** Processed output slots are defined after their actual stores. Exact bytes
    outside those slots and exact headers then preserve original initialization,
    without requiring any output bytes to be initialized on entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingNumericalBudget FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality TypedStorage.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Analyses Require Import memory.NumericalOutputStore.
Import ListNotations.
Open Scope Z_scope.

Definition floating_output_byteb slots id address:=existsb(fun slot=>
 Nat.eqb(output_allocation slot)id&&(output_offset slot<=?address)&&
 (address<?output_offset slot+Z.of_nat(floating_bytes(output_format slot))))slots.
Lemma floating_output_byteb_spec:forall slots id address,
 floating_output_byteb slots id address=true <->floating_output_byte slots id address.
Proof.
 intros slots id address;unfold floating_output_byteb,floating_output_byte.
 rewrite existsb_exists;split.
 - intros[slot[Member Checked]];repeat rewrite Bool.andb_true_iff in Checked.
   destruct Checked as[[Allocation Lower]Upper];apply Nat.eqb_eq in Allocation;apply Z.leb_le in Lower;apply Z.ltb_lt in Upper.
   exists slot;auto.
 - intros[slot[Member[Allocation[Lower Upper]]]];exists slot;split;[exact Member|].
   repeat rewrite Bool.andb_true_iff;repeat split;[apply Nat.eqb_eq|apply Z.leb_le|apply Z.ltb_lt];assumption.
Qed.

Lemma actual_read_bytes_defined_in_range:forall count cells offset bytes address,
 read_bytes cells offset count=Returned bytes ->offset<=address<offset+Z.of_nat count ->cell_initialized cells address.
Proof.
 induction count as[|count IH];intros cells offset bytes address Read Range;[cbn in Range;lia|].
 cbn[read_bytes]in Read.
 destruct(cells offset)as[byte|]eqn:Byte;[|discriminate].
 destruct(byte_validb byte)eqn:Valid;[|discriminate].
 destruct(read_bytes cells(offset+1)count)as[rest|reason| |reason|reason]eqn:Tail;
 cbn[bind_execution]in Read;try discriminate.
 destruct(Z.eq_dec address offset)as[->|Different].
 - exists byte;split;[exact Byte|apply byte_validb_spec;exact Valid].
 - eapply IH;[exact Tail|rewrite Nat2Z.inj_succ in Range;lia].
Qed.

Lemma actual_floating_slot_defined_bytes:forall order memory slot raw id allocation address,
 floating_slot_value order memory slot=Some raw ->output_allocation slot=id ->memory id=Some allocation ->
 output_offset slot<=address<output_offset slot+Z.of_nat(floating_bytes(output_format slot)) ->
 cell_initialized(allocation_cells allocation)address.
Proof.
 intros order memory slot raw id allocation address Value Identity Allocation Range.
 unfold floating_slot_value in Value;rewrite Identity,Allocation in Value.
 destruct(read_bytes(allocation_cells allocation)(output_offset slot)(floating_bytes(output_format slot)))
 as[bytes|reason| |reason|reason]eqn:Read;try discriminate.
 eapply actual_read_bytes_defined_in_range;eassumption.
Qed.

Theorem framed_defined_output_preserves_initialization:forall order slots initial final,
 memory_headers_equiv initial final ->memory_framing slots initial final ->
 floating_observation_defined order slots final ->memory_initialized_extension initial final.
Proof.
 intros order slots initial final Headers Frame Defined id;specialize(Headers id).
 destruct(initial id)as[first|]eqn:Initial;destruct(final id)as[last|]eqn:Final;try contradiction;[|exact I].
 split;[exact Headers|]. intros address Initialized.
 destruct(floating_output_byteb slots id address)eqn:Covered.
 - apply floating_output_byteb_spec in Covered as[slot[Member[Identity Range]]].
   destruct(Defined slot Member)as[raw[Value Valid]].
   eapply actual_floating_slot_defined_bytes;eassumption.
 - assert(Outside:~floating_output_byte slots id address).
   { intro Inside;apply floating_output_byteb_spec in Inside;congruence. }
   specialize(Frame id address Outside);rewrite Initial,Final in Frame.
   unfold cell_initialized in Initialized|-*;rewrite<-Frame;exact Initialized.
Qed.

Theorem processed_source_preserves_initialization:forall order budget initial_source initial_candidate slots source candidate,
 processed_output_memory order budget initial_source initial_candidate slots source candidate ->
 memory_initialized_extension initial_source source.
Proof.
 intros order budget initial_source initial_candidate slots source candidate[Observe[Defined[Headers[Frame Rest]]]].
 eapply framed_defined_output_preserves_initialization;eassumption.
Qed.

Lemma budgeted_observation_target_defined:forall order slots budget source candidate,
 budgeted_memory_observation order slots budget source candidate ->floating_observation_defined order slots source ->
 floating_observation_defined order slots candidate.
Proof.
 intros order slots budget source candidate Observe Defined.
 pose proof(budgeted_observation_defined_numerical _ _ _ _ _ Observe Defined)as[_[_ Outputs]].
 intros slot Member;destruct(Outputs slot Member)as[reference[actual[Source[Candidate[Bound[Reference[Valid Error]]]]]]].
 exists actual;auto.
Qed.

Theorem processed_candidate_preserves_initialization:forall order budget initial_source initial_candidate slots source candidate,
 processed_output_memory order budget initial_source initial_candidate slots source candidate ->
 memory_initialized_extension initial_candidate candidate.
Proof.
 intros order budget initial_source initial_candidate slots source candidate[Observe[Defined[_[_[Headers Frame]]]]].
 eapply framed_defined_output_preserves_initialization;[exact Headers|exact Frame|].
 eapply budgeted_observation_target_defined;eassumption.
Qed.

(** Memory permissions of the persistent cell. Both cells read earlier sequence
    outputs. LSTM also carries cell state; the GRU cell-state slots are unused.
    Every bound descriptor still has a physical placement, including unused
    operands and the write-only final hidden state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding MemoryEquivalence.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnKernel.
Open Scope Z_scope.

Definition rnn_read_slot (lstm:bool) k :=
 if (Nat.eqb k id_c0 || Nat.eqb k id_cn)%bool then lstm else negb (Nat.eqb k id_hn).
Definition rnn_write_slot (lstm:bool) k :=
 if Nat.eqb k id_cn then lstm else (5 <=? k)%nat.
Definition rnn_initialized_slot (lstm:bool) k := ((k <? 5)%nat && rnn_read_slot lstm k)%bool.
Definition rnn_slot_access lstm k mode :=
 match mode with ReadAccess=>rnn_read_slot lstm k | WriteAccess=>rnn_write_slot lstm k end.

Definition rnn_view_placement (memory:byte_memory) descriptor extent domain base :=
 exists a, memory (view_allocation descriptor)=Some a /\ allocation_domain a=domain /\
 allocation_base a=base /\ flat_view descriptor extent /\ allocation_live a=true /\
 forall i,0<=i<extent -> 4*i+4<=allocation_size a.

Lemma rnn_placement_ready : forall iw cfg owner mode memory descriptor extent domain base,
 view_at iw cfg owner mode memory descriptor extent domain base ->
 rnn_view_placement memory descriptor extent domain base.
Proof.
 intros * [a [Ready [D B]]]. exists a;split;[exact (ready_found _ _ _ _ _ _ _ _ Ready)|].
 split;[exact D|split;[exact B|split;[exact (ready_flat _ _ _ _ _ _ _ _ Ready)|]]].
 split;[exact (ready_live _ _ _ _ _ _ _ _ Ready)|];intros i I;eapply flat_bytes_inside;eassumption.
Qed.

Lemma rnn_placement_headers : forall memory other descriptor extent domain base,
 rnn_view_placement memory descriptor extent domain base -> memory_headers_equal memory other ->
 rnn_view_placement other descriptor extent domain base.
Proof.
 intros * [a [A [D [B [F [L Size]]]]]] Headers.
 specialize (Headers (view_allocation descriptor));rewrite A in Headers.
 destruct (other (view_allocation descriptor)) as [b|] eqn:At;[|discriminate].
 cbn [option_map] in Headers. assert (H:allocation_header a=allocation_header b) by congruence. destruct (header_fields _ _ H) as [Hd [Hb [Hs [Hl _]]]].
 exists b;split;[exact At|]. rewrite <-Hd,<-Hb,<-Hl,<-Hs;auto 6.
Qed.

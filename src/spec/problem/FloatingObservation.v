(** * Typed floating-point output observations with exact metadata and framing. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingValue FloatingResult ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage MemoryEquivalence.
Import ListNotations.
Open Scope Z_scope.
Record floating_output_slot := {
  output_format:floating_format;
  output_allocation:nat;
  output_offset:Z;
}.
Definition floating_output_byte slots id address : Prop := exists slot,
  In slot slots /\ output_allocation slot=id /\
  output_offset slot<=address<output_offset slot+Z.of_nat (floating_bytes (output_format slot)).
Definition floating_slot_value order memory slot := match memory (output_allocation slot) with
  | None=>None | Some allocation=>match read_bytes (allocation_cells allocation) (output_offset slot) (floating_bytes (output_format slot)) with
    | Returned bytes=>option_map typed_storage_bits (typed_storage_decode order (FloatingStorage (output_format slot)) bytes)
    | _=>None end end.
Definition memory_headers_equiv (left right:byte_memory) : Prop := forall id,
  match left id,right id with None,None=>True | Some a,Some b=>allocation_header a=allocation_header b | _,_=>False end.
Definition memory_framing slots (left right:byte_memory) : Prop := forall id address,
  ~floating_output_byte slots id address ->
  match left id,right id with None,None=>True | Some a,Some b=>allocation_cells a address=allocation_cells b address | _,_=>False end.
Definition floating_observation_defined order slots memory := forall slot,In slot slots ->
  exists raw,floating_slot_value order memory slot=Some raw /\ floating_raw_valid (output_format slot) raw.
Definition floating_memory_observation order slots (reference actual:byte_memory) : Prop :=
  memory_headers_equiv reference actual /\ memory_framing slots reference actual /\
  forall slot,In slot slots -> exists x y,
    floating_slot_value order reference slot=Some x /\ floating_slot_value order actual slot=Some y /\
    floating_result_equiv (output_format slot) x y.
Theorem memory_headers_equiv_refl : forall memory,memory_headers_equiv memory memory.
Proof. intros memory id;destruct (memory id);auto. Qed.
Theorem memory_headers_equiv_sym : forall left right,memory_headers_equiv left right -> memory_headers_equiv right left.
Proof. intros left right H id;specialize (H id);destruct (left id),(right id);try contradiction;auto. Qed.
Theorem memory_headers_equiv_trans : forall left middle right,
  memory_headers_equiv left middle -> memory_headers_equiv middle right -> memory_headers_equiv left right.
Proof. intros left middle right H1 H2 id;specialize (H1 id);specialize (H2 id);destruct (left id),(middle id),(right id);try contradiction;congruence || exact I. Qed.
Theorem memory_framing_refl : forall slots memory,memory_framing slots memory memory.
Proof. intros slots memory id address H;destruct (memory id);auto. Qed.
Theorem memory_framing_sym : forall slots left right,memory_framing slots left right -> memory_framing slots right left.
Proof. intros slots left right H id address Hout;specialize (H id address Hout);destruct (left id),(right id);try contradiction;auto. Qed.
Theorem memory_framing_trans : forall slots left middle right,
  memory_framing slots left middle -> memory_framing slots middle right -> memory_framing slots left right.
Proof. intros slots left middle right H1 H2 id address Hout;specialize (H1 id address Hout);specialize (H2 id address Hout);destruct (left id),(middle id),(right id);try contradiction;congruence || exact I. Qed.
Theorem floating_memory_observation_refl : forall order slots memory,
  floating_observation_defined order slots memory -> floating_memory_observation order slots memory memory.
Proof.
  intros order slots memory H;split;[apply memory_headers_equiv_refl|].
  split;[apply memory_framing_refl|]. intros slot Hin;destruct (H slot Hin) as [raw [Er Hv]].
  exists raw,raw;split;[exact Er|]. split;[exact Er|apply floating_result_equiv_refl;exact Hv].
Qed.
Theorem floating_memory_observation_sym : forall order slots left right,
  floating_memory_observation order slots left right -> floating_memory_observation order slots right left.
Proof.
  intros order slots left right [Hh [Hf Hs]];split;[apply memory_headers_equiv_sym;exact Hh|].
  split;[apply memory_framing_sym;exact Hf|]. intros slot Hin;destruct (Hs slot Hin) as [x [y [Ex [Ey Hr]]]].
  exists y,x;split;[exact Ey|]. split;[exact Ex|apply floating_result_equiv_sym;exact Hr].
Qed.
Theorem floating_memory_observation_trans : forall order slots left middle right,
  floating_memory_observation order slots left middle -> floating_memory_observation order slots middle right ->
  floating_memory_observation order slots left right.
Proof.
  intros order slots left middle right [Hh [Hf Hs]] [Hh' [Hf' Hs']].
  split;[eapply memory_headers_equiv_trans;eassumption|]. split;[eapply memory_framing_trans;eassumption|].
  intros slot Hin;destruct (Hs slot Hin) as [x [y [Ex [Ey Hr]]]];destruct (Hs' slot Hin) as [y' [z [Ey' [Ez Hr']]]].
  rewrite Ey in Ey';inversion Ey';subst y'. exists x,z;split;[exact Ex|]. split;[exact Ez|eapply floating_result_equiv_trans;eassumption].
Qed.
Theorem floating_memory_observation_defined : forall order slots left right,
  floating_memory_observation order slots left right ->
  floating_observation_defined order slots left /\ floating_observation_defined order slots right.
Proof.
  intros order slots left right [_ [_ H]];split;intros slot Hin;destruct (H slot Hin) as [x [y [Ex [Ey [Hx [Hy Hr]]]]]];
    [exists x;auto|exists y;auto].
Qed.
Theorem floating_slot_value_byte_equiv : forall order left right slot,
  byte_memory_equiv left right -> floating_slot_value order left slot=floating_slot_value order right slot.
Proof.
  intros order left right slot H;specialize (H (output_allocation slot));unfold floating_slot_value.
  destruct (left (output_allocation slot)) as [a|],(right (output_allocation slot)) as [b|];try contradiction;[|reflexivity].
  destruct H as [Hheaders Hcells]. rewrite (read_bytes_extensional (floating_bytes (output_format slot)) (allocation_cells a) (allocation_cells b) (output_offset slot) (fun address _=>Hcells address));reflexivity.
Qed.
Theorem exact_memory_implies_floating_observation : forall order slots left right,
  byte_memory_equiv left right -> floating_observation_defined order slots left ->
  floating_memory_observation order slots left right.
Proof.
  intros order slots left right He Hd;split.
  - intros id;specialize (He id);destruct (left id),(right id);try contradiction;auto;exact (proj1 He).
  - split.
    + intros id address Hout;specialize (He id);destruct (left id),(right id);try contradiction;auto;exact (proj2 He address).
    + intros slot Hin;destruct (Hd slot Hin) as [raw [Er Hv]].
      exists raw,raw;split;[exact Er|]. split;[rewrite <- (floating_slot_value_byte_equiv order left right slot He);exact Er|apply floating_result_equiv_refl;exact Hv].
Qed.
Theorem floating_observation_nonoutput_exact : forall order slots left right id address a b,
  floating_memory_observation order slots left right -> left id=Some a -> right id=Some b ->
  ~floating_output_byte slots id address -> allocation_header a=allocation_header b /\ allocation_cells a address=allocation_cells b address.
Proof. intros order slots left right id address a b [Hh [Hf Hs]] Ea Eb Hout;specialize (Hh id);specialize (Hf id address Hout);rewrite Ea,Eb in Hh,Hf;auto. Qed.

(** An encoded write defines one typed output slot. *)
Definition floating_write_memory order memory id allocation offset format raw :=
  replace_allocation memory id (with_cells allocation (write_bytes (allocation_cells allocation) offset
    (typed_storage_encode order {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}))).
Theorem floating_written_slot_value : forall order memory id allocation offset format raw,
  floating_raw_valid format raw ->
  floating_slot_value order (floating_write_memory order memory id allocation offset format raw)
    {|output_format:=format;output_allocation:=id;output_offset:=offset|}=Some raw.
Proof.
  intros order memory id allocation offset format raw Hv;unfold floating_slot_value,floating_write_memory;cbn [output_allocation output_offset output_format].
  rewrite replace_allocation_same;cbn [allocation_cells with_cells].
  replace (floating_bytes format) with (length (typed_storage_encode order
    {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}))
    by (rewrite typed_storage_encode_length;apply typed_floating_size).
  rewrite read_bytes_write_same by apply typed_storage_encode_valid.
  assert (Hs:typed_storage_valid {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}).
  { unfold typed_storage_valid;cbn;rewrite typed_floating_capacity;exact Hv. }
  pose proof (typed_storage_decode_encode order _ Hs) as Hd;cbn [typed_storage_kind] in Hd;rewrite Hd;reflexivity.
Qed.
Theorem floating_writes_observation : forall order memory id allocation offset format reference actual,
  floating_result_equiv format reference actual ->
  floating_memory_observation order [{|output_format:=format;output_allocation:=id;output_offset:=offset|}]
    (floating_write_memory order memory id allocation offset format reference)
    (floating_write_memory order memory id allocation offset format actual).
Proof.
  intros order memory id allocation offset format reference actual Hr.
  split.
  - intros other;unfold floating_write_memory,replace_allocation;destruct (Nat.eqb other id);cbn;
      [reflexivity|destruct (memory other);auto].
  - split.
    + intros other address Hout;unfold floating_write_memory,replace_allocation;destruct (Nat.eqb other id) eqn:E;
        [|destruct (memory other);auto].
      apply Nat.eqb_eq in E;subst other;cbn [allocation_cells with_cells].
      assert (Hrange:address<offset \/ offset+Z.of_nat (floating_bytes format)<=address).
      { destruct (Z_lt_ge_dec address offset);[auto|].
        destruct (Z_lt_ge_dec address (offset+Z.of_nat (floating_bytes format)));[|lia].
        exfalso;apply Hout;eexists;split;[left;reflexivity|];cbn;split;[reflexivity|lia]. }
      rewrite !write_bytes_frame;try reflexivity;
        rewrite typed_storage_encode_length;cbn [typed_storage_kind];rewrite typed_floating_size;exact Hrange.
    + intros slot [<-|[]];exists reference,actual;split.
      * apply floating_written_slot_value;exact (proj1 Hr).
      * split;[apply floating_written_slot_value;exact (proj1 (proj2 Hr))|exact Hr].
Qed.
Theorem floating_observation_transport : forall order slots left right left' right',
  byte_memory_equiv left left' -> byte_memory_equiv right right' -> floating_memory_observation order slots left right ->
  floating_memory_observation order slots left' right'.
Proof.
  intros order slots left right left' right' El Er Ho.
  destruct (floating_memory_observation_defined _ _ _ _ Ho) as [Hl Hr].
  eapply floating_memory_observation_trans.
  - apply floating_memory_observation_sym;apply exact_memory_implies_floating_observation;[exact El|exact Hl].
  - eapply floating_memory_observation_trans;[exact Ho|apply exact_memory_implies_floating_observation;[exact Er|exact Hr]].
Qed.
